/- A limit for a whole day: what the trader can take out of a vault in any stretch of time, however many instructions
it sends. `vault_safe` is about one instruction. Here the draws are added up. -/
import Vault.Whole
import Vault.Coins
open LeanSVM LeanSVM.Verify
namespace Vault
variable {progId k : Pubkey}

/-- What can happen between two instructions of this program: time passes, and others send the vault SOL. On the network
only the program that owns an account can take its lamports or change its data. It is a hypothesis here. -/
structure Meanwhile (c c' : Chain) (k : Pubkey) : Prop where
  later : c.unixTimestamp.toNat ≤ c'.unixTimestamp.toNat
  vault : ∀ A, c.accts k = some A → ∃ A', c'.accts k = some A' ∧ A'.owner = A.owner ∧ A'.data = A.data ∧
    A.lamports.toNat ≤ A'.lamports.toNat

/-- Any number of instructions of this program, by anybody except the owner of the vault `k`, in any order and with
other people's activity in between. They may be about this vault or about another one. -/
inductive Quiet (progId k : Pubkey) : Chain → Chain → Prop where
  | start {c : Chain} : Quiet progId k c c
  | next {a c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (before : Quiet progId k a c)
      (tx : Tx c c' progId metas signers ix) (owner : ∀ A, c.accts k = some A → ownerOf A ∉ signers) : Quiet progId k a c'
  | wait {a c c' : Chain} (before : Quiet progId k a c) (m : Meanwhile c c' k) : Quiet progId k a c'

/-- An instruction doesn't move the clock. -/
theorem same_clock {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (tx : Tx c c' progId metas signers ix) :
    c'.unixTimestamp = c.unixTimestamp := by
  obtain ⟨_, exec⟩ := tx.exec
  subst exec
  simp only [executeChainTxnWithCpi]
  split <;> rfl

/-- After `n` draws: `n` times `max` at most is gone, and the next draw has to wait until `n` gaps after the beginning. -/
theorem counted {a c : Chain} {A : ChainAcct} (V : IsVault a progId k A) (h : Quiet progId k a c) :
    ∃ B n, IsVault c progId k B ∧ maxOf B = maxOf A ∧ gapOf B = gapOf A ∧ a.unixTimestamp.toNat ≤ c.unixTimestamp.toNat ∧
      A.lamports.toNat ≤ B.lamports.toNat + n * (maxOf A).toNat ∧
      (n = 0 ∨ a.unixTimestamp.toNat + n * (gapOf A).toNat ≤ (nextOf B).toNat ∧
        (nextOf B).toNat ≤ c.unixTimestamp.toNat + (gapOf A).toNat) := by
  induction h with
  | start => exact ⟨A, 0, V, rfl, rfl, Nat.le_refl _, by omega, .inl rfl⟩
  | wait _ m ih =>
    obtain ⟨B, n, W, hm, hg, t, l, r⟩ := ih
    obtain ⟨B', h1, h2, h3, h4⟩ := m.vault B W.here
    have := m.later
    refine ⟨B', n, W.stays h1 h2 h3, by unfold maxOf; rw [h3]; exact hm, by unfold gapOf; rw [h3]; exact hg, by omega, by omega, ?_⟩
    have e : nextOf B' = nextOf B := by unfold nextOf; rw [h3]
    rw [e]; omega
  | next _ tx o ih =>
    obtain ⟨B, n, W, hm, hg, t, l, r⟩ := ih
    obtain ⟨B', W', D⟩ := vault_safe tx W
    have no := o B W.here
    have clk := same_clock tx
    cases D with
    | kept d m =>
      refine ⟨B', n, W', by unfold maxOf; rw [d]; exact hm, by unfold gapOf; rw [d]; exact hg, by rw [clk]; exact t, by omega, ?_⟩
      have e : nextOf B' = nextOf B := by unfold nextOf; rw [d]
      rw [e, clk]; exact r
    | limits h => exact absurd h no
    | withdrawn _ h => exact absurd h no
    | drawn amt _ P small due next =>
      have less := P.less
      have due := UInt64.le_iff_toNat_le.mp due
      rw [hm] at small; rw [hg] at next
      have s1 : (n + 1) * (maxOf A).toNat = n * (maxOf A).toNat + (maxOf A).toNat := Nat.succ_mul ..
      have s2 : (n + 1) * (gapOf A).toNat = n * (gapOf A).toNat + (gapOf A).toNat := Nat.succ_mul ..
      refine ⟨B', n + 1, W', (u64_same fun i _ _ => P.same i (by omega) (by omega)).trans hm,
        (u64_same fun i _ _ => P.same i (by omega) (by omega)).trans hg, by rw [clk]; exact t, by omega, .inr ?_⟩
      rw [clk, next, s2]
      rcases r with rfl | r <;> omega

/-- While the owner signs nothing, a vault loses in any stretch of time at most `max` for every `gap` that fits into it,
and once more. It doesn't matter how many instructions are sent, who signs them, or which programs they call. -/
theorem loss_over_time {a c : Chain} {A : ChainAcct} (V : IsVault a progId k A) (h : Quiet progId k a c) (gap : 0 < (gapOf A).toNat) :
    ∃ B, IsVault c progId k B ∧ maxOf B = maxOf A ∧ gapOf B = gapOf A ∧
      A.lamports.toNat ≤ B.lamports.toNat +
        ((c.unixTimestamp.toNat - a.unixTimestamp.toNat) / (gapOf A).toNat + 1) * (maxOf A).toNat := by
  obtain ⟨B, n, W, hm, hg, t, l, r⟩ := counted V h
  refine ⟨B, W, hm, hg, Nat.le_trans l (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)⟩
  rcases r with rfl | r
  · exact Nat.zero_le _
  · cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      have s : (m + 1) * (gapOf A).toNat = m * (gapOf A).toNat + (gapOf A).toNat := Nat.succ_mul ..
      exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le gap).mpr (by omega))

/-- A day. -/
theorem day_limit {a c : Chain} {A : ChainAcct} (V : IsVault a progId k A) (h : Quiet progId k a c) (gap : 0 < (gapOf A).toNat)
    (day : c.unixTimestamp.toNat ≤ a.unixTimestamp.toNat + 86400) :
    ∃ B, IsVault c progId k B ∧ A.lamports.toNat ≤ B.lamports.toNat + (86400 / (gapOf A).toNat + 1) * (maxOf A).toNat := by
  obtain ⟨B, W, _, _, l⟩ := loss_over_time V h gap
  exact ⟨B, W, Nat.le_trans l (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))) _)⟩

/-- Daemok's numbers on the test network: 0.05 SOL at most, once in 2 hours. That is 0.65 SOL in a day at most. -/
theorem daemoks_day {a c : Chain} {A : ChainAcct} (V : IsVault a progId k A) (h : Quiet progId k a c)
    (max : maxOf A = 50000000) (gap : gapOf A = 7200) (day : c.unixTimestamp.toNat ≤ a.unixTimestamp.toNat + 86400) :
    ∃ B, IsVault c progId k B ∧ A.lamports.toNat ≤ B.lamports.toNat + 650000000 := by
  have := day_limit V h (by rw [gap]; decide) day
  rw [max, gap] at this
  exact this
end Vault
