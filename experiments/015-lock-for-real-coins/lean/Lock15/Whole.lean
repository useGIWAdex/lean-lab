/- The whole program, from its entry point: an accepted `create` makes a lock, and until the date comes the lock and its
coins stay, whatever the network accepts. -/
import Lock15.Withdraw
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
open LeanSVM.Verify.HandlerContract
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 1000000

/-- A transaction to the program at `progId` that turns the chain `c` into `c'`. `cpi` is how the called programs behave:
it can be any, and each theorem says what it needs of it. -/
structure Tx (cpi : VerifyCpiHandler) (c c' : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) : Prop where
  /-- it fits the network's limits -/
  bounds : AgaveTxBounds c metas signers ix
  /-- no account is listed twice -/
  once : (metas.map TxAccMeta.key).Nodup
  /-- every account on the chain holds some lamports, as on the network -/
  live : LiveChain c
  /-- the network runs the program -/
  exec : executeChainTxnWithCpi c progId entrypoint metas signers ix cpi = c'

/-- A transaction that changed something was accepted, and ran one of the three instructions. -/
theorem Tx.ran {cpi : VerifyCpiHandler} {c c' : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (tx : Tx cpi c c' progId metas signers ix) (changed : c' ≠ c) :
    ∃ post, c' = commitTx c metas signers post ∧
      entrypoint ACC_MEM_LO ((canonical (ix := ix) (sg := signers) tx.bounds progId).sPreCpi cpi) = .ok () post := by
  have exec := tx.exec
  have code : executeChainTxnWithCpi c progId entrypoint metas signers ix cpi =
      match entrypoint ACC_MEM_LO ((canonical (ix := ix) (sg := signers) tx.bounds progId).sPreCpi cpi) with
      | .ok () post => commitTx c metas signers post
      | .err _ _ => c := rfl
  rw [code] at exec
  split at exec
  · next post run => exact ⟨post, exec.symm, run⟩
  · exact absurd exec.symm changed

/-- Instruction 0, whole. If the network accepts a `create` and something changed, then the account in place 0 was not
in use before and is now a lock in the sense of `Locked`: its vault is the account in place 3, untouched, which belongs to
this lock's own derived address; its coin is the mint in place 2, its owner the account in place 1, its date the one that
the instruction names. The mint belongs to the same token program as the vault, nobody can freeze its coins, and it has no
extension but the allowed ones. Every other account is the same. It holds however the called programs behave. -/
theorem create_locks {cpi : VerifyCpiHandler} {c c' : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (tx : Tx cpi c c' progId metas signers ix) (opcode : byteArrayRead ix 0 = 0) (changed : c' ≠ c) :
    ∃ k owner mint vault authority v m,
      (metas[0]?).map TxAccMeta.key = some k ∧ (metas[1]?).map TxAccMeta.key = some owner ∧
      (metas[2]?).map TxAccMeta.key = some mint ∧ (metas[3]?).map TxAccMeta.key = some vault ∧
      byteArrayRead (c.acctOrEmpty k).data 0 = 0 ∧
      c.accts vault = some v ∧ c.accts mint = some m ∧ m.owner = v.owner ∧ PlainMint m.data ∧
      Locked c' progId k ⟨vault, mint, owner, authority, byteArrayRead ix 1⟩ (byteArrayReadU64 ix 2) v ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) := by
  obtain ⟨post, rfl, run⟩ := tx.ran changed
  have nd := full (ix := ix) (progId := progId) tx.bounds tx.once
  generalize canonical (ix := ix) (sg := signers) tx.bounds progId = b at run nd
  rcases dispatch tx.bounds b run with ⟨L4, -, run⟩ | ⟨-, op, -⟩ | ⟨-, op, -⟩
  · obtain ⟨-, only, free, v, m, authority, hv, hm, same, plain, L⟩ := create_here tx.bounds b nd L4 tx.live run
    have others : ∀ k' a, k' ≠ (metas[0]'(by omega)).key → c.accts k' = some a → (commitTx c metas signers post).accts k' = some a :=
      fun k' a ne ha => others_same tx.bounds b nd (by omega) only tx.live ne ha
    exact ⟨_, _, _, _, authority, v, m, at_key (by omega), at_key (by omega), at_key (by omega), at_key (by omega), free,
      hv, hm, same, plain, L, others⟩
  · rw [opcode] at op; exact absurd op (by decide)
  · rw [opcode] at op; exact absurd op (by decide)

/-- What `stays_locked` needs of a transaction about the lock `k`, besides `Tx`. -/
structure Plain (progId k authority : Pubkey) (metas : List TxAccMeta) : Prop where
  /-- at least one account is listed, and it is not another lock with the same derived address -/
  some_ : 0 < metas.length
  noTwin : NoTwin progId k authority (metas[0]'some_).key
  /-- the lock program is not itself a token program -/
  notToken : ¬ TokenProgram progId

/-- Whatever the network accepts before the date, whoever signs it and whichever lock it is about: the lock is still
there with the same terms, its date has not come closer, and its vault has lost no coin. -/
theorem stays_locked {cpi : VerifyCpiHandler} (arrive : TokensArrive cpi)
    {c c' : Chain} {progId k : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : Terms}
    (tx : Tx cpi c c' progId metas signers ix) (plain : Plain progId k t.authority metas)
    {date : UInt64} {v : ChainAcct} (L : Locked c progId k t date v) (early : c.unixTimestamp < date) :
    ∃ date' v', date ≤ date' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat ∧ Locked c' progId k t date' v' := by
  by_cases changed : c' = c
  · exact ⟨date, v, UInt64.le_refl _, Nat.le_refl _, changed ▸ L⟩
  obtain ⟨post, rfl, run⟩ := tx.ran changed
  have L0 := plain.some_
  have nd := full (ix := ix) (progId := progId) tx.bounds tx.once
  have paid := fun L7 => withdraw_paid (cpi := cpi) (ix := ix) (progId := progId) (post := post) tx.bounds tx.once L7
  generalize canonical (ix := ix) (sg := signers) tx.bounds progId = b at run nd paid
  by_cases here : (metas[0]'L0).key = k
  · subst here
    rcases dispatch tx.bounds b run with ⟨L4, -, run⟩ | ⟨L7, -, run⟩ | ⟨-, -, run⟩
    · obtain ⟨-, -, free, -⟩ := create_here tx.bounds b nd L4 tx.live run
      obtain ⟨A, hA, -, -, b0, -⟩ := L.lock
      rw [acctOrEmpty_eq hA, b0] at free
      exact absurd free (by decide)
    · obtain ⟨u, P⟩ := paid L7 run
      obtain ⟨A, hA, -, zA, -, -, -, -, -, dA⟩ := L.lock
      have S := slot_at b nd L0
      rw [show b.acct ⟨0, L0⟩ = A from acctOrEmpty_eq hA] at S
      have due := P.due
      rw [show b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + 104) = date from (S.word (o := 104) (by omega)).trans dA] at due
      have h1 := UInt64.lt_iff_toNat_lt.mp early
      have h2 := UInt64.le_iff_toNat_le.mp due
      omega
    · obtain ⟨o, E⟩ := extend_run run
      obtain ⟨le, L'⟩ := extend_here tx.bounds b nd L0 tx.live E L
      exact ⟨_, v, le, Nat.le_refl _, L'⟩
  · rcases dispatch tx.bounds b run with ⟨L4, -, run⟩ | ⟨L7, -, run⟩ | ⟨-, -, run⟩
    · obtain ⟨size, only, -⟩ := create_here tx.bounds b nd L4 tx.live run
      exact ⟨date, v, UInt64.le_refl _, Nat.le_refl _, carry_others tx.bounds b nd L0 only tx.live size L (fun e => here e.symm)⟩
    · obtain ⟨u, P⟩ := paid L7 run
      obtain ⟨v', R, L'⟩ := withdraw_elsewhere arrive tx.bounds b nd L7 tx.live plain.notToken P L plain.noTwin here
      exact ⟨date, v', UInt64.le_refl _, R.coins, L'⟩
    · obtain ⟨o, E⟩ := extend_run run
      exact ⟨date, v, UInt64.le_refl _, Nat.le_refl _,
        carry_others tx.bounds b nd L0 (extend_only b nd L0 E).1 tx.live E.lock.size L (fun e => here e.symm)⟩

/-- What everybody else can do to a lock without this program: nothing, or send coins to its vault. On the network this
holds because only the program that owns an account can change its data, because only this program can sign for the
vault's authority, and because nobody can freeze a coin whose mint has no freeze authority. It is a hypothesis here. -/
structure Outside (c c' : Chain) (k vault : Pubkey) : Prop where
  lock : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  coins : ∀ v, c.accts vault = some v → ∃ v', c'.accts vault = some v' ∧ Received v v'

/-- Every history that begins at the chain `c₀` and in which each transaction to the program runs before `date`. -/
inductive Before (cpi : VerifyCpiHandler) (c₀ : Chain) (progId k : Pubkey) (t : Terms) (date : UInt64) : Chain → Prop where
  | start : Before cpi c₀ progId k t date c₀
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (before : Before cpi c₀ progId k t date c)
      (early : c.unixTimestamp < date) (tx : Tx cpi c c' progId metas signers ix) (plain : Plain progId k t.authority metas) :
      Before cpi c₀ progId k t date c'
  | outside {c c' : Chain} (before : Before cpi c₀ progId k t date c) (o : Outside c c' k t.vault) : Before cpi c₀ progId k t date c'

/-- The whole program, every history: until the date comes, the lock keeps its terms and the vault never has fewer coins
than at the start. -/
theorem never_early {cpi : VerifyCpiHandler} (arrive : TokensArrive cpi) {c₀ c : Chain} {progId k : Pubkey} {t : Terms}
    {date : UInt64} {v : ChainAcct} (L : Locked c₀ progId k t date v) (h : Before cpi c₀ progId k t date c) :
    ∃ date' v', date ≤ date' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat ∧ Locked c progId k t date' v' := by
  induction h with
  | start => exact ⟨date, v, UInt64.le_refl _, Nat.le_refl _, L⟩
  | next _ early tx plain ih =>
    obtain ⟨d, w, d1, w1, L1⟩ := ih
    obtain ⟨d', w', d2, w2, L2⟩ := stays_locked arrive tx plain L1 (UInt64.lt_of_lt_of_le early d1)
    exact ⟨d', w', UInt64.le_trans d1 d2, Nat.le_trans w1 w2, L2⟩
  | outside _ o ih =>
    obtain ⟨d, w, d1, w1, L1⟩ := ih
    obtain ⟨w', hw', R⟩ := o.coins w L1.vault.1
    exact ⟨d, w', d1, Nat.le_trans w1 R.coins, L1.carry (fun a ha => by
      obtain ⟨a', ha', oa', da'⟩ := o.lock a ha
      exact ⟨a', ha', oa', by rw [da'], fun _ _ => by rw [da'], fun h => by rw [da']; exact h⟩) hw' R⟩
end Lock15
