/- What a lock is on the chain, and which instruction the program ran. -/
import Lock15.Rule
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
open LeanSVM.Verify.HandlerContract
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 1000000

/-- What a lock says of itself, apart from its date. None of it ever changes. -/
structure Terms where
  /-- the account with the locked coins -/
  vault : Pubkey
  /-- the coin -/
  mint : Pubkey
  /-- who can take the coins out when the date has come -/
  owner : Pubkey
  /-- the address, derived from the lock, that the vault belongs to -/
  authority : Pubkey
  bump : UInt8

/-- Chain `c` has a lock at `k`, with the terms `t`, that opens at `date`. `v` is its vault: a token account of 165 bytes
that belongs to the lock's own derived address, and that nobody else was allowed to spend from or to close. -/
structure Locked (c : Chain) (progId k : Pubkey) (t : Terms) (date : UInt64) (v : ChainAcct) : Prop where
  lock : ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.data.size = 112 ∧ byteArrayRead a.data 0 = 1 ∧
    byteArrayRead a.data 1 = t.bump ∧ byteArrayReadPubkey a.data 8 = t.mint ∧ byteArrayReadPubkey a.data 40 = t.vault ∧
    byteArrayReadPubkey a.data 72 = t.owner ∧ byteArrayReadU64 a.data 104 = date
  vault : c.accts t.vault = some v ∧ v.data.size = 165
  token : TokenProgram v.owner
  coin : byteArrayReadPubkey v.data 0 = t.mint
  ours : byteArrayReadPubkey v.data 32 = t.authority
  derived : pdaDerive (pda3SeedsBytes tag k t.bump) (pubkeyToBytes progId) = pubkeyToBytes t.authority
  noDelegate : byteArrayReadU32 v.data 72 = 0
  inUse : byteArrayRead v.data 108 = 1
  noCloser : byteArrayReadU32 v.data 129 = 0

/-- A lock and a vault whose bytes are as before, but for the date and the count of coins. -/
theorem Locked.carry {c c' : Chain} {progId k : Pubkey} {t : Terms} {date date' : UInt64} {v v' : ChainAcct}
    (L : Locked c progId k t date v)
    (lock : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (∀ i, i < 104 → byteArrayRead a'.data i = byteArrayRead a.data i) ∧
      (byteArrayReadU64 a.data 104 = date → byteArrayReadU64 a'.data 104 = date'))
    (vault : c'.accts t.vault = some v') (received : Received v v') : Locked c' progId k t date' v' := by
  obtain ⟨A, hA, oA, zA, b0, b1, b8, b40, b72, d⟩ := L.lock
  obtain ⟨A', hA', oA', zA', same, d'⟩ := lock A hA
  have vz := L.vault.2
  have byte : ∀ i, i < 165 → ¬ (64 ≤ i ∧ i < 72) → byteArrayRead v'.data i = byteArrayRead v.data i :=
    fun i h n => received.rest i (by omega) n
  exact ⟨⟨A', hA', oA'.trans oA, zA'.trans zA, (same 0 (by omega)).trans b0, (same 1 (by omega)).trans b1,
      (pubkey_same fun i _ _ => same i (by omega)).trans b8, (pubkey_same fun i _ _ => same i (by omega)).trans b40,
      (pubkey_same fun i _ _ => same i (by omega)).trans b72, d' d⟩,
    ⟨vault, received.size.trans vz⟩, received.owner ▸ L.token,
    (pubkey_same fun i _ _ => byte i (by omega) (by omega)).trans L.coin,
    (pubkey_same fun i _ _ => byte i (by omega) (by omega)).trans L.ours, L.derived,
    (u32_same fun i _ _ => byte i (by omega) (by omega)).trans L.noDelegate,
    (byte 108 (by omega) (by omega)).trans L.inUse,
    (u32_same fun i _ _ => byte i (by omega) (by omega)).trans L.noCloser⟩

theorem Received.refl (v : ChainAcct) : Received v v := ⟨rfl, rfl, fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}

/-- Where the instruction data begins in memory. -/
abbrev ixAt (b : TxSlotBundle c metas signers ix progId metas.length) : Ptr := afterAccsPtr ACC_MEM_LO b.specs + 8

/-- Which instruction ran. -/
theorem dispatch (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    {post : SvmState} (run : entrypoint ACC_MEM_LO (b.sPreCpi cpi) = .ok () post) :
    (4 ≤ metas.length ∧ byteArrayRead ix 0 = 0 ∧
      create (b.slotPtr 0) b.progIdPtr (ixAt b) (UInt64.ofNat ix.size) (b.sPreCpi cpi) = .ok () post) ∨
    (7 ≤ metas.length ∧ byteArrayRead ix 0 = 1 ∧ withdraw (b.slotPtr 0) b.progIdPtr (b.sPreCpi cpi) = .ok () post) ∨
    (2 ≤ metas.length ∧ byteArrayRead ix 0 = 2 ∧
      extend (b.slotPtr 0) b.progIdPtr (ixAt b) (UInt64.ofNat ix.size) (b.sPreCpi cpi) = .ok () post) := by
  have parse := (DispatchAuto.AccountCursorChain.of_valid (b.validInputWithCpi cpi)).parse
  have few : ∀ k : UInt64, UInt64.ofNat b.specs.length ≥ k → k.toNat ≤ metas.length := fun k hk => by
    have le := bounds.1
    have := UInt64.le_iff_toNat_le.mp hk
    rwa [show b.specs.length = metas.length from txAccSpecs_length c metas signers, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  have need : ∀ {q : Bool} {e : UInt64} {m : SolanaM Unit} {s t : SvmState}, (SolanaM.require q e >>= fun _ => m) s = .ok () t → q = true ∧ m s = .ok () t := by
    intro q e m s t h
    obtain ⟨_, u, h1, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r, rfl⟩ := (require_ok_iff q e _ s u).mp h1
    exact ⟨r, h2⟩
  unfold entrypoint at run
  replace run := (bind_ok_iff ..).mp run
  obtain ⟨⟨n, a0, ixS, pid⟩, s1, h1, run⟩ := run
  rw [parse] at h1
  cases h1
  dsimp only at run
  replace run := need run
  obtain ⟨size, run⟩ := run
  replace run := (bind_ok_iff ..).mp run
  obtain ⟨op, s2, h2, run⟩ := run
  have room : 1 ≤ ix.size := by
    have le := bounds.2.2
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true size)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  have code : op = byteArrayRead ix 0 := (SvmStep.ok.inj h2).1.symm.trans (byte0 bounds b room rfl)
  obtain rfl : b.sPreCpi cpi = s2 := (SvmStep.ok.inj h2).2
  split at run
  · rename_i o
    replace run := need run
    exact .inl ⟨few _ (of_decide_eq_true run.1), code ▸ eq_of_beq o, run.2⟩
  split at run
  · rename_i o
    replace run := need run
    exact .inr (.inl ⟨few _ (of_decide_eq_true run.1), code ▸ eq_of_beq o, run.2⟩)
  split at run
  · rename_i o
    replace run := need run
    exact .inr (.inr ⟨few _ (of_decide_eq_true run.1), code ▸ eq_of_beq o, run.2⟩)
  · cases run

def cursorOf (p : Ptr) (dup : UInt8) (len : UInt64) : Ptr :=
  if dup == ABI.nonDupMarker then p + (len + ABI.accStrideRoundAdd &&& ABI.align8Mask) else p + 8

theorem step_cursor (p : Ptr) (s : SvmState) :
    AccountView.nextCursor p s = .ok (cursorOf p (s.readU8 p) (s.readU64 (p + ABI.accDataLenOffset))) s := by
  unfold AccountView.nextCursor cursorOf
  change (if s.readU8 p == ABI.nonDupMarker then _ else _ : SolanaM Ptr) s = _
  split <;> rfl

/-- The next account in memory is the next one of the transaction. -/
theorem next_slot (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) {i : Nat}
    (hi : i < metas.length) {s : SvmState} (same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    {q : Ptr} (e : AccountView.nextCursor (b.slotPtr i) s = .ok q s) : q = b.slotPtr (i + 1) := by
  have S := slot_at b nd hi
  have N := b.nextCursor_at_cpi defaultCpiHandler hi
  have lo := S.lo; have h := S.hi
  have a : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 := SplTokenSpecs.ptr_add 80 80 (by omega)
  have w : s.readU64 (b.slotPtr i + ABI.accDataLenOffset) = (b.sPreCpi defaultCpiHandler).readU64 (b.slotPtr i + ABI.accDataLenOffset) :=
    word_same (s := b.sPre) (by omega) fun x h1 _ => same x (by omega)
  have d : s.readU8 (b.slotPtr i) = (b.sPreCpi defaultCpiHandler).readU8 (b.slotPtr i) := same _ lo
  rw [step_cursor] at e N
  rw [w, d] at e
  exact (SvmStep.ok.inj e).1.symm.trans (SvmStep.ok.inj N).1
end
end Lock15
