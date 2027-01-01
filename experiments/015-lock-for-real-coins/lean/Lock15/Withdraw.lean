/- Instruction 1: what it checked, and what one of another lock can do to this lock. -/
import Lock15.Create
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.CallRecord LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
open LeanSVM.Verify.HandlerContract
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 1000000

/-- SHA-256 gives no two locks the same derived address: if `first` has the address of the lock `k`, it is `k`. -/
def NoTwin (progId k authority first : Pubkey) : Prop :=
  ∀ bump, pdaDerive (pda3SeedsBytes tag first bump) (pubkeyToBytes progId) = pubkeyToBytes authority → first = k

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}

theorem in_commitTx (live : LiveChain c) {s : SvmState} {k : Pubkey} {a : ChainAcct} :
    (commitTx c metas signers s).accts k = some a ↔ (commitIx c metas signers s).accts k = some a ∧ a.lamports ≠ 0 := by
  rw [← reapZeroLamportAccounts_commitIx_eq_commitTx c metas signers s live]
  exact reapZeroLamportAccounts_accts_some

/-- While only the stack has changed, the accounts are as they were. -/
theorem still (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) (live : LiveChain c) {u : SvmState} {n : Nat} (on : OnStack (b.sPreCpi cpi) u n)
    {k : Pubkey} {a : ChainAcct} (ha : c.accts k = some a) : (commitIx c metas signers u).accts k = some a := by
  refine ((in_commitTx live).mp (same_back bounds b nd ha (fun k _ => live k) fun j hj _ x h1 _ => ?_)).1
  have := (slot_at b nd hj).lo
  have up : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact on.mem x (by omega)

/-- What an accepted `withdraw` checked and called, in terms of the transaction. -/
structure Paid (b : TxSlotBundle c metas signers ix progId metas.length) (L7 : 7 ≤ metas.length) (cpi : VerifyCpiHandler)
    (u post : SvmState) : Prop where
  due : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + 104) ≤ c.unixTimestamp
  on : OnStack (b.sPreCpi cpi) u 128
  token : TokenProgram (metas[6]'(by omega)).key
  source : (c.acctOrEmpty (metas[3]'(by omega)).key).owner = (metas[6]'(by omega)).key
  dest : (c.acctOrEmpty (metas[4]'(by omega)).key).owner = (metas[6]'(by omega)).key
  destSize : 165 ≤ (c.acctOrEmpty (metas[4]'(by omega)).key).data.size
  authority : ∃ bump, pdaDerive (pda3SeedsBytes tag (metas[0]'(by omega)).key bump) (pubkeyToBytes progId) =
    pubkeyToBytes (readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 3) + 32))
  call : ∃ amount decimals, AfterCall cpi (metas[6]'(by omega)).key (transferCheckedData amount decimals)
      (transferAccounts (metas[3]'(by omega)).key (metas[2]'(by omega)).key (metas[4]'(by omega)).key (metas[5]'(by omega)).key)
      (commitIx c metas signers u) (commitIx c metas signers post)
  others : ∀ key, key ≠ (metas[3]'(by omega)).key → key ≠ (metas[4]'(by omega)).key →
      (commitIx c metas signers post).accts key = (commitIx c metas signers u).accts key
end

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}

theorem withdraw_paid (bounds : AgaveTxBounds c metas signers ix) (once : (metas.map TxAccMeta.key).Nodup) (L7 : 7 ≤ metas.length)
    {post : SvmState}
    (run : withdraw ((canonical (ix := ix) (sg := signers) bounds progId).slotPtr 0) (canonical (ix := ix) (sg := signers) bounds progId).progIdPtr
      ((canonical (ix := ix) (sg := signers) bounds progId).sPreCpi cpi) = .ok () post) :
    ∃ u, Paid (canonical (ix := ix) (sg := signers) bounds progId) L7 cpi u post := by
  have nd := full (ix := ix) (progId := progId) bounds once
  generalize hb : canonical (ix := ix) (sg := signers) bounds progId = b at run nd ⊢
  have sp : (b.sPreCpi cpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have big : 1000 < STACK_MEM_HI.toNat := by decide
  have up : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨w, u, o, m, v, d, a, k, W⟩ := withdraw_run (by omega) (by omega) run
  have pre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → w.mem x = b.sPre.mem x := fun x h => W.clock.mem x (by omega)
  obtain rfl := next_slot b nd (i := 0) (by omega) pre W.cur1
  obtain rfl := next_slot b nd (i := 1) (by omega) pre W.cur2
  obtain rfl := next_slot b nd (i := 2) (by omega) pre W.cur3
  obtain rfl := next_slot b nd (i := 3) (by omega) pre W.cur4
  obtain rfl := next_slot b nd (i := 4) (by omega) pre W.cur5
  obtain rfl := next_slot b nd (i := 5) (by omega) pre W.cur6
  simp only [Nat.reduceAdd] at W
  have a0 := slot_at b nd (i := 0) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have a4 := slot_at b nd (i := 4) (by omega)
  have a6 := slot_at b nd (i := 6) (by omega)
  have pub : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey w p = readPubkey b.sPre p := fun p lo hi =>
    address_same hi fun x _ _ => pre x (by omega)
  have kp : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 :=
    fun i h => SplTokenSpecs.ptr_add 8 8 (by omega)
  have op : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.ownerPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 40 :=
    fun i h => SplTokenSpecs.ptr_add 40 40 (by omega)
  have l0 := a0.lo; have l3 := a3.lo; have l4 := a4.lo; have l6 := a6.lo
  have h0 := a0.hi; have h3 := a3.hi; have h4 := a4.hi; have h6 := a6.hi; have d3 := a3.dp
  have p0 := kp 0 (by omega)
  have p6 := kp 6 (by omega)
  have q3 := op 3 (by omega)
  have q4 := op 4 (by omega)
  have key6 : readPubkey w (AccountView.keyPtr (b.slotPtr 6)) = (metas[6]'(by omega)).key :=
    (pub _ (by omega) (by omega)).trans a6.key
  have key0 : readPubkey w (AccountView.keyPtr (b.slotPtr 0)) = (metas[0]'(by omega)).key :=
    (pub _ (by omega) (by omega)).trans a0.key
  obtain ⟨pid, pl, ph⟩ := own_address (cpi := cpi) b nd (by omega)
  rw [b.sPreCpi_readPubkey] at pid
  have v32 : (AccountView.dataPtr (b.slotPtr 3) + 32).toNat = (b.slotPtr 3).toNat + 120 := by
    have h3' : (b.slotPtr 3).toNat + 88 + (b.acct ⟨3, by omega⟩).data.size + 10240 < 2 ^ 64 := h3
    rw [SplTokenSpecs.ptr_add 32 32 (by omega), d3]
  have sw := W.clock.sp
  obtain ⟨der, on⟩ := requireVaultOf_run (by omega) (by omega) (by omega) (by omega) pl ph (by omega) (by omega) W.ours
  have whole := W.clock.trans on
  have su := whole.sp
  have a4len : (b.slotPtr 4 + ABI.accDataLenOffset).toNat = (b.slotPtr 4).toNat + 80 := SplTokenSpecs.ptr_add 80 80 (by omega)
  have ds : 165 ≤ (c.acctOrEmpty (metas[4]'(by omega)).key).data.size := by
    have h := W.destSize
    have hi' : (b.slotPtr 4).toNat + 88 + (c.acctOrEmpty (metas[4]'(by omega)).key).data.size + 10240 < 2 ^ 64 := h4
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => pre x (by omega), a4.len] at h
    have h := UInt64.le_iff_toNat_le.mp h
    change 165 ≤ (UInt64.ofNat (c.acctOrEmpty (metas[4]'(by omega)).key).data.size).toNat at h
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  subst hb
  have Z := called bounds once L7 whole (by omega) (by omega) W.call
  have due := W.due
  rw [dataW] at due
  rw [key0, pub _ pl (by omega), pid, pub _ (by omega) (by omega)] at der
  refine ⟨u, due, whole, key6 ▸ W.token, ?_, ?_, ds, ⟨_, der⟩, ⟨_, _, Z.1⟩, Z.2⟩
  · exact a3.owner.symm.trans ((pub _ (by omega) (by omega)).symm.trans (W.vaultOf.trans key6))
  · exact a4.owner.symm.trans ((pub _ (by omega) (by omega)).symm.trans (W.destOf.trans key6))

/-- An accepted `withdraw` of another lock: this lock is the same, and its vault has no fewer coins. -/
theorem withdraw_elsewhere (arrive : TokensArrive cpi) (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) (L7 : 7 ≤ metas.length)
    (live : LiveChain c) (notToken : ¬ TokenProgram progId) {u post : SvmState} (P : Paid b L7 cpi u post)
    {k : Pubkey} {t : Terms} {date : UInt64} {v : ChainAcct} (L : Locked c progId k t date v)
    (twin : NoTwin progId k t.authority (metas[0]'(by omega)).key) (other : (metas[0]'(by omega)).key ≠ k) :
    ∃ v', Received v v' ∧ Locked (commitTx c metas signers post) progId k t date v' := by
  obtain ⟨A, hA, oA, zA, -⟩ := L.lock
  have cv := L.vault.1
  have kept : ∀ κ a, c.accts κ = some a → κ ≠ (metas[3]'(by omega)).key → κ ≠ (metas[4]'(by omega)).key →
      (commitTx c metas signers post).accts κ = some a := fun κ a ha n3 n4 =>
    (in_commitTx live).mpr ⟨(P.others κ n3 n4).trans (still bounds b nd live P.on ha), live κ a ha⟩
  have k3 : k ≠ (metas[3]'(by omega)).key := fun e => by
    have h := P.source
    rw [← e, acctOrEmpty_eq hA, oA] at h
    exact notToken (h ▸ P.token)
  have k4 : k ≠ (metas[4]'(by omega)).key := fun e => by
    have h := P.destSize
    rw [← e, acctOrEmpty_eq hA, zA] at h
    exact absurd h (by decide)
  have lock' := kept k A hA k3 k4
  have v3 : t.vault ≠ (metas[3]'(by omega)).key := fun e => by
    obtain ⟨bump, der⟩ := P.authority
    have S := slot_at b nd (i := 3) (by omega)
    have at3 : b.acct ⟨3, by omega⟩ = v := by
      change c.acctOrEmpty (metas[3]'(by omega)).key = v
      rw [← e]; exact acctOrEmpty_eq cv
    rw [at3] at S
    have own := S.address (o := 32) (by have := L.vault.2; omega)
    change readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 3) + 32) = _ at own
    rw [own, L.ours] at der
    exact other (twin bump der)
  have keep : ∀ a, c.accts k = some a → ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧
      a'.data.size = a.data.size ∧ (∀ i, i < 104 → byteArrayRead a'.data i = byteArrayRead a.data i) ∧
      (byteArrayReadU64 a.data 104 = date → byteArrayReadU64 a'.data 104 = date) := fun a ha =>
    ⟨a, kept k a ha k3 k4, rfl, rfl, fun _ _ => rfl, id⟩
  by_cases v4 : t.vault = (metas[4]'(by omega)).key
  · obtain ⟨amount, decimals, after⟩ := P.call
    have here := still bounds b nd live P.on cv
    have at4 : (commitIx c metas signers u).acctOrEmpty (metas[4]'(by omega)).key = v := by
      rw [← v4]; exact acctOrEmpty_eq here
    have atc : c.acctOrEmpty (metas[4]'(by omega)).key = v := by rw [← v4]; exact acctOrEmpty_eq cv
    have some3 : ∃ s, c.accts (metas[3]'(by omega)).key = some s := by
      cases e : c.accts (metas[3]'(by omega)).key with
      | some s => exact ⟨s, rfl⟩
      | none =>
        have h := P.source
        simp only [Chain.acctOrEmpty, e] at h
        rcases P.token with q | q <;> rw [q] at h <;> exact absurd h (by decide)
    obtain ⟨s, hs⟩ := some3
    have src : ((commitIx c metas signers u).acctOrEmpty (metas[3]'(by omega)).key).owner = (metas[6]'(by omega)).key := by
      rw [acctOrEmpty_eq (still bounds b nd live P.on hs), ← P.source, acctOrEmpty_eq hs]
    have R := arrive _ _ _ _ _ _ _ _ _ P.token (by rw [← v4]; exact v3.symm) src (by rw [at4, ← P.dest, atc]) (by rw [at4]; exact L.vault.2) after
    rw [at4] at R
    have alive := live _ _ cv
    have more : ((commitIx c metas signers post).acctOrEmpty (metas[4]'(by omega)).key).lamports ≠ 0 := fun z => by
      have h := R.lamports
      rw [z] at h
      exact alive (UInt64.toNat_inj.mp (Nat.le_zero.mp h))
    have there : (commitIx c metas signers post).accts t.vault = some ((commitIx c metas signers post).acctOrEmpty (metas[4]'(by omega)).key) := by
      rw [v4]
      cases e : (commitIx c metas signers post).accts (metas[4]'(by omega)).key with
      | some s => simp only [Chain.acctOrEmpty, e]
      | none => exact absurd (by simp only [Chain.acctOrEmpty, e]) more
    exact ⟨_, R, L.carry keep ((in_commitTx live).mpr ⟨there, more⟩) R⟩
  · exact ⟨v, Received.refl v, L.carry keep (kept _ v cv v3 v4) (Received.refl v)⟩
end
end Lock15
