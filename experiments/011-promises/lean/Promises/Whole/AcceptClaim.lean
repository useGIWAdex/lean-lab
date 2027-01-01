/- The two payouts are never refused: the fees that wait can always be sent, by anybody, to the address they belong to.
For a patient creator: as soon as the day is over. -/
import Promises.Whole.Accept
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

/-- The two accounts of a payout: the curve, and the address that is paid. -/
def payoutAccounts (k to : Pubkey) : List TxAccMeta := [⟨k, true⟩, ⟨to, true⟩]

/-- The instruction data that the client builds. -/
def claimCreatorData : ByteArray := ⟨#[3]⟩
def claimPadData : ByteArray := ⟨#[4]⟩

/-- `claim` ends well when the curve account has the fees and the other balance has room for them. -/
theorem claim_answers {u : SvmState} {cur to : AccountView} {off : UInt64} (wr : u.readU8 (to + ABI.accIsWritableOffset) ≠ 0)
    (enough : (u.readU64 (cur + (ABI.accDataOffset + off))).toNat ≤ (u.readU64 (cur + ABI.accLamportsOffset)).toNat)
    (fits : (u.readU64 (to + ABI.accLamportsOffset)).toNat + (u.readU64 (cur + (ABI.accDataOffset + off))).toNat < 2 ^ 64) :
    ∃ t, claim cur to off u = .ok () t := by
  have e : AccountView.dataPtr cur + off = cur + (ABI.accDataOffset + off) := UInt64.add_assoc ..
  let f := u.readU64 (cur + (ABI.accDataOffset + off))
  unfold claim
  refine andSome (TxForward.fwd_isWritable ..).run ?_
  refine andSome (require_succeeds _ _ _ (bne_iff_ne.mpr wr)) ?_
  refine andSome (a := f) (t := u) (congrArg (fun p => SvmStep.ok (u.readU64 p) u) e) ?_
  refine andSome (a := ()) (t := (u.writeU64 (cur + ABI.accLamportsOffset) (u.readU64 (cur + ABI.accLamportsOffset) - f)).writeU64
    (to + ABI.accLamportsOffset) (u.readU64 (to + ABI.accLamportsOffset) + f)) ?_ ⟨_, rfl⟩
  unfold payOut
  refine andThen (a := u.readU64 (cur + ABI.accLamportsOffset)) (t := u) rfl ?_
  refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ enough).run ?_
  refine andThen (a := u.readU64 (to + ABI.accLamportsOffset)) (t := u) rfl ?_
  refine andThen (TxForward.fwd_checkedAdd64 _ _ _ fits).run ?_
  rfl

/-- `requireDay` ends well when the rules say that the creator can be paid. -/
theorem requireDay_answers {u : SvmState} {cur : AccountView} (lv : Level u) {μ : Mark} {pool : Bool}
    (on : (u.readU64 (cur + (ABI.accDataOffset + oPatient))).toNat = if μ.on then 1 else 0)
    (since : (u.readU64 (cur + (ABI.accDataOffset + oSince))).toNat = μ.since)
    (stage : u.readU8 (cur + (ABI.accDataOffset + oStage)) = stageByte pool)
    (pays : μ.Pays pool (seen u.unixTimestamp)) : ∃ t, requireDay cur u = .ok () t := by
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have eD : day.toNat = DAY := by decide
  have pD : DAY = 86400 := rfl
  unfold requireDay
  refine andSome (a := u.readU64 (cur + (ABI.accDataOffset + oPatient))) (t := u) rfl ?_
  by_cases y : μ.on = true
  · rw [ite_eq_left y] at on
    obtain ⟨p, n, late⟩ := pays y
    have date : u.unixTimestamp ≤ maxDate := by
      by_cases d : u.unixTimestamp ≤ maxDate
      · exact d
      · unfold seen at late; rw [ite_eq_right d] at late; omega
    unfold seen at late
    rw [ite_eq_left date] at late
    rw [ite_eq_right (by rw [beq_iff_eq]; intro z; rw [z, e0] at on; cases on)]
    refine andSome (a := u.readU8 (cur + (ABI.accDataOffset + oStage))) (t := u) rfl ?_
    refine andSome (a := u.readU64 (cur + (ABI.accDataOffset + oSince))) (t := u) rfl ?_
    refine andSome (require_succeeds _ _ _ (by rw [stage, p]; rfl)) ?_
    refine andSome (require_succeeds _ _ _ (bne_iff_ne.mpr fun z => n (by rw [← since, z, e0]))) ?_
    obtain ⟨t, r⟩ := readNow_answers lv date
    have le : u.readU64 (cur + (ABI.accDataOffset + oSince)) ≤ u.unixTimestamp := UInt64.le_iff_toNat_le.mpr (by omega)
    refine andSome r ?_
    refine andSome (require_succeeds _ _ _ (decide_eq_true le)) ?_
    exact ⟨t, require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ le, eD]; omega)))⟩
  · rw [ite_eq_right y] at on
    rw [ite_eq_left (by rw [beq_iff_eq]; exact UInt64.toNat_inj.mp on)]
    exact ⟨u, rfl⟩

/-- What both payouts need: the curve at `k` and the address `to` are two accounts, both within the network's limits, and the
balance of `to` and the `fees` fit in 64 bits together. -/
structure HonestPayout (c : Chain) (k to : Pubkey) (fees : Nat) : Prop where
  /-- the coin's own account is not the address that is paid -/
  two : k ≠ to
  /-- the paid address holds no more data than the network allows (10 MiB); a wallet holds none -/
  size : (c.acctOrEmpty to).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the balance after the payout fits in 64 bits (all SOL there is fits 30 times) -/
  room : (c.acctOrEmpty to).lamports.toNat + fees < 2 ^ 64

section
variable {c : Chain} {progId k to : Pubkey} {signers : List Pubkey} {rent : Nat} {s : State} {fees : Nat}

theorem HonestPayout.distinct (h : HonestPayout c k to fees) : ((payoutAccounts k to).map TxAccMeta.key).Nodup := by simp [payoutAccounts, h.two]

theorem HonestPayout.setup (h : HonestPayout c k to fees) (sh : Shows c progId k rent s) {ix : ByteArray} (one : ix.size = 1) :
    LocalTxSetup c (payoutAccounts k to) signers ix progId := by
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  refine ⟨fun m hm => ?_, show 2 ≤ MAX_TX_ACCOUNTS by decide, by rw [one]; decide, h.distinct⟩
  have : m = ⟨k, true⟩ ∨ m = ⟨to, true⟩ := by simpa [payoutAccounts] using hm
  rcases this with rfl | rfl
  · change (c.acctOrEmpty k).data.size ≤ _; rw [acctOrEmpty_eq hA, zA]; decide
  · exact h.size

/-- What both payouts see before they pay. -/
structure Sees (S : LocalTxSetup c (payoutAccounts k to) signers ix progId) (A : ChainAcct) : Prop where
  curve : requireCurve (S.slots.slotPtr 0) (S.slots.ixSlice.ptr + S.slots.ixSlice.len) S.slots.sPre = .ok () S.slots.sPre
  word : ∀ o : UInt64, o.toNat + 8 ≤ 216 → S.slots.sPre.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat
  byte : ∀ o : UInt64, o.toNat + 1 ≤ 216 → S.slots.sPre.readU8 (S.slots.slotPtr 0 + (ABI.accDataOffset + o)) = byteArrayRead A.data o.toNat
  have_ : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = A.lamports
  has : S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty to).lamports
  wr : S.slots.sPre.readU8 (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0
  marker : S.slots.sPre.mem (S.slots.slotPtr 1) = ABI.nonDupMarker
  key : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) = to
  kept : readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + oCreator) = byteArrayReadPubkey A.data 72
  apart : (S.slots.slotPtr 0).toNat + 400 < (S.slots.slotPtr 1).toNat ∧ (S.slots.slotPtr 1).toNat + 88 < 2 ^ 64

theorem sees (S : LocalTxSetup c (payoutAccounts k to) signers ix progId) {A : ChainAcct} (hA : c.accts k = some A) (oA : A.owner = progId)
    (zA : A.data.size = 216) (bA : byteArrayRead A.data 0 = 1) : Sees S A := by
  have L {i : Nat} (hi : i < 2) : i < (payoutAccounts k to).length := hi
  have f0 := S.facts 0 (L (by decide))
  have f1 := S.facts 1 (L (by decide))
  have e0 : S.slots.acct ⟨0, L (by decide)⟩ = A := (S.acct_eq ⟨0, L (by decide)⟩ k).trans (acctOrEmpty_eq hA)
  have e1 : S.slots.acct ⟨1, L (by decide)⟩ = c.acctOrEmpty to := S.acct_eq ⟨1, L (by decide)⟩ to
  have o01 := slot_order S.bounds S.slots (fun _ => rfl) (i := 0) (j := 1) (by decide) (L (by decide))
  have h1 := f1.fits
  rw [show S.slots.acct ⟨0, _⟩ = A from e0, zA] at o01
  exact {
    curve := requireCurve_ok f0.marker (f0.writable_ne (S.metaWritable ⟨0, L (by decide)⟩ rfl)) (f0.owned (by rw [e0]; exact oA))
      (f0.dataLen.trans (by rw [e0, zA]; rfl)) (by rw [dataW]; exact (f0.readU8 0 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact bA))
    word := fun o fit => by rw [dataW]; exact (f0.readU64 o (by rw [e0, zA]; exact fit)).trans (by rw [e0])
    byte := fun o fit => by rw [dataW]; exact (f0.readU8 o (by rw [e0, zA]; exact fit)).trans (by rw [e0])
    have_ := f0.lamports.trans (by rw [e0])
    has := f1.lamports.trans (by rw [e1])
    wr := f1.writable_ne (S.metaWritable ⟨1, L (by decide)⟩ rfl)
    marker := f1.marker
    key := f1.key
    kept := (f0.readPubkey oCreator (by rw [e0, zA]; decide)).trans (by rw [e0]; rfl)
    apart := by
      change (S.slots.slotPtr 0).toNat + _ + _ + _ ≤ (S.slots.slotPtr 1).toNat at o01
      change (S.slots.slotPtr 1).toNat + _ + _ + _ < _ at h1
      omega }

/-- **The creator's payout is never refused.** If the curve at `k` shows a good state and notes `μ`, and the rules let the
creator be paid now (a creator without patience always, a patient one from a day after `μ.since`, in the pool), then the
network accepts the payout, whoever sends it: nobody has to sign, except the one who pays the network's own fee, which is
outside this model. After it the address that launched the coin has exactly the waiting fees more, none wait, the curve
shows the next state of the rules, and nothing else is different. The chain really changes if any fees waited. -/
theorem claimCreator_accepted (h : HonestPayout c k to s.creatorFees) (signers : List Pubkey) (g : Good s) (sh : Shows c progId k rent s)
    (whose : byteArrayReadPubkey (c.acctOrEmpty k).data 72 = to) {μ : Mark} (n : Notes c k μ) (pays : μ.Pays s.pool (seen c.unixTimestamp)) :
    ∃ c' t, executeChainTxn c progId entrypoint (payoutAccounts k to) signers claimCreatorData = c' ∧ (0 < s.creatorFees → c' ≠ c) ∧
      step s .claimCreator = some t ∧ t.creatorFees = 0 ∧ Good t ∧ Shows c' progId k rent t ∧ Notes c' k μ ∧
      (c'.acctOrEmpty to).lamports.toNat = (c.acctOrEmpty to).lamports.toNat + s.creatorFees ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a →
        ∃ a', c'.accts k' = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ (k' ≠ to → a'.lamports = a.lamports)) := by
  have S : LocalTxSetup c (payoutAccounts k to) signers claimCreatorData progId := h.setup sh rfl
  obtain ⟨A, hA, oA, zA, bA, _, _, cF, pF, lA, _⟩ := sh.curve
  have v := sees S hA oA zA bA
  rw [acctOrEmpty_eq hA] at whose
  have M := sh.more _ hA
  have N := n _ hA
  have cov := g.covered
  have room := h.room
  have qF : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + oCreatorFees))).toNat = s.creatorFees :=
    (congrArg UInt64.toNat (v.word oCreatorFees (by decide))).trans cF
  obtain ⟨u, hc⟩ := claim_answers (off := oCreatorFees) v.wr (by rw [qF, v.have_]; omega) (by rw [qF, v.has]; exact room)
  obtain ⟨apart, last⟩ := v.apart
  obtain ⟨sp, clock, mem⟩ := claim_mem hc (by omega) last (by decide)
  have sp' : u.stackSp = STACK_MEM_HI := sp
  have o120 : oCreatorFees.toNat = 120 := rfl
  have at_ (o : UInt64) (h : o.toNat ≤ 216) : (S.slots.slotPtr 0 + (ABI.accDataOffset + o)).toNat = (S.slots.slotPtr 0).toNat + 88 + o.toNat := by
    have e : (ABI.accDataOffset + o).toNat = 88 + o.toNat := u64_add_toNat_noWrap (a := ABI.accDataOffset) (by change 88 + _ < _; omega)
    rw [u64_add_toNat_noWrap (by omega), e]; omega
  have word (o : UInt64) (h1 : 128 ≤ o.toNat) (h2 : o.toNat + 8 ≤ 216) :
      u.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    have a := at_ o (by omega)
    rw [← v.word o h2]
    exact word_same (by omega) fun x _ _ => mem x (by omega) (by omega) (by omega)
  have stage : u.readU8 (S.slots.slotPtr 0 + (ABI.accDataOffset + oStage)) = stageByte s.pool := by
    have a := at_ oStage (by decide)
    have e : oStage.toNat = 2 := rfl
    exact (mem _ (by omega) (by omega) (by omega)).trans ((v.byte oStage (by decide)).trans M.stage)
  obtain ⟨post, day⟩ := requireDay_answers (u := u) (cur := S.slots.slotPtr 0) (μ := μ) (pool := s.pool)
    ⟨by rw [sp']; decide, by rw [sp']; exact Nat.le_refl _, by rw [sp']; decide⟩
    ((congrArg UInt64.toNat (word oPatient (by decide) (by decide))).trans N.on)
    ((congrArg UInt64.toNat (word oSince (by decide) (by decide))).trans N.since) stage (by rw [clock]; exact pays)
  have run : entrypoint ACC_MEM_LO S.slots.sPre = .ok () post := by
    have len1 : (TxBuilderAuto.ixSlice S.slots).len = 1 := UInt64.toNat_inj.mp S.ixLen
    have op0 : byteArrayRead claimCreatorData 0 = 3 := rfl
    have tag (w : UInt8) := S.ixTag_ne 0 (by decide) op0 (w := w)
    unfold entrypoint
    refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
    refine andThen (require_succeeds _ _ _ (by rw [len1]; decide)) ?_
    refine andThen (TxForward.fwd_loadU8 ..).run ?_
    rw [ite_eq_right (tag 0 (by decide)), ite_eq_right (tag 1 (by decide)), ite_eq_right (tag 2 (by decide)),
      ite_eq_left (S.ixTag 0 (by decide) op0)]
    refine andThen (require_succeeds _ _ _ rfl) ?_
    refine andThen v.curve ?_
    refine andThen (S.slots.nextCursor_at (i := 0) (show 0 < 2 by decide)) ?_
    refine andThen (requireKept_ok v.marker (v.kept.trans (whose.trans v.key.symm))) ?_
    exact andThen hc day
  obtain ⟨t, a, st, sh', its, pay, rest, notes⟩ := claimCreator_of_run S.bounds (h.distinct) (by decide) rfl run rfl (fun k' _ a ha => h.live k' a ha) g rfl sh
  rw [acctOrEmpty_eq hA, whose] at its
  subst its
  have le : s.creatorFees ≤ s.sol := by omega
  have st' : step s .claimCreator = some { s with creatorFees := 0, sol := s.sol - s.creatorFees } := ite_eq_left le
  rw [st] at st'
  cases st'
  have paid : ((commitTx c (payoutAccounts k a) signers post).acctOrEmpty a).lamports.toNat = (c.acctOrEmpty a).lamports.toNat + s.creatorFees := by
    have : _ + (s.sol - s.creatorFees) = _ := pay
    omega
  refine ⟨_, _, ?_, fun some_ same => ?_, st, rfl, good_step g st, sh', (notes μ n).1, paid, rest⟩
  · unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (payoutAccounts k a) signers claimCreatorData progId) = .ok () post := run
    simp only [run']
  · rw [same] at paid; omega

/-- **The platform's payout is never refused**, whoever sends it. After it the platform's address has exactly the waiting fees
more, none wait, and nothing else is different. -/
theorem claimPad_accepted (h : HonestPayout c k padKey s.padFees) (signers : List Pubkey) (g : Good s) (sh : Shows c progId k rent s) :
    ∃ c' t, executeChainTxn c progId entrypoint (payoutAccounts k padKey) signers claimPadData = c' ∧ (0 < s.padFees → c' ≠ c) ∧
      step s .claimPad = some t ∧ t.padFees = 0 ∧ Good t ∧ Shows c' progId k rent t ∧ (∀ μ, Notes c k μ → Notes c' k μ) ∧
      (c'.acctOrEmpty padKey).lamports.toNat = (c.acctOrEmpty padKey).lamports.toNat + s.padFees ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a →
        ∃ a', c'.accts k' = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ (k' ≠ padKey → a'.lamports = a.lamports)) := by
  have S : LocalTxSetup c (payoutAccounts k padKey) signers claimPadData progId := h.setup sh rfl
  obtain ⟨A, hA, oA, zA, bA, _, _, cF, pF, lA, _⟩ := sh.curve
  have v := sees S hA oA zA bA
  have cov := g.covered
  have room := h.room
  have qF : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + oPadFees))).toNat = s.padFees :=
    (congrArg UInt64.toNat (v.word oPadFees (by decide))).trans pF
  obtain ⟨post, hc⟩ := claim_answers (off := oPadFees) v.wr (by rw [qF, v.have_]; omega) (by rw [qF, v.has]; exact room)
  have run : entrypoint ACC_MEM_LO S.slots.sPre = .ok () post := by
    have len1 : (TxBuilderAuto.ixSlice S.slots).len = 1 := UInt64.toNat_inj.mp S.ixLen
    have op0 : byteArrayRead claimPadData 0 = 4 := rfl
    have tag (w : UInt8) := S.ixTag_ne 0 (by decide) op0 (w := w)
    unfold entrypoint
    refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
    refine andThen (require_succeeds _ _ _ (by rw [len1]; decide)) ?_
    refine andThen (TxForward.fwd_loadU8 ..).run ?_
    rw [ite_eq_right (tag 0 (by decide)), ite_eq_right (tag 1 (by decide)), ite_eq_right (tag 2 (by decide)), ite_eq_right (tag 3 (by decide)),
      ite_eq_left (S.ixTag 0 (by decide) op0)]
    refine andThen (require_succeeds _ _ _ rfl) ?_
    refine andThen v.curve ?_
    refine andThen (S.slots.nextCursor_at (i := 0) (show 0 < 2 by decide)) ?_
    refine andThen (a := ()) (t := S.slots.sPre) ?_ hc
    have key := v.key
    unfold readPubkey padKey at key
    injection key with k0 k1 k2 k3
    unfold requirePad
    refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨v.marker, rfl⟩) ?_
    refine andThen (a := 0x621f9cafe0b4eb7c) (t := S.slots.sPre) (congrArg (fun x => SvmStep.ok x S.slots.sPre) ((congrArg _ (UInt64.add_zero _)).trans k0)) ?_
    refine andThen (a := 0x2cd186b683bc2db3) (t := S.slots.sPre) (congrArg (fun x => SvmStep.ok x S.slots.sPre) k1) ?_
    refine andThen (a := 0xd9d482e82e6ec593) (t := S.slots.sPre) (congrArg (fun x => SvmStep.ok x S.slots.sPre) k2) ?_
    refine andThen (a := 0x3f50c370854e737d) (t := S.slots.sPre) (congrArg (fun x => SvmStep.ok x S.slots.sPre) k3) ?_
    exact require_succeeds _ _ _ (by decide)
  obtain ⟨t, a, st, sh', its, pay, rest, notes⟩ := claimPad_of_run S.bounds (h.distinct) (by decide) rfl run rfl (fun k' _ a ha => h.live k' a ha) g rfl sh
  subst its
  have le : s.padFees ≤ s.sol := by omega
  have st' : step s .claimPad = some { s with padFees := 0, sol := s.sol - s.padFees } := ite_eq_left le
  rw [st] at st'
  cases st'
  have paid : ((commitTx c (payoutAccounts k padKey) signers post).acctOrEmpty padKey).lamports.toNat = (c.acctOrEmpty padKey).lamports.toNat + s.padFees := by
    have : _ + (s.sol - s.padFees) = _ := pay
    omega
  refine ⟨_, _, ?_, fun some_ same => ?_, st, rfl, good_step g st, sh', notes, paid, rest⟩
  · unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (payoutAccounts k padKey) signers claimPadData progId) = .ok () post := run
    simp only [run']
  · rw [same] at paid; omega
end
end Promises.Whole
