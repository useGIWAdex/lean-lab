/- Instruction 6, the other direction: before the first date the creator can always buy coins that wait, for the same price as
everybody, as long as the curve has them. -/
import Promises.Whole.Held
import Promises.Whole.AcceptBuy
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CallLinked
open LeanSVM.Verify.MathSpecs (StackRoom)
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

/-- The accounts of a purchase to hold, in the order the client sends them; `true` = the transaction may write it. -/
def heldAccounts (creator curve : Pubkey) : List TxAccMeta := [⟨creator, true⟩, ⟨curve, true⟩, ⟨systemProgId, false⟩]

/-- An honest purchase to hold for `l` lamports that asks for at least `min` coins, sent to the curve at `k` that shows `s`. -/
structure HonestHeld (c : Chain) (k creator : Pubkey) (signers : List Pubkey) (ix : ByteArray) (l min : UInt64) (s : State) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ m ∈ heldAccounts creator k, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the three accounts are three different accounts -/
  once : ((heldAccounts creator k).map TxAccMeta.key).Nodup
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the creator that the curve account names signed -/
  itsCreator : byteArrayReadPubkey (c.acctOrEmpty k).data 72 = creator
  signed : creator ∈ signers
  /-- the instruction data is 17 bytes: the number 6, the lamports, the fewest coins the creator accepts -/
  size : ix.size = 17
  opcode : byteArrayRead ix 0 = 6
  amount : byteArrayReadU64 ix 1 = l
  limit : byteArrayReadU64 ix 9 = min
  /-- the network's clock shows a date (a number of seconds that is not negative), and it is before the first date of the coin -/
  date : c.unixTimestamp ≤ maxDate
  early : c.unixTimestamp.toNat < s.cfg.cliff
  /-- no waiting coin has come out yet: before the first date none can (`nothing_before_cliff`) -/
  untouched : s.taken = 0
  /-- the payment is worth at least the smallest part of a coin (a millionth) -/
  something : 0 < buyCoins s l.toNat
  /-- the buy leaves as many coins in the formula as the stage asks for -/
  left : minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l.toNat
  /-- the creator asks for no more coins than the rules give -/
  price : min.toNat ≤ buyCoins s l.toNat
  /-- the creator pays from a plain wallet: an account of the system program, without data, that is not a program -/
  wallet : (c.acctOrEmpty creator).owner = systemProgId ∧ (c.acctOrEmpty creator).data.size = 0 ∧ (c.acctOrEmpty creator).executable = false
  /-- the wallet has the SOL -/
  funds : l.toNat ≤ (c.acctOrEmpty creator).lamports.toNat
  /-- the curve account is not a program (a program's account belongs to a loader, never to this program) -/
  curvePlain : (c.acctOrEmpty k).executable = false
  /-- the lamports of the curve, the payment and 100 SOL together fit in 64 bits (all SOL there is fits 30 times) -/
  room : (c.acctOrEmpty k).lamports.toNat + l.toNat + 100000000000 < 2 ^ 64

section
variable {c : Chain} {progId k creator : Pubkey} {signers : List Pubkey} {ix : ByteArray} {l min : UInt64} {s : State}

theorem HonestHeld.setup (h : HonestHeld c k creator signers ix l min s) : LocalTxSetup c (heldAccounts creator k) signers ix progId :=
  ⟨h.sizes, show 3 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

/-- The program runs to its end. -/
theorem held_runs (h : HonestHeld c k creator signers ix l min s) {rent : Nat} (g : Good s) (sh : Shows c progId k rent s) :
    ∃ post, entrypoint ACC_MEM_LO (h.setup (progId := progId)).slots.sPre = .ok () post := by
  generalize hS : h.setup (progId := progId) = S
  clear hS
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, _⟩ := sh.curve
  have kA := acctOrEmpty_eq hA
  have itsCreator := h.itsCreator
  have roomL := h.room
  have plainA := h.curvePlain
  rw [kA] at itsCreator roomL plainA
  have L {i : Nat} (hi : i < 3) : i < (heldAccounts creator k).length := hi
  have f0 := S.facts 0 (L (by decide))
  have f1 := S.facts 1 (L (by decide))
  have f2 := S.facts 2 (L (by decide))
  have e0 : S.slots.acct ⟨0, L (by decide)⟩ = c.acctOrEmpty creator := S.acct_eq ⟨0, L (by decide)⟩ creator
  have e1 : S.slots.acct ⟨1, L (by decide)⟩ = A := (S.acct_eq ⟨1, L (by decide)⟩ k).trans kA
  have hSU : SUPPLY = 1000000000000000 := rfl
  have hGA : GAP = 73000000000000 := rfl
  let p := S.slots.slotPtr
  let m := S.slots.sPre
  have M := sh.more _ hA
  have r1 (o : UInt64) (fit : o.toNat + 1 ≤ 216) : m.readU8 (p 1 + (ABI.accDataOffset + o)) = byteArrayRead A.data o.toNat := by
    rw [dataW]; exact (f1.readU8 o (by rw [e1, zA]; exact fit)).trans (by rw [e1])
  have r8 (o : UInt64) (fit : o.toNat + 8 ≤ 216) : m.readU64 (p 1 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    rw [dataW]; exact (f1.readU64 o (by rw [e1, zA]; exact fit)).trans (by rw [e1])
  have order {i j : Nat} (hj : j < 3) (hij : i < j) := slot_order S.bounds S.slots (fun _ => rfl) (i := i) (j := j) hij (L hj)
  have o01 : (p 0).toNat + 88 + (S.slots.acct ⟨0, L (by decide)⟩).data.size + 10240 ≤ (p 1).toNat := order (j := 1) (by decide) (by decide)
  have o12 : (p 1).toNat + 88 + (S.slots.acct ⟨1, L (by decide)⟩).data.size + 10240 ≤ (p 2).toNat := order (j := 2) (by decide) (by decide)
  have lo0 : ACC_MEM_LO.toNat ≤ (p 0).toNat := f0.above
  have h2 : (p 2).toNat + 88 + (S.slots.acct ⟨2, L (by decide)⟩).data.size + 10240 < 2 ^ 64 := f2.fits
  have hi2 : (p 2).toNat + 88 < 2 ^ 64 := by omega
  clear h2
  rw [e1, zA] at o12
  have z0 : m.readU64 (p 0 + ABI.accDataLenOffset) = 0 := f0.dataLen.trans (by rw [e0, h.wallet.2.1]; rfl)
  have z1 : m.readU64 (p 1 + ABI.accDataLenOffset) = 216 := f1.dataLen.trans (by rw [e1, zA]; rfl)
  have l0 : m.readU64 (p 0 + ABI.accLamportsOffset) = (c.acctOrEmpty creator).lamports := f0.lamports.trans (by rw [e0])
  have l1 : m.readU64 (p 1 + ABI.accLamportsOffset) = A.lamports := f1.lamports.trans (by rw [e1])
  -- the time
  obtain ⟨t, hn⟩ := readNow_answers (s := m) ⟨by change _ < STACK_MEM_HI.toNat; decide, Nat.le_refl _, by change STACK_MEM_HI.toNat % 8 = 0; decide⟩ h.date
  obtain ⟨_, _, _, sm⟩ := readNow_is hn (by change _ < STACK_MEM_HI.toNat; decide) (Nat.le_refl _)
  have asked := readNow_asks hn (by change _ < STACK_MEM_HI.toNat; decide)
  obtain ⟨link, budget, base⟩ := readNow_quiet hn
  have sp : t.stackSp.toNat + 40 = STACK_MEM_HI.toNat := asked.sp
  have eHi : STACK_MEM_HI.toNat = 8590196728 := rfl
  have eLo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have c8 : ABI.accKeyOffset.toNat = 8 := rfl
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have c80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hdr (i : Nat) (lo : ACC_MEM_LO.toNat ≤ (p i).toNat) (hi : (p i).toNat + 88 < 2 ^ 64) :
      t.readU64 (p i + ABI.accLamportsOffset) = m.readU64 (p i + ABI.accLamportsOffset) ∧
      t.readU64 (p i + ABI.accDataLenOffset) = m.readU64 (p i + ABI.accDataLenOffset) ∧ accKey t (p i) = accKey m (p i) ∧ accOwner t (p i) = accOwner m (p i) := by
    have a72 : (p i + ABI.accLamportsOffset).toNat = (p i).toNat + 72 := u64_add_toNat_noWrap (by omega)
    have a80 : (p i + ABI.accDataLenOffset).toNat = (p i).toNat + 80 := u64_add_toNat_noWrap (by omega)
    have a8 : (AccountView.keyPtr (p i)).toNat = (p i).toNat + 8 := keyPtr_toNat_of_lt (by omega)
    have a40 : (AccountView.ownerPtr (p i)).toNat = (p i).toNat + 40 := u64_add_toNat_noWrap (b := ABI.accOwnerOffset) (by change _ + 40 < _; omega)
    exact ⟨word_same (by omega) fun x _ _ => sm x (by omega), word_same (by omega) fun x _ _ => sm x (by omega),
      address_same (by omega) fun x _ _ => sm x (by omega), address_same (by omega) fun x _ _ => sm x (by omega)⟩
  have H0 := hdr 0 (by omega) (by omega)
  have H1 := hdr 1 (by omega) (by omega)
  have H2 := hdr 2 (by omega) (by omega)
  have at1 (o : UInt64) (fit : o.toNat ≤ 216) : (p 1 + (ABI.accDataOffset + o)).toNat = (p 1).toNat + 88 + o.toNat := by
    have e : (ABI.accDataOffset + o).toNat = 88 + o.toNat := u64_add_toNat_noWrap (a := ABI.accDataOffset) (by change 88 + _ < _; omega)
    rw [u64_add_toNat_noWrap (by omega), e]; omega
  have t8 (o : UInt64) (fit : o.toNat + 8 ≤ 216) : t.readU64 (p 1 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    have := at1 o (by omega)
    rw [← r8 o fit]; exact word_same (by omega) fun x _ _ => sm x (by omega)
  have t1 (o : UInt64) (fit : o.toNat + 1 ≤ 216) : t.readU8 (p 1 + (ABI.accDataOffset + o)) = byteArrayRead A.data o.toNat := by
    have := at1 o (by omega)
    rw [← r1 o fit]; exact sm _ (by omega)
  have qS := (t1 oStage (by decide)).trans M.stage
  have qG := (t1 oGraduates (by decide)).trans M.graduates
  have qB := (congrArg UInt64.toNat (t8 oFeeBps (by decide))).trans M.fee
  have qV := (congrArg UInt64.toNat (t8 oV0 (by decide))).trans M.v0
  have q1 := (congrArg UInt64.toNat (t8 oVSol (by decide))).trans vS
  have q2 := (congrArg UInt64.toNat (t8 oVTok (by decide))).trans vT
  have qH := (congrArg UInt64.toNat (t8 oHeld (by decide))).trans M.held
  have qC := (congrArg UInt64.toNat (t8 oCliff (by decide))).trans M.cliff
  have vmax : gapSol s.cfg s.pool ≤ 100000000000 := by
    have := g.ok.v0High
    unfold gapSol; split <;> omega
  have cov := g.covered
  have vlo := g.vSolLow
  have room8 : StackRoom t 8 := ⟨by omega, by omega⟩
  obtain ⟨q, hq⟩ := anyBuy_accepts (l := l) room8 g qV qB q1 q2 (by omega) h.something h.left
  obtain ⟨_, _, _, out, _, _, _, cr, pd⟩ := anyBuy_is_the_rule g room8.1 qV qB q1 q2 hq
  have sum : (t.readU64 (p 1 + (ABI.accDataOffset + oHeld))).toNat + q.out.toNat < 2 ^ 64 := by
    have := g.coins
    have := g.vaultMax
    have := gapTok_le s.cfg.graduates s.pool
    have := (buy_facts g h.something h.left).1
    have := h.untouched
    omega
  -- the SOL from the creator's wallet to the curve account
  have ready : SystemCall.Ready S.slots t := by
    refine ⟨by omega, fun x hx => sm x (CpiCallerFrame.CallerHeaderByte.input_le S.slots.validInput hx.header), asked.prog, asked.rights, asked.slots, by rw [link]; exact unlinked_nil, base.trans rfl, fun i _ => ?_⟩
    have f := S.facts i.val i.isLt
    have up := f.fits
    have H := hdr i.val f.above (by change (S.slots.slotPtr i.val).toNat + 88 < _; omega)
    refine Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat (H.2.1.trans f.dataLen))) ?_
    rw [UInt64.toNat_ofNat']
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)
  have big (i : Nat) (hi : i < 3) : (S.slots.acct ⟨i, L hi⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat :=
    h.sizes _ (List.getElem_mem (L hi))
  have grant0 : CallAccepted.Granted S.slots ⟨0, L (by decide)⟩ true true :=
    ⟨rfl, big 0 (by decide), fun _ => ⟨S.metaWritable ⟨0, L (by decide)⟩ rfl, by rw [e0]; exact h.wallet.2.2⟩, fun _ => h.signed⟩
  have grant1 : CallAccepted.Granted S.slots ⟨1, L (by decide)⟩ true false :=
    ⟨rfl, big 1 (by decide), fun _ => ⟨S.metaWritable ⟨1, L (by decide)⟩ rfl, by rw [e1]; exact plainA⟩, nofun⟩
  have differ := S.key_ne (i := ⟨0, L (by decide)⟩) (j := ⟨1, L (by decide)⟩) (by simp)
  have sysKey : accKey t (p 2) = systemProgId := H2.2.2.1.trans f2.key
  have wallet0 : t.readU64 (p 0 + ABI.accDataLenOffset) = 0 := H0.2.1.trans z0
  have small1 : (t.readU64 (p 1 + ABI.accDataLenOffset)).toNat ≤ 10485760 := by rw [H1.2.1, z1]; decide
  have owner0 : accOwner t (p 0) = systemProgId := H0.2.2.2.trans (f0.owner.trans (by rw [e0]; exact h.wallet.1))
  have enough0 : l.toNat ≤ (t.readU64 (p 0 + ABI.accLamportsOffset)).toNat := by rw [H0.1, l0]; exact h.funds
  have fits1 : (t.readU64 (p 1 + ABI.accLamportsOffset)).toNat + l.toNat < 2 ^ 64 := by rw [H1.1, l1]; omega
  obtain ⟨u, hp, _⟩ := PayIn.payment_works (i := ⟨0, L (by decide)⟩) (k := ⟨1, L (by decide)⟩) (j := ⟨2, L (by decide)⟩)
    (amount := l) ready rfl sysKey grant0 grant1 differ (by omega)
    (by rw [asked.hand]; exact defaultCpiHandler_satisfies_cpiPolicyNested progId) wallet0 small1 owner0 enough0 fits1
    (by rw [budget]; exact (show (0 : UInt64).toNat + 20480 ≤ MAX_TX_DATA_ALLOC.toNat by decide))
  have hp : CPI.systemTransfer (p 2) (p 0) (p 1) l t = .ok () u := hp
  have own (i : Nat) (hi : i < 3) (lo : ACC_MEM_LO.toNat ≤ (p i).toNat) (up : (p i).toNat + 88 < 2 ^ 64) : OwnRecord t (p i) :=
    OwnRecord.of_header (OwnRecord.of_bundle S.slots (i := ⟨i, L hi⟩) rfl) asked.slots (by omega) fun x _ _ _ => sm x (by omega)
  have P := paid (s := t) (sys := p 2) (F := p 0) (T := p 1) (asked.hand.trans rfl) ⟨by omega, by omega⟩ (by omega) (Nat.le_of_lt hi2) sysKey lo0 (by omega)
    (by omega) (by omega) (by omega)
    (by rw [H0.2.2.1, H1.2.2.1, show accKey m (p 0) = _ from f0.key, show accKey m (p 1) = _ from f1.key]; exact differ)
    (own 0 (by decide) (by omega) (by omega)) (own 1 (by decide) (by omega) (by omega)) hp
  have u8 (o : UInt64) (fit : o.toNat + 8 ≤ 216) : u.readU64 (p 1 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    have := at1 o (by omega)
    rw [← t8 o fit]; exact word_same (by omega) fun x _ _ => P.mem x (by omega) (by omega) (by omega)
  have spu : u.stackSp.toNat = t.stackSp.toNat - 200 := by
    rw [P.sp]; exact u64_sub_toNat_noWrap (by change 200 ≤ _; omega)
  have pt := parts (fee (bpsNow s) l.toNat)
  have fl := fee_le (bpsNow_le g.ok) l.toNat
  obtain ⟨z, kept, zsp⟩ := keep_accepts (u := u) (cur := p 1) (q := q)
    (by rw [u8 oCreatorFees (by decide), show (byteArrayReadU64 A.data oCreatorFees.toNat).toNat = _ from cF, cr]; omega)
    (by rw [u8 oPadFees (by decide), show (byteArrayReadU64 A.data oPadFees.toNat).toNat = _ from pF, pd]; omega)
  let held' := t.readU64 (p 1 + (ABI.accDataOffset + oHeld)) + q.out
  obtain ⟨post, last⟩ := watch_answers (s := z.writeU64 (p 1 + (ABI.accDataOffset + oHeld)) held') (p 1) false
    ⟨by change _ < z.stackSp.toNat; rw [zsp]; omega, by change z.stackSp.toNat ≤ _; rw [zsp]; omega, by change z.stackSp.toNat % 8 = 0; rw [zsp]; omega⟩
  refine ⟨post, ?_⟩
  have len17 : (TxBuilderAuto.ixSlice S.slots).len = 17 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have Q : ACC_MEM_LO.toNat ≤ (TxBuilderAuto.ixSlice S.slots).ptr.toNat ∧ (TxBuilderAuto.ixSlice S.slots).ptr.toNat + ix.size + 32 < 2 ^ 64 := ix_ptr S.bounds
  have atIx (o : UInt64) (fit : o.toNat + 8 ≤ ix.size) : t.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + o) = byteArrayReadU64 ix o.toNat := by
    have a : ((TxBuilderAuto.ixSlice S.slots).ptr + o).toNat = (TxBuilderAuto.ixSlice S.slots).ptr.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact (word_same (by omega) fun x _ _ => sm x (by omega)).trans (S.ixWord o fit)
  have i1 := (atIx 1 (by rw [h.size]; decide)).trans h.amount
  have i9 := (atIx 9 (by rw [h.size]; decide)).trans h.limit
  have next (i : Nat) (hi : i < 3) := S.slots.nextCursor_at (i := i) (L hi)
  have tagNo (w : UInt8) := S.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (w := w)
  have tag6 := S.ixTag 0 (by rw [h.size]; decide) h.opcode
  unfold entrypoint
  refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
  refine andThen (require_succeeds _ _ _ (by rw [len17]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [ite_eq_right (tagNo 0 (by decide)), ite_eq_right (tagNo 1 (by decide)), ite_eq_right (tagNo 2 (by decide)), ite_eq_right (tagNo 3 (by decide)),
    ite_eq_right (tagNo 4 (by decide)), ite_eq_right (tagNo 5 (by decide)), ite_eq_left tag6]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  unfold buyHeld
  refine andThen (require_succeeds _ _ _ (by rw [len17]; decide)) ?_
  refine andThen (next 0 (by decide)) ?_
  refine andThen (next 1 (by decide)) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.signer_ne h.signed))) ?_
  refine andThen (requireCurve_ok f1.marker (f1.writable_ne (S.metaWritable ⟨1, L (by decide)⟩ rfl))
    (f1.owned (by rw [e1]; exact oA)) z1
    (by rw [dataW]; exact (f1.readU8 0 (by rw [e1, zA]; decide)).trans (by rw [e1]; exact bA))) ?_
  refine andThen (requireKept_ok f0.marker ((f1.readPubkey oCreator (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsCreator : _ = creator).trans f0.key.symm))) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f2.marker, rfl⟩) ?_
  refine andThen (TxForward.fwd_checkSystemProg _ _ f2.key).run ?_
  refine andThen hn ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oCliff))) (t := t) rfl ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [qC]; exact h.early)))) ?_
  refine andThen (a := l) (t := t) (congrArg (fun x => SvmStep.ok x t) i1) ?_
  refine andThen (a := min) (t := t) (congrArg (fun x => SvmStep.ok x t) i9) ?_
  refine andThen (a := t.readU8 (p 1 + (ABI.accDataOffset + oStage))) (t := t) rfl ?_
  refine andThen (a := t.readU8 (p 1 + (ABI.accDataOffset + oGraduates))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oFeeBps))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oHeld))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oV0))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oVSol))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oVTok))) (t := t) rfl ?_
  rw [qS, qG]
  refine andThen hq ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [out]; exact h.price)))) ?_
  refine andThen (TxForward.fwd_checkedAdd64 _ _ _ sum).run ?_
  refine andThen hp ?_
  refine andThen kept ?_
  exact andThen (a := ()) (t := z.writeU64 (p 1 + (ABI.accDataOffset + oHeld)) held') rfl last

/-- **Every honest purchase to hold is accepted, at everybody's price.** If the curve at `k` shows a good state and the purchase
is honest, the network runs the program to its end, the chain really changes, and after it: the curve shows the next state of
the rules, in which `buyCoins s l` more coins wait, the creator has exactly `l` lamports less, and every other account is as
it was: not one coin has moved. (The network's own fee for the transaction is outside this model.) -/
theorem held_accepted (h : HonestHeld c k creator signers ix l min s) {rent : Nat} (g : Good s) (sh : Shows c progId k rent s) :
    ∃ c' t, executeChainTxn c progId entrypoint (heldAccounts creator k) signers ix = c' ∧ c' ≠ c ∧
      step s (.buyHeld c.unixTimestamp.toNat l.toNat) = some t ∧ t.held = s.held + buyCoins s l.toNat ∧ t.sol = s.sol + l.toNat ∧
      Good t ∧ Shows c' progId k rent t ∧
      (c'.acctOrEmpty creator).lamports.toNat + l.toNat = (c.acctOrEmpty creator).lamports.toNat ∧ min.toNat ≤ buyCoins s l.toNat ∧
      (∀ k' a, k' ≠ creator → k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  have S := h.setup (progId := progId)
  obtain ⟨post, run⟩ := held_runs (progId := progId) h g sh
  obtain ⟨t, cr, st, sh', its, _, pay, rest⟩ := held_of_run S.bounds h.once (by rw [h.size]; decide) h.opcode run rfl
    (fun k' _ a ha => h.live k' a ha) g rfl sh
  rw [h.itsCreator] at its
  subst its
  rw [h.amount] at st pay
  have runs : executeChainTxn c progId entrypoint (heldAccounts cr k) signers ix = commitTx c (heldAccounts cr k) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (heldAccounts cr k) signers ix progId) = .ok () post := run
    simp only [run']
  have st' : step s (.buyHeld c.unixTimestamp.toNat l.toNat) = some _ := ite_eq_left ⟨h.early, h.something, h.left⟩
  have gt := good_step g st
  rw [st] at st'
  cases st'
  refine ⟨_, _, runs, ?_, st, rfl, rfl, gt, sh', pay, h.price, rest⟩
  intro same
  rw [same] at sh'
  have a := (sh.more _ (sh.curve.choose_spec.1)).held
  have b := (sh'.more _ (sh.curve.choose_spec.1)).held
  have b : _ = s.held + buyCoins s l.toNat := b
  have := h.something
  omega
end

/-- The instruction data that the client builds: the number 6, then the two amounts, lowest byte first. -/
def heldData (l min : UInt64) : ByteArray := ⟨((6 : UInt8) :: (u64ToLeBytes l ++ u64ToLeBytes min)).toArray⟩

/-- For every two amounts, the client's data is what `HonestHeld` asks for. -/
theorem heldData_ok (l min : UInt64) : (heldData l min).size = 17 ∧ byteArrayRead (heldData l min) 0 = 6 ∧
    byteArrayReadU64 (heldData l min) 1 = l ∧ byteArrayReadU64 (heldData l min) 9 = min := by
  refine ⟨rfl, rfl, read_back (show 1 + 8 ≤ 17 by decide) (show 17 < 2 ^ 32 by decide) ?_,
    read_back (show 9 + 8 ≤ 17 by decide) (show 17 < 2 ^ 32 by decide) ?_⟩ <;>
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
end Promises.Whole
