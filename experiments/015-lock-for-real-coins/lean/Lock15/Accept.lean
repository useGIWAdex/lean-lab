/-
  Instruction 1, the other direction: after the date the program accepts the owner's withdrawal.

  `Whole.lean` says that nothing leaves the vault before the date. This file says that the tokens are not stuck after it:
  if the date has come and the owner signs, the program runs to its end, its call to the token program included, and the
  receiver gets everything the vault holds.
-/
import Lock15.Steps
import LeanSVM.Verify.DslSplForwardBridge
open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveAuto
  LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.DslSplForward
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 2000000

/-! ## What is assumed about the token programs -/

/-- A tag of a token account or a mint that says whether the address after it is there: 0 or 1, and nothing else. -/
def Tag (d : ByteArray) (o : Nat) : Prop := byteArrayReadU32 d o = 0 ∨ byteArrayReadU32 d o = 1

/-- The mint is one that the token program `token` itself wrote. SPL Token has no extensions. Token-2022 keeps the 83 bytes
between the mint and its extensions at zero. -/
structure MintOf (token : Pubkey) (d : ByteArray) : Prop where
  authority : Tag d 0
  plain : PlainMint d
  classic : token = splTokenProgId → d.size = 82
  padding : ∀ o, 82 ≤ o → o < 165 → o < d.size → byteArrayRead d o = 0

/-- A usable account for the coin `mint`: in use and not frozen, and not wrapped SOL. It has no extension (165 bytes), or
it is what Token-2022's usual address for a wallet has: 170 bytes, with the mark that its owner can't change. -/
structure Usable (token mint : Pubkey) (a : ChainAcct) : Prop where
  owner : a.owner = token
  shape : a.data.size = 165 ∨ (token = splToken2022ProgId ∧ a.data.size = 170 ∧ byteArrayRead a.data 165 = 2 ∧
    byteArrayReadU16 a.data 166 = 7 ∧ byteArrayReadU16 a.data 168 = 0)
  mint : a.splMint = mint
  state : a.splState = 1
  plain : a.splIsNative = 0
  delegate : Tag a.data 72
  closer : Tag a.data 129
  data : a.executable = false

/-- A transfer of `amount` coins of `mint` (the account `m`) that a token program has no reason to refuse: from `s`, which
is `auth`'s, has no delegate and holds enough, to `r`, which has room. `auth` is not an account of the token program itself
(that could be a multisig, for which others have to sign). -/
structure HonestTransfer (token mint auth : Pubkey) (s m r a : ChainAcct) (amount : UInt64) (decimals : UInt8) : Prop where
  program : TokenProgram token
  source : Usable token mint s
  sourceSize : s.data.size = 165
  dest : Usable token mint r
  mintOwner : m.owner = token
  mint : MintOf token m.data
  decimals : byteArrayRead m.data 44 = decimals
  authority : s.splOwner = auth
  single : a.owner ≠ token
  noDelegate : s.splDelegateOpt = 0
  enough : amount.toNat ≤ s.splAmount.toNat
  room : r.splAmount.toNat + amount.toNat < 2 ^ 64

/-- At `p` the memory of `s` has the account `a` with the address `k`. -/
structure Shows (s : SvmState) (p : AccountView) (k : Pubkey) (a : ChainAcct) : Prop where
  key : readPubkey s (AccountView.keyPtr p) = k
  owner : readPubkey s (AccountView.ownerPtr p) = a.owner
  len : s.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat a.data.size
  bytes : ∀ o, o < a.data.size → s.mem (AccountView.dataPtr p + UInt64.ofNat o) = byteArrayRead a.data o

/-- The second assumption, used by `unlock_accepted` alone. When the program calls a token program for an honest transfer,
in a form that the network lets through and signed by the source's owner, and the two balances are in two places, then the token program answers success, the
source has `amount` fewer coins, the receiver has `amount` more, and no other byte changes. -/
def HonestTransfersWork (cpi : VerifyCpiHandler) : Prop :=
  ∀ (s : SvmState) (tokenAt sourceAt mintAt destAt authAt : AccountView) (token source mint dest auth : Pubkey) (S M R U : ChainAcct)
    (amount : UInt64) (decimals : UInt8), s.cpiHandler = cpi →
    TransferViewsGeom s tokenAt sourceAt mintAt destAt authAt →
    readPubkey s (AccountView.keyPtr tokenAt) = token → Shows s authAt auth U →
    Shows s sourceAt source S → Shows s mintAt mint M → Shows s destAt dest R →
    ((AccountView.dataPtr sourceAt + 64).toNat + 8 ≤ (AccountView.dataPtr destAt + 64).toNat ∨
      (AccountView.dataPtr destAt + 64).toNat + 8 ≤ (AccountView.dataPtr sourceAt + 64).toNat) →
    HonestTransfer token mint auth S M R U amount decimals →
    TransferCalleeAdmits s tokenAt sourceAt mintAt destAt authAt amount decimals

/-! ## An honest withdrawal -/

/-- The accounts of a withdrawal, in the order the client sends them; `true` = the transaction may write it. -/
def unlockAccounts (k owner mint vault to authority token : Pubkey) : List TxAccMeta :=
  [⟨k, false⟩, ⟨owner, false⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨to, true⟩, ⟨authority, false⟩, ⟨token, false⟩]

/-- An honest withdrawal from the lock at `k`, after its date. -/
structure HonestUnlock (c : Chain) (progId k to token : Pubkey) (t : Terms) (date : UInt64) (signers : List Pubkey) (ix : ByteArray)
    (v m r : ChainAcct) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ a ∈ unlockAccounts k t.owner t.mint t.vault to t.authority token, (c.acctOrEmpty a.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the seven accounts are seven different accounts -/
  once : ((unlockAccounts k t.owner t.mint t.vault to t.authority token).map TxAccMeta.key).Nodup
  /-- every account on the chain holds some lamports, as on the network -/
  live : LiveChain c
  /-- the owner written in the lock signed -/
  signed : t.owner ∈ signers
  /-- the instruction data is one byte: the number 1 -/
  size : ix.size = 1
  opcode : byteArrayRead ix 0 = 1
  /-- the date has come -/
  due : date ≤ c.unixTimestamp
  /-- the network's clock shows a date: it is a signed number and not negative -/
  clock : c.unixTimestamp ≤ maxDate
  /-- the coin and the receiver's account exist -/
  mintHere : c.accts t.mint = some m
  toHere : c.accts to = some r
  /-- a transfer of everything in the vault to the receiver is an honest one: nobody has frozen the vault, and the
  receiver's account is a usable account of the coin with room for it -/
  honest : HonestTransfer token t.mint t.authority v m r (c.acctOrEmpty t.authority) v.splAmount (byteArrayRead m.data 44)
  /-- the vault's authority is not on the curve, so that nobody can have a key for it -/
  offCurve : ConcreteIsOffCurvePda t.authority

section
variable {c : Chain} {progId k to token : Pubkey} {t : Terms} {date : UInt64} {signers : List Pubkey} {ix : ByteArray}
  {v m r : ChainAcct} {cpi : VerifyCpiHandler}

theorem HonestUnlock.setup (h : HonestUnlock c progId k to token t date signers ix v m r) :
    LocalTxSetup c (unlockAccounts k t.owner t.mint t.vault to t.authority token) signers ix progId :=
  ⟨h.sizes, show 7 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

theorem OnStack.of_plain {s u : SvmState} {n : Nat} (p : PlainStep s u) (m : MemStackOr s u (fun _ => False))
    (sp : u.stackSp.toNat = s.stackSp.toNat - n) : OnStack s u n := by
  obtain ⟨mem, q, rfl⟩ := p
  exact ⟨rfl, stackOnly_iff.mp m, sp⟩

/-- The program runs to its end. In memory the two balances changed, and nothing else above the stack. -/
theorem unlock_runs (works : HonestTransfersWork cpi) (L : Locked c progId k t date v)
    (h : HonestUnlock c progId k to token t date signers ix v m r) :
    ∃ post, entrypoint ACC_MEM_LO (h.setup.slots.sPreCpi cpi) = .ok () post ∧
      splBalance post (h.setup.slots.slotPtr 3) = v.splAmount - v.splAmount ∧
      splBalance post (h.setup.slots.slotPtr 4) = r.splAmount + v.splAmount ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr (h.setup.slots.slotPtr 3) + 64) 8 x →
        ¬ inSpanNat (AccountView.dataPtr (h.setup.slots.slotPtr 4) + 64) 8 x → post.mem x = h.setup.slots.sPre.mem x := by
  have bounds := h.setup.bounds
  have nd : ∀ j, h.setup.slots.nonDup j = true := fun _ => rfl
  have f1 := h.setup.facts 1 (show 1 < 7 by decide)
  have w3 := h.setup.metaWritable ⟨3, show 3 < 7 by decide⟩ rfl
  have w4 := h.setup.metaWritable ⟨4, show 4 < 7 by decide⟩ rfl
  have tagged := h.setup.ixTag 0 (by rw [h.size]; decide) h.opcode
  have not0 := h.setup.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (show (1 : UInt8) ≠ 0 by decide)
  have len1 : (TxBuilderAuto.ixSlice h.setup.slots).len = 1 := UInt64.toNat_inj.mp (h.setup.ixLen.trans h.size)
  have sizes := h.sizes
  generalize h.setup.slots = b at *
  have H := h.honest
  obtain ⟨A, hA, oA, zA, bA, cA, mA, vA, wA, dA⟩ := L.lock
  have kA := acctOrEmpty_eq hA
  have kv := acctOrEmpty_eq L.vault.1
  have km := acctOrEmpty_eq h.mintHere
  have kr := acctOrEmpty_eq h.toHere
  have a0 := slot_at b nd (i := 0) (show 0 < 7 by decide)
  have a1 := slot_at b nd (i := 1) (show 1 < 7 by decide)
  have a2 := slot_at b nd (i := 2) (show 2 < 7 by decide)
  have a3 := slot_at b nd (i := 3) (show 3 < 7 by decide)
  have a4 := slot_at b nd (i := 4) (show 4 < 7 by decide)
  have a5 := slot_at b nd (i := 5) (show 5 < 7 by decide)
  have a6 := slot_at b nd (i := 6) (show 6 < 7 by decide)
  have e0 : b.acct ⟨0, show 0 < 7 by decide⟩ = A := kA
  have e2 : b.acct ⟨2, show 2 < 7 by decide⟩ = m := km
  have e3 : b.acct ⟨3, show 3 < 7 by decide⟩ = v := kv
  have e4 : b.acct ⟨4, show 4 < 7 by decide⟩ = r := kr
  rw [e0] at a0
  rw [e2] at a2
  rw [e3] at a3
  rw [e4] at a4
  change SlotAt b 0 k A at a0
  change SlotAt b 1 t.owner _ at a1
  change SlotAt b 2 t.mint m at a2
  change SlotAt b 3 t.vault v at a3
  change SlotAt b 4 to r at a4
  change SlotAt b 5 t.authority _ at a5
  change SlotAt b 6 token _ at a6
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have big : 1000 < STACK_MEM_HI.toNat := by decide
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have when_ : (b.sPreCpi cpi).readU64 (b.slotPtr 0 + (ABI.accDataOffset + oDate)) = date := by
    rw [dataW, b.sPreCpi_readU64]; exact (a0.word (o := 104) (by omega)).trans dA
  obtain ⟨w, clock, plain, stack, sp⟩ := requireOpen_ok (s := b.sPreCpi cpi) (v := b.slotPtr 0) rfl when_ h.due h.clock
  have spw : w.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by rw [sp]; decide
  have on := OnStack.of_plain (n := 40) plain stack spw
  have pre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → w.mem x = b.sPre.mem x := fun x hx => on.mem x (by omega)
  have lo0 := a0.lo; have lo1 := a1.lo; have lo2 := a2.lo; have lo3 := a3.lo; have lo4 := a4.lo; have lo5 := a5.lo; have lo6 := a6.lo
  have hi0 := a0.hi; have hi1 := a1.hi; have hi2 := a2.hi; have hi3 := a3.hi; have hi4 := a4.hi; have hi5 := a5.hi; have hi6 := a6.hi
  have lo (i : Nat) (hi : i < 7) : ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat := (slot_at b nd (i := i) hi).lo
  have up (i : Nat) (hi : i < 7) : (b.slotPtr i).toNat + 88 < 2 ^ 64 := by have := (slot_at b nd (i := i) hi).hi; omega
  have at_ (i : Nat) (hi : i < 7) (o : UInt64) (n : Nat) (e : o.toNat = n) (le : n ≤ 88) : (b.slotPtr i + o).toNat = (b.slotPtr i).toNat + n := by
    have := up i hi
    rw [u64_add_toNat_noWrap (by omega), e]
  have mark (i : Nat) (hi : i < 7) : w.mem (b.slotPtr i) = ABI.nonDupMarker :=
    (pre _ (lo i hi)).trans (b.slot_info (nd ⟨i, hi⟩)).2.2.1
  have pub : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey w p = readPubkey b.sPre p := fun p l u =>
    address_same u fun x _ _ => pre x (by omega)
  have keyOf (i : Nat) (hi : i < 7) : readPubkey w (AccountView.keyPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) := by
    have e : (AccountView.keyPtr (b.slotPtr i)).toNat = _ := at_ i hi 8 8 rfl (by decide)
    have := lo i hi; have := up i hi
    exact pub _ (by omega) (by omega)
  have ownOf (i : Nat) (hi : i < 7) : readPubkey w (AccountView.ownerPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr i)) := by
    have e : (AccountView.ownerPtr (b.slotPtr i)).toNat = _ := at_ i hi 40 40 rfl (by decide)
    have := lo i hi; have := up i hi
    exact pub _ (by omega) (by omega)
  have lenOf (i : Nat) (hi : i < 7) : w.readU64 (b.slotPtr i + ABI.accDataLenOffset) = b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) := by
    have e : (b.slotPtr i + ABI.accDataLenOffset).toNat = _ := at_ i hi _ 80 rfl (by decide)
    have := lo i hi; have := up i hi
    exact word_same (by omega) fun x _ _ => pre x (by omega)
  have next (i : Nat) (hi : i < 6) : AccountView.nextCursor (b.slotPtr i) w = .ok (b.slotPtr (i + 1)) w :=
    nextCursor_same (b.nextCursor_at (i := i) (show i < 7 by omega)) (pre _ (lo i (by omega))) (lenOf i (by omega))
  have sign : w.readU8 (b.slotPtr 1 + ABI.accIsSignerOffset) ≠ 0 := by
    have e : (b.slotPtr 1 + ABI.accIsSignerOffset).toNat = _ := at_ 1 (by decide) _ 1 rfl (by decide)
    rw [show w.readU8 (b.slotPtr 1 + ABI.accIsSignerOffset) = b.sPre.readU8 (b.slotPtr 1 + ABI.accIsSignerOffset) from pre _ (by omega)]
    exact f1.signer_ne h.signed
  have field (o : UInt64) (n : Nat) (e : o.toNat = n) (fit : n + 32 ≤ 112) :
      readPubkey w (AccountView.dataPtr (b.slotPtr 0) + o) = byteArrayReadPubkey A.data n := by
    have dp := a0.dp
    have e' : (AccountView.dataPtr (b.slotPtr 0) + o).toNat = (b.slotPtr 0).toNat + 88 + n := by rw [u64_add_toNat_noWrap (by omega)]; omega
    rw [pub _ (by omega) (by omega), ← a0.address (o := n) (by omega), show o = UInt64.ofNat n by rw [← e, UInt64.ofNat_toNat]]
  have byteAt {i n : Nat} {κ : Pubkey} {a : ChainAcct} (S : SlotAt b i κ a) (o : UInt64) (e : o.toNat = n) (fit : n < a.data.size) :
      w.readU8 (AccountView.dataPtr (b.slotPtr i) + o) = byteArrayRead a.data n := by
    have dp := S.dp; have h1 := S.lo; have h2 := S.hi
    have e' : (AccountView.dataPtr (b.slotPtr i) + o).toNat = (b.slotPtr i).toNat + 88 + n := by rw [u64_add_toNat_noWrap (by omega)]; omega
    rw [← S.bytes n fit, show UInt64.ofNat n = o by rw [← e, UInt64.ofNat_toNat]]
    exact pre _ (by omega)
  have zv := H.sourceSize
  have zm : 82 ≤ m.data.size := by rcases H.mint.plain.extensions with q | q <;> omega
  have zr : 165 ≤ r.data.size := by rcases H.dest.shape with q | q <;> omega
  have amount : w.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64) = v.splAmount := by
    have dp := a3.dp
    have e' : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by
      rw [SplTokenSpecs.ptr_add 64 64 (by omega)]; omega
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => pre x (by omega)]
    exact a3.word (o := 64) (by omega)
  have decimals : w.readU8 (AccountView.dataPtr (b.slotPtr 2) + 44) = byteArrayRead m.data 44 := byteAt a2 44 rfl (by omega)
  have bump : w.readU8 (b.slotPtr 0 + (ABI.accDataOffset + 1)) = t.bump := by rw [dataW]; exact (byteAt (n := 1) a0 1 rfl (by omega)).trans cA
  have e165 : (165 : UInt64).toNat = 165 := rfl
  have len4 : (165 : UInt64) ≤ w.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) := by
    rw [lenOf 4 (by decide), a4.len, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨pid, pl, ph⟩ := own_address (cpi := cpi) b nd (show 0 < 7 by decide)
  rw [b.sPreCpi_readPubkey] at pid
  have dp3 := a3.dp
  have v32 : (AccountView.dataPtr (b.slotPtr 3) + 32).toNat = (b.slotPtr 3).toNat + 120 := by rw [SplTokenSpecs.ptr_add 32 32 (by omega)]; omega
  have k0 : (AccountView.keyPtr (b.slotPtr 0)).toNat = _ := at_ 0 (by decide) 8 8 rfl (by decide)
  have key0 : readPubkey w (AccountView.keyPtr (b.slotPtr 0)) = k := (keyOf 0 (by decide)).trans a0.key
  have auth3 : readPubkey w (AccountView.dataPtr (b.slotPtr 3) + 32) = t.authority :=
    (pub _ (by omega) (by omega)).trans ((a3.address (o := 32) (by omega)).trans L.ours)
  obtain ⟨u, drawn, on'⟩ := requireVaultOf_ok (l := b.slotPtr 0) (v := b.slotPtr 3) (p := b.progIdPtr) (bump := t.bump) (s := w)
    (by omega) (by omega) (by rw [spw]; decide) (by omega) (by omega) pl ph (by omega) (by omega) key0
    ((pub _ pl (by omega)).trans pid) auth3 L.derived h.offCurve
  have whole := on.trans on'
  have spu : u.stackSp.toNat = STACK_MEM_HI.toNat - 128 := by rw [on'.sp, spw]; omega
  have shape := whole.state
  have mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = b.sPre.mem x := fun x hx => whole.mem x (by omega)
  have small (i : Nat) (hi : i < 7) : (b.acct ⟨i, hi⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat :=
    sizes ((unlockAccounts k t.owner t.mint t.vault to t.authority token)[i]'hi) (List.getElem_mem hi)
  have geom : TransferViewsGeom u (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 2) (b.slotPtr 4) (b.slotPtr 5) :=
    TxSlotBundle.transferViewsGeom_of_mid b (dirty := []) (iTok := ⟨6, show 6 < 7 by decide⟩) (iSrc := ⟨3, show 3 < 7 by decide⟩)
      (iMint := ⟨2, show 2 < 7 by decide⟩) (iDst := ⟨4, show 4 < 7 by decide⟩) (iAuth := ⟨5, show 5 < 7 by decide⟩)
      (fun y out => whole.mem y (Nat.le_of_not_lt fun under => out (Or.inl under)))
      (by rw [shape]; rfl) (by rw [shape]; rfl) (nd _) (nd _) (nd _) (nd _) (nd _)
      (by simp [Fin.ext_iff]) w3 w4 (by rw [e3]; exact H.source.data) (by rw [e4]; exact H.dest.data)
      (fun j _ => small j.val j.isLt) (by rw [shape]; exact (by decide : (0 : UInt64) ≤ MAX_TX_DATA_ALLOC)) (by rw [shape]; rfl)
      (by rw [shape]; exact List.not_mem_nil)
  have pubu : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey u p = readPubkey b.sPre p := fun p l u =>
    address_same u fun x _ _ => mem x (by omega)
  have keyu (i : Nat) (hi : i < 7) : readPubkey u (AccountView.keyPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) := by
    have e : (AccountView.keyPtr (b.slotPtr i)).toNat = _ := at_ i hi 8 8 rfl (by decide)
    have := lo i hi; have := up i hi
    exact pubu _ (by omega) (by omega)
  have shows {i : Nat} {κ : Pubkey} {a : ChainAcct} (S : SlotAt b i κ a) : Shows u (b.slotPtr i) κ a := by
    have l := S.lo; have h' := S.hi; have dp := S.dp
    have ek : (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
    have eo : (AccountView.ownerPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
    have el : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 := SplTokenSpecs.ptr_add 80 80 (by omega)
    refine ⟨(pubu _ (by omega) (by omega)).trans S.key, (pubu _ (by omega) (by omega)).trans S.owner,
      (word_same (by omega) fun x _ _ => mem x (by omega)).trans S.len, fun o ho => (mem _ ?_).trans (S.bytes o ho)⟩
    rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
  have s3 := shows a3
  have s4 := shows a4
  have two : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat + 8 ≤ (AccountView.dataPtr (b.slotPtr 4) + 64).toNat := by
    have far := slot_order bounds b nd (i := 3) (j := 4) (by decide) (show 4 < 7 by decide)
    have dp4 := a4.dp
    rw [SplTokenSpecs.ptr_add 64 64 (by omega), SplTokenSpecs.ptr_add 64 64 (by omega)]
    omega
  have admits := works u (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 2) (b.slotPtr 4) (b.slotPtr 5) token t.vault t.mint to t.authority v m r
    (c.acctOrEmpty t.authority) v.splAmount (byteArrayRead m.data 44) (by rw [shape]; rfl) geom ((keyu 6 (by decide)).trans a6.key) (shows a5)
    s3 (shows a2) s4 (Or.inl two) H
  have caller : u.callerProgramId = pubkeyToBytes progId := by rw [shape]; rfl
  have key5 : accKey u (b.slotPtr 5) = t.authority := (keyu 5 (by decide)).trans a5.key
  have key6 : accKey u (b.slotPtr 6) = token := (keyu 6 (by decide)).trans a6.key
  obtain ⟨post, sent, P⟩ := tokenTransferCheckedSigned_fwd_core (tagU32 := tag) (keySeedPtr := AccountView.keyPtr (b.slotPtr 0)) (bump := t.bump)
    geom (by omega) (by omega) (by omega) (by omega) (by rw [caller]; rfl)
    (s3.owner.trans (H.source.owner.trans key6.symm)) (s4.owner.trans (H.dest.owner.trans key6.symm))
    (by rw [s3.len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega) (by rw [s4.len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [(keyu 0 (by decide)).trans a0.key, caller, key5]; exact L.derived) (by rw [key5]; exact h.offCurve) admits
  have bal {i : Nat} {κ : Pubkey} {a : ChainAcct} (S : SlotAt b i κ a) (z : 72 ≤ a.data.size) : splBalance u (b.slotPtr i) = a.splAmount := by
    have l := S.lo; have h' := S.hi; have dp := S.dp
    have e' : (AccountView.dataPtr (b.slotPtr i) + 64).toNat = (b.slotPtr i).toNat + 152 := by
      rw [SplTokenSpecs.ptr_add 64 64 (by omega)]; omega
    exact (word_same (s := b.sPre) (p := AccountView.dataPtr (b.slotPtr i) + 64) (by omega) fun x _ _ => mem x (by omega)).trans (S.word (o := 64) (by omega))
  refine ⟨post, ?_, P.srcBal.trans (by rw [bal a3 (by omega)]), P.dstBal.trans (by rw [bal a4 (by omega)]),
    fun x hx n3 n4 => (P.frame x hx n3 n4).trans (mem x hx)⟩
  have i0 := b.slot_info (nd ⟨0, show 0 < 7 by decide⟩)
  have key2 : readPubkey w (AccountView.keyPtr (b.slotPtr 2)) = t.mint := (keyOf 2 (by decide)).trans a2.key
  have key6w : readPubkey w (AccountView.keyPtr (b.slotPtr 6)) = token := (keyOf 6 (by decide)).trans a6.key
  have parsed : Input.parseIxOnly ACC_MEM_LO (b.sPreCpi cpi) =
      .ok (UInt64.ofNat 7, b.slotPtr 0, TxBuilderAuto.ixSlice b, b.progIdPtr) (b.sPreCpi cpi) := (DispatchAuto.AccountCursorChain.of_valid (b.validInputWithCpi cpi)).parse
  have mark0 : (b.sPreCpi cpi).mem (b.slotPtr 0) = ABI.nonDupMarker := by rw [b.sPreCpi_mem]; exact i0.2.2.1
  have locked : requireLock (b.slotPtr 0) b.progIdPtr (b.sPreCpi cpi) = .ok () (b.sPreCpi cpi) :=
    requireLock_ok mark0 (by rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey, a0.owner, pid]; exact oA)
      (by rw [b.sPreCpi_readU64, a0.len, zA]; rfl)
      (by rw [dataW, b.sPreCpi_readU8]; exact (a0.bytes 0 (by omega)).trans bA)
  have s3amount : u.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64) = v.splAmount := bal a3 (by omega)
  have s2decimals : u.readU8 (AccountView.dataPtr (b.slotPtr 2) + 44) = byteArrayRead m.data 44 := (shows a2).bytes 44 (by omega)
  unfold entrypoint
  refine andThen parsed ?_
  refine andThen (require_succeeds _ _ _ (by rw [len1]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [b.sPreCpi_readU8, ite_eq_right not0, ite_eq_left tagged]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  unfold withdraw
  refine andThen locked ?_
  refine andThen clock ?_
  refine andThen (next 0 (by decide)) ?_
  refine andThen (next 1 (by decide)) ?_
  refine andThen (next 2 (by decide)) ?_
  refine andThen (next 3 (by decide)) ?_
  refine andThen (next 4 (by decide)) ?_
  refine andThen (next 5 (by decide)) ?_
  refine andThen (requireKept_ok (mark 1 (by decide)) ((field oOwner 72 rfl (by decide)).trans (wA.trans ((keyOf 1 (by decide)).trans a1.key).symm))) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr sign)) ?_
  refine andThen (requireKept_ok (mark 2 (by decide)) ((field oMint 8 rfl (by decide)).trans (mA.trans key2.symm))) ?_
  refine andThen (requireKept_ok (mark 3 (by decide)) ((field oVault 40 rfl (by decide)).trans (vA.trans ((keyOf 3 (by decide)).trans a3.key).symm))) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨mark 4 (by decide), rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨mark 5 (by decide), rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨mark 6 (by decide), rfl⟩) ?_
  refine andThen (requireTokenProgram_ok (by rw [key6w]; exact H.program)) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ ((ownOf 2 (by decide)).trans (a2.owner.trans (H.mintOwner.trans key6w.symm)))).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ ((ownOf 3 (by decide)).trans (a3.owner.trans (H.source.owner.trans key6w.symm)))).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ ((ownOf 4 (by decide)).trans (a4.owner.trans (H.dest.owner.trans key6w.symm)))).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_dataLen ..).run ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true len4)) ?_
  refine andThen (a := t.bump) (t := w) (congrArg (fun x => SvmStep.ok x w) bump) ?_
  refine andThen drawn ?_
  refine andThen (a := v.splAmount) (t := u) (congrArg (fun x => SvmStep.ok x u) (s3amount)) ?_
  refine andThen (a := byteArrayRead m.data 44) (t := u) (congrArg (fun x => SvmStep.ok x u) s2decimals) ?_
  exact sent

/-- **After the date the owner's withdrawal is accepted.** The network runs the program to its end. After it the vault is
empty, the receiver has everything that was in it, and no other account changed. -/
theorem unlock_accepted (works : HonestTransfersWork cpi) (L : Locked c progId k t date v)
    (h : HonestUnlock c progId k to token t date signers ix v m r) :
    ∃ c' v' r', executeChainTxnWithCpi c progId entrypoint (unlockAccounts k t.owner t.mint t.vault to t.authority token) signers ix cpi = c' ∧
      c'.accts t.vault = some v' ∧ v'.splAmount.toNat = 0 ∧
      c'.accts to = some r' ∧ r'.splAmount.toNat = r.splAmount.toNat + v.splAmount.toNat ∧
      (∀ k' a, k' ≠ t.vault → k' ≠ to → c.accts k' = some a → c'.accts k' = some a) := by
  obtain ⟨post, run, bv, br, mem⟩ := unlock_runs works L h
  have bounds := h.setup.bounds
  have live : ∀ k', metaIsWritable (unlockAccounts k t.owner t.mint t.vault to t.authority token) k' = true → ∀ a, c.accts k' = some a →
      a.lamports ≠ 0 := fun k' _ a ha => h.live k' a ha
  have runs : executeChainTxnWithCpi c progId entrypoint (unlockAccounts k t.owner t.mint t.vault to t.authority token) signers ix cpi =
      commitTx c (unlockAccounts k t.owner t.mint t.vault to t.authority token) signers post := by
    have code : executeChainTxnWithCpi c progId entrypoint (unlockAccounts k t.owner t.mint t.vault to t.authority token) signers ix cpi =
        match entrypoint ACC_MEM_LO (h.setup.slots.sPreCpi cpi) with
        | .ok () post => commitTx c (unlockAccounts k t.owner t.mint t.vault to t.authority token) signers post
        | .err _ _ => c := rfl
    rw [code, run]
  have w3 := h.setup.metaWritable ⟨3, show 3 < 7 by decide⟩ rfl
  have w4 := h.setup.metaWritable ⟨4, show 4 < 7 by decide⟩ rfl
  have nd : ∀ j, h.setup.slots.nonDup j = true := fun _ => rfl
  revert bv br mem nd
  generalize h.setup.slots = b
  intro bv br mem nd
  have S3 := slot_at b nd (i := 3) (show 3 < 7 by decide)
  have S4 := slot_at b nd (i := 4) (show 4 < 7 by decide)
  have at3 : b.acct ⟨3, show 3 < 7 by decide⟩ = v := acctOrEmpty_eq L.vault.1
  have at4 : b.acct ⟨4, show 4 < 7 by decide⟩ = r := acctOrEmpty_eq h.toHere
  rw [at3] at S3
  rw [at4] at S4
  have zv := h.honest.sourceSize
  have zr : 165 ≤ r.data.size := by rcases h.honest.dest.shape with q | q <;> omega
  have hi3 := S3.hi; have lo3 := S3.lo; have dp3 := S3.dp
  have hi4 := S4.hi; have lo4 := S4.lo; have dp4 := S4.dp
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have w3' : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), dp3, e64]
  have w4' : (AccountView.dataPtr (b.slotPtr 4) + 64).toNat = (b.slotPtr 4).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), dp4, e64]
  have keep : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 3).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 160) →
      ¬ ((b.slotPtr 4).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 160) → post.mem x = b.sPre.mem x := fun x hx a3 a4 =>
    mem x hx (by unfold inSpanNat; omega) (by unfold inSpanNat; omega)
  have n34 : ∀ x : UInt64, (b.slotPtr 4).toNat ≤ x.toNat → x.toNat < (b.slotPtr 4).toNat + 253 →
      ¬ ((b.slotPtr 3).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 253) := fun x x1 x2 => by
    have a := apart bounds b nd (i := 3) (j := 4) (show 3 < 7 by decide) (show 4 < 7 by decide) (by decide) (x := x) x1 (by rw [at4]; omega)
    rw [at3] at a; omega
  have lamAt (i : Nat) (hi : (b.slotPtr i).toNat + 88 < 2 ^ 64) : (b.slotPtr i + ABI.accLamportsOffset).toNat = (b.slotPtr i).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have lam3 : post.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) = v.lamports :=
    (word_same (by rw [lamAt 3 (by omega)]; omega) fun x x1 x2 => by
      rw [lamAt 3 (by omega)] at x1 x2
      have := n34 x
      exact keep x (by omega) (by omega) (by omega)).trans S3.lam
  have lam4 : post.readU64 (b.slotPtr 4 + ABI.accLamportsOffset) = r.lamports :=
    (word_same (by rw [lamAt 4 (by omega)]; omega) fun x x1 x2 => by
      rw [lamAt 4 (by omega)] at x1 x2
      have := n34 x
      exact keep x (by omega) (by omega) (by omega)).trans S4.lam
  obtain ⟨v', hv', _, _, _, _, words3⟩ := slot_back bounds b nd (i := 3) (show 3 < 7 by decide) L.vault.1 w3
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega))
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega)) (by rw [lam3]; exact h.live _ _ L.vault.1)
  obtain ⟨r', hr', _, _, _, _, words4⟩ := slot_back bounds b nd (i := 4) (show 4 < 7 by decide) h.toHere w4
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega))
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega)) (by rw [lam4]; exact h.live _ _ h.toHere)
  refine ⟨_, v', r', runs, hv', ?_, hr', ?_, fun k' a n3 n4 ha => same_back bounds b nd ha live fun j hj e x x1 x2 => ?_⟩
  · have := (words3 64 (by omega)).trans bv
    change (byteArrayReadU64 v'.data 64).toNat = 0
    rw [this, UInt64.sub_self]; rfl
  · have := (words4 64 (by omega)).trans br
    change (byteArrayReadU64 r'.data 64).toNat = _
    rw [this]; exact u64_add_toNat_noWrap h.honest.room
  · have atj : b.acct ⟨j, hj⟩ = a := by subst e; exact acctOrEmpty_eq ha
    have j3 : j ≠ 3 := by rintro rfl; exact n3 e.symm
    have j4 : j ≠ 4 := by rintro rfl; exact n4 e.symm
    have a3 := apart bounds b nd (i := 3) (j := j) (show 3 < 7 by decide) hj j3 (x := x) (by omega) (by rw [atj]; omega)
    have a4 := apart bounds b nd (i := 4) (j := j) (show 4 < 7 by decide) hj j4 (x := x) (by omega) (by rw [atj]; omega)
    rw [at3] at a3
    rw [at4] at a4
    have := (slot_at b nd hj).lo
    exact keep x (by omega) (by omega) (by omega)
end
end Lock15
