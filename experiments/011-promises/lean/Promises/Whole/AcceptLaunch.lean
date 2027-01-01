/-
  Instruction 0, the other direction: the program accepts every honest launch.

  `Start.lean` says what an accepted launch does. This file says that an honest launch is accepted: if the curve account
  is new and both signed, the coin has the full supply with nobody who can make or freeze more, and the vault holds all
  of it under the address that is derived for this curve, then the program runs to its end, the chain changes, and the
  curve shows the starting state of the rules.
-/
import Promises.Whole.Start
import Promises.Whole.Accept
open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

/-! ## The address of the vault's authority -/

theorem readBytes_mem (s : SvmState) : ∀ (n : Nat) (p : UInt64), s.readBytes p n = memReadBytes s.mem p n
  | 0, _ => rfl
  | n + 1, p => by unfold SvmState.readBytes memReadBytes; rw [readBytes_mem s n (p + 1)]; rfl

/-- The network derives the address for the three seeds that the program wrote into `buf` ("curv", the curve account,
the bump), when that address is off the curve, and changes nothing outside the program's own stack. `s₉` is the memory after
the program has written the seeds. -/
theorem derive_runs {s s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : SvmState} {buf key prog : UInt64} {bump : UInt8} {k progId authority : Pubkey}
    (pos : 0 < buf.toNat) (even : buf.toNat % 8 = 0) (low : buf.toNat + 88 ≤ ACC_MEM_LO.toNat)
    (k₁ : ACC_MEM_LO.toNat ≤ key.toNat) (k₂ : key.toNat + 32 < 2 ^ 64) (p₁ : ACC_MEM_LO.toNat ≤ prog.toNat) (p₂ : prog.toNat + 32 < 2 ^ 64)
    (h₂ : s₂ = s.writeU32 (buf + 0) tag) (h₃ : s₃ = s₂.writeU8 (buf + 4) bump) (h₄ : s₄ = s₃.writeU64 (buf + 8) buf)
    (h₅ : s₅ = s₄.writeU64 (buf + 16) 4) (h₆ : s₆ = s₅.writeU64 (buf + 24) key) (h₇ : s₇ = s₆.writeU64 (buf + 32) 32)
    (h₈ : s₈ = s₇.writeU64 (buf + 40) (buf + 4)) (h₉ : s₉ = s₈.writeU64 (buf + 48) 1)
    (isKey : readPubkey s key = k) (isProg : readPubkey s prog = progId)
    (derived : pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes authority)
    (off : ConcreteIsOffCurvePda authority) :
    ∃ u, createProgramAddress (buf + 8) 3 prog (buf + 56) s₉ = .ok 0 u ∧ readPubkey u (buf + 56) = authority ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := by
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have at_ : ∀ o : UInt64, o.toNat ≤ 88 → (buf + o).toNat = buf.toNat + o.toNat := fun o h => u64_add_toNat_noWrap (by omega)
  let t := (s₉.writeU64 (buf + 56) (buf + 8)).writeU64 (buf + 64) 3
  have M : SplTokenSpecs.mirrorWritePdaSigner3 buf tag key bump s = .ok (buf + 56) t := by
    unfold SplTokenSpecs.mirrorWritePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, UInt64.add_zero, u64_add_assoc,
      show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl, show (8 : UInt64) + 24 = 32 from rfl,
      show (8 : UInt64) + 32 = 40 from rfl, show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl]
    rw [UInt64.add_zero] at h₂
    simp only [t, h₉, h₈, h₇, h₆, h₅, h₄, h₃, h₂]
  obtain ⟨_, _, _, _, _, _, ⟨r0, r4, r8, r16, r24, r32, r40, r48, _⟩, out⟩ := SplTokenSpecs.mirrorWritePdaSigner3_ok_spec buf tag key bump s t (buf + 56) (by omega) M
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have a56 := at_ 56 (by decide)
  have a64 := at_ 64 (by decide)
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have tm : ∀ x : UInt64, x.toNat < buf.toNat + 56 ∨ buf.toNat + 72 ≤ x.toNat → t.mem x = s₉.mem x := fun x hx => by
    show ((s₉.writeU64 (buf + 56) (buf + 8)).writeU64 (buf + 64) 3).mem x = _
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega), mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega)]
  have w : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s₉.readU64 (buf + o) = t.readU64 (buf + o) := fun o h =>
    (word_same (by rw [at_ _ (by omega)]; omega) fun x _ x2 => tm x (by rw [at_ _ (by omega)] at x2; omega)).symm
  have far : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = s.mem x := fun x hx => by
    rw [← tm x (by omega)]; exact out x (by unfold inSpanNat; omega)
  have pk : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 → readPubkey s₉ p = readPubkey s p := fun p lo hi =>
    readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact far x (by omega)
  have wd : ∀ o v : UInt64, o.toNat + 8 ≤ 56 → t.readU64 (buf + o) = v → memReadU64 s₉.mem (buf + o) = v := fun o v h e => (w o h).trans e
  have hTag : memReadU32 s₉.mem buf = tag := by
    have e : t.readU32 buf = s₉.readU32 buf := readU32_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact tm x (by omega)
    exact e.symm.trans r0
  have hBump : s₉.mem (buf + 4) = bump := by rw [← tm _ (by rw [at_ _ (by decide)]; omega)]; exact r4
  have ne : ∀ c : UInt64, c.toNat ≤ 88 → (buf + c == 0) = false := fun c hc => beq_false_of_ne fun h => by
    have := congrArg UInt64.toNat h; rw [at_ c hc] at this; change _ = 0 at this; omega
  have nb : (buf == 0) = false := beq_false_of_ne fun h => by have := congrArg UInt64.toNat h; change buf.toNat = 0 at this; omega
  have big : 0 < ACC_MEM_LO.toNat := by decide
  have nk : (key == 0) = false := beq_false_of_ne fun h => by have := congrArg UInt64.toNat h; change key.toNat = 0 at this; omega
  have hDec : decodeSignerSeedGroup s₉.mem (buf + 8) 3 =
      some (memReadBytes s₉.mem buf 4 ++ (memReadBytes s₉.mem key 32 ++ memReadBytes s₉.mem (buf + 4) 1)) := by
    simp only [decodeSignerSeedGroup, u64_add_assoc,
      show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl, show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      show (24 : UInt64) + 8 = 32 from rfl, show (40 : UInt64) + 8 = 48 from rfl, show (24 : UInt64) + 16 = 40 from rfl, show (24 : UInt64) + 24 = 48 from rfl,
      show (8 : UInt64) + 24 = 32 from rfl, show (8 : UInt64) + 32 = 40 from rfl, show (32 : UInt64) + 8 = 40 from rfl, show (16 : UInt64) + 24 = 40 from rfl, show (8 : UInt64) + 40 = 48 from rfl,
      wd 8 _ (by decide) r8, wd 16 _ (by decide) r16, wd 24 _ (by decide) r24, wd 32 _ (by decide) r32, wd 40 _ (by decide) r40, wd 48 _ (by decide) r48,
      show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show ((4 : UInt64) != 0) = true by decide,
      show ((32 : UInt64) != 0) = true by decide, show ((1 : UInt64) != 0) = true by decide,
      nb, nk, ne 4 (by decide), Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
  let digest := Sha256.hash (memReadBytes s₉.mem buf 4 ++ (memReadBytes s₉.mem key 32 ++ memReadBytes s₉.mem (buf + 4) 1) ++ s₉.readBytes prog 32 ++ pdaMarkerBytes)
  have same : digest = pubkeyToBytes authority := by
    rw [← derived, ← isKey, ← isProg]
    unfold pdaDerive pda3SeedsBytes
    simp only [digest]
    rw [readBytes_mem, memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, hTag, pk key k₁ k₂, pk prog p₁ p₂,
      show memReadBytes s₉.mem (buf + 4) 1 = [s₉.mem (buf + 4)] from rfl, hBump]
    simp only [List.append_assoc]
  have len : digest.length = 32 := Sha256.hash_length _
  have offB : LeanSVM.Ed25519.isOffCurveBytes digest = true := by rw [same]; exact (concreteIsOffCurvePda_iff_isOffCurveBytes authority).mp off
  have np : (prog == 0) = false := beq_false_of_ne fun h => by have := congrArg UInt64.toNat h; change prog.toNat = 0 at this; omega
  have a8 : (buf + 8).toNat = buf.toNat + 8 := at_ 8 (by decide)
  refine ⟨s₉.writeBytes (buf + 56) digest, ?_, ?_, fun x hx => ?_⟩
  · unfold LeanSVM.createProgramAddress sysCreateProgramAddress
    rw [show (3 : UInt64).toNat = 3 from rfl, hDec]
    have g1 : (prog == 0 || decide ((3 : UInt64) > MAX_PDA_SEEDS) || ((3 : UInt64) != 0 && buf + 8 == 0)) = false := by
      rw [np, ne 8 (by decide)]; decide
    have g2 : ((3 : UInt64) != 0 && (buf + 8).toNat % 8 != 0) = false := by
      rw [a8, show (buf.toNat + 8) % 8 = 0 by omega]; decide
    rw [g1, g2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (if LeanSVM.Ed25519.isOffCurveBytes digest then if buf + 56 == 0 then _ else SvmStep.ok 0 (s₉.writeBytes (buf + 56) digest) else _) = _
    rw [offB, ne 56 (by decide)]
    rfl
  · apply pubkeyToBytes_injective
    have R := SvmState.readBytes_writeBytes_same s₉ (buf + 56) digest (by omega)
    rw [len] at R
    rw [← memReadBytes_32_eq_pubkeyToBytes _ (buf + 56), ← readBytes_mem, R, same]
  · rw [SvmState.writeBytes_mem_outside s₉ (buf + 56) digest x (by omega) (by omega)]
    exact far x hx

/-- Moving the stack pointer does not change what is read. -/
theorem stack_same (m : SvmState) (sp q : UInt64) : readPubkey { m with stackSp := sp } q = readPubkey m q := rfl

/-- Where the instruction data lies in memory, with the program's own address behind it. -/
theorem ix_ptr (bounds : AgaveTxBounds c metas signers ix) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := by
  have hNoWrap := bounds.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  omega

/-! ## An honest launch -/

/-- The accounts of a launch, in the order the client sends them; `true` = the transaction may write it. -/
def launchAccounts (creator curve mint vault : Pubkey) : List TxAccMeta :=
  [⟨creator, true⟩, ⟨curve, true⟩, ⟨mint, false⟩, ⟨vault, false⟩]

/-- An honest launch of the coin `mint`, whose supply lies in `vault`, with a new curve account `k`. -/
structure HonestLaunch (c : Chain) (progId k authority mint vault creator : Pubkey) (signers : List Pubkey) (ix : ByteArray)
    (bump : UInt8) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ m ∈ launchAccounts creator k mint vault, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the four accounts are four different accounts -/
  once : ((launchAccounts creator k mint vault).map TxAccMeta.key).Nodup
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the creator and the new curve account signed -/
  signed : creator ∈ signers ∧ k ∈ signers
  /-- the instruction data is 36 bytes: the number 0, the bump and the choices -/
  size : ix.size = 36
  opcode : byteArrayRead ix 0 = 0
  itsBump : byteArrayRead ix 1 = bump
  /-- the choices are ones that the rules allow: a known way to grow, a fee of 2 % at most, dates in order, 0.01 to 100 SOL to
  start with, and a goal that divides half of the coins -/
  way : byteArrayRead ix 2 ≤ 2
  fair : (picked ix).Ok
  /-- the last date is one that a clock can show -/
  dates : (picked ix).stop ≤ maxDate.toNat
  /-- patience is a yes or a no, and a yes needs a coin that can leave its curve -/
  patience : byteArrayRead ix 35 = 0 ∨ byteArrayRead ix 35 = 1 ∧ byteArrayRead ix 2 ≠ 0
  /-- the curve account is new: it belongs to the program, has 216 bytes, and its first byte is 0 -/
  curveNew : (c.acctOrEmpty k).owner = progId ∧ (c.acctOrEmpty k).data.size = 216 ∧ byteArrayRead (c.acctOrEmpty k).data 0 = 0
  /-- the coin: an initialized mint of the token program with 6 decimals, all 1,000,000,000 coins made, and nobody who can
  make more or freeze an account -/
  mintOwner : (c.acctOrEmpty mint).owner = splTokenProgId
  mintSize : (c.acctOrEmpty mint).data.size = 82
  noMore : byteArrayReadU32 (c.acctOrEmpty mint).data 0 = 0
  all : (byteArrayReadU64 (c.acctOrEmpty mint).data 36).toNat = SUPPLY
  mintDecimals : byteArrayRead (c.acctOrEmpty mint).data 44 = 6
  mintInit : byteArrayRead (c.acctOrEmpty mint).data 45 = 1
  noFreeze : byteArrayReadU32 (c.acctOrEmpty mint).data 46 = 0
  /-- the vault: an account of the coin with all coins in it, in use, without a delegate and without somebody who may close
  it, that belongs to the authority -/
  vaultHolds : Holds mint (c.acctOrEmpty vault)
  vaultFull : (c.acctOrEmpty vault).splAmount.toNat = SUPPLY
  vaultOpen : (c.acctOrEmpty vault).splState = 1
  vaultAlone : (c.acctOrEmpty vault).splDelegateOpt = 0 ∧ (c.acctOrEmpty vault).splCloseAuthOpt = 0
  vaultOwner : (c.acctOrEmpty vault).splOwner = authority
  /-- the authority is the address derived from "curv", the curve account and the bump, and it is off the curve (nobody
  can hold a key for it) -/
  derived : pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes authority
  offCurve : ConcreteIsOffCurvePda authority

section
variable {c : Chain} {progId k authority mint vault creator : Pubkey} {signers : List Pubkey} {ix : ByteArray} {bump : UInt8}

theorem HonestLaunch.setup (h : HonestLaunch c progId k authority mint vault creator signers ix bump) :
    LocalTxSetup c (launchAccounts creator k mint vault) signers ix progId :=
  ⟨h.sizes, show 4 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

theorem requireTokenOwned_ok {m : SvmState} {acc : Ptr} (h : readPubkey m (AccountView.ownerPtr acc) = splTokenProgId) :
    requireTokenOwned acc m = .ok () m := by
  unfold readPubkey splTokenProgId at h
  injection h with a b c d
  have a' : m.readU64 (AccountView.ownerPtr acc + 0) = TOKEN_PROG_W0 := by rw [UInt64.add_zero]; exact a
  unfold requireTokenOwned
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 0)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 8)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 16)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 24)) (t := m) rfl ?_
  refine require_succeeds _ _ _ ?_
  rw [a', b, c, d]; decide

/-- Writing the new curve account ends well. `P` is its first byte, `K₁ K₂ K₃` are the addresses copied into it. -/
theorem fresh_runs {u : SvmState} {cur mi va cr : AccountView} {bump gr : UInt8} {vs vt fb cl st v0 pa : UInt64}
    (fit : (AccountView.dataPtr cur).toNat + 216 < 2 ^ 64)
    (far : ∀ a ∈ [mi, va, cr], (AccountView.keyPtr a).toNat + 32 ≤ 2 ^ 64 ∧
      ((AccountView.keyPtr a).toNat + 32 ≤ (AccountView.dataPtr cur).toNat ∨ (AccountView.dataPtr cur).toNat + 216 ≤ (AccountView.keyPtr a).toNat)) :
    ∃ post, (do
      AccountView.writeDataU8 cur 0 1
      AccountView.writeDataU8 cur 1 bump
      AccountView.writeDataU8 cur oStage 1
      AccountView.writeDataU8 cur oGraduates gr
      pubkeyCopy (AccountView.dataPtr cur + oMint) (AccountView.keyPtr mi)
      pubkeyCopy (AccountView.dataPtr cur + oVault) (AccountView.keyPtr va)
      pubkeyCopy (AccountView.dataPtr cur + oCreator) (AccountView.keyPtr cr)
      AccountView.writeDataU64 cur oVSol vs
      AccountView.writeDataU64 cur oVTok vt
      AccountView.writeDataU64 cur oCreatorFees 0
      AccountView.writeDataU64 cur oPadFees 0
      AccountView.writeDataU64 cur oFeeBps fb
      AccountView.writeDataU64 cur oCliff cl
      AccountView.writeDataU64 cur oStop st
      AccountView.writeDataU64 cur oHeld 0
      AccountView.writeDataU64 cur oTaken 0
      AccountView.writeDataU64 cur oV0 v0
      AccountView.writeDataU64 cur oPatient pa
      AccountView.writeDataU64 cur oTopSol 0
      AccountView.writeDataU64 cur oTopTok 0
      AccountView.writeDataU64 cur oSince 0) u = .ok () post := by
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have a8 : (AccountView.dataPtr cur + oMint).toNat = (AccountView.dataPtr cur).toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have a40 : (AccountView.dataPtr cur + oVault).toNat = (AccountView.dataPtr cur).toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
  have a72 : (AccountView.dataPtr cur + oCreator).toNat = (AccountView.dataPtr cur).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have f1 := far mi (by simp)
  have f2 := far va (by simp)
  have f3 := far cr (by simp)
  let u₀ := (u.writeU8 (cur + (ABI.accDataOffset + 0)) 1).writeU8 (cur + (ABI.accDataOffset + 1)) bump
  let u₀' := u₀.writeU8 (cur + (ABI.accDataOffset + oStage)) 1
  let u₁ := u₀'.writeU8 (cur + (ABI.accDataOffset + oGraduates)) gr
  let u₂ := writePubkey u₁ (AccountView.dataPtr cur + oMint) (readPubkey u₁ (AccountView.keyPtr mi))
  let u₃ := writePubkey u₂ (AccountView.dataPtr cur + oVault) (readPubkey u₂ (AccountView.keyPtr va))
  let u₄ := writePubkey u₃ (AccountView.dataPtr cur + oCreator) (readPubkey u₃ (AccountView.keyPtr cr))
  refine ⟨(((((((((((((u₄.writeU64 (cur + (ABI.accDataOffset + oVSol)) vs).writeU64 (cur + (ABI.accDataOffset + oVTok))
    vt).writeU64 (cur + (ABI.accDataOffset + oCreatorFees)) 0).writeU64 (cur + (ABI.accDataOffset + oPadFees)) 0).writeU64
    (cur + (ABI.accDataOffset + oFeeBps)) fb).writeU64 (cur + (ABI.accDataOffset + oCliff)) cl).writeU64 (cur +
    (ABI.accDataOffset + oStop)) st).writeU64 (cur + (ABI.accDataOffset + oHeld)) 0).writeU64 (cur + (ABI.accDataOffset +
    oTaken)) 0).writeU64 (cur + (ABI.accDataOffset + oV0)) v0).writeU64 (cur + (ABI.accDataOffset + oPatient))
    pa).writeU64 (cur + (ABI.accDataOffset + oTopSol)) 0).writeU64 (cur + (ABI.accDataOffset + oTopTok)) 0).writeU64 (cur
    + (ABI.accDataOffset + oSince)) 0, ?_⟩
  refine andThen (a := ()) (t := u.writeU8 (cur + (ABI.accDataOffset + 0)) 1) rfl ?_
  refine andThen (a := ()) (t := u₀) rfl ?_
  refine andThen (a := ()) (t := u₀') rfl ?_
  refine andThen (a := ()) (t := u₁) rfl ?_
  refine andThen (TxForward.fwd_pubkeyCopy _ _ u₁ (by unfold spansDisjoint; omega) (by omega) f1.1).run ?_
  refine andThen (TxForward.fwd_pubkeyCopy _ _ u₂ (by unfold spansDisjoint; omega) (by omega) f2.1).run ?_
  refine andThen (TxForward.fwd_pubkeyCopy _ _ u₃ (by unfold spansDisjoint; omega) (by omega) f3.1).run ?_
  rfl

/-- The program runs to its end. -/
theorem launch_runs (h : HonestLaunch c progId k authority mint vault creator signers ix bump) :
    ∃ post, entrypoint ACC_MEM_LO h.setup.slots.sPre = .ok () post := by
  generalize hS : h.setup = S
  clear hS
  have L {i : Nat} (hi : i < 4) : i < (launchAccounts creator k mint vault).length := hi
  have f0 := S.facts 0 (L (by decide))
  have f1 := S.facts 1 (L (by decide))
  have f2 := S.facts 2 (L (by decide))
  have f3 := S.facts 3 (L (by decide))
  have s1 : (S.slots.acct ⟨1, L (by decide)⟩).data.size = 216 := h.curveNew.2.1
  have s2 : (S.slots.acct ⟨2, L (by decide)⟩).data.size = 82 := h.mintSize
  have s3 : (S.slots.acct ⟨3, L (by decide)⟩).data.size = 165 := h.vaultHolds.2.1
  let p := S.slots.slotPtr
  let m := S.slots.sPre
  let ip := (TxBuilderAuto.ixSlice S.slots).ptr
  have order {i j : Nat} (hj : j < 4) (hij : i < j) := slot_order S.bounds S.slots (fun _ => rfl) (i := i) (j := j) hij (L hj)
  have o01 : (p 0).toNat + 88 + (S.slots.acct ⟨0, L (by decide)⟩).data.size + 10240 ≤ (p 1).toNat := order (j := 1) (by decide) (by decide)
  have o12 : (p 1).toNat + 88 + (S.slots.acct ⟨1, L (by decide)⟩).data.size + 10240 ≤ (p 2).toNat := order (j := 2) (by decide) (by decide)
  have o23 : (p 2).toNat + 88 + (S.slots.acct ⟨2, L (by decide)⟩).data.size + 10240 ≤ (p 3).toNat := order (j := 3) (by decide) (by decide)
  have h3 : (p 3).toNat + 88 + (S.slots.acct ⟨3, L (by decide)⟩).data.size + 10240 < 2 ^ 64 := f3.fits
  have lo0 : ACC_MEM_LO.toNat ≤ (p 0).toNat := f0.above
  rw [s1] at o12; rw [s2] at o23; rw [s3] at h3
  have kp (i : Nat) (hi : (p i).toNat + 88 < 2 ^ 64) : (AccountView.keyPtr (p i)).toNat = (p i).toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have k0 := kp 0 (by omega)
  have k1 := kp 1 (by omega)
  have k2 := kp 2 (by omega)
  have k3 := kp 3 (by omega)
  have d1 : (AccountView.dataPtr (p 1)).toNat = (p 1).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have d3 : (AccountView.dataPtr (p 3)).toNat = (p 3).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have d32 : (AccountView.dataPtr (p 3) + 32).toNat = (p 3).toNat + 120 := by rw [SplTokenSpecs.ptr_add 32 32 (by omega), d3]
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have sup : supply.toNat = SUPPLY := by decide
  -- the seeds on the stack, and the address derived from them
  let buf := m.stackSp - 88
  have bufN : buf.toNat = STACK_MEM_HI.toNat - 88 := u64_sub_toNat_noWrap (by change 88 ≤ STACK_MEM_HI.toNat; decide)
  have hv : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have hi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  let m₁ : SvmState := { m with stackSp := buf }
  let m₂ := m₁.writeU32 (buf + 0) tag
  let m₃ := m₂.writeU8 (buf + 4) bump
  let m₄ := m₃.writeU64 (buf + 8) buf
  let m₅ := m₄.writeU64 (buf + 16) 4
  let m₆ := m₅.writeU64 (buf + 24) (AccountView.keyPtr (p 1))
  let m₇ := m₆.writeU64 (buf + 32) 32
  let m₈ := m₇.writeU64 (buf + 40) (buf + 4)
  let m₉ := m₈.writeU64 (buf + 48) 1
  have P : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c (launchAccounts creator k mint vault) signers) + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c (launchAccounts creator k mint vault) signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := ix_ptr S.bounds
  have pp : S.slots.progIdPtr.toNat = (afterAccsPtr ACC_MEM_LO (txAccSpecs c (launchAccounts creator k mint vault) signers) + 8).toNat + ix.size :=
    u64_add_ofNat_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) P.2)
  obtain ⟨u, hu, isAuth, far⟩ := derive_runs (s := m₁) (buf := buf) (key := AccountView.keyPtr (p 1)) (prog := S.slots.progIdPtr)
    (s₂ := m₂) (s₃ := m₃) (s₄ := m₄) (s₅ := m₅) (s₆ := m₆) (s₇ := m₇) (s₈ := m₈) (s₉ := m₉) (bump := bump) (k := k) (progId := progId) (authority := authority)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
    ((stack_same m buf _).trans f1.key) ((stack_same m buf _).trans S.progIdRead) h.derived h.offCurve
  have owner : readPubkey u (AccountView.dataPtr (p 3) + 32) = authority := by
    refine (readPubkey_eq_of_memEqRange (s2 := m) (by omega) fun x hx => far x (by have := hx.1; omega)).trans ?_
    exact (f3.readPubkey 32 (by rw [s3]; decide)).trans h.vaultOwner
  obtain ⟨post, written⟩ := fresh_runs (u := u) (cur := p 1) (mi := p 2) (va := p 3) (cr := p 0) (bump := bump) (by omega) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨by omega, by omega⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨by omega, by omega⟩
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨by omega, by omega⟩)
  refine ⟨post, ?_⟩
  have len2 : (TxBuilderAuto.ixSlice S.slots).len = 36 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have ib : m.readU8 (ip + 1) = bump := (S.ixByte 1 (by rw [h.size]; decide)).trans h.itsBump
  have w8 (o : UInt64) (fit : o.toNat < 36) : m.readU8 (ip + o) = byteArrayRead ix o.toNat := S.ixByte o (by rw [h.size]; exact fit)
  have w64 (o : UInt64) (fit : o.toNat + 8 ≤ 36) : m.readU64 (ip + o) = byteArrayReadU64 ix o.toNat := S.ixWord o (by rw [h.size]; exact fit)
  have le : ∀ {x y : UInt64}, x.toNat ≤ y.toNat → decide (x ≤ y) = true := fun h => decide_eq_true (UInt64.le_iff_toNat_le.mpr h)
  have two : decide (byteArrayRead ix 2 ≤ 2) = true := decide_eq_true h.way
  have hh : half.toNat = HALF := by decide
  have one : (1 : UInt64).toNat = 1 := rfl
  have low : 10000000 ≤ (byteArrayReadU64 ix 27).toNat := h.fair.v0Low
  have hH : HALF < 2 ^ 64 := by decide
  have all1 : HALF / (byteArrayReadU64 ix 27).toNat ≤ HALF := Nat.div_le_self ..
  obtain ⟨rate, x1, hr, rv, _⟩ := TxForward.fwd_mulDiv64 half 1 (byteArrayReadU64 ix 27) m
    (fun e => by rw [e] at low; exact absurd low (by decide))
    (by unfold MathSpecs.floorMulDiv; rw [hh, one, Nat.mul_one]; omega) (S.room (by decide))
  have same := ((Math.mulDiv64_ok_iff ..).mp hr.run).2.2
  subst same
  have rv : rate.toNat = HALF / (byteArrayReadU64 ix 27).toNat := by
    rw [rv]; unfold MathSpecs.floorMulDiv; rw [hh, one, Nat.mul_one]
  have fits : rate.toNat * (byteArrayReadU64 ix 27).toNat ≤ HALF := by rw [rv]; exact Nat.div_mul_le_self ..
  obtain ⟨exact_, x2, he, ev, _⟩ := TxForward.fwd_mulDiv64 rate (byteArrayReadU64 ix 27) 1 m (by decide)
    (by unfold MathSpecs.floorMulDiv; rw [one, Nat.div_one]; omega) (S.room (by decide))
  have same := ((Math.mulDiv64_ok_iff ..).mp he.run).2.2
  subst same
  have ev : exact_.toNat = rate.toNat * (byteArrayReadU64 ix 27).toNat := by
    rw [ev]; unfold MathSpecs.floorMulDiv; rw [one, Nat.div_one]
  have goal : (byteArrayRead ix 2 != 2 || exact_ == half) = true := by
    by_cases e : byteArrayRead ix 2 = 2
    · have even : HALF % (byteArrayReadU64 ix 27).toNat = 0 := h.fair.even (by change wayOf _ = _; rw [e]; rfl)
      have := Nat.div_add_mod HALF (byteArrayReadU64 ix 27).toNat
      have : exact_ = half := UInt64.toNat_inj.mp (by rw [ev, rv, hh, Nat.mul_comm]; omega)
      rw [this, beq_self_eq_true, Bool.or_true]
    · rw [bne_iff_ne.mpr e, Bool.true_or]
  have next (i : Nat) (hi : i < 4) := S.slots.nextCursor_at (i := i) (L hi)
  unfold entrypoint
  refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
  refine andThen (require_succeeds _ _ _ (by rw [len2]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [ite_eq_left (S.ixTag 0 (by rw [h.size]; decide) h.opcode)]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  unfold launch
  refine andThen (require_succeeds _ _ _ (by rw [len2]; decide)) ?_
  refine andThen (next 0 (by decide)) ?_
  refine andThen (next 1 (by decide)) ?_
  refine andThen (next 2 (by decide)) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f1.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f2.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f3.marker, rfl⟩) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.signer_ne h.signed.1))) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f1.signer_ne h.signed.2))) ?_
  refine andThen (TxForward.fwd_isWritable ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f1.writable_ne (S.metaWritable ⟨1, L (by decide)⟩ rfl)))) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ (f1.owned h.curveNew.1)).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_dataLen ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr (f1.dataLen.trans (by rw [s1]; rfl)))) ?_
  refine andThen (a := m.readU8 (p 1 + (ABI.accDataOffset + 0))) (t := m) rfl ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr (by
    rw [dataW]; exact (f1.readU8 0 (by rw [s1]; decide)).trans h.curveNew.2.2))) ?_
  refine andThen (requireTokenOwned_ok (f2.owner.trans h.mintOwner)) ?_
  refine andThen (TxForward.fwd_dataLen ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr (f2.dataLen.trans (by rw [s2]; rfl)))) ?_
  refine andThen (TxForward.fwd_loadU32 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f2.readU32 0 (by rw [s2]; decide)).trans h.noMore))) ?_
  refine andThen (TxForward.fwd_loadU64 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f2.readU64 36 (by rw [s2]; decide)).trans
    (UInt64.toNat_inj.mp (h.all.trans sup.symm))))) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f2.readU8 44 (by rw [s2]; decide)).trans h.mintDecimals))) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f2.readU8 45 (by rw [s2]; decide)).trans h.mintInit))) ?_
  refine andThen (TxForward.fwd_loadU32 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f2.readU32 46 (by rw [s2]; decide)).trans h.noFreeze))) ?_
  refine andThen (requireTokenOwned_ok (f3.owner.trans h.vaultHolds.1)) ?_
  refine andThen (TxForward.fwd_dataLen ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr (f3.dataLen.trans (by rw [s3]; rfl)))) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ (by
    have r := f3.readPubkey 0 (by rw [s3]; decide)
    rw [UInt64.add_zero] at r
    exact (r.trans h.vaultHolds.2.2).trans f2.key.symm)).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_loadU64 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f3.readU64 64 (by rw [s3]; decide)).trans
    (UInt64.toNat_inj.mp (h.vaultFull.trans sup.symm))))) ?_
  refine andThen (TxForward.fwd_loadU32 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f3.readU32 72 (by rw [s3]; decide)).trans h.vaultAlone.1))) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f3.readU8 108 (by rw [s3]; decide)).trans h.vaultOpen))) ?_
  refine andThen (TxForward.fwd_loadU32 ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr ((f3.readU32 129 (by rw [s3]; decide)).trans h.vaultAlone.2))) ?_
  refine andThen (a := bump) (t := m) (congrArg (fun x => SvmStep.ok x m) ib) ?_
  refine andThen (a := byteArrayRead ix 2) (t := m) (congrArg (fun x => SvmStep.ok x m) (w8 2 (by decide))) ?_
  refine andThen (a := byteArrayReadU64 ix 3) (t := m) (congrArg (fun x => SvmStep.ok x m) (w64 3 (by decide))) ?_
  refine andThen (a := byteArrayReadU64 ix 11) (t := m) (congrArg (fun x => SvmStep.ok x m) (w64 11 (by decide))) ?_
  refine andThen (a := byteArrayReadU64 ix 19) (t := m) (congrArg (fun x => SvmStep.ok x m) (w64 19 (by decide))) ?_
  refine andThen (a := byteArrayReadU64 ix 27) (t := m) (congrArg (fun x => SvmStep.ok x m) (w64 27 (by decide))) ?_
  refine andThen (a := byteArrayRead ix 35) (t := m) (congrArg (fun x => SvmStep.ok x m) (w8 35 (by decide))) ?_
  refine andThen (require_succeeds _ _ _ two) ?_
  refine andThen (require_succeeds _ _ _ (le h.fair.fee)) ?_
  refine andThen (require_succeeds _ _ _ (le h.fair.dates)) ?_
  refine andThen (require_succeeds _ _ _ (le h.dates)) ?_
  refine andThen (require_succeeds _ _ _ (le h.fair.v0Low)) ?_
  refine andThen (require_succeeds _ _ _ (le h.fair.v0High)) ?_
  refine andThen (require_succeeds _ _ _ (by
    rcases h.patience with e | ⟨e, n⟩
    · rw [e]; rfl
    · rw [e, bne_iff_ne.mpr n]; rfl)) ?_
  refine andThen hr.run ?_
  refine andThen he.run ?_
  refine andThen (require_succeeds _ _ _ goal) ?_
  refine andThen (a := buf) (t := m₁) rfl ?_
  refine andThen (a := ()) (t := m₂) rfl ?_
  refine andThen (a := ()) (t := m₃) rfl ?_
  refine andThen (a := ()) (t := m₄) rfl ?_
  refine andThen (a := ()) (t := m₅) rfl ?_
  refine andThen (a := ()) (t := m₆) rfl ?_
  refine andThen (a := ()) (t := m₇) rfl ?_
  refine andThen (a := ()) (t := m₈) rfl ?_
  refine andThen (a := ()) (t := m₉) rfl ?_
  refine andThen hu ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ (owner.trans isAuth.symm)).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  exact written
end

section
variable {c : Chain} {progId k authority mint vault creator : Pubkey} {signers : List Pubkey} {ix : ByteArray} {bump : UInt8}

/-- **Every honest launch is accepted, and the curve starts where the rules say.** If the launch is honest, the network
runs the program to its end, the chain really changes, and after it: the curve account shows the starting state of the
rules (all coins in the vault, no SOL owed to anybody, the lamports it already held as its deposit), which is a good
state; it names this coin, this vault, this creator and this bump; and every other account, also the coin and the vault, is
as it was. -/
theorem launch_accepted (h : HonestLaunch c progId k authority mint vault creator signers ix bump) :
    ∃ c', executeChainTxn c progId entrypoint (launchAccounts creator k mint vault) signers ix = c' ∧ c' ≠ c ∧
      Shows c' progId k (c.acctOrEmpty k).lamports.toNat (start (picked ix)) ∧ Good (start (picked ix)) ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = mint ∧ byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 72 = creator ∧ byteArrayRead (c'.acctOrEmpty k).data 1 = bump ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧ Notes c' k ⟨pickedPatient ix, 0, 0, 0⟩ := by
  have S := h.setup
  obtain ⟨post, run⟩ := launch_runs h
  obtain ⟨b1, _, ok, sh, ⟨cr, mi, va, _, _, e0, e2, e3, n8, n40, n72, _⟩, _, rest, notes, _⟩ := launch_of_run S.bounds h.once (by rw [h.size]; decide)
    h.opcode run (fun k' _ a ha => h.live k' a ha) (k := k) rfl rfl
  cases e0; cases e2; cases e3
  have runs : executeChainTxn c progId entrypoint (launchAccounts creator k mint vault) signers ix =
      commitTx c (launchAccounts creator k mint vault) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (launchAccounts creator k mint vault) signers ix progId) = .ok () post := run
    simp only [run']
  refine ⟨_, runs, ?_, sh, good_start ok, n8, n40, n72, b1.trans h.itsBump, rest, notes⟩
  intro same
  obtain ⟨A, hA, _, _, one, _⟩ := sh.curve
  rw [same] at hA
  have zero := h.curveNew.2.2
  rw [acctOrEmpty_eq hA, one] at zero
  exact absurd zero (by decide)
end

/-- The instruction data that the client builds: the number 0, the bump, the way to grow, the fee, the two dates, what the
price starts with, and the patience. -/
def launchData (bump way : UInt8) (fee cliff stop v0 : UInt64) (patient : UInt8) : ByteArray :=
  ⟨((0 : UInt8) :: bump :: way :: (u64ToLeBytes fee ++ u64ToLeBytes cliff ++ u64ToLeBytes stop ++ u64ToLeBytes v0 ++ [patient])).toArray⟩

/-- For all choices, the client's data is what `HonestLaunch` reads. -/
theorem launchData_ok (bump way : UInt8) (fee cliff stop v0 : UInt64) (patient : UInt8) :
    (launchData bump way fee cliff stop v0 patient).size = 36 ∧
    byteArrayRead (launchData bump way fee cliff stop v0 patient) 0 = 0 ∧
    byteArrayRead (launchData bump way fee cliff stop v0 patient) 1 = bump ∧
    picked (launchData bump way fee cliff stop v0 patient) = ⟨fee.toNat, wayOf way, cliff.toNat, stop.toNat, v0.toNat⟩ ∧
    pickedPatient (launchData bump way fee cliff stop v0 patient) = (patient == 1) := by
  have back : ∀ (o : Nat) (x : UInt64), o + 8 ≤ 36 → (∀ i, i < 8 → byteArrayRead (launchData bump way fee cliff stop v0 patient) (o + i) =
      (u64ToLeBytes x)[i]?.getD 0) → byteArrayReadU64 (launchData bump way fee cliff stop v0 patient) o = x := fun o x fit h =>
    read_back fit (show 36 < 2 ^ 32 by decide) h
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  unfold picked
  rw [back 3 fee (by decide), back 11 cliff (by decide), back 19 stop (by decide), back 27 v0 (by decide)]
  · rfl
  all_goals
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
end Promises.Whole
