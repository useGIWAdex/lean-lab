/-
  Instruction 0, the other direction: the program accepts every honest launch.

  `Start.lean` says what an accepted launch does. This file says that an honest launch is accepted: if the curve account
  is new and both signed, the coin has the full supply with nobody who can make or freeze more, and the vault holds all
  of it under the address that is derived for this curve, then the program runs to its end, the chain changes, and the
  curve shows the starting state of the rules.
-/
import Graduate.Whole.Start
import Graduate.Whole.Accept
open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.AccountFrameAuto
namespace Graduate.Whole
open Graduate.Program Graduate.Rules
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
  /-- the instruction data is 2 bytes: the number 0 and the bump -/
  size : ix.size = 2
  opcode : byteArrayRead ix 0 = 0
  itsBump : byteArrayRead ix 1 = bump
  /-- the curve account is new: it belongs to the program, has 136 bytes, and its first byte is 0 -/
  curveNew : (c.acctOrEmpty k).owner = progId ∧ (c.acctOrEmpty k).data.size = 136 ∧ byteArrayRead (c.acctOrEmpty k).data 0 = 0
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
theorem fresh_runs {u : SvmState} {cur mi va cr : AccountView} {bump : UInt8} (fit : (AccountView.dataPtr cur).toNat + 136 < 2 ^ 64)
    (far : ∀ a ∈ [mi, va, cr], (AccountView.keyPtr a).toNat + 32 ≤ 2 ^ 64 ∧
      ((AccountView.keyPtr a).toNat + 32 ≤ (AccountView.dataPtr cur).toNat ∨ (AccountView.dataPtr cur).toNat + 136 ≤ (AccountView.keyPtr a).toNat)) :
    ∃ post, (do
      AccountView.writeDataU8 cur 0 1
      AccountView.writeDataU8 cur 1 bump
      AccountView.writeDataU8 cur oStage 1
      pubkeyCopy (AccountView.dataPtr cur + oMint) (AccountView.keyPtr mi)
      pubkeyCopy (AccountView.dataPtr cur + oVault) (AccountView.keyPtr va)
      pubkeyCopy (AccountView.dataPtr cur + oCreator) (AccountView.keyPtr cr)
      AccountView.writeDataU64 cur oVSol v0
      AccountView.writeDataU64 cur oVTok t0
      AccountView.writeDataU64 cur oCreatorFees 0
      AccountView.writeDataU64 cur oPadFees 0) u = .ok () post := by
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have a8 : (AccountView.dataPtr cur + oMint).toNat = (AccountView.dataPtr cur).toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have a40 : (AccountView.dataPtr cur + oVault).toNat = (AccountView.dataPtr cur).toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
  have a72 : (AccountView.dataPtr cur + oCreator).toNat = (AccountView.dataPtr cur).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have f1 := far mi (by simp)
  have f2 := far va (by simp)
  have f3 := far cr (by simp)
  let u₀ := (u.writeU8 (cur + (ABI.accDataOffset + 0)) 1).writeU8 (cur + (ABI.accDataOffset + 1)) bump
  let u₁ := u₀.writeU8 (cur + (ABI.accDataOffset + oStage)) 1
  let u₂ := writePubkey u₁ (AccountView.dataPtr cur + oMint) (readPubkey u₁ (AccountView.keyPtr mi))
  let u₃ := writePubkey u₂ (AccountView.dataPtr cur + oVault) (readPubkey u₂ (AccountView.keyPtr va))
  let u₄ := writePubkey u₃ (AccountView.dataPtr cur + oCreator) (readPubkey u₃ (AccountView.keyPtr cr))
  refine ⟨(((u₄.writeU64 (cur + (ABI.accDataOffset + oVSol)) v0).writeU64 (cur + (ABI.accDataOffset + oVTok)) t0).writeU64
    (cur + (ABI.accDataOffset + oCreatorFees)) 0).writeU64 (cur + (ABI.accDataOffset + oPadFees)) 0, ?_⟩
  refine andThen (a := ()) (t := u.writeU8 (cur + (ABI.accDataOffset + 0)) 1) rfl ?_
  refine andThen (a := ()) (t := u₀) rfl ?_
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
  have s1 : (S.slots.acct ⟨1, L (by decide)⟩).data.size = 136 := h.curveNew.2.1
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
  have len2 : (TxBuilderAuto.ixSlice S.slots).len = 2 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have ib : m.readU8 (ip + 1) = bump := (S.ixByte 1 (by rw [h.size]; decide)).trans h.itsBump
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

/-- The bump that the program writes stays in the second byte of the curve account. -/
theorem fresh_bump {s s₁ s₂ s₂' s₃ s₄ s₅ t : SvmState} {P K₁ K₂ K₃ : UInt64} {bump : UInt8} (fit : P.toNat + 136 < 2 ^ 64)
    (_h₁ : s₁ = s.writeU8 (P + 0) 1) (h₂ : s₂' = s₁.writeU8 (P + 1) bump) (h₂' : s₂ = s₂'.writeU8 (P + oStage) 1)
    (h₃ : pubkeyCopy (P + oMint) K₁ s₂ = .ok () s₃) (h₄ : pubkeyCopy (P + oVault) K₂ s₃ = .ok () s₄)
    (h₅ : pubkeyCopy (P + oCreator) K₃ s₄ = .ok () s₅)
    (h₆ : t = (((s₅.writeU64 (P + 104) v0).writeU64 (P + 112) t0).writeU64 (P + 120) 0).writeU64 (P + 128) 0) :
    t.mem (P + 1) = bump := by
  have a1 : (P + 1).toNat = P.toNat + 1 := SplTokenSpecs.ptr_add 1 1 (by omega)
  have a2 : (P + oStage).toNat = P.toNat + 2 := SplTokenSpecs.ptr_add 2 2 (by omega)
  have a8 : (P + oMint).toNat = P.toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have a40 : (P + oVault).toNat = P.toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
  have a72 : (P + oCreator).toNat = P.toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨_, _, _, _, wm⟩ := four_words fit h₆
  have cp : ∀ {a b : SvmState} {D S : UInt64}, pubkeyCopy D S a = .ok () b → D.toNat + 32 ≤ 2 ^ 64 →
      (P + 1).toNat < D.toNat → b.mem (P + 1) = a.mem (P + 1) :=
    fun run d lt => WritesWithin.pubkeyCopy _ _ d _ _ _ run _ (by unfold inSpan; omega)
  rw [wm _ (by omega), cp h₅ (by omega) (by omega), cp h₄ (by omega) (by omega), cp h₃ (by omega) (by omega), h₂', out8 _ _ _ _ (fun e => by rw [e] at a1; omega), h₂]
  unfold SvmState.writeU8; simp

/-- `launch_whole`, said of a run of the program instead of a changed chain. It also says which bump is kept. -/
theorem launch_of_run
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0) {post : SvmState}
    (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k)
    {c' : Chain} (com : c' = commitTx c metas signers post) :
    byteArrayRead (c'.acctOrEmpty k).data 1 = byteArrayRead ix 1 ∧
    Shows c' progId k (c.acctOrEmpty k).lamports.toNat start ∧
    (∃ creator mint vault m v,
      (metas[0]?).map TxAccMeta.key = some creator ∧ (metas[2]?).map TxAccMeta.key = some mint ∧ (metas[3]?).map TxAccMeta.key = some vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = mint ∧ byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 72 = creator ∧
      c'.accts mint = some m ∧ m.owner = splTokenProgId ∧ (byteArrayReadU64 m.data 36).toNat = SUPPLY ∧
      byteArrayReadU32 m.data 0 = 0 ∧ byteArrayReadU32 m.data 46 = 0 ∧
      c'.accts vault = some v ∧ Holds mint v ∧ v.splAmount.toNat = SUPPLY ∧
      byteArrayReadU32 v.data 72 = 0 ∧ byteArrayReadU32 v.data 129 = 0 ∧ creator ∈ signers) ∧
    k ∈ signers ∧
    (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) := by
  revert run
  generalize hb : TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup = b
  intro run
  have nd : ∀ j, b.nonDup j = true := by subst hb; exact fun _ => rfl
  svm_peel_prefix run with b
  have hOp := byte0 bounds b room opcode
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  rw [hOp] at hBranch
  simp only [beq_self_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 4) (body := fun a0 pid p l => launch a0 pid p l) hBranch
  unfold launch requireTokenOwned at hBranch
  svm_peel_prefix hBranch with b
  have h4 : 4 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  have sp : 88 ≤ b.sPre.stackSp.toNat := (room0 b (n := 88) (by decide)).1
  svm_symexec hBranch 60
  obtain ⟨rc, s10, hc, hBranch⟩ := (bind_ok_iff ..).mp hBranch
  clear hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉
  have hi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hv : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have spE : b.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have b56 : (buf + 56).toNat = buf.toNat + 56 := SplTokenSpecs.ptr_add 56 56 (by omega)
  have keep1 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s10.mem x = b.sPre.mem x := by
    intro x hx
    have e32 : (32 : UInt64).toNat = 32 := rfl
    rw [WritesWithin.createProgramAddress _ _ _ _ (by omega) _ _ _ hc x (by unfold inSpan; omega)]
    refine hframe.1 x fun h => ?_
    rcases h with h | h
    · omega
    · have a0 : (buf + 0).toNat = buf.toNat + 0 := SplTokenSpecs.ptr_add 0 0 (by omega)
      have a4 : (buf + 4).toNat = buf.toNat + 4 := SplTokenSpecs.ptr_add 4 4 (by omega)
      have a8 : (buf + 8).toNat = buf.toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
      have a16 : (buf + 16).toNat = buf.toNat + 16 := SplTokenSpecs.ptr_add 16 16 (by omega)
      have a24 : (buf + 24).toNat = buf.toNat + 24 := SplTokenSpecs.ptr_add 24 24 (by omega)
      have a32 : (buf + 32).toNat = buf.toNat + 32 := SplTokenSpecs.ptr_add 32 32 (by omega)
      have a40 : (buf + 40).toNat = buf.toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
      have a48 : (buf + 48).toNat = buf.toNat + 48 := SplTokenSpecs.ptr_add 48 48 (by omega)
      rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> have := in_span (by omega) h <;> omega
  clear hframe hstack
  svm_symexec hBranch
  clear hframe hstack hF₄ hF₅ hF₆
  simp only [dataW] at hs10₁ hs10₂ hs10₃ hs10₇ hs10₈ hs10₉ hs10₁₀
  have k1 := key_at (by omega) hk
  subst k1
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have z1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 136 :=
    (size_of_len a1.len (by have := a1.hi; omega)).trans (congrArg UInt64.toNat h_len_1)
  have z2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size = 82 :=
    (size_of_len a2.len (by have := a2.hi; omega)).trans (congrArg UInt64.toNat hreq_2)
  have z3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 :=
    (size_of_len a3.len (by have := a3.hi; omega)).trans (congrArg UInt64.toNat hreq_9)
  have hA := exists_of_size (c := c) (k := (metas[1]'(by omega)).key) (by omega)
  have hm := exists_of_size (c := c) (k := (metas[2]'(by omega)).key) (by omega)
  have hv := exists_of_size (c := c) (k := (metas[3]'(by omega)).key) (by omega)
  have ne21 : (metas[2]'(by omega)).key ≠ (metas[1]'(by omega)).key :=
    b.key_ne (i := ⟨2, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show (2:Nat) ≠ 1 by decide)) (nd _) (nd _)
  have ne31 : (metas[3]'(by omega)).key ≠ (metas[1]'(by omega)).key :=
    b.key_ne (i := ⟨3, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show (3:Nat) ≠ 1 by decide)) (nd _) (nd _)
  change SlotAt b 1 _ (c.acctOrEmpty (metas[1]'(by omega)).key) at a1
  change SlotAt b 2 _ (c.acctOrEmpty (metas[2]'(by omega)).key) at a2
  change SlotAt b 3 _ (c.acctOrEmpty (metas[3]'(by omega)).key) at a3
  change _ + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 ≤ _ at o12
  have l0 := a0.lo; have l1 := a1.lo; have l2 := a2.lo; have l3 := a3.lo
  have h1 := a1.hi; have h2 := a2.hi; have h3 := a3.hi; have d1 := a1.dp
  have kp : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 :=
    fun i h => SplTokenSpecs.ptr_add 8 8 (by omega)
  have p0 := kp 0 (by omega)
  have p2 := kp 2 (by omega)
  have p3 := kp 3 (by omega)
  obtain ⟨fb, fst, fm, fv, fc, w1, w2, w3, w4, fmem⟩ := fresh (P := AccountView.dataPtr (b.slotPtr 1)) (t := post)
    (K₁ := AccountView.keyPtr (b.slotPtr 2)) (K₂ := AccountView.keyPtr (b.slotPtr 3)) (K₃ := AccountView.keyPtr (b.slotPtr 0))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs10₁ hs10₂ hs10₃ hcopy hcopy_1 hcopy_2
    (by rw [hs10₁₀, hs10₉, hs10₈, hs10₇]; rfl)
  have m0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < (b.slotPtr 1).toNat + 88 ∨ (b.slotPtr 1).toNat + 224 ≤ x.toNat) → post.mem x = b.sPre.mem x :=
    fun x hx h => (fmem x (by omega)).trans (keep1 x hx)
  have key' : ∀ i, ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 →
      readPubkey s10 (AccountView.keyPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) := by
    intro i hl h
    have := kp i h
    exact address_same (by omega) fun x _ _ => keep1 x (by omega)
  have q1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have lam1 : post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[1]'(by omega)).key).lamports := by
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => m0 x (by omega) (by omega), a1.lam]
  have wr := a1.w.mp h_wr_1
  have alive := live _ wr _ hA
  obtain ⟨A', hA', oA', zA', lA', bytes, words⟩ := slot_back bounds b nd (i := 1) (by omega) hA wr (post := post)
    (fun x _ _ => m0 x (by omega) (by omega)) (fun x _ _ => m0 x (by omega) (by omega)) (by rw [lam1]; exact alive)
  have other : ∀ k' a, k' ≠ (metas[1]'(by omega)).key → c.accts k' = some a → (commitTx c metas signers post).accts k' = some a := by
    intro k' a ne ha
    refine same_back bounds b nd ha live fun j hj hkj x x1 x2 => ?_
    have j1 : j ≠ 1 := by rintro rfl; exact ne hkj.symm
    have aj := (slot_at b nd hj).lo
    have acj : b.acct ⟨j, hj⟩ = a := by change c.acctOrEmpty (metas[j]'hj).key = a; rw [hkj]; exact acctOrEmpty_eq ha
    refine m0 x (by omega) ?_
    rcases Nat.lt_or_gt_of_ne j1 with lt | gt
    · have := slot_order bounds b nd lt (show 1 < metas.length by omega)
      rw [show b.acct ⟨j, _⟩ = a from acj] at this
      left; omega
    · have := slot_order bounds b nd gt hj
      change _ + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 ≤ _ at this
      right; omega
  have addr : ∀ o, o + 32 ≤ 136 → readPubkey post (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat o) = byteArrayReadPubkey A'.data o :=
    fun o ho => address_of_bytes (by omega) (by omega) fun i h => bytes i (by omega)
  have c8 : byteArrayReadPubkey A'.data 8 = (metas[2]'(by omega)).key := by rw [← addr 8 (by omega), ← a2.key, ← key' 2 (by omega) (by omega)]; exact fm
  have c40 : byteArrayReadPubkey A'.data 40 = (metas[3]'(by omega)).key := by rw [← addr 40 (by omega), ← a3.key, ← key' 3 (by omega) (by omega)]; exact fv
  have c72 : byteArrayReadPubkey A'.data 72 = (metas[0]'(by omega)).key := by rw [← addr 72 (by omega), ← a0.key, ← key' 0 (by omega) (by omega)]; exact fc
  have b0 : byteArrayRead A'.data 0 = 1 := by
    rw [← bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact fb
  have b2 : byteArrayRead A'.data 2 = 1 := by rw [← bytes 2 (by omega)]; exact fst
  have hm' := other _ _ ne21 hm
  have hv' := other _ _ ne31 hv
  have prog : ∀ i (B : ChainAcct) κ, SlotAt b i κ B →
      (((b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 0) = CPI.TOKEN_PROG_W0 ∧ b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 8) = CPI.TOKEN_PROG_W1) ∧
        b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 16) = CPI.TOKEN_PROG_W2) ∧ b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 24) = CPI.TOKEN_PROG_W3) →
      B.owner = splTokenProgId := by
    intro i B κ at_ h
    obtain ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩ := h
    rw [UInt64.add_zero] at x0
    rw [← at_.owner]; unfold readPubkey splTokenProgId; rw [x0, x1, x2, x3]
  have amt : (c.acctOrEmpty (metas[3]'(by omega)).key).splAmount = supply := (a3.word (o := 64) (by omega)).symm.trans hreq_11
  have sup : supply.toNat = SUPPLY := by decide
  rw [← com] at hA' hm' hv' other
  refine ⟨?_, ⟨?_, fun a ha => by rw [hA'] at ha; cases ha; exact b2, A', hA', ?_, by omega, b0, ?_, ?_, ?_, ?_, ?_, _, by rw [c40]; exact hv', z3, by rw [amt]; exact sup⟩,
    ⟨_, _, _, _, _, at_key (by omega), at_key (by omega), at_key (by omega), ?_, ?_, ?_, hm', prog 2 _ _ a2 hreq_1, ?_, ?_, ?_, hv',
      ⟨prog 3 _ _ a3 hreq_8, z3, ?_⟩, by rw [amt]; exact sup, ?_, ?_, ?_⟩, ?_, other⟩
  · rw [acctOrEmpty_eq hA', ← bytes 1 (by omega), show UInt64.ofNat 1 = 1 from rfl]
    refine (fresh_bump (P := AccountView.dataPtr (b.slotPtr 1)) (t := post)
      (K₁ := AccountView.keyPtr (b.slotPtr 2)) (K₂ := AccountView.keyPtr (b.slotPtr 3)) (K₃ := AccountView.keyPtr (b.slotPtr 0))
      (by omega) hs10₁ hs10₂ hs10₃ hcopy hcopy_1 hcopy_2 (by rw [hs10₁₀, hs10₉, hs10₈, hs10₇]; rfl)).trans ?_
    have size2 : ix.size = 2 := by
      have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
      rw [hh]; exact congrArg UInt64.toNat h_guard_1
    exact TxBuilderAuto.readIxByte b 1 (by omega)
  · exact Nat.pos_of_ne_zero fun h => alive (UInt64.toNat_inj.mp h)
  · rw [oA', ← a1.owner]; exact h_own_1.trans (serializeTx_progId_eq c metas signers ix progId bounds)
  · rw [words 104 (by omega)]; exact congrArg UInt64.toNat w1
  · rw [words 112 (by omega)]; exact congrArg UInt64.toNat w2
  · rw [words 120 (by omega)]; exact congrArg UInt64.toNat w3
  · rw [words 128 (by omega)]; exact congrArg UInt64.toNat w4
  · rw [lA', lam1]; rfl
  · rw [acctOrEmpty_eq hA']; exact c8
  · rw [acctOrEmpty_eq hA']; exact c40
  · rw [acctOrEmpty_eq hA']; exact c72
  · rw [← a2.word (o := 36) (by omega)]; exact (congrArg UInt64.toNat hreq_4).trans sup
  · rw [← a2.word32 (o := 0) (by omega)]; exact hreq_3
  · rw [← a2.word32 (o := 46) (by omega)]; exact hreq_7
  · rw [← a3.address (o := 0) (by omega), ← a2.key, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hreq_10
  · rw [← a3.word32 (o := 72) (by omega)]; exact hreq_12
  · rw [← a3.word32 (o := 129) (by omega)]; exact hreq_14
  · exact ((b.slot_info (nd ⟨0, by omega⟩)).2.2.2.2.2.2.2.1).mp (by assumption)
  · exact ((b.slot_info (nd ⟨1, by omega⟩)).2.2.2.2.2.2.2.1).mp (by assumption)

section
variable {c : Chain} {progId k authority mint vault creator : Pubkey} {signers : List Pubkey} {ix : ByteArray} {bump : UInt8}

/-- **Every honest launch is accepted, and the curve starts where the rules say.** If the launch is honest, the network
runs the program to its end, the chain really changes, and after it: the curve account shows the starting state of the
rules (all coins in the vault, no SOL owed to anybody, the lamports it already held as its deposit), which is a good
state; it names this coin, this vault, this creator and this bump; and every other account, also the coin and the vault, is
as it was. -/
theorem launch_accepted (h : HonestLaunch c progId k authority mint vault creator signers ix bump) :
    ∃ c', executeChainTxn c progId entrypoint (launchAccounts creator k mint vault) signers ix = c' ∧ c' ≠ c ∧
      Shows c' progId k (c.acctOrEmpty k).lamports.toNat start ∧ Good start ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = mint ∧ byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 72 = creator ∧ byteArrayRead (c'.acctOrEmpty k).data 1 = bump ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) := by
  have S := h.setup
  obtain ⟨post, run⟩ := launch_runs h
  obtain ⟨b1, sh, ⟨cr, mi, va, _, _, e0, e2, e3, n8, n40, n72, _⟩, _, rest⟩ := launch_of_run S.bounds h.once (by rw [h.size]; decide)
    h.opcode run (fun k' _ a ha => h.live k' a ha) (k := k) rfl rfl
  cases e0; cases e2; cases e3
  have runs : executeChainTxn c progId entrypoint (launchAccounts creator k mint vault) signers ix =
      commitTx c (launchAccounts creator k mint vault) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (launchAccounts creator k mint vault) signers ix progId) = .ok () post := run
    simp only [run']
  refine ⟨_, runs, ?_, sh, good_start, n8, n40, n72, b1.trans h.itsBump, rest⟩
  intro same
  obtain ⟨A, hA, _, _, one, _⟩ := sh.curve
  rw [same] at hA
  have zero := h.curveNew.2.2
  rw [acctOrEmpty_eq hA, one] at zero
  exact absurd zero (by decide)
end

/-- The instruction data that the client builds: the number 0 and the bump. -/
def launchData (bump : UInt8) : ByteArray := ⟨#[0, bump]⟩

/-- For every bump, the client's data is what `HonestLaunch` asks for. -/
theorem launchData_ok (bump : UInt8) : (launchData bump).size = 2 ∧ byteArrayRead (launchData bump) 0 = 0 ∧
    byteArrayRead (launchData bump) 1 = bump := ⟨rfl, rfl, rfl⟩
end Graduate.Whole
