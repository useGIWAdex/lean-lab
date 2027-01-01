/- Small facts about account bytes in the program's memory. -/
import Lock15.Program
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock15

theorem u64_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 8 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU64 x o = byteArrayReadU64 y o := by
  unfold byteArrayReadU64 byteArrayReadU32
  rw [h o (by omega) (by omega), h (o+1) (by omega) (by omega), h (o+2) (by omega) (by omega), h (o+3) (by omega) (by omega),
    h (o+4) (by omega) (by omega), h (o+5) (by omega) (by omega), h (o+6) (by omega) (by omega), h (o+7) (by omega) (by omega)]

theorem u32_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 4 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU32 x o = byteArrayReadU32 y o := by
  unfold byteArrayReadU32
  rw [h o (by omega) (by omega), h (o+1) (by omega) (by omega), h (o+2) (by omega) (by omega), h (o+3) (by omega) (by omega)]

theorem pubkey_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 32 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadPubkey x o = byteArrayReadPubkey y o := by
  unfold byteArrayReadPubkey
  rw [u64_same fun i _ _ => h i (by omega) (by omega), u64_same fun i _ _ => h i (by omega) (by omega),
    u64_same fun i _ _ => h i (by omega) (by omega), u64_same fun i _ _ => h i (by omega) (by omega)]

/-- A word of an account's data, read from the program's memory. -/
theorem word_of_bytes {m : SvmState} {p : Ptr} {d : ByteArray} {o : Nat} (fit : o + 8 ≤ d.size) (nw : p.toNat + o + 8 ≤ 2 ^ 64)
    (bytes : ∀ i, i < d.size → m.mem (p + UInt64.ofNat i) = byteArrayRead d i) :
    m.readU64 (p + UInt64.ofNat o) = byteArrayReadU64 d o := by
  rw [← byteArrayReadU64_readByteArray m p d.size o fit nw]
  apply u64_same
  intro i _ _
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  exact bytes i (by omega)

/-- An address inside an account's data, read from the program's memory. -/
theorem address_of_bytes {m : SvmState} {p : Ptr} {d : ByteArray} {o : Nat} (fit : o + 32 ≤ d.size) (nw : p.toNat + d.size < 2 ^ 64)
    (bytes : ∀ i, i < d.size → m.mem (p + UInt64.ofNat i) = byteArrayRead d i) :
    readPubkey m (p + UInt64.ofNat o) = byteArrayReadPubkey d o := by
  rw [← byteArrayReadPubkey_readByteArray m p d.size o fit nw]
  apply pubkey_same
  intro i _ _
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  exact bytes i (by omega)

/-- (from the compiler's own BondingCurve example) -/
theorem wrapPrefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n)
    {k : UInt64} {body : UInt64 → AccountView → Ptr → UInt64 → SolanaM Unit}
    (hRun : (SolanaM.require (UInt64.ofNat b.specs.length >= k) Err.notEnoughAccountKeys >>=
      fun _ => body (b.slotPtr 0) (b.ixSlice.ptr + b.ixSlice.len) b.ixSlice.ptr b.ixSlice.len)
      b.sPre = .ok () t) :
    (do
      let (cnt, a0, ixS, pid) ← Input.parseIxOnly ACC_MEM_LO
      SolanaM.require (cnt >= k) Err.notEnoughAccountKeys
      body a0 pid ixS.ptr ixS.len) b.sPre = .ok () t := by
  have hParse : Input.parseIxOnly ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat b.specs.length, b.slotPtr 0, b.ixSlice, b.ixSlice.ptr + b.ixSlice.len)
        b.sPre := by
    simpa only [TxSlotBundle.ixSlice, TxSlotBundle.slotPtr] using
      (DispatchAuto.AccountCursorChain.of_valid b.validInput).parse
  exact (bind_ok_iff ..).mpr ⟨_, _, hParse, hRun⟩

theorem byte0 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId n) (room : 1 ≤ ix.size) {op : UInt8}
    (opcode : byteArrayRead ix 0 = op) : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = op := by
  have h := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 room
  simpa only [TxSlotBundle.sPre, TxSlotBundle.specs, show (0 : UInt64) = UInt64.ofNat 0 from rfl, opcode] using h

end Lock15
