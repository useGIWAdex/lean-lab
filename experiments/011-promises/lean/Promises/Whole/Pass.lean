/- The payment in SOL from a wallet into the curve, as the program asks the system program for it. -/
import Promises.Whole.Trade
import LeanSVM.Verify.CallLinked
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CallLinked
namespace Promises.Whole
set_option maxHeartbeats 1000000

/-- What a payment from `F` to `T` does to the program's memory and setting. -/
structure Paid (s u : SvmState) (F T : AccountView) (l : UInt64) : Prop where
  sp : u.stackSp = s.stackSp - 200
  hand : u.cpiHandler = s.cpiHandler
  slots : u.callerSlots = s.callerSlots
  rights : u.callerSlotPrivileges = s.callerSlotPrivileges
  clock : u.unixTimestamp = s.unixTimestamp
  fromW : SplTokenSpecs.accCallerWritable s F = true
  enough : l.toNat ≤ (s.readU64 (F + ABI.accLamportsOffset)).toNat
  fits : (s.readU64 (T + ABI.accLamportsOffset)).toNat + l.toNat < 2 ^ 64
  src : u.readU64 (F + ABI.accLamportsOffset) = s.readU64 (F + ABI.accLamportsOffset) - l
  dst : u.readU64 (T + ABI.accLamportsOffset) = s.readU64 (T + ABI.accLamportsOffset) + l
  mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (F.toNat + 72 ≤ x.toNat ∧ x.toNat < F.toNat + 80) →
    ¬ (T.toNat + 72 ≤ x.toNat ∧ x.toNat < T.toNat + 80) → u.mem x = s.mem x

theorem paid {s u : SvmState} {sys F T : AccountView} {l : UInt64}
    (hH : s.cpiHandler = defaultCpiHandler) (room : MathSpecs.StackRoom s 200)
    (sLo : ACC_MEM_LO.toNat ≤ sys.toNat) (sHi : sys.toNat + 88 ≤ 2 ^ 64) (id : accKey s sys = systemProgId)
    (fLo : ACC_MEM_LO.toNat ≤ F.toNat) (fHi : F.toNat + 88 ≤ 2 ^ 64) (tLo : ACC_MEM_LO.toNat ≤ T.toNat) (tHi : T.toNat + 88 ≤ 2 ^ 64)
    (apart : F.toNat + 88 ≤ T.toNat) (ne : accKey s F ≠ accKey s T) (fR : OwnRecord s F) (tR : OwnRecord s T)
    (run : CPI.systemTransfer sys F T l s = .ok () u) : Paid s u F T l := by
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have qF : (F + ABI.accLamportsOffset).toNat = F.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have qT : (T + ABI.accLamportsOffset).toNat = T.toNat + 72 := u64_add_toNat_noWrap (by omega)
  obtain ⟨sp, hand, _, _, _, fw, _, enough, fits, src, dst, mem, _, _⟩ :=
    systemTransfer_ok_of_model (hCpi := defaultCpiHandler) (fun _ _ _ _ => rfl) hH room.1 room.2 sLo sHi id fLo fHi tLo tHi
      (by unfold spansDisjoint; omega) ne fR tR run
  refine ⟨sp, hand, (tables_systemTransfer _ _ _ _ _ _ _ run).2, (keeps_systemTransfer _ _ _ _ _ _ _ run).1, (keeps_systemTransfer _ _ _ _ _ _ _ run).2, fw, enough, fits, src, dst, ?_⟩
  intro x hx h1 h2
  refine mem x fun h => ?_
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold stackOrRegion at h
  rcases h with h | h
  · omega
  · rcases h with h | h <;> unfold inSpan at h <;> omega
end Promises.Whole
