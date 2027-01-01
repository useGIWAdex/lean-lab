/- What a call to another program can change: only the accounts that were handed over. For ANY called program. -/
import Vault.Money
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI
namespace Vault
open Vault.Program
set_option maxHeartbeats 4000000

/-- The table entry at `p` describes the account `a`. -/
structure Info (u s : SvmState) (p : Ptr) (a : AccountView) : Prop where
  lam : u.readU64 (p + 8) = a + ABI.accLamportsOffset
  len : u.readU64 (p + 16) = s.readU64 (a + ABI.accDataLenOffset)
  dat : u.readU64 (p + 24) = AccountView.dataPtr a
  own : u.readU64 (p + 32) = AccountView.ownerPtr a

def Infos (u s : SvmState) : Ptr → List AccountView → Prop
  | _, [] => True
  | p, a :: rest => Info u s p a ∧ Infos u s (p + 56) rest

/-- The bytes of the account `a` and the room it may grow into. -/
def Near (s : SvmState) (a : AccountView) (x : Ptr) : Prop :=
  a.toNat + 40 ≤ x.toNat ∧ x.toNat < a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat + 10240

/-- The account lies in the input and does not reach the end of memory. -/
def Fits (s : SvmState) (a : AccountView) : Prop :=
  ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64

theorem sub_span {x p n : UInt64} (fits : p.toNat + n.toNat ≤ 2 ^ 64) (h : x - p < n) : p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at h
  have := p.toNat_lt; have := x.toNat_lt; have := n.toNat_lt
  omega

theorem listed {u s : SvmState} : ∀ (views : List AccountView) (p : Ptr), p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat → Infos u s p views →
    ∀ i ∈ decodeCpiInfos u.mem p views.length, ∃ a ∈ views, i.lamportsPtr = a + ABI.accLamportsOffset ∧
      i.dataLen = s.readU64 (a + ABI.accDataLenOffset) ∧ i.dataPtr = AccountView.dataPtr a ∧ i.ownerPtr = AccountView.ownerPtr a ∧
      (i.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
  | [], _, _, _, i, h => by cases h
  | a :: l, p, room, ⟨I, rest⟩, i, h => by
    have hi : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have e56 : (56 : UInt64).toNat = 56 := rfl
    have e16 : (16 : UInt64).toNat = 16 := rfl
    simp only [List.length_cons] at room h
    have t : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    have t16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, List.mem_cons_self, I.lam, I.len, I.dat, I.own, by change (p + 16).toNat + 8 ≤ _; omega⟩
    · obtain ⟨b, hb, r⟩ := listed l (p + 56) (by omega) rest i h
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

/-- After a call, a byte of the input is what it was if, for every handed-over account, it is not one of that account's
or the account belongs to another program than the called one and the byte is not in its lamports. -/
theorem call_far' {ip ap al sp sl rc : UInt64} {u t s : SvmState} (run : sysInvokeSignedC ip ap al sp sl u = .ok rc t)
    (views : List AccountView) (n : al.toNat = views.length) (room : ap.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (I : Infos u s ap views) (fits : ∀ a ∈ views, Fits s a) {x : Ptr} (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (far : ∀ a ∈ views, ¬ Near s a x ∨ (u.linkedCalleeProgs = [] ∧ ¬ (a.toNat + 72 ≤ x.toNat ∧ x.toNat < a.toNat + 80) ∧
      memEq32 u.mem (AccountView.ownerPtr a) (u.readU64 ip) = false)) : t.mem x = u.mem x := by
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨i, act, _, _, win⟩ := TxCpiWallAuto.cpi_wall run ne
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have m : i ∈ decodeCpiInfos u.mem ap views.length := n ▸ cpiActiveInfos_mem act
  obtain ⟨a, ha, l, d, dp, o, k⟩ := listed views ap room I i m
  obtain ⟨f1, f2⟩ := fits a ha
  have no := far a ha
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have a72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have a80 : (a + ABI.accLamportsOffset + 8).toNat = a.toNat + 80 := by rw [u64_add_toNat_noWrap (by omega), a72, e8]
  have a40 : (AccountView.ownerPtr a).toNat = a.toNat + 40 := u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
  have a88 : (AccountView.dataPtr a).toNat = a.toNat + 88 := u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)
  have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have sum : (i.dataLen + MAX_PERMITTED_DATA_INCREASE).toNat = i.dataLen.toNat + 10240 := u64_add_toNat_noWrap (by rw [d]; omega)
  rcases no with no | ⟨link, no, other⟩
  rotate_left
  · rcases win with w | ⟨w | w, _⟩
    · have := sub_span (by rw [l]; omega) w; rw [l] at this; omega
    · rw [o] at w; exact absurd (w.symm.trans other) (by decide)
    · exact absurd ((TxCpiWallAuto.direct_of_unlinked link _).symm.trans w) (by decide)
  unfold Near at no
  rcases win with w | ⟨_, w | w | w | w⟩
  · have := sub_span (by rw [l]; omega) w; rw [l] at this; omega
  · have := sub_span (by rw [o]; omega) w; rw [o] at this; omega
  · have := sub_span (by omega) w; omega
  · have := sub_span (by rw [l]; omega) w; rw [l] at this; omega
  · have le := cpiWritebackDataLen_le (origLen := i.dataLen) (newLen := memReadU64 (u.cpiHandler u.mem (CpiCallArgs.inv ⟨ip, ap, al, sp, sl⟩ u)).2 (i.infoPtr + 16))
      (UInt64.le_iff_toNat_le.mpr (by omega))
    have lt := UInt64.lt_of_lt_of_le w le
    have := sub_span (by rw [sum, dp, d]; omega) lt
    rw [sum, dp, d] at this; omega

theorem call_far {ip ap al sp sl rc : UInt64} {u t s : SvmState} (run : sysInvokeSignedC ip ap al sp sl u = .ok rc t)
    (views : List AccountView) (n : al.toNat = views.length) (room : ap.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (I : Infos u s ap views) (fits : ∀ a ∈ views, Fits s a) {x : Ptr} (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (far : ∀ a ∈ views, ¬ Near s a x) : t.mem x = u.mem x :=
  call_far' run views n room I fits hx fun a ha => Or.inl (far a ha)

/-- One entry written, read in a later state that kept it. -/
theorem info_set {s v w u : SvmState} {p : Ptr} {a : AccountView} (run : writeAccountInfo p a v = .ok () w)
    (room : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (fit : Fits s a)
    (up : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x)
    (kept : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 56 → u.mem x = w.mem x) : Info u s p a := by
  have hi : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  obtain ⟨f1, f2⟩ := fit
  obtain ⟨_, _, _, _, _, l, n, d, o, _⟩ := writeAccountInfo_ok_spec p a v w (by omega) run
  have at_ : ∀ c : UInt64, c.toNat ≤ 48 → (p + c).toNat = p.toNat + c.toNat := fun c h => u64_add_toNat_noWrap (by omega)
  have rd : ∀ c : UInt64, c.toNat ≤ 48 → u.readU64 (p + c) = w.readU64 (p + c) := fun c h =>
    word_same (by rw [at_ c h]; omega) fun x a b => by rw [at_ c h] at a b; exact kept x (by omega) (by omega)
  refine ⟨(rd 8 (by decide)).trans l, ((rd 16 (by decide)).trans n).trans ?_, (rd 24 (by decide)).trans d, (rd 32 (by decide)).trans o⟩
  have a80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  exact word_same (by omega) fun x h _ => up x (by omega)
end Vault
