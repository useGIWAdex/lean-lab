/- What an accepted run of each instruction has checked and what it did to memory, from any state and with any other
programs on the network. -/
import Lock15.Checks
import Lock15.Derive
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

theorem OnStack.trans {s t u : SvmState} {m n : Nat} (h : OnStack s t m) (k : OnStack t u n) : OnStack s u (m + n) :=
  ⟨by rw [k.state, h.state], fun x hx => (k.mem x hx).trans (h.mem x hx), by rw [k.sp, h.sp]; omega⟩

theorem span_nat {a x : UInt64} {n : Nat} (nw : a.toNat + n ≤ 2 ^ 64) (h : SymExec.WSpan a n x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  unfold SymExec.WSpan at h
  have := x.toNat_lt
  omega

theorem clock_only {a rc : UInt64} {s t : SvmState} (h : sysGetClock a s = .ok rc t) : t = { s with mem := t.mem } := by
  unfold sysGetClock at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

theorem requireAllowed_pure : ∀ (k : Nat) (left p : UInt64), left.toNat ≤ k → PureM (requireAllowed p left) := by
  intro k
  induction k with
  | zero =>
    intro left p h
    unfold requireAllowed
    have : left < 2 := by rw [UInt64.lt_iff_toNat_lt]; change left.toNat < 2; omega
    rw [ite_eq_left this]
    exact PureM.pure _
  | succ k ih =>
    intro left p h
    unfold requireAllowed
    split
    · exact PureM.pure _
    · refine PureM.bind (PureM.loadU16 _ _) fun ty => ?_
      split
      · exact PureM.pure _
      · refine PureM.bind (PureM.require _ _) fun _ => ?_
        split
        · next four =>
          refine PureM.bind (PureM.loadU16 _ _) fun size => ?_
          dsimp only
          split
          · next fits =>
            refine ih _ _ ?_
            have e4 : (4 : UInt64).toNat = 4 := rfl
            have := UInt64.le_iff_toNat_le.mp four
            rw [UInt64.toNat_sub_of_le _ _ fits, UInt64.toNat_sub_of_le _ _ four]
            omega
          · exact PureM.fail _
        · exact PureM.fail _

theorem requireMint_pure (m : Ptr) : PureM (requireMint m) := by
  unfold requireMint AccountView.dataLen
  refine PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU8 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU32 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ => ?_
  split
  · exact PureM.pure _
  · exact PureM.bind (PureM.loadU8 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ => requireAllowed_pure _ _ _ (Nat.le_refl _)

theorem requireOpen_run {l : AccountView} {s t : SvmState} (room : 40 ≤ s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : requireOpen l s = .ok () t) : s.readU64 (l + (ABI.accDataOffset + oDate)) ≤ s.unixTimestamp ∧ OnStack s t 40 := by
  unfold requireOpen at h
  svm_symexec h
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have tp : STACK_MEM_HI.toNat < 2 ^ 40 := by decide
  rcases hclock_1 with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, _, now⟩
  · rw [h] at hreq; exact absurd hreq (by decide)
  have shape := clock_only hclock
  have sp : t.stackSp = buf := by rw [shape, hs₁]; rfl
  refine ⟨?_, ?_, fun x hx => ?_, by rw [sp]; omega⟩
  · rw [now, hs₁] at hreq_1; exact hreq_1
  · rw [sp]; refine shape.trans ?_; rw [hs₁]; rfl
  · refine hframe.mem x ?_
    rintro (h | h)
    · omega
    · have := span_nat (by omega) h
      omega

/-- The checks that `withdraw` and `extend` begin with. -/
structure IsLock (s : SvmState) (l p : Ptr) : Prop where
  ours : readPubkey s (AccountView.ownerPtr l) = readPubkey s p
  size : s.readU64 (l + ABI.accDataLenOffset) = 112
  used : s.readU8 (l + (ABI.accDataOffset + 0)) = 1

theorem requireLock_run {l p : Ptr} {s t : SvmState} (h : requireLock l p s = .ok () t) : IsLock s l p ∧ t = s := by
  unfold requireLock at h
  svm_symexec h
  exact ⟨⟨by assumption, by assumption, by assumption⟩, by assumption⟩

theorem requireKept_run {l a : Ptr} {off : UInt64} {s t : SvmState} (h : requireKept l a off s = .ok () t) :
    readPubkey s (AccountView.dataPtr l + off) = readPubkey s (AccountView.keyPtr a) ∧ t = s := by
  unfold requireKept at h
  svm_symexec h
  exact ⟨by assumption, by assumption⟩

/-- What an accepted `extend` checked: `o` is the owner's account. -/
structure Extended (s t : SvmState) (l p ix n o : Ptr) : Prop where
  len : n = 9
  lock : IsLock s l p
  writable : s.readU8 (l + ABI.accIsWritableOffset) ≠ 0
  cur : AccountView.nextCursor l s = .ok o s
  kept : readPubkey s (AccountView.dataPtr l + oOwner) = readPubkey s (AccountView.keyPtr o)
  signed : s.readU8 (o + ABI.accIsSignerOffset) ≠ 0
  possible : s.readU64 (ix + 1) ≤ maxDate
  later : s.readU64 (l + (ABI.accDataOffset + oDate)) ≤ s.readU64 (ix + 1)
  after : t = s.writeU64 (l + (ABI.accDataOffset + oDate)) (s.readU64 (ix + 1))

theorem extend_run {l p ix n : Ptr} {s t : SvmState} (h : extend l p ix n s = .ok () t) : ∃ o, Extended s t l p ix n o := by
  unfold extend at h
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨L, rfl⟩ := requireLock_run h1
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨K, rfl⟩ := requireKept_run h1
  svm_symexec h
  exact ⟨_, hreq, L, hreq_1, hcursor, K, hreq_2, hreq_4, hreq_3, hu₁⟩

/-- What an accepted `create` checked: `o m v` are the owner, the mint and the vault. -/
structure Created (s t : SvmState) (l p ix n o m v : Ptr) : Prop where
  len : n = 10
  ours : readPubkey s (AccountView.ownerPtr l) = readPubkey s p
  size : s.readU64 (l + ABI.accDataLenOffset) = 112
  free : s.readU8 (l + (ABI.accDataOffset + 0)) = 0
  signed : s.readU8 (l + ABI.accIsSignerOffset) ≠ 0
  writable : s.readU8 (l + ABI.accIsWritableOffset) ≠ 0
  cur1 : AccountView.nextCursor l s = .ok o s
  cur2 : AccountView.nextCursor o s = .ok m s
  cur3 : AccountView.nextCursor m s = .ok v s
  token : TokenProgram (readPubkey s (AccountView.ownerPtr v))
  vaultSize : s.readU64 (v + ABI.accDataLenOffset) = 165
  coin : readPubkey s (AccountView.dataPtr v) = readPubkey s (AccountView.keyPtr m)
  same : readPubkey s (AccountView.ownerPtr m) = readPubkey s (AccountView.ownerPtr v)
  mint : requireMint m s = .ok () s
  noDelegate : s.readU32 (AccountView.dataPtr v + 72) = 0
  inUse : s.readU8 (AccountView.dataPtr v + 108) = 1
  possible : s.readU64 (ix + 2) ≤ maxDate
  noCloser : s.readU32 (AccountView.dataPtr v + 129) = 0
  vaultOf : ∃ u, requireVaultOf l v p (s.readU8 (ix + 1)) s = .ok () u ∧ ∃ u₁ u₂ u₃ u₄ u₅,
    u₁ = u.writeU8 (l + (ABI.accDataOffset + 0)) 1 ∧ u₂ = u₁.writeU8 (l + (ABI.accDataOffset + 1)) (s.readU8 (ix + 1)) ∧
    pubkeyCopy (AccountView.dataPtr l + oMint) (AccountView.keyPtr m) u₂ = .ok () u₃ ∧
    pubkeyCopy (AccountView.dataPtr l + oVault) (AccountView.keyPtr v) u₃ = .ok () u₄ ∧
    pubkeyCopy (AccountView.dataPtr l + oOwner) (AccountView.keyPtr o) u₄ = .ok () u₅ ∧
    t = u₅.writeU64 (l + (ABI.accDataOffset + oDate)) (s.readU64 (ix + 2))

theorem create_run {l p ix n : Ptr} {s t : SvmState} (h : create l p ix n s = .ok () t) : ∃ o m v, Created s t l p ix n o m v := by
  unfold create at h
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨T, rfl⟩ := requireTokenProgram_run h1
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h2, h⟩ := h
  obtain rfl := requireMint_pure _ _ _ _ h2
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h3, h⟩ := h
  svm_symexec h
  exact ⟨_, _, _, hreq, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hcursor, hcursor_1, hcursor_2, T, hreq_6, hreq_7, hreq_8, h2,
    hreq_9, hreq_10, hreq_12, hreq_11, _, h3, _, _, _, _, _, hu₁, hu₂, hcopy, hcopy_1, hcopy_2, hu₆⟩

/-- What an accepted `withdraw` checked before it called the token program. The accounts are `o`wner, `m`int, `v`ault,
`d`estination, `a`uthority and `k`, the token program. `w` is the state after the clock, `u` the state at the call. -/
structure Drawn (s w u t : SvmState) (l p o m v d a k : Ptr) : Prop where
  lock : IsLock s l p
  due : s.readU64 (l + (ABI.accDataOffset + oDate)) ≤ s.unixTimestamp
  clock : OnStack s w 40
  cur1 : AccountView.nextCursor l w = .ok o w
  cur2 : AccountView.nextCursor o w = .ok m w
  cur3 : AccountView.nextCursor m w = .ok v w
  cur4 : AccountView.nextCursor v w = .ok d w
  cur5 : AccountView.nextCursor d w = .ok a w
  cur6 : AccountView.nextCursor a w = .ok k w
  owner : readPubkey w (AccountView.dataPtr l + oOwner) = readPubkey w (AccountView.keyPtr o)
  signed : w.readU8 (o + ABI.accIsSignerOffset) ≠ 0
  mint : readPubkey w (AccountView.dataPtr l + oMint) = readPubkey w (AccountView.keyPtr m)
  vault : readPubkey w (AccountView.dataPtr l + oVault) = readPubkey w (AccountView.keyPtr v)
  token : TokenProgram (readPubkey w (AccountView.keyPtr k))
  mintOf : readPubkey w (AccountView.ownerPtr m) = readPubkey w (AccountView.keyPtr k)
  vaultOf : readPubkey w (AccountView.ownerPtr v) = readPubkey w (AccountView.keyPtr k)
  destOf : readPubkey w (AccountView.ownerPtr d) = readPubkey w (AccountView.keyPtr k)
  destSize : 165 ≤ w.readU64 (d + ABI.accDataLenOffset)
  ours : requireVaultOf l v p (w.readU8 (l + (ABI.accDataOffset + 1))) w = .ok () u
  call : CPI.tokenTransferCheckedSigned k v m d a (u.readU64 (AccountView.dataPtr v + 64)) (u.readU8 (AccountView.dataPtr m + 44))
    tag (AccountView.keyPtr l) (w.readU8 (l + (ABI.accDataOffset + 1))) u = .ok () t

theorem withdraw_run {l p : Ptr} {s t : SvmState} (room : 40 ≤ s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : withdraw l p s = .ok () t) : ∃ w u o m v d a k, Drawn s w u t l p o m v d a k := by
  unfold withdraw at h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨L, rfl⟩ := requireLock_run h1
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, w, h1, h⟩ := h
  obtain ⟨due, C⟩ := requireOpen_run room low h1
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨K1, rfl⟩ := requireKept_run h1
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨K2, rfl⟩ := requireKept_run h1
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨K3, rfl⟩ := requireKept_run h1
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, u, h1, h⟩ := h
  obtain ⟨T, rfl⟩ := requireTokenProgram_run h1
  svm_symexec h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨_, x, h2, h⟩ := h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨amt, y, ha, h⟩ := h
  replace h := (bind_ok_iff ..).mp h
  obtain ⟨dec, z, hd, h⟩ := h
  cases ha
  cases hd
  exact ⟨_, _, _, _, _, _, _, _, L, due, C, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, K1, hreq, K2, K3, T,
    hreq_1, hreq_2, hreq_3, hreq_4, h2, h⟩
end Lock15
