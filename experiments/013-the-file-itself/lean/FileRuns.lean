/- One transaction, run by the file. The part of "what we prove about the program holds for the file" that is the same
for every program of the lab. -/
import LeanSVM.Svm.ElfStepProof
import LeanSVM.Svm.ElfStepBridge
set_option autoImplicit false
namespace FileRuns
open LeanSVM LeanSVM.Svm LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.SBPF.AssembleSound

/-- A theorem that its module keeps to itself. -/
elab "of% " m:ident n:ident : term => do
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore m.getId n.getId)

/-- The machine runs the bytes of `so` on one transaction to the program at `progId`, with the framework's models of the
token program and the system program. Either the file succeeds, Solana accepts what it did, and the chain is what the
machine left in the accounts; or the transaction changes nothing. -/
def FileExec (so : ByteArray) (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (c' : Chain) : Prop :=
  c' = c ∨ ∃ z, ElfRan so c metas signers ix progId defaultCpiHandler [] (fun _ _ => none) z ∧
    c' = commitTx c metas signers (machineSvmState z)

theorem go_same {s1 s2 : SvmState} (all : List TxAccMeta) (specs : List SerializedAccSpec) :
    ∀ (ms : List TxAccMeta) (idx : Nat) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct),
      (∀ k m spec, ms[k]? = some m → ss[k]? = some spec → spec.isDup = false →
        readChainAcctFromSlot s1 m.key (accPtr ACC_MEM_LO specs (idx + k)) (spec.isExecutable != 0) =
          readChainAcctFromSlot s2 m.key (accPtr ACC_MEM_LO specs (idx + k)) (spec.isExecutable != 0)) →
      commitAcctsGo all specs s1 idx ms ss acc = commitAcctsGo all specs s2 idx ms ss acc := by
  intro ms
  induction ms with
  | nil => intros; rfl
  | cons m ms ih =>
    intro idx ss acc same
    cases ss with
    | nil => rfl
    | cons spec ss =>
      have tail : ∀ acc, commitAcctsGo all specs s1 (idx + 1) ms ss acc = commitAcctsGo all specs s2 (idx + 1) ms ss acc :=
        fun acc => ih (idx + 1) ss acc fun k m' spec' hm hs hd => by
          have h := same (k + 1) m' spec' hm hs hd
          rwa [show idx + (k + 1) = idx + 1 + k by omega] at h
      unfold commitAcctsGo
      by_cases w : (metaIsWritable all m.key && !spec.isDup) = true
      · have h := w
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        have here := same 0 m spec rfl rfl h.2
        rw [Nat.add_zero] at here
        simp only [w, ↓reduceIte, here]
        exact tail _
      · simp only [w, Bool.false_eq_true, ↓reduceIte]
        exact tail _

/-- The chain after a transaction depends on the memory of the accounts only. -/
theorem commit_same {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) {s1 s2 : SvmState} (same : AccMemEq s1 s2)
    (ok : LengthsOk c metas signers s1) : commitTx c metas signers s1 = commitTx c metas signers s2 := by
  have accts : commitAcctsGo metas (txAccSpecs c metas signers) s1 0 metas (txAccSpecs c metas signers) c.accts =
      commitAcctsGo metas (txAccSpecs c metas signers) s2 0 metas (txAccSpecs c metas signers) c.accts := by
    refine go_same _ _ _ 0 _ _ fun k m spec hm hs hd => ?_
    rw [Nat.zero_add]
    have room := slot_room bounds hs hd
    exact (of% LeanSVM.Svm.ElfStepProof LeanSVM.Svm.readChainAcct_congr) same _ _
      (room := spec.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) room.1 (by omega) (ok k m spec hm hs hd)
  unfold commitTx
  simp only [accts]

variable {so : ByteArray} {entry : Ptr → SolanaM Unit}

/-- What a file that is proved to be a program does to the chain in one transaction, the program does in the sense of our
whole-program theorems: the chain is the same, or it is the chain after `executeChainTxn`. -/
theorem source (same : CertifiedElf so entry) {c c' : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (run : FileExec so c progId metas signers ix c') (changed : c' ≠ c) :
    executeChainTxn c progId entry metas signers ix = c' := by
  obtain h | ⟨z, ran, rfl⟩ := run
  · exact absurd h changed
  · cases e : entry ACC_MEM_LO (instrStart c metas signers ix progId defaultCpiHandler [] (fun _ _ => none)) with
    | err code post => exact absurd ran.succeeded (same.err _ _ _ _ _ _ _ _ _ _ _ ran.solana e ran.runs)
    | ok u post =>
      obtain ⟨z', halts, _, mem, _⟩ := same.ok _ _ _ _ _ _ _ _ _ ran.solana e
      obtain rfl := rawMachineHalts_deterministic _ _ _ _ _ halts ran.runs
      have start : instrStart c metas signers ix progId defaultCpiHandler [] (fun _ _ => none) =
          serializeTx c metas signers ix progId := rfl
      rw [start] at e
      unfold executeChainTxn
      dsimp only
      rw [e]
      exact (commit_same ran.solana.bounds mem ran.lengths).symm

/-- And back: what the program does to the chain, if Solana accepts it, the file does. -/
theorem file (same : CertifiedElf so entry) {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (bounds : AgaveTxBounds c metas signers ix)
    (accepted : ∀ post, entry ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post →
      EndAccepted c metas signers progId post) :
    FileExec so c progId metas signers ix (executeChainTxn c progId entry metas signers ix) := by
  unfold executeChainTxn
  dsimp only
  cases e : entry ACC_MEM_LO (serializeTx c metas signers ix progId) with
  | err code post => exact .inl rfl
  | ok u post =>
    have solana : SolanaFacts progId defaultCpiHandler [] (fun _ _ => none) c metas signers ix :=
      ⟨defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked_nil, defaultCpiHandler_sees_only_the_call, bounds⟩
    have e' : entry ACC_MEM_LO (instrStart c metas signers ix progId defaultCpiHandler [] (fun _ _ => none)) = .ok () post := e
    obtain ⟨z, halts, rc, _, holds⟩ := same.elf solana e'
    obtain ⟨z', halts', _, mem, _⟩ := same.ok _ _ _ _ _ _ _ _ _ solana e'
    obtain rfl := rawMachineHalts_deterministic _ _ _ _ _ halts halts'
    have ran : ElfRan so c metas signers ix progId defaultCpiHandler [] (fun _ _ => none) z :=
      ⟨solana, halts, rc, (holds (accepted post e)).1⟩
    exact .inr ⟨z, ran, (commit_same bounds mem ran.lengths).symm⟩

end FileRuns
#print axioms FileRuns.source
#print axioms FileRuns.file
