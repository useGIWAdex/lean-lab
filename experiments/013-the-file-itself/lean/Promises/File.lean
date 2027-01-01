/- From the program to the file: the promise about every history of a coin. -/
import Promises.Whole
import FileRuns
set_option autoImplicit false
namespace Promises.File
open LeanSVM LeanSVM.Svm LeanSVM.Verify Promises.Program Promises.Rules Promises.Whole

/-- `Accepted`, with the machine on the bytes of `so` in the place of the Lean program. -/
structure ByFile (so : ByteArray) (c c' : Chain) (progId k : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  bounds : AgaveTxBounds c metas signers ix
  once : (metas.map TxAccMeta.key).Nodup
  live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0
  /-- the machine runs the file -/
  exec : FileRuns.FileExec so c progId metas signers ix c'
  changed : c' ≠ c
  curve : (metas[if byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 then 0 else 1]?).map TxAccMeta.key = some k

variable {so : ByteArray}

theorem ByFile.accepted (same : CertifiedElf so entrypoint) {c c' : Chain} {progId k : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (tx : ByFile so c c' progId k metas signers ix) :
    Accepted c c' progId k metas signers ix :=
  ⟨tx.bounds, tx.once, tx.live, FileRuns.source same tx.exec tx.changed, tx.changed, tx.curve⟩

/-- `History`, with the file in the place of the program. -/
inductive History (so : ByteArray) (progId k : Pubkey) (T : Nat) (cfg : Choices) (patient : Bool) : Chain → Nat → Prop where
  | launch {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (tx : ByFile so c c' progId k metas signers ix) (op : byteArrayRead ix 0 = 0) (is : cfg = picked ix)
      (is' : patient = pickedPatient ix) : History so progId k T cfg patient c' (c.acctOrEmpty k).lamports.toNat
  | next {c c' : Chain} {rent : Nat} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : History so progId k T cfg patient c rent) (coin : Coin c k) (clock : c.unixTimestamp.toNat ≤ T)
      (tx : ByFile so c c' progId k metas signers ix) : History so progId k T cfg patient c' rent
  | outside {c c' : Chain} {rent : Nat} (before : History so progId k T cfg patient c rent) (o : Outside c c' k) :
      History so progId k T cfg patient c' rent

theorem History.source (same : CertifiedElf so entrypoint) {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool}
    {c : Chain} {rent : Nat} (h : History so progId k T cfg patient c rent) : Whole.History progId k T cfg patient c rent := by
  induction h with
  | launch tx op is is' => exact .launch (tx.accepted same) op is is'
  | next _ coin clock tx ih => exact .next ih coin clock (tx.accepted same)
  | outside _ o ih => exact .outside ih o

/-- **`whole_history` of the file.** Whatever the file did to a coin since its launch, in any order and number of
transactions: the accounts show a state that the rules reach with exactly the choices of the launch. -/
theorem whole_history (same : CertifiedElf so entrypoint) {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool}
    {c : Chain} {rent : Nat} (h : History so progId k T cfg patient c rent) :
    cfg.Ok ∧ (patient = true → cfg.graduates ≠ .never) ∧
    ∃ p, Runs (startWith cfg patient) p ∧ Rules.Until T (start cfg) p.s ∧ Is c progId k rent p :=
  Whole.whole_history (h.source same)

end Promises.File
#print axioms Promises.File.whole_history
