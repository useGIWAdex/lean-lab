/- From the program to the file: the promise about every history of a curve. -/
import Graduate.Whole
import FileRuns
set_option autoImplicit false
namespace Graduate.File
open LeanSVM LeanSVM.Svm LeanSVM.Verify Graduate.Program Graduate.Rules Graduate.Whole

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
inductive History (so : ByteArray) (progId k : Pubkey) : Chain → Nat → Prop where
  | launch {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (tx : ByFile so c c' progId k metas signers ix) (op : byteArrayRead ix 0 = 0) :
      History so progId k c' (c.acctOrEmpty k).lamports.toNat
  | next {c c' : Chain} {rent : Nat} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : History so progId k c rent) (coin : Coin c k) (tx : ByFile so c c' progId k metas signers ix) :
      History so progId k c' rent
  | outside {c c' : Chain} {rent : Nat} (before : History so progId k c rent) (o : Outside c c' k) : History so progId k c' rent

theorem History.source (same : CertifiedElf so entrypoint) {progId k : Pubkey} {c : Chain} {rent : Nat}
    (h : History so progId k c rent) : Whole.History progId k c rent := by
  induction h with
  | launch tx op => exact .launch (tx.accepted same) op
  | next _ coin tx ih => exact .next ih coin (tx.accepted same)
  | outside _ o ih => exact .outside ih o

/-- **`whole_history` of the file.** Whatever the file did to a coin since its launch, in any order and number of
transactions: the curve shows a good state. -/
theorem whole_history (same : CertifiedElf so entrypoint) {progId k : Pubkey} {c : Chain} {rent : Nat}
    (h : History so progId k c rent) : ∃ s, Good s ∧ Shows c progId k rent s :=
  Whole.whole_history (h.source same)

end Graduate.File
#print axioms Graduate.File.whole_history
