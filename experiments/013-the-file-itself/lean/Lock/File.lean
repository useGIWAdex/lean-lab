/- From the program to the file: the vault keeps its coins until the date. -/
import Lock.Whole
import FileRuns
set_option autoImplicit false
namespace Lock.File
open LeanSVM LeanSVM.Svm LeanSVM.Verify Lock.Program

/-- `Accepted`, with the machine on the bytes of `so` in the place of the Lean program. -/
structure ByFile (so : ByteArray) (c c' : Chain) (progId k authority : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  bounds : AgaveTxBounds c metas signers ix
  once : (metas.map TxAccMeta.key).Nodup
  live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0
  /-- the machine runs the file -/
  exec : FileRuns.FileExec so c progId metas signers ix c'
  changed : c' ≠ c
  some_ : 0 < metas.length
  derived : Derived progId k authority (metas[0]'some_).key signers

variable {so : ByteArray}

theorem ByFile.accepted (same : CertifiedElf so entrypoint) {c c' : Chain} {progId k authority : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (tx : ByFile so c c' progId k authority metas signers ix) :
    Accepted c c' progId k authority metas signers ix :=
  ⟨tx.bounds, tx.once, tx.live, FileRuns.source same tx.exec tx.changed, tx.some_, tx.derived⟩

/-- `Before`, with the file in the place of the program. -/
inductive Before (so : ByteArray) (c₀ : Chain) (progId k vault authority : Pubkey) (date : UInt64) : Chain → Prop where
  | start : Before so c₀ progId k vault authority date c₀
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : Before so c₀ progId k vault authority date c) (early : c.unixTimestamp < date)
      (tx : ByFile so c c' progId k authority metas signers ix) : Before so c₀ progId k vault authority date c'
  | outside {c c' : Chain} (before : Before so c₀ progId k vault authority date c) (o : Outside c c' k vault) :
      Before so c₀ progId k vault authority date c'

/-- **`never_early` of the file.** Whatever the file did before the date, in any order and number of transactions: the
lock is there, its date has not come closer, and its vault has no fewer coins than at the start. -/
theorem never_early (same : CertifiedElf so entrypoint) {c₀ c : Chain} {progId k vault authority : Pubkey} {date : UInt64}
    {v : ChainAcct} (L : Locked c₀ progId k date vault authority v) (h : Before so c₀ progId k vault authority date c) :
    ∃ date' v', date ≤ date' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat ∧ Locked c progId k date' vault authority v' := by
  refine Lock.never_early L ?_
  clear L
  induction h with
  | start => exact .start
  | next _ early tx ih => exact .next ih early (tx.accepted same)
  | outside _ o ih => exact .outside ih o

end Lock.File
#print axioms Lock.File.never_early
