/- From the program to the file: the promise about every history of a pool. -/
import Pool.Whole
import FileRuns
set_option autoImplicit false
namespace Pool.File
open LeanSVM LeanSVM.Svm LeanSVM.Verify Pool.Program Pool.Rules Pool.Whole

/-- `Accepted`, with the machine on the bytes of `so` in the place of the Lean program. -/
structure ByFile (so : ByteArray) (c c' : Chain) (progId k : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  bounds : AgaveTxBounds c metas signers ix
  once : (metas.map TxAccMeta.key).Nodup
  live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0
  /-- the machine runs the file -/
  exec : FileRuns.FileExec so c progId metas signers ix c'
  changed : c' ≠ c
  pool : (metas[if byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 then 0 else 1]?).map TxAccMeta.key = some k

variable {so : ByteArray}

theorem ByFile.accepted (same : CertifiedElf so entrypoint) {c c' : Chain} {progId k : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (tx : ByFile so c c' progId k metas signers ix) :
    Accepted c c' progId k metas signers ix :=
  ⟨tx.bounds, tx.once, tx.live, FileRuns.source same tx.exec tx.changed, tx.changed, tx.pool⟩

/-- `History`, with the file in the place of the program. -/
inductive History (so : ByteArray) (progId k : Pubkey) (l n rent : Nat) : Chain → Prop where
  | opens {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (tx : ByFile so c c' progId k metas signers ix) (op : byteArrayRead ix 0 = 0)
      (sol : l = (byteArrayReadU64 ix 2).toNat) (deposit : rent + l = (c.acctOrEmpty k).lamports.toNat)
      (coins : ∃ v, c'.accts (byteArrayReadPubkey (c'.acctOrEmpty k).data 40) = some v ∧ n = v.splAmount.toNat) :
      History so progId k l n rent c'
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : History so progId k l n rent c) (coin : Coin c k) (tx : ByFile so c c' progId k metas signers ix) :
      History so progId k l n rent c'
  | outside {c c' : Chain} (before : History so progId k l n rent c) (o : Outside c c' k) : History so progId k l n rent c'

theorem History.source (same : CertifiedElf so entrypoint) {progId k : Pubkey} {l n rent : Nat} {c : Chain}
    (h : History so progId k l n rent c) : Whole.History progId k l n rent c := by
  induction h with
  | opens tx op sol deposit coins => exact .opens (tx.accepted same) op sol deposit coins
  | next _ coin tx ih => exact .next ih coin (tx.accepted same)
  | outside _ o ih => exact .outside ih o

/-- **`whole_history` of the file.** Whatever the file did to a pool since it opened, in any order and number of
transactions: the pool shows a good state, and the liquidity is not less than at the start. -/
theorem whole_history (same : CertifiedElf so entrypoint) {progId k : Pubkey} {l n rent : Nat} {c : Chain}
    (h : History so progId k l n rent c) : ∃ s, Good s ∧ l * n ≤ s.rSol * s.rTok ∧ Shows c progId k rent s :=
  Whole.whole_history (h.source same)

end Pool.File
#print axioms Pool.File.whole_history
