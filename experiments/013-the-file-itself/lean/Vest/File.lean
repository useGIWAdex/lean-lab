/- From the program to the file: what has not vested is in the vault. -/
import Vest.Whole
import FileRuns
set_option autoImplicit false
namespace Vest.File
open LeanSVM LeanSVM.Svm LeanSVM.Verify Vest.Program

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

/-- `Until`, with the file in the place of the program. -/
inductive Until (so : ByteArray) (c₀ : Chain) (progId k vault authority : Pubkey) (now : UInt64) : Chain → Prop where
  | start : Until so c₀ progId k vault authority now c₀
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : Until so c₀ progId k vault authority now c) (clock : c.unixTimestamp ≤ now)
      (tx : ByFile so c c' progId k authority metas signers ix) : Until so c₀ progId k vault authority now c'
  | outside {c c' : Chain} (before : Until so c₀ progId k vault authority now c) (o : Outside c c' k vault) :
      Until so c₀ progId k vault authority now c'

/-- **`always_the_rest` of the file.** Whatever the file did up to `now`, in any order and number of transactions: the
owner has taken out at most what the rule gives at `now`, and all the rest is in the vault. -/
theorem always_the_rest (same : CertifiedElf so entrypoint) {c₀ c : Chain} {progId k authority : Pubkey} {B : Book}
    {v : ChainAcct} {now : UInt64} (L : Vesting c₀ progId k B authority v) (fair : B.taken.toNat ≤ B.free now)
    (h : Until so c₀ progId k B.vault authority now c) :
    ∃ taken v', Vesting c progId k { B with taken := taken } authority v' ∧
      taken.toNat ≤ B.free now ∧ B.total.toNat ≤ v'.splAmount.toNat + B.free now := by
  refine Vest.always_the_rest L fair ?_
  clear L fair
  induction h with
  | start => exact .start
  | next _ clock tx ih => exact .next ih clock (tx.accepted same)
  | outside _ o ih => exact .outside ih o

end Vest.File
#print axioms Vest.File.always_the_rest
