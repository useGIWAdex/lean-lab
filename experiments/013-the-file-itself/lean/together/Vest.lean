/- The promise and the file in one theorem: `CERT` is the certificate that `lean-svm certify` wrote and the kernel checked. -/
import CERT
import Vest.File
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Vest.Program Vest

/-- Whatever the file with this hash did up to `now`: the owner has taken out at most what the rule gives at `now`, and all
the rest is in the vault. -/
theorem together {c₀ c : Chain} {progId k authority : Pubkey} {B : Book} {v : ChainAcct} {now : UInt64}
    (L : Vesting c₀ progId k B authority v) (fair : B.taken.toNat ≤ B.free now)
    (h : Vest.File.Until CERT.suppliedElf c₀ progId k B.vault authority now c) :
    ∃ taken v', Vesting c progId k { B with taken := taken } authority v' ∧
      taken.toNat ≤ B.free now ∧ B.total.toNat ≤ v'.splAmount.toNat + B.free now :=
  Vest.File.always_the_rest CERT.certifiedElf_so L fair h

#check @CERT.so_sha256
#print axioms together
