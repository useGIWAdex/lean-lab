/- The promise and the file in one theorem: `CERT` is the certificate that `lean-svm certify` wrote and the kernel checked. -/
import CERT
import Lock.File
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Lock.Program Lock

/-- Whatever the file with this hash did before the date: the lock is there, its date has not come closer, and its vault has
no fewer coins. -/
theorem together {c₀ c : Chain} {progId k vault authority : Pubkey} {date : UInt64} {v : ChainAcct}
    (L : Locked c₀ progId k date vault authority v) (h : Lock.File.Before CERT.suppliedElf c₀ progId k vault authority date c) :
    ∃ date' v', date ≤ date' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat ∧ Locked c progId k date' vault authority v' :=
  Lock.File.never_early CERT.certifiedElf_so L h

#check @CERT.so_sha256
#print axioms together
