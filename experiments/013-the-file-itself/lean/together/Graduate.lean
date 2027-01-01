/- The promise and the file in one theorem: `CERT` is the certificate that `lean-svm certify` wrote and the kernel checked. -/
import CERT
import Graduate.File
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Graduate.Program Graduate.Rules Graduate.Whole

/-- Whatever the file with this hash did to a coin since its launch: the curve shows a good state. -/
theorem together {progId k : Pubkey} {c : Chain} {rent : Nat} (h : Graduate.File.History CERT.suppliedElf progId k c rent) :
    ∃ s, Good s ∧ Shows c progId k rent s :=
  Graduate.File.whole_history CERT.certifiedElf_so h

#check @CERT.so_sha256
#print axioms together
