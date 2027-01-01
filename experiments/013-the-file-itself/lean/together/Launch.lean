/- The promise and the file in one theorem: `CERT` is the certificate that `lean-svm certify` wrote and the kernel checked. -/
import CERT
import Launch.File
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Launch.Program Launch.Rules Launch.Whole

/-- Whatever the file with this hash did to a coin since its launch: the curve shows a good state. -/
theorem together {progId k : Pubkey} {c : Chain} {rent : Nat} (h : Launch.File.History CERT.suppliedElf progId k c rent) :
    ∃ s, Good s ∧ Shows c progId k rent s :=
  Launch.File.whole_history CERT.certifiedElf_so h

#check @CERT.so_sha256
#print axioms together
