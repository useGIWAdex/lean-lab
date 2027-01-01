/- The promise and the file in one theorem: `CERT` is the certificate that `lean-svm certify` wrote and the kernel checked. -/
import CERT
import Pool.File
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Pool.Program Pool.Rules Pool.Whole

/-- Whatever the file with this hash did to a pool since it opened: the pool shows a good state, and the liquidity is not
less than at the start. -/
theorem together {progId k : Pubkey} {l n rent : Nat} {c : Chain}
    (h : Pool.File.History CERT.suppliedElf progId k l n rent c) :
    ∃ s, Good s ∧ l * n ≤ s.rSol * s.rTok ∧ Shows c progId k rent s :=
  Pool.File.whole_history CERT.certifiedElf_so h

#check @CERT.so_sha256
#print axioms together
