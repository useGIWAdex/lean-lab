/- The promise and the file in one theorem: `CERT` is the certificate that `lean-svm certify` wrote and the kernel checked. -/
import CERT
import Promises.File
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Promises.Program Promises.Rules Promises.Whole

/-- Whatever the file with this hash did to a coin since its launch: the accounts show a state that the rules reach with
exactly the choices of the launch. -/
theorem together {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c : Chain} {rent : Nat}
    (h : Promises.File.History CERT.suppliedElf progId k T cfg patient c rent) :
    cfg.Ok ∧ (patient = true → cfg.graduates ≠ .never) ∧
    ∃ p, Runs (startWith cfg patient) p ∧ Promises.Rules.Until T (start cfg) p.s ∧ Is c progId k rent p :=
  Promises.File.whole_history CERT.certifiedElf_so h

#check @CERT.so_sha256
#print axioms together
