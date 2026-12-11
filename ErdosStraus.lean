import ErdosStraus.Basic
import ErdosStraus.Check
import ErdosStraus.Mordell
import ErdosStraus.Subclasses
import ErdosStraus.Certificates
import ErdosStraus.Reduction

/-! Main results (see README):
* `mordell`      : every n ≥ 2 outside six residue classes mod 840 satisfies `ES n`.
* `ES_covered`   : adds subclasses of those six classes mod 840·q, q prime in 11..43.
* `ES_upto`      : every 2 ≤ n < 4,200,840 satisfies `ES n`. -/

#print axioms mordell
#print axioms ES_covered
#print axioms ES_upto
#print axioms reduction_to_primes
#print axioms ES_typeII_cong
