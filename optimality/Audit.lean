import Optimality
import Density

/-! Axiom audit of the optimality project's main theorems, run in CI
(`lake env lean Audit.lean`; every line must be a subset of the standard axioms). Not a library
target. -/

#print axioms ErdosStrausOptimality.no_poly_of_square
#print axioms ErdosStrausOptimality.no_poly_of_unit_square
#print axioms ErdosStrausOptimality.no_poly_hsq_892371480
#print axioms ErdosStrausOptimality.no_poly_mordell840
#print axioms ErdosStrausOptimality.no_poly_iw9240
#print axioms ErdosStrausOptimality.prime_solution_constraint
#print axioms ErdosStrausOptimality.infinite_primes_not_covered
#print axioms ErdosStrausOptimality.not_covered_of_unit_square
#print axioms ErdosStrausOptimality.solvable_of_witOK
#print axioms ErdosStrausOptimality.solvable_of_famOK
#print axioms ErdosStrausOptimality.solvable_of_divisor
#print axioms ErdosStrausOptimality.solvable_of_entryOK
#print axioms ErdosStrausOptimality.Reason.not_covers_all_primes
#print axioms ErdosStrausOptimality.Reason.infinite_primes_not_covered
#print axioms ErdosStrausOptimality.entryOK_infinite_primes_not_covered
#print axioms ErdosStrausOptimality.Parity.II1_parity
#print axioms ErdosStrausOptimality.Parity.I4_parity
#print axioms ErdosStrausOptimality.Parity.II2_parity
#print axioms ErdosStrausOptimality.Parity.I1_parity
#print axioms ErdosStrausOptimality.Parity.I2_parity
#print axioms ErdosStrausOptimality.Parity.II3_parity
#print axioms ErdosStrausOptimality.Parity.I3_parity
#print axioms ErdosStrausOptimality.Parity.dvd_of_solvable
#print axioms ErdosStrausOptimality.Parity.dvd_witness_modulus
#print axioms ErdosStrausOptimality.Parity.witII_parity
#print axioms ErdosStrausOptimality.Parity.II1_class
#print axioms ErdosStrausOptimality.Parity.I4_class
#print axioms ErdosStrausOptimality.Parity.II2_class
#print axioms ErdosStrausOptimality.Parity.I1_class
#print axioms ErdosStrausOptimality.Parity.I2_class
#print axioms ErdosStrausOptimality.Parity.II3_class
#print axioms ErdosStrausOptimality.Parity.I3_class
#print axioms ErdosStrausDensity.card_not_ES_le
#print axioms ErdosStrausDensity.card_not_ES_le'
#print axioms ErdosStrausOptimality.Parity.entryOK_parity
#print axioms ErdosStrausOptimality.Parity.entryOK_dvd_ownModulus
#print axioms ErdosStrausOptimality.Parity.witI_parity
#print axioms ErdosStrausOptimality.Parity.Lineage.not_covered_1801801
#print axioms ErdosStrausOptimality.Parity.Lineage.not_covered_2521
#print axioms ErdosStrausOptimality.ES_prime_iff_witness
#print axioms ErdosStrausOptimality.ES_prime_iff_witness_le
#print axioms ErdosStrausOptimality.ES_prime_iff_witSearch
#print axioms ErdosStrausOptimality.conjecture_iff_witnesses
#print axioms ErdosStrausOptimality.conjecture_iff_witSearch
#print axioms ErdosStrausDensity.witOK_family
#print axioms ErdosStrausDensity.ES_prime_family
#print axioms ErdosStrausDensity.not_ES_imp
#print axioms ErdosStrausDensity.card_not_ES_le_sieve
#print axioms ErdosStrausDensity.totient_prod_primes
#print axioms ErdosStrausDensity.not_summable_prime_mod_three_eq_two
#print axioms ErdosStrausDensity.exists_primes_prod_lt
#print axioms ErdosStrausDensity.card_not_ES_eventually_le
#print axioms ErdosStrausDensity.density_not_ES_zero
#print axioms ErdosStrausOptimality.witness_neg_ab_nonres
#print axioms ErdosStrausOptimality.witness_ab_nonres
#print axioms ErdosStrausOptimality.witness_prime_nonres
#print axioms ErdosStrausOptimality.leastNonRes_spec
#print axioms ErdosStrausOptimality.leastNonRes_prime
#print axioms ErdosStrausOptimality.leastNonRes_le_witness
#print axioms ErdosStrausOptimality.infinite_primes_witness_factor_ge
#print axioms ErdosStrausOptimality.no_uniform_witness_bound
#print axioms Xi5.Fam.mem_iff_of_modEq
#print axioms Xi5.LimitCert.mem_of_cert
#print axioms Xi5.LimitCert.easy_direction_17_11
#print axioms Xi5.LimitCert.easy_direction_17_13
#print axioms Xi5.two_not_in_abL
#print axioms Xi5.two_inv_not_in_abL
#print axioms Xi5.two_not_in_witness
#print axioms Xi5.two_inv_not_in_witness
