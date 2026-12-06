import Moments.SchurReduction
import Moments.CharacterExpansion
import Moments.BumpGamburd
import Moments.FirstMomentCounting

namespace Moments

example : Fintype.card (Lattice.Free 1 1 (by decide)) = 1 := by
  rw [Lattice.dimension]; decide
example : Fintype.card (Lattice.Free 2 1 (by decide)) = 3 := by
  rw [Lattice.dimension]; decide
example : Fintype.card (Lattice.Free 3 1 (by decide)) = 7 := by
  rw [Lattice.dimension]; decide
example : Fintype.card (Lattice.Free 4 1 (by decide)) = 13 := by
  rw [Lattice.dimension]; decide

#check Analytic.theorem1_1_of_BG
#print axioms Elimination.System.solutionEquiv
#print axioms Lattice.dimension
#print axioms Lattice.equation_6
#print axioms Lattice.region_convex
#print axioms Lattice.region_compact
#print axioms Lattice.volume_dilate
#print axioms Analytic.moment_integrable
#print axioms Cubes.lattice_isBigO_of_ball
#print axioms Lattice.region_contains_ball
#print axioms Lattice.coefficient_pos
#print axioms Analytic.latticeEstimate
#print axioms Projection.coefficient_extraction
#print axioms Analytic.moment_eq_torus_average
#print axioms Analytic.momentCountIdentity_of_BG
#print axioms Analytic.theorem1_1_of_BG

#print axioms HaarRepresentation.average_isProj
#print axioms HaarRepresentation.integral_character
#print axioms HaarRepresentation.schur_orthogonality
#print axioms HaarRepresentation.integral_character_expansion
#print axioms Tableaux.rectPatternEquiv
#print axioms Tableaux.Rect.rowSum_eq_countBefore
#print axioms Tableaux.contentGTEquiv
#print axioms Tableaux.generatingFunction_eq
#print axioms Tableaux.schur_quotient_eq
#print axioms Tableaux.contentArrayEquiv
#print axioms Tableaux.integral_schur_quotient
#check Analytic.BGIdentity_iff_schur
#print axioms Analytic.BGIdentity_iff_schur

end Moments

#check Moments.Analytic.bumpGamburd
#check Moments.Analytic.momentCountIdentity
#check Moments.Analytic.proposition_2_12
#check Moments.Analytic.theorem1_1
#print axioms Moments.PolynomialCharacters.invariant_of_unitary
#print axioms Moments.PolynomialCharacters.schurRepresentation_irreducible
#print axioms Moments.PolynomialCharacters.matrixCharacter_mul_exterior
#print axioms Moments.PolynomialCharacters.schurRepresentation_trace
#print axioms Moments.PolynomialCharacters.integral_schur_self
#print axioms Moments.PolynomialCharacters.integral_schur_distinct
#print axioms Moments.PolynomialCharacters.integral_matrixCharacter_different_degree
#print axioms Moments.PolynomialCharacters.exteriorCharacter_eq_principalMinors
#print axioms Moments.PolynomialCharacters.schurCharacter_rectangle
#print axioms Moments.PolynomialCharacters.schurCharacter_mul_secular
#print axioms Moments.PolynomialCharacters.integral_det_secularProduct
#print axioms Moments.PolynomialCharacters.pathTableauEquiv
#print axioms Moments.PolynomialCharacters.integral_det_secular_eq_rectSchur
#print axioms Moments.PolynomialCharacters.norm_secular_sq
#print axioms Moments.Analytic.bumpGamburd
#print axioms Moments.Analytic.momentCountIdentity
#print axioms Moments.Analytic.proposition_2_12
#print axioms Moments.Analytic.theorem1_1
#print axioms Moments.Analytic.theorem1_1_first

#check Moments.Analytic.theorem1_1_positive
#print axioms Moments.Analytic.theorem1_1_positive
