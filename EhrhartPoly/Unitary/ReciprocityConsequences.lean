import EhrhartPoly.Reuse.UnitaryPolytope
import EhrhartPoly.Unitary.InteriorLattice
import EhrhartPoly.PolynomialStructure

set_option autoImplicit false

/-! CONDITIONAL assembly of the exact structural conclusion of Theorem 1.2,
arXiv:2111.07879v2. The named remaining inputs are a genuine integer-domain
quasipolynomial for the actual closed lattice counts and reciprocity at positive
ranks with the source degree. Neither input is proved or hidden in a definition.
Polynomial existence, its degree, and Ehrhart existence are not asserted here. -/

namespace EhrhartPoly.Unitary

variable (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
  (P : Polynomial ℂ) (hP : IsUnitaryMoMPolynomial k q P) (Q : Quasipolynomial)
  (closedCountRepresentation : ∀ N : ℕ, Q.eval (N : ℤ) =
    (Nat.card (Polytope.LatticePoints N k q hq) : ℂ))
  (positiveRankReciprocity : ∀ N : ℕ, 0 < N → Q.eval (-(N : ℤ)) =
    (-1 : ℂ) ^ degreeU k q * (Nat.card (Polytope.InteriorLatticePoints N k q hq) : ℂ))

include hP Q closedCountRepresentation positiveRankReciprocity in
/-- Conditional reciprocity for the already identified polynomial, at positive ranks only. -/
theorem polynomial_reciprocity_of_source_quasipolynomial (N : ℕ) (hN : 0 < N) :
    P.eval (-(N : ℂ)) =
      (-1 : ℂ) ^ degreeU k q * (Nat.card (Polytope.InteriorLatticePoints N k q hq) : ℂ) := by
  have hcontinue := Reuse.source_count_quasipolynomial_eq_momPolynomial
    k q hq P hP Q closedCountRepresentation
  calc
    P.eval (-(N : ℂ)) = Q.eval (-(N : ℤ)) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using (hcontinue (-(N : ℤ))).symm
    _ = _ := positiveRankReciprocity N hN

include hP Q closedCountRepresentation in
/-- Closed-count continuation includes zero, so every nonnegative integer evaluation is nonzero. -/
theorem polynomial_nat_eval_ne_zero_of_source_quasipolynomial (N : ℕ) :
    P.eval (N : ℂ) ≠ 0 := by
  rw [Reuse.unitaryMoMPolynomial_eval_nat_eq_source_count_of_quasipolynomial
    k q hq P hP Q closedCountRepresentation N]
  exact_mod_cast ne_of_gt (Polytope.lattice_card_pos N k q hq)

include hk hP Q closedCountRepresentation positiveRankReciprocity in
/-- The proved positive-rank interior vanishing gives precisely the required negative root inclusion. -/
theorem polynomial_negative_root_of_source_reciprocity (N : ℕ) (hN : 0 < N) (hbelow : N < 2 * k * q) :
    P.eval (-(N : ℂ)) = 0 := by
  rw [polynomial_reciprocity_of_source_quasipolynomial k q hq P hP Q
    closedCountRepresentation positiveRankReciprocity N hN,
    Polytope.interior_lattice_card_eq_zero_below N k q hN hk hq hbelow, Nat.cast_zero, mul_zero]

include hk hP Q closedCountRepresentation positiveRankReciprocity in
/-- The actual closed/interior lattice bijection gives the negative-tail polynomial identity. -/
theorem polynomial_negative_tail_of_source_reciprocity (N : ℕ) (hN : 2 * k * q < N) :
    P.eval (-(N : ℂ)) =
      (-1 : ℂ) ^ degreeU k q * P.eval ((N : ℂ) - ((2 * k * q : ℕ) : ℂ)) := by
  have hpos : 0 < N := by omega
  have hshift := Polytope.interior_lattice_card_shift (N - 2 * k * q) k q hk hq
  have hheight : N - 2 * k * q + 2 * k * q = N := Nat.sub_add_cancel (by omega)
  rw [hheight] at hshift
  have heval := Reuse.unitaryMoMPolynomial_eval_nat_eq_source_count_of_quasipolynomial
    k q hq P hP Q closedCountRepresentation (N - 2 * k * q)
  have harg : ((N - 2 * k * q : ℕ) : ℂ) = (N : ℂ) - ((2 * k * q : ℕ) : ℂ) :=
    Nat.cast_sub (by omega)
  calc
    P.eval (-(N : ℂ)) =
        (-1 : ℂ) ^ degreeU k q * (Nat.card (Polytope.InteriorLatticePoints N k q hq) : ℂ) :=
      polynomial_reciprocity_of_source_quasipolynomial k q hq P hP Q
        closedCountRepresentation positiveRankReciprocity N hpos
    _ = (-1 : ℂ) ^ degreeU k q *
        (Nat.card (Polytope.LatticePoints (N - 2 * k * q) k q hq) : ℂ) := by rw [hshift]
    _ = _ := by rw [← heval, harg]

include hk hP Q closedCountRepresentation positiveRankReciprocity in

theorem unitary_structure_of_source_quasipolynomial_reciprocity :
    UnitaryIntegerRoots k q P ∧ UnitaryReflection k q P := by
  have htail := polynomial_negative_tail_of_source_reciprocity k q hk hq P hP Q
    closedCountRepresentation positiveRankReciprocity
  refine ⟨?_, unitaryReflection_of_negative_tail k q P htail⟩
  apply unitaryIntegerRoots_of_reflection k q P
  · exact polynomial_nat_eval_ne_zero_of_source_quasipolynomial k q hq P hP Q closedCountRepresentation
  · exact polynomial_negative_root_of_source_reciprocity k q hk hq P hP Q
      closedCountRepresentation positiveRankReciprocity
  · exact reflection_of_negative_tail (2 * k * q) (degreeU k q) P htail

end EhrhartPoly.Unitary

namespace EhrhartPoly

theorem theorem12_of_source_quasipolynomial_reciprocity
    (sourceQuasipolynomialReciprocity : ∀ k q : ℕ, 0 < k → ∀ hq : 0 < q,
      ∃ Q : Quasipolynomial,
        (∀ N : ℕ, Q.eval (N : ℤ) = (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ)) ∧
        (∀ N : ℕ, 0 < N → Q.eval (-(N : ℤ)) = (-1 : ℂ) ^ degreeU k q *
          (Nat.card (Unitary.Polytope.InteriorLatticePoints N k q hq) : ℂ))) :
    Draft.Theorem12 := by
  intro k q hk hq P hP
  obtain ⟨Q, hclosed, hreciprocity⟩ := sourceQuasipolynomialReciprocity k q hk hq
  exact Unitary.unitary_structure_of_source_quasipolynomial_reciprocity
    k q hk hq P hP Q hclosed hreciprocity

end EhrhartPoly
