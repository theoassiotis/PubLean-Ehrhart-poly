import EhrhartPoly.Reuse.UnitaryMoments
import EhrhartPoly.Unitary.Polytope
import EhrhartPoly.Unitary.GTBridge
import EhrhartPoly.Quasipolynomial

set_option autoImplicit false

namespace EhrhartPoly.Reuse

/-- Proposition 2.14 in the actual Definition-2.13 diamond coordinates. -/
theorem momU_eq_UP_count (N k q : ℕ) (hq : 0 < q) :
    momU N k q = (Nat.card (Unitary.UP N k q) : ℝ) := by
  rw [momU_eq_array_count N k q hq,
    ← Nat.card_congr (gtArrayEquiv N k q), Unitary.gt_up_count N k q hq]

/-- Proposition 2.18 in the actual reduced coordinates of Definition 2.15, including rank zero. -/
theorem momU_eq_source_lattice_count (N k q : ℕ) (hq : 0 < q) :
    momU N k q = (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℝ) := by
  rw [momU_eq_UP_count N k q hq, Unitary.Polytope.up_lattice_count N k q hq]

theorem unitaryMoMPolynomial_eval_source_lattice_count (k q : ℕ) (P : Polynomial ℂ)
    (hP : IsUnitaryMoMPolynomial k q P) (hq : 0 < q) (N : ℕ) (hN : 0 < N) :
    P.eval (N : ℂ) = (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ) := by
  rw [hP N hN]
  exact_mod_cast momU_eq_source_lattice_count N k q hq

/-- CONDITIONAL continuation: an actual quasipolynomial of the closed source counts
agrees with any identified moment polynomial at every integer argument. -/
theorem source_count_quasipolynomial_eq_momPolynomial (k q : ℕ) (hq : 0 < q)
    (P : Polynomial ℂ) (hP : IsUnitaryMoMPolynomial k q P) (Q : Quasipolynomial)
    (hQ : ∀ N : ℕ, Q.eval (N : ℤ) =
      (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ)) :
    ∀ z : ℤ, Q.eval z = P.eval (z : ℂ) := by
  apply Q.eval_eq_polynomial_of_positive_nat_eval_eq P
  intro N hN
  rw [hQ N]
  exact (unitaryMoMPolynomial_eval_source_lattice_count k q P hP hq N hN).symm

/-- CONDITIONAL: the closed-count quasipolynomial supplies the value missing from
the polynomial's positive-rank defining property. -/
theorem unitaryMoMPolynomial_eval_nat_eq_source_count_of_quasipolynomial
    (k q : ℕ) (hq : 0 < q) (P : Polynomial ℂ) (hP : IsUnitaryMoMPolynomial k q P)
    (Q : Quasipolynomial)
    (hQ : ∀ N : ℕ, Q.eval (N : ℤ) =
      (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ)) (N : ℕ) :
    P.eval (N : ℂ) = (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ) := by
  have h := source_count_quasipolynomial_eq_momPolynomial k q hq P hP Q hQ (N : ℤ)
  simpa only [Int.cast_natCast, hQ N] using h.symm

/-- CONDITIONAL on the closed-count quasipolynomial input; no global claim `P(0)=1`
is made from the positive-rank identification alone. -/
theorem unitaryMoMPolynomial_eval_zero_of_source_count_quasipolynomial
    (k q : ℕ) (hq : 0 < q) (P : Polynomial ℂ) (hP : IsUnitaryMoMPolynomial k q P)
    (Q : Quasipolynomial)
    (hQ : ∀ N : ℕ, Q.eval (N : ℤ) =
      (Nat.card (Unitary.Polytope.LatticePoints N k q hq) : ℂ)) :
    P.eval 0 = 1 := by
  have h := unitaryMoMPolynomial_eval_nat_eq_source_count_of_quasipolynomial k q hq P hP Q hQ 0
  simpa only [Nat.cast_zero, Unitary.Polytope.lattice_card_zero, Nat.cast_one] using h

end EhrhartPoly.Reuse
