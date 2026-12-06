import EhrhartPoly.Unitary.FirstCase
import EhrhartPoly.Reuse.UnitaryPolytope
import EhrhartPoly.Unitary.InteriorLattice
import EhrhartPoly.Unitary.ReciprocityConsequences

set_option autoImplicit false

namespace EhrhartPoly.Unitary
open Polytope

/-- The closed source lattice count at k=q=1, including zero dilation. -/
theorem first_closed_lattice_count (N : ℕ) :
    Nat.card (LatticePoints N 1 1 (by omega)) = N + 1 := by
  have h := Reuse.momU_eq_source_lattice_count N 1 1 (by omega)
  rw [momU_first] at h
  exact_mod_cast h.symm

/-- Interior counts are N-1 at positive dilation. Literal zero dilation is excluded. -/
theorem first_interior_lattice_count (N : ℕ) (hN : 0 < N) :
    Nat.card (InteriorLatticePoints N 1 1 (by omega)) = N - 1 := by
  by_cases h : N < 2
  · have hcard := interior_lattice_card_eq_zero_below N 1 1 hN (by omega) (by omega)
      (by simpa using h)
    rw [hcard]
    omega
  · have hshift := interior_lattice_card_shift (N-2) 1 1 (by omega) (by omega)
    have heq : N - 2 + 2 * 1 * 1 = N := by omega
    rw [heq, first_closed_lattice_count] at hshift
    omega

/-- Period-one continuation of the actual closed count, at every integer. -/
noncomputable def firstClosedQuasipolynomial : Quasipolynomial where
  period := 1
  period_pos := by omega
  constituent _ := firstPolynomial

@[simp] theorem firstClosedQuasipolynomial_eval (z : ℤ) :
    firstClosedQuasipolynomial.eval z = (z : ℂ) + 1 := by
  simp [Quasipolynomial.eval, firstClosedQuasipolynomial, firstPolynomial]

theorem firstClosedQuasipolynomial_counts (N : ℕ) :
    firstClosedQuasipolynomial.eval (N : ℤ) =
      (Nat.card (LatticePoints N 1 1 (by omega)) : ℂ) := by
  rw [firstClosedQuasipolynomial_eval, first_closed_lattice_count]
  simp

/-- Ehrhart–Macdonald reciprocity for the actual first source region, positive N only. -/
theorem first_ehrhart_reciprocity (N : ℕ) (hN : 0 < N) :
    firstClosedQuasipolynomial.eval (-(N : ℤ)) = (-1 : ℂ) ^ degreeU 1 1 *
      (Nat.card (InteriorLatticePoints N 1 1 (by omega)) : ℂ) := by
  rw [firstClosedQuasipolynomial_eval, first_interior_lattice_count N hN]
  have hle : 1 ≤ N := hN
  simp only [Int.cast_neg, Int.cast_natCast, degreeU]
  norm_num
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Positive-rank continuation of the interior count, with its forced value at zero. -/
noncomputable def firstInteriorQuasipolynomial : Quasipolynomial where
  period := 1
  period_pos := by omega
  constituent _ := Polynomial.X - 1

@[simp] theorem firstInteriorQuasipolynomial_eval (z : ℤ) :
    firstInteriorQuasipolynomial.eval z = (z : ℂ) - 1 := by
  simp [Quasipolynomial.eval, firstInteriorQuasipolynomial]

theorem firstInteriorQuasipolynomial_counts (N : ℕ) (hN : 0 < N) :
    firstInteriorQuasipolynomial.eval (N : ℤ) =
      (Nat.card (InteriorLatticePoints N 1 1 (by omega)) : ℂ) := by
  rw [firstInteriorQuasipolynomial_eval, first_interior_lattice_count N hN]
  rw [Nat.cast_sub (show 1 ≤ N from hN)]
  simp

theorem first_interior_continuation_zero_ne_literal :
    firstInteriorQuasipolynomial.eval 0 ≠
      (Nat.card (InteriorLatticePoints 0 1 1 (by omega)) : ℂ) := by
  rw [firstInteriorQuasipolynomial_eval,
    interior_lattice_card_zero 1 1 (by omega) (by omega)]
  norm_num

/-- The generic conditional proof has all its Ehrhart inputs discharged in this case. -/
theorem first_structure_via_reciprocity (P : Polynomial ℂ)
    (hP : IsUnitaryMoMPolynomial 1 1 P) :
    UnitaryIntegerRoots 1 1 P ∧ UnitaryReflection 1 1 P :=
  unitary_structure_of_source_quasipolynomial_reciprocity 1 1 (by omega) (by omega)
    P hP firstClosedQuasipolynomial firstClosedQuasipolynomial_counts first_ehrhart_reciprocity

end EhrhartPoly.Unitary
