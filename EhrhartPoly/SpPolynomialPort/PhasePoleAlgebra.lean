import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-! # Denominator closure and parity in elementary phase elimination

The identities hold inside the coefficient ring. In particular the unit
proofs do not pass to its fraction field, where denominator control would
be lost. They cover differences of a phase variable and its inverse, of
two inverse phase variables, and the self-inverse collision.
-/

namespace BaileyKeating.Polynomiality

section CoefficientRing
variable {R : Type*} [CommRing R]

theorem phase_sub_inverse_identity (u v : Rˣ) :
    (u : R) - (v⁻¹ : Rˣ) = - (1-(u : R)*(v : R)) * (v⁻¹ : Rˣ) := by
  simp only [neg_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one, one_mul]

theorem inverse_phase_difference_identity (u v : Rˣ) :
    (u⁻¹ : Rˣ) - (v⁻¹ : Rˣ) =
      -((u : R)-(v : R)) * (u⁻¹ : Rˣ) * (v⁻¹ : Rˣ) := by
  calc
    _ = ((v : R)-(u : R)) * (u⁻¹ : Rˣ) * (v⁻¹ : Rˣ) := by
      simp only [sub_mul, mul_assoc, Units.mul_inv]
      rw [mul_left_comm (v : R), Units.mul_inv, one_mul, mul_one]
    _ = _ := by ring

theorem isUnit_phase_sub_inverse (u v : Rˣ)
    (h : IsUnit (1-(u : R)*(v : R))) :
    IsUnit ((u : R)-(v⁻¹ : Rˣ)) := by
  rw [phase_sub_inverse_identity]
  exact h.neg.mul (v⁻¹).isUnit

theorem isUnit_inverse_phase_difference (u v : Rˣ)
    (h : IsUnit ((u : R)-(v : R))) :
    IsUnit (((u⁻¹ : Rˣ) : R)-((v⁻¹ : Rˣ) : R)) := by
  rw [inverse_phase_difference_identity]
  exact (h.neg.mul (u⁻¹).isUnit).mul (v⁻¹).isUnit

theorem isUnit_one_sub_phase_square (u : R)
    (hm : IsUnit (1-u)) (hp : IsUnit (1+u)) : IsUnit (1-u^2) := by
  convert hm.mul hp using 1
  ring

theorem isUnit_phase_sub_self_inverse (u : Rˣ)
    (hm : IsUnit (1-(u : R))) (hp : IsUnit (1+(u : R))) :
    IsUnit ((u : R)-(u⁻¹ : Rˣ)) := by
  apply isUnit_phase_sub_inverse
  simpa only [pow_two] using isUnit_one_sub_phase_square (u : R) hm hp

end CoefficientRing

section EvenSlopes

/-- A phase block contains beta occurrences of each phase sign. Any CFKRS
choice of signs therefore has an even projected exponent slope. -/
theorem phase_block_slope_even (beta : ℕ)
    (delta epsilon : Fin beta × Fin 2 → ℤ)
    (hd : ∀ j, delta j = 1 ∨ delta j = -1)
    (he : ∀ j, epsilon j = 1 ∨ epsilon j = -1) :
    Even (∑ j, delta j * epsilon j) := by
  have ho (j : Fin beta × Fin 2) : Odd (delta j * epsilon j) := by
    apply Odd.mul
    · rcases hd j with h | h <;> rw [h] <;> norm_num
    · rcases he j with h | h <;> rw [h] <;> norm_num
  rw [Fintype.sum_prod_type]
  apply Finset.even_sum
  intro j _
  rw [Fin.sum_univ_two]
  exact (ho (j, 0)).add_odd (ho (j, 1))

theorem even_updated_slopes {a b : ℤ} (ha : Even a) (hb : Even b) :
    Even (b-a) ∧ Even (b+a) := ⟨hb.sub ha, hb.add ha⟩

/-- A repeated pole at -1 contributes a fixed sign along an even affine slope. -/
theorem neg_one_zpow_even_affine {K : Type*} [Field K] (a b : ℤ) (ha : Even a)
    (N : ℕ) : (-1 : K)^(a*(N : ℤ)+b) = (-1 : K)^b := by
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), (ha.mul_right (N : ℤ)).neg_one_zpow,
    one_mul]

end EvenSlopes
end BaileyKeating.Polynomiality
