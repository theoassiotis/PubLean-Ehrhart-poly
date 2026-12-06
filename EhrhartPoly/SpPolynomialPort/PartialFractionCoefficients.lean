import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-! # Coefficients used in elementary elimination of phase variables

The rescaled geometric series is an actual inverse of `(1-lambda*X)^r`.
Its coefficients are a power of lambda times an explicit binomial, and
that binomial has an explicit polynomial witness for an affine rank index.
-/

noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

def poleSeries (lambda : K) (r : ℕ) : PowerSeries K :=
  PowerSeries.rescale lambda (PowerSeries.invOneSubPow K r).val

omit [CharZero K] in
theorem poleSeries_mul_denominator (lambda : K) (r : ℕ) :
    poleSeries lambda r * (1 - PowerSeries.C lambda * PowerSeries.X)^r = 1 := by
  have h : (PowerSeries.invOneSubPow K r).val * (1-PowerSeries.X)^r = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow K r).val_inv
  have he := congrArg (PowerSeries.rescale lambda) h
  simpa only [poleSeries, map_mul, map_pow, map_sub, map_one,
    PowerSeries.rescale_X] using he

omit [CharZero K] in
theorem poleSeries_coeff (lambda : K) (r n : ℕ) :
    (poleSeries lambda (r+1)).coeff n = lambda^n * ((r+n).choose r : K) := by
  rw [poleSeries, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]

/-- The binomial factor from a pole of order r+1, evaluated at a*N+b. -/
def poleCoefficientPolynomial (a b : ℤ) (r : ℕ) : K[X] :=
  C ((r.factorial : K)⁻¹) *
    (descPochhammer K r).comp (C (a : K)*X + C ((b : K)+(r : K)))

theorem poleCoefficientPolynomial_eval (a b : ℤ) (r N n : ℕ)
    (hn : (n : ℤ) = a*(N : ℤ)+b) :
    (poleCoefficientPolynomial (K := K) a b r).eval (N : K) =
      ((r+n).choose r : K) := by
  rw [Nat.cast_choose_eq_descPochhammer_div K]
  have hcast : (n : K) = (a : K)*(N : K)+(b : K) := by exact_mod_cast hn
  simp only [poleCoefficientPolynomial, eval_mul, eval_C, eval_comp, eval_add,
    eval_X, Nat.cast_add]
  rw [hcast]
  rw [div_eq_mul_inv]
  rw [mul_comm ((r.factorial : K)⁻¹)]
  congr 1
  congr 1
  ring

/-- The coefficient-extraction identity with its explicit polynomial rank factor. -/
theorem poleSeries_coeff_affine (lambda : K) (a b : ℤ) (r N n : ℕ)
    (hn : (n : ℤ) = a*(N : ℤ)+b) :
    (poleSeries lambda (r+1)).coeff n = lambda^n *
      (poleCoefficientPolynomial (K := K) a b r).eval (N : K) := by
  rw [poleSeries_coeff, poleCoefficientPolynomial_eval a b r N n hn]

/-- Unit differences suffice for partial fractions over the coefficient ring
itself; no arbitrary rational-function denominator is introduced. -/
theorem partialFractions_unit_separated {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R[X] F] [IsFractionRing R[X] F]
    {ι : Type*} (s : Finset ι) (rho : ι → R) (r : ι → ℕ) (f : R[X])
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (rho i-rho j)) :
    ∃ (q : R[X]) (rem : ι → R[X]),
      (∀ i ∈ s, (rem i).degree < ((X-C (rho i))^(r i)).degree) ∧
      (algebraMap R[X] F f) /
          (∏ i ∈ s, algebraMap R[X] F ((X-C (rho i))^(r i))) =
        algebraMap R[X] F q +
          ∑ i ∈ s, algebraMap R[X] F (rem i) /
            algebraMap R[X] F ((X-C (rho i))^(r i)) := by
  apply div_prod_eq_quo_add_sum_rem_div F f
  · intro i _
    exact (monic_X_sub_C (rho i)).pow (r i)
  · intro i hi j hj hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (hsep i hi j hj hij)).pow

end BaileyKeating.Polynomiality
