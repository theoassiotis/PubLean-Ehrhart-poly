import EhrhartPoly.SpPolynomialPort.PartialFractionCoefficients
import EhrhartPoly.SpPolynomialPort.PhasePoleAlgebra

/-! # Polynomiality of constant-pole contributions along even affine rays

This proves the rank-dependent coefficient calculation at poles +1 and -1,
including arbitrary signed fixed shifts and an explicit sufficient rank
threshold. The higher-dimensional constant-term induction is separate.
-/

noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

theorem affine_index_nonneg (a b : ℤ) (ha : 0 < a) (N : ℕ)
    (hN : (-b).toNat ≤ N) : 0 ≤ a*(N : ℤ)+b := by
  have hn : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
  have hlarge : -b ≤ (N : ℤ) := by omega
  have hmul : (N : ℤ) ≤ a*(N : ℤ) := by nlinarith
  omega

/-- The pole at +1 gives one polynomial beyond the explicit cutoff. -/
theorem positive_pole_coeff_eventual (a b : ℤ) (ha : 0 < a) (r : ℕ) :
    ∀ N : ℕ, (-b).toNat ≤ N →
      (poleSeries (1 : K) (r+1)).coeff ((a*(N : ℤ)+b).toNat) =
        (poleCoefficientPolynomial (K := K) a b r).eval (N : K) := by
  intro N hN
  have hn : (((a*(N : ℤ)+b).toNat : ℕ) : ℤ) = a*(N : ℤ)+b :=
    Int.toNat_of_nonneg (affine_index_nonneg a b ha N hN)
  rw [poleSeries_coeff_affine 1 a b r N _ hn, one_pow, one_mul]

/-- The pole at -1 has constant sign along an even affine ray, including
when the fixed shift is negative. -/
theorem negative_pole_coeff_eventual (a b : ℤ) (ha : 0 < a) (heven : Even a)
    (r : ℕ) : ∀ N : ℕ, (-b).toNat ≤ N →
      (poleSeries (-1 : K) (r+1)).coeff ((a*(N : ℤ)+b).toNat) =
        (C ((-1 : K)^b) * poleCoefficientPolynomial (K := K) a b r).eval (N : K) := by
  intro N hN
  have hn : (((a*(N : ℤ)+b).toNat : ℕ) : ℤ) = a*(N : ℤ)+b :=
    Int.toNat_of_nonneg (affine_index_nonneg a b ha N hN)
  rw [poleSeries_coeff_affine (-1) a b r N _ hn, eval_mul, eval_C]
  have hsign : (-1 : K)^((a*(N : ℤ)+b).toNat) = (-1 : K)^b := by
    rw [← zpow_natCast, hn]
    exact neg_one_zpow_even_affine a b heven N
  rw [hsign]

end BaileyKeating.Polynomiality
