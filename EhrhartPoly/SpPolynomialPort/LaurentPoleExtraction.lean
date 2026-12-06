import EhrhartPoly.SpPolynomialPort.OrderedLaurentCoefficients
import EhrhartPoly.SpPolynomialPort.PartialFractionCoefficients

/-! # Exact Laurent extraction at repeated poles

These are identities of genuine Laurent series. Negative coefficient
indices give zero. Fixed and moving integer monomial powers are retained
exactly, including at small ranks.
-/

noncomputable section
namespace BaileyKeating.Polynomiality
variable {K : Type*} [Field K]

def laurentPole (lambda : K) (r : ℕ) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K (poleSeries lambda r)

/-- The expansion denotes the inverse of the intended denominator inside
the Laurent-series field itself. -/
theorem laurentPole_mul_denominator (lambda : K) (r : ℕ) :
    laurentPole lambda r * (1-HahnSeries.single 1 lambda)^r = 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (poleSeries_mul_denominator lambda r)
  simpa only [laurentPole, map_mul, map_pow, map_sub, map_one,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one] using h

theorem laurentCoeff_single_mul (e n : ℤ) (c : K) (f : LaurentSeries K) :
    (HahnSeries.single e c*f).coeff n = c*f.coeff (n-e) := by
  simpa only [sub_add_cancel] using
    (HahnSeries.coeff_single_mul_add (r := c) (x := f) (a := n-e) (b := e))

theorem laurentPole_coeff (lambda : K) (r : ℕ) (n : ℤ) :
    (laurentPole lambda (r+1)).coeff n =
      if n < 0 then 0 else lambda^n.toNat * ((r+n.toNat).choose r : K) := by
  by_cases hn : n < 0
  · rw [if_pos hn]
    exact (PowerSeries.coeff_coe (f := poleSeries lambda (r+1)) n).trans (if_pos hn)
  · have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [if_neg hn, ← hcast]
    change (HahnSeries.ofPowerSeries ℤ K (poleSeries lambda (r+1))).coeff (n.toNat : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, poleSeries_coeff]
    simp only [Int.toNat_natCast]

/-- The exact elimination rule, including the zero contribution when the
required coefficient index is negative. -/
theorem constantTerm_monomial_pole (lambda B : K) (r : ℕ) (e : ℤ) :
    (HahnSeries.single e B*laurentPole lambda (r+1)).coeff 0 =
      if 0 < e then 0 else
        B * lambda^(-e).toNat * ((r+(-e).toNat).choose r : K) := by
  rw [laurentCoeff_single_mul, zero_sub, laurentPole_coeff]
  by_cases he : 0 < e
  · rw [if_pos (by omega), if_pos he, mul_zero]
  · rw [if_neg (by omega), if_neg he, mul_assoc]

/-- The affine-rank version keeps the moving exponent and its cutoff. -/
theorem constantTerm_rank_monomial_pole (lambda B : K) (r N : ℕ) (a b : ℤ) :
    (HahnSeries.single (a*(N : ℤ)+b) B*laurentPole lambda (r+1)).coeff 0 =
      if 0 < a*(N : ℤ)+b then 0 else
        B * lambda^(-(a*(N : ℤ)+b)).toNat *
          ((r+(-(a*(N : ℤ)+b)).toNat).choose r : K) :=
  constantTerm_monomial_pole lambda B r (a*(N : ℤ)+b)

end BaileyKeating.Polynomiality
