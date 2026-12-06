import EhrhartPoly.SpPolynomialPort.CFKRSAlternantExpansion

/-! # The actual symplectic CFKRS sign-sum formula at regular parameters -/
noncomputable section
namespace BaileyKeating.TypeC
open Matrix Finset
variable {K : Type*} [Field K]

def cfkrsDenominator {m : ℕ} (x : Fin m → Kˣ) : K :=
  (∏ i, (1-(x i : K)⁻¹*(x i : K)⁻¹)) *
    ∏ i, ∏ j ∈ Ioi i, (1-(x i : K)⁻¹*(x j : K)⁻¹)

theorem cfkrsDenominator_fraction {m : ℕ} (x : Fin m → Kˣ) :
    cfkrsDenominator x =
      ((∏ i, ((x i : K)^2-1)) * ∏ i, ∏ j ∈ Ioi i, ((x i : K)*(x j : K)-1)) /
        (∏ i, (x i : K))^(m+1) := by
  have hd (i : Fin m) : 1-(x i : K)⁻¹*(x i : K)⁻¹ = ((x i : K)^2-1)/(x i : K)^2 := by
    field_simp
  have hp (i j : Fin m) : 1-(x i : K)⁻¹*(x j : K)⁻¹ =
      ((x i : K)*(x j : K)-1)/((x i : K)*(x j : K)) := by
    field_simp
  have hc : (∏ i, (x i : K))^2 * (∏ i, ∏ j ∈ Ioi i, (x i : K)*(x j : K)) =
      (∏ i, (x i : K))^(m+1) := by
    calc
      _ = (∏ i, (x i : K))*
        ((∏ i, (x i : K))*(∏ i, ∏ j ∈ Ioi i, (x i : K)*(x j : K))) := by ring
      _ = (∏ i, (x i : K))*(∏ i, (x i : K))^m := by rw [prod_diagonal_mul_pairs]
      _ = _ := (pow_succ' _ _).symm
  unfold cfkrsDenominator
  simp_rw [hd,hp,Finset.prod_div_distrib]
  rw [div_mul_div_comm,Finset.prod_pow,hc]

theorem cfkrs_weyl_denominator {m : ℕ} (x : Fin m → Kˣ) :
    (weylDenominator x).det = cfkrsDenominator x * (∏ i, (x i : K)) *
      (∏ i, ∏ j ∈ Ioi i, ((x i : K)-(x j : K))) := by
  have hx : (∏ i, (x i : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero (x i))
  rw [weylDenominator_det,cfkrsDenominator_fraction]
  simp_rw [Finset.prod_mul_distrib]
  rw [pow_succ]
  field_simp

theorem positivePowerMatrix_div_weyl {m : ℕ} (N : ℕ) (x : Fin m → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) :
    (positivePowerMatrix N x).det/(weylDenominator x).det =
      (∏ i, (x i : K))^N/cfkrsDenominator x := by
  have hprod : cfkrsDenominator x*(∏ i, (x i : K))*
      (∏ i, ∏ j ∈ Ioi i, ((x i : K)-(x j : K))) ≠ 0 := by
    rwa [← cfkrs_weyl_denominator]
  have hbase : (∏ i, (x i : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero (x i))
  have hv := (mul_ne_zero_iff.mp hprod).2
  have hd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1
  rw [positivePowerMatrix_det,cfkrs_weyl_denominator,pow_succ]
  field_simp

theorem signed_weyl_denominator {m : ℕ} (s : Fin m → Bool) (x : Fin m → Kˣ) :
    (weylDenominator (signedParameters s x)).det =
      (∏ i, parameterSign (K := K) s i)*(weylDenominator x).det := by
  have hm : weylDenominator (signedParameters s x) =
      Matrix.of (fun i j => parameterSign (K := K) s j*weylDenominator x i j) := by
    ext i j
    cases h : s j <;> simp [signedParameters,parameterSign,weylDenominator,h]
  rw [hm,Matrix.det_mul_row]

theorem parameterSign_product_square {m : ℕ} (s : Fin m → Bool) :
    (∏ i, parameterSign (K := K) s i)*(∏ i, parameterSign (K := K) s i) = 1 := by
  rw [← Finset.prod_mul_distrib]
  have h : ∀ i, parameterSign (K := K) s i*parameterSign (K := K) s i = 1 := by
    intro i
    cases hi : s i <;> simp [parameterSign,hi]
  simp only [h,Finset.prod_const_one]

/-- The CFKRS formula for the literal rectangular GT Laurent polynomial. -/
theorem gt_rectangle_cfkrs {m : ℕ} (N : ℕ) (x : Fin m → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) :
    gtSymplecticSchur (rectangleSignature m N) x =
      ∑ s : Fin m → Bool,
        (∏ i, (signedParameters s x i : K))^N/cfkrsDenominator (signedParameters s x) := by
  rw [gt_rectangle_sign_ratio N x hx]
  apply Finset.sum_congr rfl
  intro s _
  have hs : (∏ i, parameterSign (K := K) s i) ≠ 0 := by
    intro h
    have h1 := parameterSign_product_square (K := K) s
    rw [h,zero_mul] at h1
    exact zero_ne_one h1
  have hD : (weylDenominator (signedParameters s x)).det ≠ 0 := by
    rw [signed_weyl_denominator]
    exact mul_ne_zero hs hx
  rw [← positivePowerMatrix_div_weyl N _ hD,signed_weyl_denominator]
  apply (div_eq_div_iff hx (mul_ne_zero hs hx)).mpr
  have hsq := parameterSign_product_square (K := K) s
  calc
    _ = ((∏ i, parameterSign (K := K) s i)*(∏ i, parameterSign (K := K) s i))*
        ((positivePowerMatrix N (signedParameters s x)).det*(weylDenominator x).det) := by ring
    _ = _ := by rw [hsq,one_mul]

end BaileyKeating.TypeC

namespace BaileyKeating.Analytic
open BaileyKeating.TypeC

/-- Proposition 2.3 for the original probability-Haar average, on its
regular parameter locus. Collision extension is a separate obligation. -/
theorem averageCharacteristicProduct_cfkrs (N m : ℕ) (x : Fin m → ℂˣ)
    (hx : (weylDenominator x).det ≠ 0) :
    averageCharacteristicProduct N m (fun i => (x i : ℂ)) =
      (∏ i, (x i : ℂ))^N *
        ∑ s : Fin m → Bool,
          (∏ i, (signedParameters s x i : ℂ))^N/cfkrsDenominator (signedParameters s x) := by
  rw [averageCharacteristicProduct_eq_rectangle,← gtSymplecticSchur_rectangle,gt_rectangle_cfkrs N x hx]

end BaileyKeating.Analytic
