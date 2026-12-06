import EhrhartPoly.SpPolynomialPort.CFKRSSignSum

/-! # A division-free CFKRS numerator with nonnegative moving powers

Clearing the Weyl denominator before specializing parameters makes the
rank-dependent powers have slopes zero or two. This identity includes
singular tuples; it never cancels a zero denominator.
-/
noncomputable section
namespace BaileyKeating.TypeC
open Matrix Finset
variable {K : Type*}

def clearedWeylDenominator [CommRing K] {m : ℕ} (x : Fin m → K) : K :=
  (∏ i, (x i ^ 2 - 1)) *
    ∏ i, ∏ j ∈ Ioi i, ((x i - x j) * (x i * x j - 1))

def clearedRectangleNumerator [CommRing K] {m : ℕ} (N : ℕ) (x : Fin m → K) : K :=
  (Matrix.of (fun i j : Fin m => x i ^ (2*N+2*m-j.val) - x i ^ j.val)).det

variable [Field K]

theorem clearedRectangleNumerator_eq {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) :
    clearedRectangleNumerator N (fun i => (x i : K)) =
      (∏ i, (x i : K))^(N+m) *
        (characterAlternant (rectangleSignature m N) x).det := by
  have hm : Matrix.of (fun i j : Fin m =>
      (x i : K)^(2*N+2*m-j.val) - (x i : K)^j.val) =
      Matrix.of (fun i j : Fin m =>
        (x i : K)^(N+m) * (characterAlternant (rectangleSignature m N) x).transpose i j) := by
    ext i j
    simp only [Matrix.of_apply,Matrix.transpose_apply,characterAlternant,rectangleSignature]
    have hj := j.isLt
    have h1 : 2*N+2*m-j.val = (N+m)+(N+m-j.val) := by omega
    have h2 : N+m = j.val+(N+m-j.val) := by omega
    rw [h1,pow_add,mul_sub]
    congr 1
    conv_rhs => lhs; rw [h2,pow_add]
    rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero (x i))),mul_one]
  unfold clearedRectangleNumerator
  rw [hm,Matrix.det_mul_column,Finset.prod_pow,Matrix.det_transpose]

theorem clearedWeylIdentity {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) :
    clearedWeylDenominator (fun i => (x i : K)) *
      ((∏ i, (x i : K))^N * gtSymplecticSchur (rectangleSignature m N) x) =
        clearedRectangleNumerator N (fun i => (x i : K)) := by
  have hx : (∏ i, (x i : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero (x i))
  have hD : clearedWeylDenominator (fun i => (x i : K)) =
      (∏ i, (x i : K))^m * (weylDenominator x).det := by
    rw [weylDenominator_det]
    exact (mul_div_cancel₀ _ (pow_ne_zero m hx)).symm
  rw [hD,clearedRectangleNumerator_eq, pow_add]
  have h := gtSymplecticSchur_alternant (rectangleSignature m N) x
  rw [← h]
  ring

end BaileyKeating.TypeC

namespace BaileyKeating.Analytic
open BaileyKeating.TypeC

/-- The cleared identity for the original Haar average, at every tuple of
nonzero complex parameters, including collisions. -/
theorem averageCharacteristicProduct_cleared (N m : ℕ) (x : Fin m → ℂˣ) :
    clearedWeylDenominator (fun i => (x i : ℂ)) *
      averageCharacteristicProduct N m (fun i => (x i : ℂ)) =
        clearedRectangleNumerator N (fun i => (x i : ℂ)) := by
  rw [averageCharacteristicProduct_eq_rectangle,← gtSymplecticSchur_rectangle]
  exact clearedWeylIdentity N x

end BaileyKeating.Analytic
