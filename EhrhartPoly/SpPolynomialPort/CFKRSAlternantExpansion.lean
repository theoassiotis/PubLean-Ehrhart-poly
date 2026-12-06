import EhrhartPoly.SpAnalyticPort.SymplecticHaarCharacterIdentity
import EhrhartPoly.SpAnalyticPort.WeylGT

/-! # The finite sign expansion behind the CFKRS symplectic formula -/
noncomputable section
namespace BaileyKeating.TypeC
open Matrix Finset
variable {K : Type*} [Field K]

def signedParameters {m : ℕ} (s : Fin m → Bool) (x : Fin m → Kˣ) : Fin m → Kˣ :=
  fun i => if s i then (x i)⁻¹ else x i

def parameterSign {m : ℕ} (s : Fin m → Bool) (i : Fin m) : K :=
  if s i then -1 else 1

def positivePowerMatrix {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => (x i : K)^(N+m-j.val)

theorem det_row_bool_sum {m : ℕ} (A : Bool → Matrix (Fin m) (Fin m) K) :
    (Matrix.of (fun i j => A false i j+A true i j)).det =
      ∑ s : Fin m → Bool, (Matrix.of (fun i j => A (s i) i j)).det := by
  have h := (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).toMultilinearMap.map_sum
    (fun i b => fun j => A b i j)
  simp only [Fintype.sum_bool] at h
  change (Matrix.of (fun i j => A true i j+A false i j)).det =
    ∑ s : Fin m → Bool, (Matrix.of (fun i j => A (s i) i j)).det at h
  simpa only [add_comm] using h

theorem positivePowerMatrix_det {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) :
    (positivePowerMatrix N x).det =
      (∏ i, (x i : K))^(N+1) * ∏ i, ∏ j ∈ Ioi i, ((x i : K)-(x j : K)) := by
  let v : Fin m → K := fun i => (x i.rev : K)
  let V : Matrix (Fin m) (Fin m) K :=
    (Matrix.vandermonde v).submatrix Fin.revPerm Fin.revPerm
  have hV : V.det = ∏ i, ∏ j ∈ Ioi i, ((x i : K)-(x j : K)) := by
    dsimp only [V]
    rw [Matrix.det_submatrix_equiv_self,Matrix.det_vandermonde]
    exact prod_Ioi_rev (fun i j => (x j : K)-(x i : K))
  have hm : positivePowerMatrix N x = Matrix.of (fun i j => (x i : K)^(N+1)*V i j) := by
    ext i j
    simp only [positivePowerMatrix,V,v,Matrix.of_apply,Matrix.submatrix_apply,
      Fin.revPerm_apply,Fin.rev_rev,Matrix.vandermonde_apply]
    rw [← pow_add]
    congr 1
    have := j.isLt
    simp only [Fin.val_rev]
    omega
  rw [hm,Matrix.det_mul_column,hV,Finset.prod_pow]

theorem rectangular_alternant_sign_expansion {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) :
    (characterAlternant (rectangleSignature m N) x).det =
      ∑ s : Fin m → Bool, (∏ i, parameterSign (K := K) s i) *
        (positivePowerMatrix N (signedParameters s x)).det := by
  let A : Bool → Matrix (Fin m) (Fin m) K := fun b =>
    Matrix.of (fun i j => if b then -((x i : K)⁻¹)^(N+m-j.val) else (x i : K)^(N+m-j.val))
  have hm : (characterAlternant (rectangleSignature m N) x).transpose =
      Matrix.of (fun i j => A false i j+A true i j) := by
    ext i j
    simp only [characterAlternant,rectangleSignature,Matrix.transpose_apply,Matrix.of_apply,A,
      Bool.false_eq_true,if_false,if_true,sub_eq_add_neg]
  rw [← Matrix.det_transpose (characterAlternant (rectangleSignature m N) x),hm,det_row_bool_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs : Matrix.of (fun i j => A (s i) i j) =
      Matrix.of (fun i j => parameterSign (K := K) s i * positivePowerMatrix N (signedParameters s x) i j) := by
    ext i j
    cases h : s i <;> simp [A,parameterSign,positivePowerMatrix,signedParameters,h]
  rw [hs,Matrix.det_mul_column]

theorem gt_rectangle_sign_ratio {m : ℕ} (N : ℕ) (x : Fin m → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) :
    gtSymplecticSchur (rectangleSignature m N) x =
      ∑ s : Fin m → Bool,
        ((∏ i, parameterSign (K := K) s i) *
          (positivePowerMatrix N (signedParameters s x)).det) / (weylDenominator x).det := by
  rw [gtSymplecticSchur_eq_weyl_ratio _ x hx,rectangular_alternant_sign_expansion,Finset.sum_div]

end BaileyKeating.TypeC

namespace BaileyKeating.Analytic
open BaileyKeating.TypeC

/-- A sign expansion of the actual symplectic Haar average at regular parameters. -/
theorem averageCharacteristicProduct_sign_ratio (N m : ℕ) (x : Fin m → ℂˣ)
    (hx : (weylDenominator x).det ≠ 0) :
    averageCharacteristicProduct N m (fun i => (x i : ℂ)) =
      (∏ i, (x i : ℂ))^N *
        ∑ s : Fin m → Bool,
          ((∏ i, parameterSign (K := ℂ) s i) *
            (positivePowerMatrix N (signedParameters s x)).det) / (weylDenominator x).det := by
  rw [averageCharacteristicProduct_eq_rectangle,← gtSymplecticSchur_rectangle,gt_rectangle_sign_ratio N x hx]

end BaileyKeating.Analytic
