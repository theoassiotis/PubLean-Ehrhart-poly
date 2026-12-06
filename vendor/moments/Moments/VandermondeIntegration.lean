import Moments.DeterminantIntegration
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Moments.DeterminantIntegration
open Matrix Finset MeasureTheory
noncomputable section

/-- Simultaneously subtract consecutive rows; the first row is retained. -/
def differenceRows {n : ℕ} {R : Type*} [Sub R]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Fin.cons (A 0) (fun i => A i.succ-A i.castSucc)

 theorem det_differenceRows {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : (differenceRows A).det=A.det := by
  symm
  apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
  · intro j; rfl
  · intro i j
    change A i.succ j = A i.succ j-A i.castSucc j+1*A i.castSucc j
    ring

/-- The determinant needed after integrating a Vandermonde over adjacent intervals. -/
theorem det_difference_powers {n : ℕ} {R : Type*} [CommRing R] (z : Fin (n+1) → R) :
    Matrix.det (fun i j : Fin n => z i.succ^(j.val+1)-z i.castSucc^(j.val+1)) =
      (Matrix.vandermonde z).det := by
  rw [← det_differenceRows (Matrix.vandermonde z),Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ]
  have hzero : ∀ i : Fin n,
      (-1:R)^i.succ.val * differenceRows (Matrix.vandermonde z) i.succ 0 *
        Matrix.det ((differenceRows (Matrix.vandermonde z)).submatrix i.succ.succAbove Fin.succ)=0 := by
    intro i
    simp [differenceRows,Matrix.vandermonde_apply]
  simp only [hzero,sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul]
  simp only [differenceRows,Fin.cons_zero,Matrix.vandermonde_apply,Fin.val_zero,pow_zero,one_mul]
  congr 1

 theorem prod_succ_fin (n : ℕ) : (∏ j : Fin n, (j.val+1:ℝ))=(n.factorial:ℝ) := by
  have h := Finset.prod_range_add_one_eq_factorial n
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => j+1) n] at h
  exact_mod_cast h

 theorem det_integrated_powers {n : ℕ} (z : Fin (n+1) → ℝ) :
    Matrix.det (fun i j : Fin n =>
      (z i.succ^(j.val+1)-z i.castSucc^(j.val+1))/(j.val+1:ℝ)) =
      (Matrix.vandermonde z).det/(n.factorial:ℝ) := by
  calc
    _ = (∏ j : Fin n, (j.val+1:ℝ)⁻¹)*
        Matrix.det (fun i j : Fin n => z i.succ^(j.val+1)-z i.castSucc^(j.val+1)) := by
      have he : (fun i j : Fin n =>
          (z i.succ^(j.val+1)-z i.castSucc^(j.val+1))/(j.val+1:ℝ)) =
          Matrix.of (fun i j : Fin n => (j.val+1:ℝ)⁻¹*
            (z i.succ^(j.val+1)-z i.castSucc^(j.val+1))) := by
        funext i j
        simp only [Matrix.of_apply,div_eq_mul_inv,mul_comm]
      rw [he,Matrix.det_mul_row]

    _ = _ := by rw [prod_inv_distrib,prod_succ_fin,det_difference_powers]; ring

/-- Integrating a Vandermonde over the interlacing box gives the next
Vandermonde divided by n!, with all constants fixed. -/
theorem integral_vandermonde_interlacing {n : ℕ} (z : Fin (n+1) → ℝ) (hz : Monotone z) :
    (∫ y : Fin n → ℝ in Set.Icc (fun i => z i.castSucc) (fun i => z i.succ),
      (Matrix.vandermonde y).det) = (Matrix.vandermonde z).det/(n.factorial:ℝ) := by
  let μ (i : Fin n) := volume.restrict (Set.Icc (z i.castSucc) (z i.succ))
  have hμ : volume.restrict (Set.Icc (fun i : Fin n => z i.castSucc) (fun i => z i.succ))=
      Measure.pi μ := by
    rw [volume_pi]
    have he : Set.Icc (fun i : Fin n => z i.castSucc) (fun i => z i.succ)=
        Set.univ.pi (fun i => Set.Icc (z i.castSucc) (z i.succ)) := by
      ext x
      simp only [Set.mem_Icc,Set.mem_univ_pi,Pi.le_def,forall_and]
    rw [he]
    exact Measure.restrict_pi_pi (μ := fun _ : Fin n => (volume : Measure ℝ)) _
  rw [hμ]
  change (∫ y : Fin n → ℝ, Matrix.det (fun i j : Fin n => y i^j.val) ∂Measure.pi μ)=_
  rw [integral_det_rows μ (fun _ j t => t^j.val)]
  · have he (i j : Fin n) : (∫ t : ℝ, t^j.val ∂μ i)=
        (z i.succ^(j.val+1)-z i.castSucc^(j.val+1))/(j.val+1:ℝ) := by
      change (∫ t : ℝ in Set.Icc (z i.castSucc) (z i.succ),t^j.val)=_
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
        (hz (Fin.castSucc_le_succ i)),integral_pow]
    simp_rw [he]
    exact det_integrated_powers z
  · intro i j
    exact ContinuousOn.integrableOn_compact isCompact_Icc (continuous_id.pow j.val).continuousOn

end
end Moments.DeterminantIntegration
