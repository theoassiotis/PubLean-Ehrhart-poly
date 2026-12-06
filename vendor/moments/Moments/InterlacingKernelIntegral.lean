import Moments.InterlacingIntervals
import Moments.BorderedDeterminant
import Moments.Andreief

namespace Moments.DeterminantIntegration
open Matrix Finset MeasureTheory Set ContinuousGT
noncomputable section

/-- Integrating normalized kernels over a row above a fixed ordered row reduces
the determinant to consecutive differences of cumulative integrals. -/
theorem integral_det_above_row {n : ℕ} (a : Row (n+1)) (ha : Monotone a)
    (f : Fin (n+2) → ℝ → ℝ) (hf : ∀ i, Integrable (f i) volume)
    (hn : ∀ i, (∫ t : ℝ,f i t)=1) :
    (∫ y : Row (n+2) in {y | Interlaces a y},Matrix.det (fun i j => f i (y j))) =
      Matrix.det (fun i j : Fin (n+1) =>
        (∫ t : ℝ in Set.Iic (a j),f i.castSucc t)-
          (∫ t : ℝ in Set.Iic (a j),f i.succ t)) := by
  let μ (j : Fin (n+2)) := volume.restrict (lowerIntervals a j)
  let F (i : Fin (n+2)) (j : Fin (n+1)) := ∫ t : ℝ in Set.Iic (a j),f i t
  let B : Matrix (Fin (n+2)) (Fin (n+2)) ℝ := fun i j => ∫ t,f i t ∂μ j
  let A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ := fun i => Fin.lastCases 1 (F i)
  have hAc (i : Fin (n+2)) (j : Fin (n+1)) : A i j.castSucc=F i j := Fin.lastCases_castSucc j
  have hAl (i : Fin (n+2)) : A i (Fin.last (n+1))=1 := Fin.lastCases_last
  have hB0 (i : Fin (n+2)) : B i 0=F i 0 := by simp only [B,μ,lowerIntervals_zero,F]
  have hBl (i : Fin (n+2)) : B i (Fin.last (n+1))=1-F i (Fin.last n) := by
    have h := integral_add_compl (s := Set.Iic (a (Fin.last n))) measurableSet_Iic (hf i)
    rw [hn i,Set.compl_Iic,← integral_Ici_eq_integral_Ioi] at h
    dsimp only [B,μ]
    rw [lowerIntervals_last]
    dsimp only [F]
    linarith
  have hBm (i : Fin (n+2)) (j : Fin n) : B i j.castSucc.succ=F i j.succ-F i j.castSucc := by
    have h := intervalIntegral.integral_Iic_sub_Iic
      ((hf i).integrableOn : IntegrableOn (f i) (Set.Iic (a j.castSucc)))
      ((hf i).integrableOn : IntegrableOn (f i) (Set.Iic (a j.succ)))
    rw [intervalIntegral.integral_of_le (ha (Fin.castSucc_le_succ j)),← integral_Icc_eq_integral_Ioc] at h
    simpa only [B,μ,lowerIntervals_middle,F] using h.symm
  have hdet : A.det=B.det := by
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => (1:ℝ))
    · intro i
      exact (hAc i 0).trans (hB0 i).symm
    · intro i j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.succ_last,hAl,hBl,hAc]
        ring
      · have hAm : A i k.castSucc.succ=F i k.succ := by
          change A i k.succ.castSucc=F i k.succ
          exact hAc i k.succ
        rw [hAm,hBm,hAc]
        ring
  calc
    _ = B.det := by
      have hs : {y : Row (n+2) | Interlaces a y}=Set.univ.pi (lowerIntervals a) :=
        Set.ext (fun y => interlaces_iff_mem_lowerIntervals a y)
      rw [hs,volume_pi,Measure.restrict_pi_pi]
      have htranspose (y : Row (n+2)) :
          Matrix.det (fun i j => f i (y j))=Matrix.det (fun i j => f j (y i)) := by
        rw [← Matrix.det_transpose]
        rfl
      simp_rw [htranspose]
      have h := integral_det_rows_general μ (fun j i t => f i t) (fun j i => (hf i).integrableOn)
      exact h.trans (Matrix.det_transpose B)
    _ = A.det := hdet.symm
    _ = _ := det_bordered_ones F

end
end Moments.DeterminantIntegration
