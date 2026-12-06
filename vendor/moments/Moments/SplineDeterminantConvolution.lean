import Moments.InterlacingKernelIntegral
import Moments.KnotWindows

namespace Moments.Splines
open Matrix MeasureTheory ContinuousGT
noncomputable section

/-- The complete analytic induction step for equation (9), with the degree
and endpoint-width factors proved exactly. -/
theorem splineDeterminant_convolution {q n d : ℕ} (z : Fin q → ℝ) (hz : StrictMono z)
    (h : (n+1)+(d+2)≤q) (a : Row (n+1)) (ha : Monotone a) :
    (∫ y : Row (n+2) in {y | Interlaces a y},
      Matrix.det (fun i j : Fin (n+2) => splineOn d (knotWindow z i.val (d+2)) (y j))) =
      (∏ i : Fin (n+1),
        (z ⟨i.val+(d+2),by have := i.isLt; omega⟩-z ⟨i.val,by have := i.isLt; omega⟩)/(d+2:ℝ))*
        Matrix.det (fun i j : Fin (n+1) => splineOn (d+1) (knotWindow z i.val (d+3)) (a j)) := by
  let f (i : Fin (n+2)) := splineOn d (knotWindow z i.val (d+2))
  have hf (i : Fin (n+2)) : Integrable (f i) volume :=
    splineOn_integrable d _ (card_knotWindow z hz.injective i.val (d+2) (by have := i.isLt; omega))
  have hn (i : Fin (n+2)) : (∫ t : ℝ,f i t)=1 :=
    integral_splineOn d _ (card_knotWindow z hz.injective i.val (d+2) (by have := i.isLt; omega))
  rw [DeterminantIntegration.integral_det_above_row a ha f hf hn]
  have he : (fun i j : Fin (n+1) =>
        (∫ t : ℝ in Set.Iic (a j),f i.castSucc t)-
          (∫ t : ℝ in Set.Iic (a j),f i.succ t)) =
      Matrix.of (fun i j : Fin (n+1) =>
        ((z ⟨i.val+(d+2),by have := i.isLt; omega⟩-z ⟨i.val,by have := i.isLt; omega⟩)/(d+2:ℝ))*
          splineOn (d+1) (knotWindow z i.val (d+3)) (a j)) := by
    funext i j
    simpa only [f,Fin.val_castSucc,Fin.val_succ,Matrix.of_apply] using
      knotWindow_cdf_difference z hz i.val d (by have := i.isLt; omega) (a j)
  rw [he,Matrix.det_mul_column]

end
end Moments.Splines
