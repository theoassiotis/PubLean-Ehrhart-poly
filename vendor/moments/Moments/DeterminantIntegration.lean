import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Moments.DeterminantIntegration
open Matrix Finset MeasureTheory Equiv
noncomputable section

theorem det_columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ)*∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A,Matrix.det_apply']
  rfl

/-- Integrate each row independently. The entrywise integrability hypotheses
justify the finite determinant expansion and finite-product Fubini. -/
theorem integral_det_rows {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Fin n → X → ℝ) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ x : Fin n → X, Matrix.det (fun i j => f i j (x i)) ∂Measure.pi μ) =
      Matrix.det (fun i j => ∫ t, f i j t ∂μ i) := by
  classical
  simp only [det_columns]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro σ hσ
    rw [integral_const_mul]
    have he : (∫ x : Fin n → X, ∏ i, f i (σ i) (x i) ∂Measure.pi μ) =
        ∏ i, ∫ t, f i (σ i) t ∂μ i := integral_fintype_prod_eq_prod _
    rw [← he]
  · intro σ hσ
    exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

end
end Moments.DeterminantIntegration
