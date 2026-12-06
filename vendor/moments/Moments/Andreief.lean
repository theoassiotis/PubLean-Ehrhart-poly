import Moments.DeterminantIntegration

namespace Moments.DeterminantIntegration
open Matrix Finset MeasureTheory Equiv
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]

 theorem det_columns_general {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ):𝕜)*∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A,Matrix.det_apply']
  rfl

 theorem integrable_det_rows {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Fin n → X → 𝕜) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun x : Fin n → X => Matrix.det (fun i j => f i j (x i))) (Measure.pi μ) := by
  simp only [det_columns_general]
  apply integrable_finsetSum
  intro σ hσ
  exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

 theorem integral_det_rows_general {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → Fin n → X → 𝕜) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ x : Fin n → X, Matrix.det (fun i j => f i j (x i)) ∂Measure.pi μ) =
      Matrix.det (fun i j => ∫ t, f i j t ∂μ i) := by
  classical
  simp only [det_columns_general]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro σ hσ
    rw [integral_const_mul,integral_fintype_prod_eq_prod]
  · intro σ hσ
    exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

/-- Andréief's identity over a genuine product measure, for real or complex
functions. The mixed integrability conditions justify every determinant term. -/
theorem andreief {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f g : Fin n → X → 𝕜)
    (hfg : ∀ i j, Integrable (fun t => f i t*g j t) μ) :
    (∫ x : Fin n → X,
      Matrix.det (fun i j => f j (x i)) * Matrix.det (fun i j => g j (x i))
      ∂Measure.pi (fun _ => μ)) =
      (n.factorial:𝕜)*Matrix.det (fun i j => ∫ t,f i t*g j t ∂μ) := by
  classical
  let G : Matrix (Fin n) (Fin n) 𝕜 := fun i j => ∫ t,f i t*g j t ∂μ
  have hm (σ : Equiv.Perm (Fin n)) (x : Fin n → X) :
      (∏ i,f (σ i) (x i))*Matrix.det (fun i j => g j (x i)) =
        Matrix.det (fun i j => f (σ i) (x i)*g j (x i)) := by
    exact (Matrix.det_mul_column (fun i => f (σ i) (x i)) (fun i j => g j (x i))).symm
  have hi (σ : Equiv.Perm (Fin n)) : Integrable (fun x : Fin n → X =>
      ((Equiv.Perm.sign σ : ℤ):𝕜)*Matrix.det (fun i j => f (σ i) (x i)*g j (x i)))
      (Measure.pi (fun _ => μ)) :=
    (integrable_det_rows (fun _ => μ) (fun i j t => f (σ i) t*g j t) (fun i j => hfg (σ i) j)).const_mul _
  have hex (x : Fin n → X) :
      Matrix.det (fun i j => f j (x i))*Matrix.det (fun i j => g j (x i)) =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ):𝕜)*
          Matrix.det (fun i j => f (σ i) (x i)*g j (x i)) := by
    rw [det_columns_general (fun i j => f j (x i)),sum_mul]
    apply sum_congr rfl
    intro σ hσ
    rw [mul_assoc,hm]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun σ hσ => hi σ)]
  simp only [integral_const_mul]
  have ht (σ : Equiv.Perm (Fin n)) :
      (∫ x : Fin n → X, Matrix.det (fun i j => f (σ i) (x i)*g j (x i)) ∂Measure.pi (fun _ => μ)) =
        ((Equiv.Perm.sign σ : ℤ):𝕜)*G.det := by
    rw [integral_det_rows_general _ _ (fun i j => hfg (σ i) j)]
    exact Matrix.det_permute σ G
  simp_rw [ht]
  have hs (σ : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign σ : ℤ):𝕜)*
      (((Equiv.Perm.sign σ : ℤ):𝕜)*G.det)=G.det := by
    rw [← mul_assoc,← Int.cast_mul]
    simp
  simp only [hs,sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rfl

end
end Moments.DeterminantIntegration
