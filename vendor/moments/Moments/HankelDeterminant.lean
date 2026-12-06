import Moments.Andreief
import Moments.GTVandermonde
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace Moments.Hankel
open Set Finset Matrix MeasureTheory
noncomputable section

/-- The moment entries displayed as g^{(n)}(t) in §4.3. Their derivative
interpretation is proved separately, rather than assumed by the definition. -/
def laplaceMoment (n : ℕ) (t : ℂ) : ℂ :=
  ∫ x : ℝ in Icc 0 1, (-(x:ℂ))^n*Complex.exp (-t*(x:ℂ))

/-- The paper's Hankel determinant, with zero-based row/column indices. -/
def hankelDet (n : ℕ) (t : ℂ) : ℂ :=
  Matrix.det (fun i j : Fin n => laplaceMoment (i.val+j.val) t)

 theorem laplaceMoment_integrable (n : ℕ) (t : ℂ) :
    Integrable (fun x : ℝ => (-(x:ℂ))^n*Complex.exp (-t*(x:ℂ))) (volume.restrict (Icc 0 1)) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact (by fun_prop : Continuous (fun x : ℝ => (-(x:ℂ))^n*Complex.exp (-t*(x:ℂ)))).continuousOn

/-- Negating all Vandermonde variables does not change the squared determinant. -/
theorem vandermonde_neg_sq {n : ℕ} (x : Fin n → ℂ) :
    (Matrix.det (Matrix.vandermonde (fun i => -x i)))^2=
      (Matrix.det (Matrix.vandermonde x))^2 := by
  have he : Matrix.vandermonde (fun i => -x i)=
      (fun i j : Fin n => (-1:ℂ)^j.val*Matrix.vandermonde x i j) := by
    funext i j
    change (-x i)^j.val=(-1:ℂ)^j.val*x i^j.val
    rw [neg_eq_neg_one_mul,mul_pow]
  rw [he]
  have hd : Matrix.det (fun i j : Fin n => (-1:ℂ)^j.val*Matrix.vandermonde x i j)=
      (∏ j : Fin n,(-1:ℂ)^j.val)*(Matrix.vandermonde x).det :=
    Matrix.det_mul_row _ _
  rw [hd]
  have hsign : (∏ j : Fin n,(-1:ℂ)^j.val)^2=1 := by
    rw [← Finset.prod_pow]
    apply prod_eq_one
    intro j hj
    rw [← pow_mul,Nat.mul_comm j.val 2,pow_mul]
    norm_num

  rw [mul_pow,hsign,one_mul]

/-- Andréief applied to the actual exponential moments, with the complete
factor n! and the paper's (-x)^p convention. -/
theorem andreief_hankel (n : ℕ) (t : ℂ) :
    (∫ x : Fin n → ℝ,
      (Matrix.det (Matrix.vandermonde (fun i => (x i:ℂ))))^2 *
        Complex.exp (-t*∑ i,(x i:ℂ))
      ∂Measure.pi (fun _ => volume.restrict (Icc (0:ℝ) 1)))=
      (n.factorial:ℂ)*hankelDet n t := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let f : Fin n → ℝ → ℂ := fun j x => (-(x:ℂ))^j.val
  let g : Fin n → ℝ → ℂ := fun j x => (-(x:ℂ))^j.val*Complex.exp (-t*(x:ℂ))
  have hfg (i j : Fin n) : Integrable (fun x => f i x*g j x) μ := by
    have he : (fun x => f i x*g j x)=
        (fun x : ℝ => (-(x:ℂ))^(i.val+j.val)*Complex.exp (-t*(x:ℂ))) := by
      funext x
      dsimp [f,g]
      rw [← mul_assoc,← pow_add]
    rw [he]
    exact laplaceMoment_integrable _ t
  have hi := DeterminantIntegration.andreief μ f g hfg
  have hmoment (i j : Fin n) : (∫ x,f i x*g j x ∂μ)=laplaceMoment (i.val+j.val) t := by
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [f,g]
    rw [← mul_assoc,← pow_add]
  simp_rw [hmoment] at hi
  change _=(n.factorial:ℂ)*hankelDet n t at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with x
  let V := Matrix.vandermonde (fun i => -(x i:ℂ))
  have hf : (fun i j : Fin n => f j (x i))=V := by funext i j; rfl
  have hg : (fun i j : Fin n => g j (x i))=
      (fun i j : Fin n => Complex.exp (-t*(x i:ℂ))*V i j) := by
    funext i j
    change (-(x i:ℂ))^j.val*Complex.exp (-t*(x i:ℂ))=
      Complex.exp (-t*(x i:ℂ))*(-(x i:ℂ))^j.val
    ring
  rw [hf,hg]
  have hd : Matrix.det (fun i j : Fin n => Complex.exp (-t*(x i:ℂ))*V i j)=
      (∏ i : Fin n,Complex.exp (-t*(x i:ℂ)))*V.det := Matrix.det_mul_column _ _
  rw [hd]
  have hexp : (∏ i : Fin n,Complex.exp (-t*(x i:ℂ)))=Complex.exp (-t*∑ i,(x i:ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
  have hv : V.det^2=(Matrix.det (Matrix.vandermonde (fun i => (x i:ℂ))))^2 :=
    vandermonde_neg_sq _
  rw [hexp]
  calc
    _ = V.det^2*Complex.exp (-t*∑ i,(x i:ℂ)) := by rw [hv]
    _ = _ := by ring

end
end Moments.Hankel
