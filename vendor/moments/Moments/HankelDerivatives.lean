import Moments.HankelDeterminant
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Moments.Hankel
open Set Finset MeasureTheory Metric
noncomputable section

/-- A uniform local bound on every differentiated moment integrand over [0,1]. -/
theorem momentIntegrand_bound (n : ℕ) (t z : ℂ) (hz : z∈ball t 1)
    (x : ℝ) (hx : x∈Set.Icc 0 1) :
    ‖(-(x:ℂ))^n*Complex.exp (-z*(x:ℂ))‖≤Real.exp (‖t‖+1) := by
  have hnorm : ‖z‖≤‖t‖+1 := by
    have h := norm_add_le (z-t) t
    rw [sub_add_cancel] at h
    have hdist : ‖z-t‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    linarith
  have hre : (-z*(x:ℂ)).re≤‖t‖+1 := by
    calc
      _ ≤ ‖-z*(x:ℂ)‖ := Complex.re_le_norm _
      _ = ‖z‖*x := by simp [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
      _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) hx.2
      _ ≤ ‖t‖+1 := hnorm
  have hp : x^n≤1 := pow_le_one₀ hx.1 hx.2
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1,Complex.norm_exp]
  calc
    _ ≤ 1*Real.exp (-z*(x:ℂ)).re := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ ≤ _ := by simpa only [one_mul] using Real.exp_le_exp.mpr hre

/-- Differentiating a moment inserts one additional factor -x. -/
theorem momentIntegrand_hasDerivAt (n : ℕ) (t : ℂ) (x : ℝ) :
    HasDerivAt (fun z : ℂ => (-(x:ℂ))^n*Complex.exp (-z*(x:ℂ)))
      ((-(x:ℂ))^(n+1)*Complex.exp (-t*(x:ℂ))) t := by
  have h := (Complex.hasDerivAt_exp (-t*(x:ℂ))).comp t
    ((hasDerivAt_id t).neg.mul_const (x:ℂ))
  have hc := h.const_mul ((-(x:ℂ))^n)
  convert hc using 1 <;> simp only [Function.comp_def,Pi.neg_apply,id_eq,pow_succ] <;> ring

/-- The integral defining every Hankel entry is differentiable over ℂ, with
an explicit integrable dominating function on a neighborhood of each point. -/
theorem laplaceMoment_hasDerivAt (n : ℕ) (t : ℂ) :
    HasDerivAt (laplaceMoment n) (laplaceMoment (n+1) t) t := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun z : ℂ => fun x : ℝ => (-(x:ℂ))^n*Complex.exp (-z*(x:ℂ)))
    (F' := fun z : ℂ => fun x : ℝ => (-(x:ℂ))^(n+1)*Complex.exp (-z*(x:ℂ)))
    (bound := fun _ : ℝ => Real.exp (‖t‖+1))
    (ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall (fun z => (laplaceMoment_integrable n z).aestronglyMeasurable))
    (laplaceMoment_integrable n t)
    (laplaceMoment_integrable (n+1) t).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx z hz
      exact momentIntegrand_bound (n+1) t z hz x hx)
    (integrable_const _)
    (Filter.Eventually.of_forall (fun x z hz => momentIntegrand_hasDerivAt n z x))
  exact h.2

/-- The scalar g in the paper is the zeroth exponential moment. -/
def g : ℂ → ℂ := laplaceMoment 0

/-- The displayed notation g^{(n)} is now proved to be its actual n-th complex
derivative, for every n and every parameter value. -/
theorem iteratedDeriv_g (n : ℕ) : iteratedDeriv n g=laplaceMoment n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    exact (laplaceMoment_hasDerivAt n t).deriv

 theorem hankelDet_eq_derivatives (n : ℕ) (t : ℂ) :
    hankelDet n t=Matrix.det (fun i j : Fin n => iteratedDeriv (i.val+j.val) g t) := by
  unfold hankelDet
  congr 1
  funext i j
  exact (congrFun (iteratedDeriv_g (i.val+j.val)) t).symm

end
end Moments.Hankel
