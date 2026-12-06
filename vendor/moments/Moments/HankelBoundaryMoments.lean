import Moments.HankelMomentRecurrence

namespace Moments.Hankel
open Set MeasureTheory
noncomputable section

 theorem exponential_weight_hasDerivAt (t : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (-t*(y:ℂ)))
      ((-t)*Complex.exp (-t*(x:ℂ))) x := by
  have hx : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  convert (hx.const_mul (-t)).cexp using 1 <;> ring

/-- The zeroth exponential moment has its actual closed form after clearing
the removable singularity at t=0. -/
theorem parameter_mul_moment_zero (t : ℂ) :
    t*laplaceMoment 0 t=1-Complex.exp (-t) := by
  have hp : Continuous (fun x : ℝ => (-t)*Complex.exp (-t*(x:ℂ))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => exponential_weight_hasDerivAt t x) (hp.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Icc_eq_integral_Ioc,
    integral_const_mul] at h
  have hg : laplaceMoment 0 t=∫ x : ℝ in Icc 0 1,Complex.exp (-t*(x:ℂ)) := by
    simp only [laplaceMoment,pow_zero,one_mul]
  rw [← hg] at h
  norm_num at h
  linear_combination -h

 theorem power_weight_hasDerivAt (p : ℕ) (t : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (-(y:ℂ))^(p+1)*Complex.exp (-t*(y:ℂ)))
      (-(((p:ℂ)+1)*((-(x:ℂ))^p*Complex.exp (-t*(x:ℂ)))+
        t*((-(x:ℂ))^(p+1)*Complex.exp (-t*(x:ℂ))))) x := by
  have hx : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h := (hx.neg.pow (p+1)).mul ((hx.const_mul (-t)).cexp)
  convert h using 1 <;> first
  | rfl
  | (simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Nat.add_sub_cancel,
      Nat.cast_add,Nat.cast_one,pow_succ]; ring)

/-- Integration by parts gives the boundary recurrence used to control the
Hankel entries on the Fourier line. -/
theorem parameter_mul_moment_succ (p : ℕ) (t : ℂ) :
    t*laplaceMoment (p+1) t+((p:ℂ)+1)*laplaceMoment p t+
      (-1:ℂ)^(p+1)*Complex.exp (-t)=0 := by
  let Q : ℝ → ℂ := fun x => ((p:ℂ)+1)*((-(x:ℂ))^p*Complex.exp (-t*(x:ℂ)))+
    t*((-(x:ℂ))^(p+1)*Complex.exp (-t*(x:ℂ)))
  have hQ : Continuous Q := by dsimp [Q]; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => power_weight_hasDerivAt p t x) (hQ.neg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Icc_eq_integral_Ioc,integral_neg] at h
  have h0 := (laplaceMoment_integrable p t).const_mul ((p:ℂ)+1)
  have h1 := (laplaceMoment_integrable (p+1) t).const_mul t
  have hi : (∫ x : ℝ in Icc 0 1,Q x)=((p:ℂ)+1)*laplaceMoment p t+t*laplaceMoment (p+1) t := by
    dsimp only [Q]
    have ha := integral_add h0 h1
    rw [ha,integral_const_mul,integral_const_mul]
    rfl
  change -(∫ x : ℝ in Icc 0 1,Q x)=_ at h
  rw [hi] at h
  norm_num at h
  linear_combination -h

end
end Moments.Hankel
