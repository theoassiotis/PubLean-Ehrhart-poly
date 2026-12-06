import Moments.HankelDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Moments.Hankel
open Set MeasureTheory
noncomputable section

/-- A boundary-vanishing integration-by-parts primitive for the Jacobi weight. -/
def jacobiPrimitive (n : ℕ) (t : ℂ) (x : ℝ) : ℂ :=
  (-(x:ℂ))^(n+1)*(1-(x:ℂ))*Complex.exp (-t*(x:ℂ))

def jacobiMomentCombination (n : ℕ) (t : ℂ) (x : ℝ) : ℂ :=
  ((n:ℂ)+1)*((-(x:ℂ))^n*Complex.exp (-t*(x:ℂ)))+
    (t+(n:ℂ)+2)*((-(x:ℂ))^(n+1)*Complex.exp (-t*(x:ℂ)))+
    t*((-(x:ℂ))^(n+2)*Complex.exp (-t*(x:ℂ)))

 theorem jacobiPrimitive_hasDerivAt (n : ℕ) (t : ℂ) (x : ℝ) :
    HasDerivAt (jacobiPrimitive n t) (-jacobiMomentCombination n t x) x := by
  have hx : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h := (((hx.neg.pow (n+1)).mul ((hasDerivAt_const x (1:ℂ)).sub hx)).mul
    ((hx.const_mul (-t)).cexp))
  change HasDerivAt (fun y : ℝ => (-(y:ℂ))^(n+1)*(1-(y:ℂ))*Complex.exp (-t*(y:ℂ)))
    (-jacobiMomentCombination n t x) x
  convert h using 1 <;> first
  | rfl
  | (simp only [jacobiMomentCombination,Function.comp_def,Pi.mul_apply,Pi.pow_apply,
      Pi.sub_apply,Pi.neg_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring)

/-- All moment entries satisfy the shifted Kummer recurrence coming from the
actual [0,1] exponential weight. This is the analytic seed for the Painlevé
Hankel identities, and it holds for every complex parameter. -/
theorem laplaceMoment_recurrence (n : ℕ) (t : ℂ) :
    t*laplaceMoment (n+2) t+(t+(n:ℂ)+2)*laplaceMoment (n+1) t+
      ((n:ℂ)+1)*laplaceMoment n t=0 := by
  have hQ : Continuous (jacobiMomentCombination n t) := by
    unfold jacobiMomentCombination
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => jacobiPrimitive_hasDerivAt n t x) (hQ.neg.intervalIntegrable 0 1)
  have hend : jacobiPrimitive n t 1-jacobiPrimitive n t 0=0 := by
    simp [jacobiPrimitive]
  rw [hend,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ← integral_Icc_eq_integral_Ioc] at hftc
  have hzero : (∫ x : ℝ in Icc 0 1,jacobiMomentCombination n t x)=0 := by
    rw [integral_neg] at hftc
    exact neg_eq_zero.mp hftc
  have h0 := (laplaceMoment_integrable n t).const_mul ((n:ℂ)+1)
  have h1 := (laplaceMoment_integrable (n+1) t).const_mul (t+(n:ℂ)+2)
  have h2 := (laplaceMoment_integrable (n+2) t).const_mul t
  have he : (∫ x : ℝ in Icc 0 1,jacobiMomentCombination n t x)=
      ((n:ℂ)+1)*laplaceMoment n t+(t+(n:ℂ)+2)*laplaceMoment (n+1) t+
        t*laplaceMoment (n+2) t := by
    unfold jacobiMomentCombination
    have ha := integral_add (h0.add h1) h2
    have hb := integral_add h0 h1
    simp only [Pi.add_apply] at ha hb
    rw [ha,hb,
      integral_const_mul,integral_const_mul,integral_const_mul]
    rfl
  rw [he] at hzero
  linear_combination hzero

/-- The scalar seed satisfies its actual second-order Kummer equation. -/
theorem g_kummer (t : ℂ) :
    t*iteratedDeriv 2 g t+(t+2)*deriv g t+g t=0 := by
  have h := laplaceMoment_recurrence 0 t
  have hg : deriv g t=laplaceMoment 1 t := (laplaceMoment_hasDerivAt 0 t).deriv
  rw [iteratedDeriv_g,hg]
  simpa [g] using h

end
end Moments.Hankel
