import Moments.HankelRealNonzero
import Moments.Section4Fourier

namespace Moments.Hankel
open Finset
noncomputable section

/-- Paper indices are i+1,j+1; its derivative order i+j-2 is our i+j. -/
theorem paper_hankel_order (i j : ℕ) : (i+1)+(j+1)-2=i+j := by omega

 theorem hankelDet_paper_matrix (n : ℕ) (t : ℂ) :
    hankelDet n t=Matrix.det (fun i j : Fin n =>
      iteratedDeriv ((i.val+1)+(j.val+1)-2) g t) := by
  simp_rw [paper_hankel_order]
  exact hankelDet_eq_derivatives n t

 theorem sigma_eq_logDeriv (n : ℕ) (t : ℂ) :
    sigma n t=t*logDeriv (hankelDet n) t+(n:ℂ)^2 := by
  simp only [sigma,logDeriv,Pi.div_apply,mul_div_assoc]

 theorem sigma_initial (n : ℕ) : sigma n 0=(n:ℂ)^2 := by simp [sigma]

/-- The regular initial derivative follows from the proved equation and the
nonvanishing of the actual moment determinant at zero. -/
theorem sigma_initial_deriv (r : ℕ) : deriv (sigma (r+1)) 0= -((r+1:ℕ):ℂ)/2 := by
  have hd : hankelDet (r+1) 0≠0 := by simpa using hankelDet_real_ne_zero (r+1) 0
  have h := hankel_painleve r 0 hd
  rw [sigma_initial] at h
  simp only [zero_mul,sub_zero,sub_self,mul_zero] at h
  have hz : (((r+1:ℕ):ℂ)^2+2*((r+1:ℕ):ℂ)*deriv (sigma (r+1)) 0)=0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    simpa using h.symm
  have hn : ((r+1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  apply (mul_left_cancel₀ hn)
  linear_combination hz/2

example : sigma 2 0=4 := by rw [sigma_initial]; norm_num
example : deriv (sigma 2) 0= -1 := by simpa using sigma_initial_deriv 1

end
end Moments.Hankel

namespace Moments.ContinuousGT
open Finset
noncomputable section

/-- The source's integer Barnes G value: 0!=1 removes the extra zero-based
factor from our product. -/
theorem gtNormalizer_factorials (r : ℕ) :
    gtNormalizer (r+1)=∏ j : Fin r,((j.val+1).factorial:ℝ) := by
  unfold gtNormalizer
  rw [Fin.prod_univ_succ]
  simp

 theorem paper_barnes_normalizer (β : ℕ) (hβ : 0<β) :
    gtNormalizer (2*β)=∏ j : Fin (2*β-1),((j.val+1).factorial:ℝ) := by
  have h : 2*β-1+1=2*β := by omega
  simpa only [h] using gtNormalizer_factorials (2*β-1)

end
end Moments.ContinuousGT
