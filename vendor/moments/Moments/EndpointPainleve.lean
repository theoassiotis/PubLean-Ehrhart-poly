import Moments.EndpointCalculus
import Moments.PainleveAlgebra

namespace Moments.Hankel
open Matrix Finset Filter
open scoped Topology
noncomputable section

 theorem endpoint_rank_identity (r : ℕ) (t : ℂ) (hd : hankelDet (r+1) t≠0) :
    4*(endpointCRate (r+1) t)^2=(endpointC (r+1) t)^2+
      4*endpointARate (r+1) t*endpointBRate (r+1) t := by
  have hr := kernel_displacement_rank_one r t hd
  rw [kernel_symmetric (r+1) t 1 0,kernelRate_symmetric (r+1) t 1 0] at hr
  unfold endpointCRate endpointC endpointARate endpointBRate endpointB
  linear_combination -4*Complex.exp (-t)*hr+
    (4*(kernelRate (r+1) t 0 1)^2-4*kernel (r+1) t 0 1*kernelRate (r+1) t 0 1)*
      (exp_half_sq t)

 theorem endpoint_quadratic_derivative (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    2*endpointC n t*endpointCRate n t= -t*deriv (endpointBRate n) t := by
  have hc : HasDerivAt (fun z => (endpointC n z)^2)
      (2*endpointC n t*endpointCRate n t) t := by
    convert (endpointC_hasDerivAt n t hd).pow 2 using 1 <;> first |rfl |norm_num
  have hb0 := (endpointB_hasDerivAt n t hd).sub
    ((hasDerivAt_id t).mul (endpointBRate_differentiableAt n t hd).hasDerivAt)
  have hb : HasDerivAt (fun z => endpointB n z-z*endpointBRate n z)
      (-t*deriv (endpointBRate n) t) t := by
    convert hb0 using 1 <;> first |rfl |(simp only [id_eq];ring)
  have he : HasDerivAt (fun z => (endpointC n z)^2)
      (-t*deriv (endpointBRate n) t) t := by
    apply hb.congr_of_eventuallyEq
    filter_upwards [hankelDet_nonzero_near n t hd] with z hz
    exact endpoint_quadratic n z hz
  exact hc.unique he

 theorem endpoint_painleve (r : ℕ) (t : ℂ) (hd : hankelDet (r+1) t≠0) :
    (t*deriv (endpointBRate (r+1)) t)^2=
      (endpointB (r+1) t+(2*((r+1:ℕ):ℂ)-t)*endpointBRate (r+1) t)^2-
        4*(endpointBRate (r+1) t)^2*
          ((((r+1:ℕ):ℂ))^2-endpointB (r+1) t+t*endpointBRate (r+1) t) := by
  apply painleve_sigma_elimination _ _ _ _ _ (endpointC (r+1) t) (endpointCRate (r+1) t)
    (endpoint_quadratic _ t hd) (endpoint_quadratic_derivative _ t hd)
  have hr := endpoint_rank_identity r t hd
  have ha := endpoint_rates_difference (r+1) t hd
  linear_combination hr+4*endpointBRate (r+1) t*ha

 theorem sigma_hasDerivAt (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    HasDerivAt (sigma n) (endpointBRate n t) t := by
  apply (endpointB_hasDerivAt n t hd).congr_of_eventuallyEq
  filter_upwards [hankelDet_nonzero_near n t hd] with z hz
  exact sigma_eq_endpoint n z hz

 theorem sigma_second_derivative (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    deriv (deriv (sigma n)) t=deriv (endpointBRate n) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hankelDet_nonzero_near n t hd] with z hz
  exact (sigma_hasDerivAt n z hz).deriv

/-- The sigma form of Painlevé V for the actual Hankel determinant, on its
natural nonzero determinant domain. Both primes are actual complex derivatives. -/
theorem hankel_painleve (r : ℕ) (t : ℂ) (hd : hankelDet (r+1) t≠0) :
    (t*deriv (deriv (sigma (r+1))) t)^2=
      (sigma (r+1) t+(2*((r+1:ℕ):ℂ)-t)*deriv (sigma (r+1)) t)^2-
        4*(deriv (sigma (r+1)) t)^2*
          ((((r+1:ℕ):ℂ))^2-sigma (r+1) t+t*deriv (sigma (r+1)) t) := by
  rw [sigma_second_derivative _ t hd,(sigma_hasDerivAt _ t hd).deriv,sigma_eq_endpoint _ t hd]
  exact endpoint_painleve r t hd

/-- The equation displayed in §4.3, with n=2β and 2n=4β. -/
theorem section4_painleve (β : ℕ) (hβ : 0<β) (t : ℂ) (hd : hankelDet (2*β) t≠0) :
    (t*deriv (deriv (sigma (2*β))) t)^2=
      (sigma (2*β) t+(4*(β:ℂ)-t)*deriv (sigma (2*β)) t)^2-
        4*(deriv (sigma (2*β)) t)^2*
          ((2*(β:ℂ))^2-sigma (2*β) t+t*deriv (sigma (2*β)) t) := by
  have hn : 2*β-1+1=2*β := by omega
  have h := hankel_painleve (2*β-1) t (by rwa [hn])
  rw [hn] at h
  push_cast at h
  convert h using 1 <;> ring

end
end Moments.Hankel
