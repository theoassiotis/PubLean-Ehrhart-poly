import Moments.KernelQuadratic
import Moments.KernelDisplacement

namespace Moments.Hankel
open Matrix Finset Filter
open scoped Topology
noncomputable section

 def endpointA (n : ℕ) (t : ℂ) : ℂ := kernel n t 0 0
 def endpointB (n : ℕ) (t : ℂ) : ℂ := Complex.exp (-t)*kernel n t 1 1
 def endpointC (n : ℕ) (t : ℂ) : ℂ := Complex.exp (-t/2)*kernel n t 0 1
 def endpointARate (n : ℕ) (t : ℂ) : ℂ := kernelRate n t 0 0
 def endpointBRate (n : ℕ) (t : ℂ) : ℂ := -endpointB n t+Complex.exp (-t)*kernelRate n t 1 1
 def endpointCRate (n : ℕ) (t : ℂ) : ℂ := -endpointC n t/2+Complex.exp (-t/2)*kernelRate n t 0 1

 theorem hankelDet_nonzero_near (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    ∀ᶠ z in 𝓝 t,hankelDet n z≠0 :=
  (hankelDet_hasDerivAt_trace n t hd).continuousAt.eventually_ne hd

 theorem endpointA_hasDerivAt (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    HasDerivAt (endpointA n) (endpointARate n t) t := kernel_hasDerivAt n t 0 0 hd

 theorem endpointB_hasDerivAt (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    HasDerivAt (endpointB n) (endpointBRate n t) t := by
  have h := ((hasDerivAt_id t).neg.cexp).mul (kernel_hasDerivAt n t 1 1 hd)
  convert h using 1 <;> first
  | rfl
  | (simp only [endpointBRate,endpointB,Pi.neg_apply,id_eq,neg_mul]; ring)

 theorem endpointC_hasDerivAt (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    HasDerivAt (endpointC n) (endpointCRate n t) t := by
  have he : HasDerivAt (fun z : ℂ => Complex.exp (-z/2)) (-Complex.exp (-t/2)/2) t := by
    convert ((hasDerivAt_id t).neg.div_const 2).cexp using 1 <;> first |rfl |(simp only [Pi.neg_apply,id_eq]; ring)
  convert he.mul (kernel_hasDerivAt n t 0 1 hd) using 1 <;> first
  | rfl
  | (simp only [endpointCRate,endpointC]; ring)

 theorem matrixProduct_entry_differentiableAt {n : ℕ}
    (A B : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hA : ∀ i j,DifferentiableAt ℂ (fun z => A z i j) t)
    (hB : ∀ i j,DifferentiableAt ℂ (fun z => B z i j) t) (i j : Fin n) :
    DifferentiableAt ℂ (fun z => (A z*B z) i j) t := by
  convert DifferentiableAt.sum (u:=univ) (fun k _ => (hA i k).mul (hB k j)) using 1
  funext z
  simp only [Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]

 theorem kernelRate_differentiableAt (n : ℕ) (t x y : ℂ) (hd : hankelDet n t≠0) :
    DifferentiableAt ℂ (fun z => kernelRate n z x y) t := by
  have hQ (i j : Fin n) := (inverseGram_entry_hasDerivAt n t hd i j).differentiableAt
  have hM (i j : Fin n) : DifferentiableAt ℂ (fun z => shiftedGram n z i j) t :=
    (positiveMoment_hasDerivAt _ t).differentiableAt
  have hQM := matrixProduct_entry_differentiableAt (inverseGram n) (shiftedGram n) t hQ hM
  have hR := matrixProduct_entry_differentiableAt
    (fun z => inverseGram n z*shiftedGram n z) (inverseGram n) t hQM hQ
  convert DifferentiableAt.sum (u:=univ) (fun i _ =>
      (DifferentiableAt.sum (u:=univ) (fun j _ =>
        (hR i j).mul_const (monomialVector n y j))).const_mul (monomialVector n x i)) using 1
  funext z
  simp only [kernelRate,inverseGramRate,dotProduct,Matrix.mulVec,Finset.sum_apply,Pi.mul_apply]

 theorem endpointBRate_differentiableAt (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    DifferentiableAt ℂ (endpointBRate n) t :=
  (endpointB_hasDerivAt n t hd).differentiableAt.neg.add
    (((hasDerivAt_id t).neg.cexp).differentiableAt.mul (kernelRate_differentiableAt n t 1 1 hd))

 theorem endpoint_rates_difference (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    endpointARate n t-endpointBRate n t=(n:ℂ) := by
  have h := (endpointA_hasDerivAt n t hd).sub (endpointB_hasDerivAt n t hd)
  have hc : HasDerivAt (fun z => endpointA n z-endpointB n z) (n:ℂ) t := by
    have hc0 : HasDerivAt (fun z : ℂ => (n:ℂ)*z) (n:ℂ) t := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul (n:ℂ)
    apply hc0.congr_of_eventuallyEq
    filter_upwards [hankelDet_nonzero_near n t hd] with z hz
    exact kernel_boundary_difference n z hz
  exact h.unique hc

 theorem exp_half_sq (t : ℂ) : (Complex.exp (-t/2))^2=Complex.exp (-t) := by
  rw [pow_two,← Complex.exp_add]
  congr 1
  ring

 theorem endpoint_quadratic (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    (endpointC n t)^2=endpointB n t-t*endpointBRate n t := by
  have h := kernel_boundary_quadratic n t hd
  have hab := kernel_boundary_difference n t hd
  have hrate := endpoint_rates_difference n t hd
  unfold endpointC
  rw [mul_pow,exp_half_sq]
  change endpointA n t-t*endpointARate n t=_ at h
  change endpointA n t-endpointB n t=_ at hab
  linear_combination -h+hab-t*hrate

end
end Moments.Hankel
