import Moments.GramKernel

namespace Moments.Hankel
open Matrix Finset
noncomputable section

 theorem trace_outer_mul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    (Matrix.vecMulVec u v*Q).trace=v ⬝ᵥ Q *ᵥ u := by
   rw [Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,dotProduct_comm,Matrix.dotProduct_mulVec]

 theorem kernel_boundary_difference (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    kernel n t 0 0-Complex.exp (-t)*kernel n t 1 1=(n:ℂ)*t := by
  let Q := inverseGram n t
  have hHQ := gram_mul_inverseGram n t hd
  have hQH := inverseGram_mul_gram n t hd
  have h1 : (lowering n*gram n t*Q).trace=0 := by
    rw [Matrix.mul_assoc,hHQ,Matrix.mul_one,lowering_trace]
  have h2 : (gram n t*(lowering n).transpose*Q).trace=0 := by
    rw [Matrix.trace_mul_cycle,hQH,Matrix.one_mul,Matrix.trace_transpose,lowering_trace]
  have h := congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => (C*Q).trace)
    (gram_boundary_derivative n t)
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at h
  rw [h1,h2,hHQ,Matrix.trace_one,trace_outer_mul,trace_outer_mul] at h
  change _=Complex.exp (-t)*(endpointOne n ⬝ᵥ Q *ᵥ endpointOne n)-
    (endpointZero n ⬝ᵥ Q *ᵥ endpointZero n) at h
  simp only [kernel,monomialVector_zero,monomialVector_one]
  simp only [Fintype.card_fin] at h
  linear_combination h

 theorem kernel_boundary_trace (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    Complex.exp (-t)*kernel n t 1 1=(n:ℂ)^2-t*(shiftedGram n t*inverseGram n t).trace := by
  let Q := inverseGram n t
  have hHQ := gram_mul_inverseGram n t hd
  have hQH := inverseGram_mul_gram n t hd
  have h1 : (degrees n*gram n t*Q).trace=(degrees n).trace := by
    rw [Matrix.mul_assoc,hHQ,Matrix.mul_one]
  have h2 : (gram n t*degrees n*Q).trace=(degrees n).trace := by
    rw [Matrix.trace_mul_cycle,hQH,Matrix.one_mul]
  have h := congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => (C*Q).trace)
    (gram_boundary_degree n t)
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at h
  rw [h1,h2,hHQ,Matrix.trace_one,trace_outer_mul] at h
  change _=Complex.exp (-t)*(endpointOne n ⬝ᵥ Q *ᵥ endpointOne n) at h
  simp only [kernel,monomialVector_one]
  simp only [Fintype.card_fin] at h
  linear_combination (degrees_trace n)-h

 theorem hankelDet_hasDerivAt_trace (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    HasDerivAt (hankelDet n) (-(shiftedGram n t*inverseGram n t).trace*hankelDet n t) t := by
  have h := MatrixCalculus.hasDerivAt_det_trace (gram n) (-shiftedGram n t)
    (inverseGram n t) t (gram_entry_hasDerivAt n t) (inverseGram_mul_gram n t hd)
  simpa only [gram_det,Matrix.neg_mul,Matrix.trace_neg] using h

 def sigma (n : ℕ) (t : ℂ) : ℂ := t*deriv (hankelDet n) t/hankelDet n t+(n:ℂ)^2

/-- The paper's logarithmic derivative is the endpoint resolvent. This form
is branch-independent on the nonzero determinant locus. -/
theorem sigma_eq_endpoint (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    sigma n t=Complex.exp (-t)*kernel n t 1 1 := by
  unfold sigma
  rw [(hankelDet_hasDerivAt_trace n t hd).deriv,kernel_boundary_trace n t hd]
  field_simp
  ring

end
end Moments.Hankel
