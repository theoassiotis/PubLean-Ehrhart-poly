import Moments.KernelBoundary

namespace Moments.Hankel
open Matrix Finset
noncomputable section

 theorem pair_sandwich_outer {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (u v w : Fin n → ℂ) :
    u ⬝ᵥ (Q*Matrix.vecMulVec w w*Q) *ᵥ v=
      (u ⬝ᵥ Q *ᵥ w)*(w ⬝ᵥ Q *ᵥ v) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMulVec_mulVec,
    dotProduct_smul,op_smul_eq_smul,smul_eq_mul,Matrix.dotProduct_mulVec]
  simp_rw [Matrix.dotProduct_mulVec]
  ring

 theorem degrees_zero_vector (n : ℕ) : degrees n *ᵥ endpointZero n=0 := by
  ext i
  rw [degrees,Matrix.mulVec_diagonal]
  by_cases hi : i.val=0 <;> simp [endpointZero,hi]

 theorem zero_vector_degrees (n : ℕ) : endpointZero n ᵥ* degrees n=0 := by
  ext i
  rw [degrees,Matrix.vecMul_diagonal]
  by_cases hi : i.val=0 <;> simp [endpointZero,hi]

 theorem gram_boundary_sandwich (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    inverseGram n t*degrees n+degrees n*inverseGram n t+inverseGram n t-
      t • inverseGramRate n t=
        Complex.exp (-t) • (inverseGram n t*
          Matrix.vecMulVec (endpointOne n) (endpointOne n)*inverseGram n t) := by
  let Q := inverseGram n t
  have hHQ := gram_mul_inverseGram n t hd
  have hQH := inverseGram_mul_gram n t hd
  have h1 : Q*(degrees n*gram n t)*Q=Q*degrees n := by
    rw [← Matrix.mul_assoc Q (degrees n),Matrix.mul_assoc (Q*degrees n),hHQ,Matrix.mul_one]
  have h2 : Q*(gram n t*degrees n)*Q=degrees n*Q := by
    rw [← Matrix.mul_assoc Q (gram n t),hQH,Matrix.one_mul]
  have h3 : Q*gram n t*Q=Q := by rw [hQH,Matrix.one_mul]
  have h := congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => Q*C*Q)
    (gram_boundary_degree n t)
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul] at h
  rw [h1,h2,h3] at h
  exact h

/-- The second integration-by-parts identity evaluated at the lower endpoint. -/
theorem kernel_boundary_quadratic (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
    kernel n t 0 0-t*kernelRate n t 0 0=
      Complex.exp (-t)*(kernel n t 0 1)^2 := by
  let v := endpointZero n
  let Q := inverseGram n t
  have h1 : v ⬝ᵥ (Q*degrees n) *ᵥ v=0 := by
    rw [← Matrix.mulVec_mulVec,degrees_zero_vector,Matrix.mulVec_zero,dotProduct_zero]
  have h2 : v ⬝ᵥ (degrees n*Q) *ᵥ v=0 := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,zero_vector_degrees,zero_dotProduct]
  have h := congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => v ⬝ᵥ C *ᵥ v)
    (gram_boundary_sandwich n t hd)
  simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_sub,
    dotProduct_add,dotProduct_smul,smul_eq_mul] at h
  rw [h1,h2,pair_sandwich_outer] at h
  have hs := kernel_symmetric n t 1 0
  simp only [kernel,monomialVector_zero,monomialVector_one] at hs
  rw [hs] at h
  simpa only [kernel,kernelRate,monomialVector_zero,monomialVector_one,zero_add,pow_two] using h

end
end Moments.Hankel
