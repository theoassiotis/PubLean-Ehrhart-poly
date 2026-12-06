import Moments.GramBoundaryIdentities
import Moments.MatrixInverseDifferentiation

namespace Moments.Hankel
open Matrix Finset
noncomputable section

 def monomialVector (n : ℕ) (x : ℂ) : Fin n → ℂ := fun i => x^i.val
 def inverseGram (n : ℕ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ := (gram n t)⁻¹
 def inverseGramRate (n : ℕ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
   inverseGram n t*shiftedGram n t*inverseGram n t
 def kernel (n : ℕ) (t x y : ℂ) : ℂ :=
   monomialVector n x ⬝ᵥ inverseGram n t *ᵥ monomialVector n y
 def kernelRate (n : ℕ) (t x y : ℂ) : ℂ :=
   monomialVector n x ⬝ᵥ inverseGramRate n t *ᵥ monomialVector n y

 theorem monomialVector_zero (n : ℕ) : monomialVector n 0=endpointZero n := by
   funext i
   by_cases hi : i.val=0
   · simp [monomialVector,endpointZero,hi]
   · simp [monomialVector,endpointZero,hi,zero_pow hi]

 theorem monomialVector_one (n : ℕ) : monomialVector n 1=endpointOne n := by
   funext i
   simp [monomialVector,endpointOne]

 theorem inverseGram_symmetric (n : ℕ) (t : ℂ) : (inverseGram n t).IsSymm :=
   (gram_symmetric n t).inv

 theorem inverseGram_mul_gram (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
     inverseGram n t*gram n t=1 := by
   exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rwa [gram_det]))

 theorem gram_mul_inverseGram (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0) :
     gram n t*inverseGram n t=1 := by
   exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rwa [gram_det]))

 theorem kernel_symmetric (n : ℕ) (t x y : ℂ) : kernel n t x y=kernel n t y x := by
   unfold kernel
   rw [Matrix.dotProduct_mulVec,dotProduct_comm]
   have he : monomialVector n x ᵥ* inverseGram n t=inverseGram n t *ᵥ monomialVector n x := by
     rw [← Matrix.vecMul_transpose,inverseGram_symmetric]
   rw [he]

 theorem inverseGram_entry_hasDerivAt (n : ℕ) (t : ℂ) (hd : hankelDet n t≠0)
     (i j : Fin n) :
     HasDerivAt (fun z => inverseGram n z i j) (inverseGramRate n t i j) t := by
   have h := MatrixCalculus.hasDerivAt_inv_entry (gram n) (-shiftedGram n t) t
     (gram_entry_hasDerivAt n t) (by rwa [gram_det]) i j
   simpa only [inverseGram,inverseGramRate,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply,neg_neg] using h

 theorem kernel_hasDerivAt (n : ℕ) (t x y : ℂ) (hd : hankelDet n t≠0) :
     HasDerivAt (fun z => kernel n z x y) (kernelRate n t x y) t := by
   have h := HasDerivAt.fun_sum (u:=univ) (fun i _ =>
     (HasDerivAt.fun_sum (u:=univ) (fun j _ =>
       ((inverseGram_entry_hasDerivAt n t hd i j).mul_const (monomialVector n y j)))).const_mul
       (monomialVector n x i))
   simpa only [kernel,kernelRate,dotProduct,Matrix.mulVec] using h

 theorem kernelRate_symmetric (n : ℕ) (t x y : ℂ) :
     kernelRate n t x y=kernelRate n t y x := by
   have hM : (shiftedGram n t).IsSymm := by
     apply Matrix.IsSymm.ext
     intro i j
     simp [shiftedGram,Nat.add_comm]
   have hQ := inverseGram_symmetric n t
   have hR : (inverseGramRate n t).IsSymm := by
     unfold inverseGramRate
     rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,hQ,hM,Matrix.mul_assoc]
   unfold kernelRate
   rw [Matrix.dotProduct_mulVec,dotProduct_comm]
   have he : monomialVector n x ᵥ* inverseGramRate n t=inverseGramRate n t *ᵥ monomialVector n x := by
     rw [← Matrix.vecMul_transpose,hR]
   rw [he]

end
end Moments.Hankel
