import Moments.GramKernel

namespace Moments.Hankel
open Matrix Finset
noncomputable section

 def kernelResidual (n : ℕ) (t x : ℂ) : Fin n → ℂ :=
   x • monomialVector n x-monomialVector n x ᵥ* (inverseGram n t*shiftedGram n t)

 theorem kernelResidual_vanish (n : ℕ) (t x : ℂ) (hd : hankelDet n t≠0)
     (j : Fin n) (hj : j.val+1<n) : kernelResidual n t x j=0 := by
   let s : Fin n := ⟨j.val+1,hj⟩
   have hcol (i : Fin n) : (inverseGram n t*shiftedGram n t) i j=
       (inverseGram n t*gram n t) i s := by
     rfl
   have he : (monomialVector n x ᵥ* (inverseGram n t*shiftedGram n t)) j=
       (monomialVector n x ᵥ* (inverseGram n t*gram n t)) s := by
     simp only [Matrix.vecMul,dotProduct]
     apply sum_congr rfl
     intro i hi
     rw [hcol]
   rw [inverseGram_mul_gram n t hd,Matrix.vecMul_one] at he
   change x*monomialVector n x j-_=0
   rw [he]
   simp only [monomialVector,s,pow_succ]
   ring

 theorem kernel_displacement_residual (n : ℕ) (t x y : ℂ) :
     x*kernel n t x y-kernelRate n t x y=
       kernelResidual n t x ⬝ᵥ inverseGram n t *ᵥ monomialVector n y := by
   unfold kernelResidual
   rw [sub_dotProduct,smul_dotProduct]
   unfold kernel kernelRate inverseGramRate
   rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
   rfl

 theorem kernel_displacement_factor (r : ℕ) (t x y : ℂ) (hd : hankelDet (r+1) t≠0) :
     x*kernel (r+1) t x y-kernelRate (r+1) t x y=
       kernelResidual (r+1) t x (Fin.last r)*
         (inverseGram (r+1) t *ᵥ monomialVector (r+1) y) (Fin.last r) := by
   rw [kernel_displacement_residual]
   apply sum_eq_single (Fin.last r)
   · intro j hj hjlast
     have hj' : j.val+1<r+1 := by
       have hne : j.val≠r := fun h => hjlast (Fin.ext h)
       omega
     rw [kernelResidual_vanish _ t x hd j hj',zero_mul]
   · simp

/-- The two endpoint displacement matrix has rank at most one. -/
theorem kernel_displacement_rank_one (r : ℕ) (t : ℂ) (hd : hankelDet (r+1) t≠0) :
    (0*kernel (r+1) t 0 0-kernelRate (r+1) t 0 0)*
      (1*kernel (r+1) t 1 1-kernelRate (r+1) t 1 1)=
    (0*kernel (r+1) t 0 1-kernelRate (r+1) t 0 1)*
      (1*kernel (r+1) t 1 0-kernelRate (r+1) t 1 0) := by
  rw [kernel_displacement_factor r t 0 0 hd,kernel_displacement_factor r t 1 1 hd,
    kernel_displacement_factor r t 0 1 hd,kernel_displacement_factor r t 1 0 hd]
  ring

end
end Moments.Hankel
