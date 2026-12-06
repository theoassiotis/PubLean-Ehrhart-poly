import Moments.Andreief
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Moments.MatrixCalculus
open Matrix Finset
noncomputable section

 theorem det_updateRow_expansion {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (A.updateRow i (B i)).det=
      ∑ σ : Equiv.Perm (Fin n),((σ.sign:ℤ):ℂ)*
        ((∏ j ∈ univ.erase i,A j (σ j))*B i (σ i)) := by
  classical
  rw [DeterminantIntegration.det_columns_general]
  apply sum_congr rfl
  intro σ hσ
  congr 1
  rw [← prod_erase_mul _ _ (mem_univ i)]
  simp only [Matrix.updateRow_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (ne_of_mem_erase hj)]

/-- The determinant product rule, proved from its finite expansion. -/
theorem hasDerivAt_det {n : ℕ} (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (B i j) t) :
    HasDerivAt (fun z => (A z).det) (∑ i,((A t).updateRow i (B i)).det) t := by
  classical
  have hprod (σ : Equiv.Perm (Fin n)) :=
    (HasDerivAt.fun_finsetProd (u:=univ) (fun i _ => hA i (σ i))).const_mul (((σ.sign:ℤ):ℂ))
  have hsum := HasDerivAt.fun_sum (u:=univ) (fun σ _ => hprod σ)
  have he : (∑ σ : Equiv.Perm (Fin n),((σ.sign:ℤ):ℂ)*
      ∑ i : Fin n,(∏ j ∈ univ.erase i,A t j (σ j))*B i (σ i))=
        ∑ i : Fin n,((A t).updateRow i (B i)).det := by
    simp_rw [det_updateRow_expansion,mul_sum]
    rw [sum_comm]
  convert hsum using 1
  · funext z
    exact DeterminantIntegration.det_columns_general _
  · simpa only [smul_eq_mul] using he.symm

/-- Jacobi's determinant formula in entrywise derivative form. -/
theorem hasDerivAt_det_trace {n : ℕ} (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (B Q : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (B i j) t)
    (hQA : Q*A t=1) :
    HasDerivAt (fun z => (A z).det) ((B*Q).trace*(A t).det) t := by
  have h := hasDerivAt_det A B t hA
  convert h using 1
  rw [Matrix.trace,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hrow : B i=∑ j : Fin n,(B*Q) i j • A t j := by
    have he : B=(B*Q)*A t := by rw [Matrix.mul_assoc,hQA,Matrix.mul_one]
    have he' := congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => C i) he
    exact he'.trans (by funext j; simp [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul])
  symm
  rw [hrow,Matrix.det_updateRow_sum]
  rfl

end
end Moments.MatrixCalculus
