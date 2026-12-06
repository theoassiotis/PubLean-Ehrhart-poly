import QICLean.Representation.UnitaryCommutant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Bridge from genuine U(q)-invariance to the matrix commutant action used in the
proved QICLean highest-weight theory. The scalar field of differentiation is ℝ;
the invariant spaces and stabilizer algebras are over ℂ.
-/
namespace Moments.PolynomialCharacters
open Matrix Finset Filter Topology
noncomputable section

/-- A derivative of a curve in a closed complex subspace stays in that subspace. -/
theorem derivative_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (W : Submodule ℂ E) {f : ℝ → E} {v : E}
    (hf : HasDerivAt f v 0) (hW : ∀ t, f t∈W) : v∈W := by
  apply W.closed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope
  filter_upwards [] with t
  exact (W.restrictScalars ℝ).smul_mem ((t-0)⁻¹) (W.sub_mem (hW t) (hW 0))

/-- Matrices that preserve a fixed subspace form a complex subalgebra. -/
def matrixStabilizer {X : Type*} [Fintype X] [DecidableEq X]
    (W : Submodule ℂ (X → ℂ)) : Subalgebra ℂ (Matrix X X ℂ) where
  carrier := {A | ∀ v∈W, A*ᵥv∈W}
  zero_mem' := by intro v hv; simp
  one_mem' := by intro v hv; simpa using hv
  add_mem' := by
    intro A B hA hB v hv
    rw [add_mulVec]
    exact W.add_mem (hA v hv) (hB v hv)
  mul_mem' := by
    intro A B hA hB v hv
    rw [← mulVec_mulVec]
    exact hA _ (hB v hv)
  algebraMap_mem' := by
    intro z v hv
    rw [Algebra.algebraMap_eq_smul_one]
    simpa only [smul_mulVec,one_mulVec] using W.smul_mem z hv

variable {q k : ℕ}

 theorem invariant_rotation_derivative (W : Submodule ℂ ((Fin k → Fin q) → ℂ))
    {P J : Matrix (Fin q) (Fin q) ℂ} (hPJ : TensorPower.IsRotationPair P J)
    (hW : ∀ (U : Matrix (Fin q) (Fin q) ℂ), U∈unitaryGroup (Fin q) ℂ →
      ∀ v∈W, TensorPower.tensorPow (k := k) U*ᵥv∈W) :
    TensorPower.diagOp (k := k) J ∈ matrixStabilizer W := by
  intro v hv
  apply derivative_mem W (f := fun t => TensorPower.tensorPow (k := k)
    (TensorPower.rotation P J t)*ᵥv) _
    (fun t => hW _ (TensorPower.rotation_mem_unitaryGroup hPJ t) v hv)
  apply hasDerivAt_pi.mpr
  intro x
  change HasDerivAt (fun t => ∑ y, TensorPower.tensorPow (k := k)
    (TensorPower.rotation P J t) x y * v y) (∑ y, TensorPower.diagOp J x y * v y) 0
  exact HasDerivAt.fun_sum (fun y _ =>
    (TensorPower.hasDerivAt_tensorPow_rotation_apply P J x y).mul_const (v y))

/-- Every complex subspace invariant under all actual unitary tensor powers is
invariant under the full matrix-commutant action. No polynomial-density assumption. -/
theorem invariant_of_unitary (W : Submodule ℂ ((Fin k → Fin q) → ℂ))
    (hW : ∀ (U : Matrix (Fin q) (Fin q) ℂ), U∈unitaryGroup (Fin q) ℂ →
      ∀ v∈W, TensorPower.tensorPow (k := k) U*ᵥv∈W) : TensorPower.IsInvariant q k W := by
  let S := matrixStabilizer W
  have hrot : ∀ {P J : Matrix (Fin q) (Fin q) ℂ}, TensorPower.IsRotationPair P J →
      TensorPower.diagOp (k := k) J∈S := fun h => invariant_rotation_derivative W h hW
  have hunit : ∀ a b : Fin q, TensorPower.diagOp (k := k) (single a b (1:ℂ))∈S := by
    intro a b
    by_cases hab : a=b
    · subst b
      have e : single a a (1:ℂ) = (-Complex.I) • (Complex.I • single a a 1) := by
        rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
      rw [e,TensorPower.diagOp_smul]
      exact S.smul_mem (hrot (TensorPower.isRotationPair_phase a)) _
    · have e : single a b (1:ℂ) = (1/2:ℂ) • ((single a b 1-single b a 1)-
          Complex.I • (Complex.I • (single a b 1+single b a 1))) := by
        rw [smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
        ext x y
        simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
        ring
      rw [e,TensorPower.diagOp_smul,TensorPower.diagOp_sub,TensorPower.diagOp_smul]
      exact S.smul_mem (S.sub_mem (hrot (TensorPower.isRotationPair_real hab))
        (S.smul_mem (hrot (TensorPower.isRotationPair_imag hab)) _)) _
  have hdiag (A : Matrix (Fin q) (Fin q) ℂ) : TensorPower.diagOp (k := k) A∈S := by
    rw [matrix_eq_sum_single A,TensorPower.diagOp_sum]
    apply S.sum_mem
    intro a ha
    rw [TensorPower.diagOp_sum]
    apply S.sum_mem
    intro b hb
    have e : single a b (A a b) = A a b • single a b (1:ℂ) := by
      rw [smul_single,smul_eq_mul,mul_one]
    rw [e,TensorPower.diagOp_smul]
    exact S.smul_mem (hunit a b) _
  have hle : TensorPower.diagAlgebra (Fin q) k ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨A,rfl⟩
    exact hdiag A
  intro A hA v hv
  exact hle (TensorPower.commutant_le_diagAlgebra hA) v hv

end
end Moments.PolynomialCharacters
