/- Modified: documentation edited; Lean declarations preserved. -/
/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license; see QICLean/LICENSE.

Trace decomposition arguments adapted from QICLean WeylCharacter.lean at the
recorded source pin. Extended here from diagonal matrices to arbitrary matrices.
-/
import Moments.UnitarySchurModules

namespace Moments.PolynomialCharacters
open Matrix Finset TensorPower PermutationRepresentation
noncomputable section
variable {q k m r : ℕ}

/-- Polynomial matrix character on an explicit Schur multiplicity space. -/
def matrixCharacter (l : IrrepLabel (Equiv.Perm (Fin k))) (A : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  (unitOp q l * tensorPow A).trace

/-- Polynomial character of the exterior power, before identifying secular coefficients. -/
def exteriorCharacter (r : ℕ) (A : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  (groupAlgebraRep (copyPerm (Fin q) r) (antisym r) * tensorPow A).trace

 theorem matrixCharacter_diagonal (l : IrrepLabel (Equiv.Perm (Fin k))) (y : Fin q → ℂ) :
    matrixCharacter l (diagonal y) = glChar q l y := rfl

 theorem matrixCharacter_zero {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : ¬HasRows q l)
    (A : Matrix (Fin q) (Fin q) ℂ) : matrixCharacter l A=0 := by
  rw [matrixCharacter,unitOp_eq_zero_of_not_hasRows hl,zero_mul,trace_zero]

/-- The finite group-algebra trace decomposes against arbitrary matrix tensor powers. -/
theorem trace_matrixCharacter_sum (a : MonoidAlgebra ℂ (Equiv.Perm (Fin k)))
    (A : Matrix (Fin q) (Fin q) ℂ) :
    (groupAlgebraRep (copyPerm (Fin q) k) a * tensorPow A).trace =
      ∑ l, (IrrepLabel.block l a).trace * matrixCharacter l A := by
  set M := tensorPow (k := k) A
  have hM := commute_permOp_copyPerm_tensorPow (k := k) A
  have hsum : (groupAlgebraRep (copyPerm (Fin q) k) a*M).trace =
      ∑ l, (M*(groupAlgebraRep (copyPerm (Fin q) k) a * labelProj (copyPerm (Fin q) k) l)).trace := by
    rw [trace_mul_comm,← trace_sum,← mul_sum,← mul_sum,sum_labelProj,Matrix.mul_one]
  rw [hsum]
  refine sum_congr rfl fun l _ => ?_
  have h := trace_mul_groupAlgebraRep_mul_labelProj (copyPerm (Fin q) k) hM a l
  rw [trace_mul_labelProj_eq hM] at h
  have hd : (l.dim:ℂ)≠0 := by exact_mod_cast l.dim_pos.ne'
  rw [matrixCharacter,trace_mul_comm (unitOp q l)]
  apply mul_left_cancel₀ hd
  rw [h]
  ring

 theorem trace_pieri_matrixCharacter (μ : IrrepLabel (Equiv.Perm (Fin m)))
    (A : Matrix (Fin q) (Fin q) ℂ) :
    (groupAlgebraRep (copyPerm (Fin q) (m+r)) (pieriElem μ r)*tensorPow A).trace =
      matrixCharacter μ A * exteriorCharacter r A := by
  rw [groupAlgebraRep_pieriElem,tensorPow_eq_splitOp,splitOp_mul,trace_splitOp]
  rfl

/-- The vertical-strip Pieri rule holds on all matrices, not only diagonal ones. -/
theorem matrixCharacter_mul_exterior {μ : IrrepLabel (Equiv.Perm (Fin m))}
    (hμ : HasRows q μ) (A : Matrix (Fin q) (Fin q) ℂ) :
    matrixCharacter μ A * exteriorCharacter r A =
      ∑ l ∈ pieriSet q μ r, matrixCharacter l A := by
  classical
  rw [← trace_pieri_matrixCharacter,trace_matrixCharacter_sum]
  simp only [trace_block_pieriElem]
  rw [← sum_add_sum_compl (pieriSet q μ r)]
  rw [sum_eq_zero (s := (pieriSet q μ r)ᶜ),add_zero]
  · exact sum_congr rfl fun l hl => by rw [pieriRank_eq_one hμ hl]; simp
  · intro l hl
    by_cases hr : HasRows q l
    · have h0 : pieriRank μ l=0 := by
        by_contra hne
        exact (mem_compl.mp hl) ((pieriRank_hasRows_eq_zero_or_mem hμ hr).2 hne)
      simp [h0]
    · simp [matrixCharacter_zero hr]

end
end Moments.PolynomialCharacters
