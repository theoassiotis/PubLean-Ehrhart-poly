import Moments.MatrixCharacters
import Mathlib.LinearAlgebra.Trace

namespace Moments.PolynomialCharacters
open Matrix TensorPower PermutationRepresentation
noncomputable section
variable {q k : ℕ}

/-- The polynomial matrix character is the trace of the constructed representation
of the actual unitary group, not an independently assumed character formula. -/
theorem schurRepresentation_trace (l : IrrepLabel (Equiv.Perm (Fin k)))
    (U : unitaryGroup (Fin q) ℂ) :
    LinearMap.trace ℂ (multSpace q l) (schurRepresentation l U) = matrixCharacter l U.val := by
  let V := multSpace q l
  let π : ((Fin k → Fin q) → ℂ) →ₗ[ℂ] V := (Matrix.toLin' (unitOp q l)).rangeRestrict
  let i : V →ₗ[ℂ] ((Fin k → Fin q) → ℂ) := V.subtype
  have hπi : π.comp i=LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact unitOp_mulVec_of_mem v.property
  have hE : i.comp ((schurRepresentation l U).comp π) =
      Matrix.toLin' (tensorPow U.val * unitOp q l) := by
    apply LinearMap.ext
    intro v
    funext x
    change (tensorPow U.val*ᵥ(unitOp q l*ᵥv)) x = ((tensorPow U.val*unitOp q l)*ᵥv) x
    rw [mulVec_mulVec]
  have h := LinearMap.trace_comp_comm' i ((schurRepresentation l U).comp π)
  rw [LinearMap.comp_assoc,hπi,LinearMap.comp_id,hE,Matrix.trace_toLin'_eq] at h
  exact h.trans (trace_mul_comm _ _)

end
end Moments.PolynomialCharacters
