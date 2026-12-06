import Moments.SchurCharacterTrace
import Moments.HaarIrreducible

namespace Moments.PolynomialCharacters
open Matrix TensorPower PermutationRepresentation MeasureTheory
noncomputable section
variable {q k : ℕ}

theorem algebraic_schurContinuousRepresentation (l : IrrepLabel (Equiv.Perm (Fin k))) :
    HaarRepresentation.algebraic (schurContinuousRepresentation (q := q) l) =
      schurRepresentation (q := q) l := by
  ext U v
  rfl

/-- The concrete polynomial character is the genuine unitary representation character. -/
theorem unitary_character_eq (l : IrrepLabel (Equiv.Perm (Fin k)))
    (U : unitaryGroup (Fin q) ℂ) :
    HaarRepresentation.character (schurContinuousRepresentation (q := q) l) U =
      matrixCharacter l U.val := by
  simp only [HaarRepresentation.character,algebraic_schurContinuousRepresentation]
  exact schurRepresentation_trace l U

/-- Unconditional Haar normalization of each actual nonzero unitary Schur character. -/
theorem integral_schur_self (l : IrrepLabel (Equiv.Perm (Fin k))) (hl : HasRows q l) :
    (∫ U : Analytic.Unitary q, matrixCharacter l (U⁻¹).val * matrixCharacter l U.val
      ∂Analytic.unitaryHaar q) = 1 := by
  haveI : Representation.IsIrreducible
      (HaarRepresentation.algebraic (schurContinuousRepresentation (q := q) l)) := by
    rw [algebraic_schurContinuousRepresentation]
    exact schurRepresentation_irreducible l hl
  have h := HaarRepresentation.integral_irreducible_self (Analytic.unitaryHaar q)
    (schurContinuousRepresentation (q := q) l) (schurContinuousRepresentation_continuous l)
  simpa only [unitary_character_eq] using h

end
end Moments.PolynomialCharacters
