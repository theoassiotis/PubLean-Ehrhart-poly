import Moments.CompactSchur
import Mathlib.RepresentationTheory.Irreducible

namespace Moments.HaarRepresentation
open MeasureTheory
noncomputable section
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ρ : G →* (V →L[ℂ] V)) (σ : G →* (W →L[ℂ] W))

omit [CompleteSpace V] in
/-- The compact Haar scalar product, in the unbundled intertwiner API used by
actual polynomial representations of the unitary group. -/
theorem integral_character_intertwining (hρ : Continuous ρ) (hσ : Continuous σ) :
    (∫ g, character ρ g⁻¹ * character σ g ∂μ) =
      (Module.finrank ℂ (Representation.IntertwiningMap (algebraic ρ) (algebraic σ)):ℂ) := by
  have h := integral_character μ (homRepresentation ρ σ)
    (homRepresentation_continuous ρ σ hρ hσ)
  have e := (homInvariantsEquiv ρ σ).trans
    (Representation.invariantsEquivIntertwiningMap (algebraic ρ) (algebraic σ))
  have hd := e.finrank_eq
  calc
    (∫ g, character ρ g⁻¹ * character σ g ∂μ) =
        ∫ g, character (homRepresentation ρ σ) g ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun g => (character_hom ρ σ g).symm)
    _ = _ := by simpa only [character,hd] using h

/-- A genuine irreducible continuous compact-group character has Haar norm one. -/
theorem integral_irreducible_self (hρ : Continuous ρ)
    [Representation.IsIrreducible (algebraic ρ)] :
    (∫ g, character ρ g⁻¹ * character ρ g ∂μ) = 1 := by
  rw [integral_character_intertwining μ ρ ρ hρ hρ,
    Representation.IsIrreducible.finrank_intertwiningMap_self]
  norm_num

/-- Characters of nonisomorphic irreducible continuous compact-group representations
are orthogonal, with nonisomorphism expressed as absence of an intertwining equivalence. -/
theorem integral_irreducible_distinct (hρ : Continuous ρ) (hσ : Continuous σ)
    [Representation.IsIrreducible (algebraic ρ)] [Representation.IsIrreducible (algebraic σ)]
    [IsEmpty (Representation.Equiv (algebraic ρ) (algebraic σ))] :
    (∫ g, character ρ g⁻¹ * character σ g ∂μ) = 0 := by
  rw [integral_character_intertwining μ ρ σ hρ hσ,Module.finrank_zero_of_subsingleton,Nat.cast_zero]

end
end Moments.HaarRepresentation
