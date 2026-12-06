import Moments.HaarProjection
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Schur orthogonality for continuous finite-dimensional representations of compact
groups, with Haar probability measure. Mathlib's algebraic Schur lemma is reused;
the integration and invariant-space projection are proved for compact groups.
-/
namespace Moments.HaarRepresentation
open MeasureTheory CategoryTheory Module
noncomputable section

variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ρ : G →* (V →L[ℂ] V)) (σ : G →* (W →L[ℂ] W))

/-- Character of the underlying finite-dimensional algebraic representation. -/
def character (g : G) : ℂ := LinearMap.trace ℂ V (algebraic ρ g)

/-- The conjugation action on the space of continuous linear maps. -/
def homMap (g : G) : (V →L[ℂ] W) →ₗ[ℂ] (V →L[ℂ] W) where
  toFun A := (σ g).comp (A.comp (ρ g⁻¹))
  map_add' A B := by ext v; simp
  map_smul' a A := by ext v; simp

def homRepresentation : G →* ((V →L[ℂ] W) →L[ℂ] (V →L[ℂ] W)) where
  toFun g := (homMap ρ σ g).toContinuousLinearMap
  map_one' := by
    ext A v
    simp [homMap]
  map_mul' g h := by
    ext A v
    simp [homMap, map_mul, mul_inv_rev]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace V] [CompleteSpace W] in
theorem homRepresentation_continuous (hρ : Continuous ρ) (hσ : Continuous σ) : Continuous (homRepresentation ρ σ) := by
  apply continuous_clm_apply.mpr
  intro A
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun g => σ g (A (ρ g⁻¹ v)))
  have hi : Continuous (fun g => ρ g⁻¹ v) := (hρ.comp continuous_inv).clm_apply continuous_const
  exact hσ.clm_apply (A.continuous.comp hi)

/-- Forgetting continuity identifies the invariant homomorphisms with the usual
algebraic intertwining space. Finite dimension makes every linear map continuous. -/
def homInvariantsEquiv :
    Representation.invariants (algebraic (homRepresentation ρ σ)) ≃ₗ[ℂ]
    Representation.invariants (Representation.linHom (algebraic ρ) (algebraic σ)) where
  toFun A := ⟨A.val.toLinearMap, by
    intro g
    ext v
    exact congrArg (fun B : V →L[ℂ] W => B v) (A.property g)⟩
  invFun A := ⟨A.val.toContinuousLinearMap, by
    intro g
    ext v
    exact congrArg (fun B : V →ₗ[ℂ] W => B v) (A.property g)⟩
  map_add' A B := rfl
  map_smul' a A := rfl
  left_inv A := by apply Subtype.ext; ext v; rfl
  right_inv A := by apply Subtype.ext; ext v; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace V] [CompleteSpace W] in
theorem character_hom (g : G) :
    character (homRepresentation ρ σ) g = character ρ g⁻¹ * character σ g := by
  let e : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (V →L[ℂ] W) := LinearMap.toContinuousLinearMap
  have he : algebraic (homRepresentation ρ σ) g =
      e.conj (Representation.linHom (algebraic ρ) (algebraic σ) g) := by
    ext A v
    rfl
  unfold character
  rw [he, LinearMap.trace_conj']
  exact FDRep.char_linHom (FDRep.of (algebraic ρ)) (FDRep.of (algebraic σ)) g

omit [CompleteSpace V] in
/-- Haar scalar product of two characters equals the dimension of their intertwiner space. -/
theorem integral_character_product (hρ : Continuous ρ) (hσ : Continuous σ) :
    (∫ g, character ρ g⁻¹ * character σ g ∂μ) =
      (Module.finrank ℂ (FDRep.of (algebraic ρ) ⟶ FDRep.of (algebraic σ)) : ℂ) := by
  have h := integral_character μ (homRepresentation ρ σ)
    (homRepresentation_continuous ρ σ hρ hσ)
  have e := (homInvariantsEquiv ρ σ).trans
    (Representation.linHom.invariantsEquivFDRepHom
      (FDRep.of (algebraic ρ)) (FDRep.of (algebraic σ)))
  have hd := e.finrank_eq
  calc
    (∫ g, character ρ g⁻¹ * character σ g ∂μ) =
        ∫ g, character (homRepresentation ρ σ) g ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun g => (character_hom ρ σ g).symm)
    _ = _ := by simpa only [character,hd] using h

open scoped Classical in
omit [CompleteSpace V] in
/-- Compact-group Schur orthogonality, with no finiteness hypothesis on the group. -/
theorem schur_orthogonality (hρ : Continuous ρ) (hσ : Continuous σ) [Simple (FDRep.of (algebraic ρ))] [Simple (FDRep.of (algebraic σ))] :
    (∫ g, character ρ g⁻¹ * character σ g ∂μ) =
      if Nonempty (FDRep.of (algebraic ρ) ≅ FDRep.of (algebraic σ)) then (1:ℂ) else 0 := by
  classical
  rw [integral_character_product μ ρ σ hρ hσ]
  rw [FDRep.finrank_hom_simple_simple (FDRep.of (algebraic ρ)) (FDRep.of (algebraic σ))]
  split_ifs <;> norm_num

end
end Moments.HaarRepresentation
