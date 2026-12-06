import Moments.MomentProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Invariants

/-!
Averaging continuous finite-dimensional representations of compact groups.
This is the Haar-integral counterpart of the finite-group average in Mathlib.
It is proved from invariance of the measure, rather than assumed.
-/
namespace Moments
namespace HaarRepresentation
open MeasureTheory Module
noncomputable section

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ρ : G →* (V →L[ℂ] V))

/-- The underlying algebraic representation. -/
def algebraic : Representation ℂ G V :=
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom).comp ρ

/-- Haar average of the operators of the representation. -/
def average : V →L[ℂ] V := ∫ g, ρ g ∂μ

omit [IsTopologicalGroup G] [FiniteDimensional ℂ V] [CompleteSpace V] [μ.IsMulLeftInvariant] in
theorem integrable (hρ : Continuous ρ) : Integrable ρ μ :=
  hρ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℂ V] [CompleteSpace V] in
/-- Left translation of Haar measure makes the average invariant. -/
theorem mul_average (hρ : Continuous ρ) (g : G) : ρ g * average μ ρ = average μ ρ := by
  change ρ g * (∫ x, ρ x ∂μ) = ∫ x, ρ x ∂μ
  rw [← integral_const_mul_of_integrable (integrable μ ρ hρ)]
  simp only [← map_mul]
  exact integral_mul_left_eq_self ρ g

omit [IsTopologicalGroup G] [FiniteDimensional ℂ V] [μ.IsMulLeftInvariant] in
/-- The average fixes every vector already fixed by the group. -/
theorem average_fixed (hρ : Continuous ρ) {v : V} (hv : ∀ g, ρ g v = v) : average μ ρ v = v := by
  rw [average, ContinuousLinearMap.integral_apply (integrable μ ρ hρ)]
  simp only [hv, integral_const, probReal_univ, one_smul]

omit [FiniteDimensional ℂ V] in
/-- The Haar average is a projection onto the invariant subspace. -/
theorem average_isProj (hρ : Continuous ρ) : LinearMap.IsProj (Representation.invariants (algebraic ρ))
    (average μ ρ).toLinearMap where
  map_mem v := by
    intro g
    have h := congrArg (fun A : V →L[ℂ] V => A v) (mul_average μ ρ hρ g)
    exact h
  map_id v hv := average_fixed μ ρ hρ hv

/-- Trace as a continuous linear map on endomorphisms. -/
def traceCLM : (V →L[ℂ] V) →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

/-- The Haar average of the character is the dimension of the invariant subspace. -/
theorem integral_character (hρ : Continuous ρ) :
    (∫ g, LinearMap.trace ℂ V (algebraic ρ g) ∂μ) =
      (Module.finrank ℂ (Representation.invariants (algebraic ρ)) : ℂ) := by
  have h : (∫ g, traceCLM (ρ g) ∂μ) = traceCLM (average μ ρ) :=
    ContinuousLinearMap.integral_comp_comm traceCLM (integrable μ ρ hρ)
  exact h.trans (average_isProj μ ρ hρ).trace

end
end HaarRepresentation
end Moments
