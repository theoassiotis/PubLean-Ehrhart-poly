import EhrhartPoly.SpPolynomialPort.OrderedPolynomialEmbedding
import EhrhartPoly.SpPolynomialPort.PhasePoleSeparation

/-! # Faithful interpretation of phase coefficients as ordered Laurent series

The injective polynomial map extends to its fraction field, then restricts
to the concrete phase coefficient ring. Every rational identity is therefore
transported to genuine ordered Laurent series without a genericity premise.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality

def orderedPhaseFieldEmbedding (k : ℕ) : PhaseField k →+* OrderedLaurent k :=
  IsFractionRing.lift (K := PhaseField k) (orderedPolynomialEmbedding_injective k)

theorem orderedPhaseFieldEmbedding_injective (k : ℕ) :
    Function.Injective (orderedPhaseFieldEmbedding k) :=
  (orderedPhaseFieldEmbedding k).injective

theorem orderedPhaseFieldEmbedding_algebraMap (k : ℕ) (p : PhasePolynomial k) :
    orderedPhaseFieldEmbedding k (algebraMap (PhasePolynomial k) (PhaseField k) p) =
      orderedPolynomialEmbedding k p :=
  IsFractionRing.lift_algebraMap (orderedPolynomialEmbedding_injective k) p

def orderedPhaseEmbedding (k : ℕ) : PhaseCoefficientRing k →+* OrderedLaurent k :=
  (orderedPhaseFieldEmbedding k).comp (phaseCoefficientAlgebra k).val.toRingHom

theorem orderedPhaseEmbedding_injective (k : ℕ) :
    Function.Injective (orderedPhaseEmbedding k) :=
  (orderedPhaseFieldEmbedding_injective k).comp Subtype.val_injective

theorem orderedPhaseEmbedding_variable (k : ℕ) (i : Fin k) :
    orderedPhaseEmbedding k (phaseVariable k i) =
      orderedMonomial k (fun j => ((Finsupp.single i (1 : ℕ)) j : ℤ)) 1 := by
  change orderedPhaseFieldEmbedding k
    (algebraMap (PhasePolynomial k) (PhaseField k) (MvPolynomial.X i)) = _
  rw [orderedPhaseFieldEmbedding_algebraMap, orderedPolynomialEmbedding_X]

theorem orderedPhaseEmbedding_inverseVariable (k : ℕ) (i : Fin k) :
    orderedPhaseEmbedding k (((phaseVariableUnit k i)⁻¹ : (PhaseCoefficientRing k)ˣ)) =
      (orderedMonomial k (fun j => ((Finsupp.single i (1 : ℕ)) j : ℤ)) 1)⁻¹ := by
  rw [map_units_inv, phaseVariableUnit_val, orderedPhaseEmbedding_variable]

theorem orderedPhaseFieldEmbedding_fraction (k : ℕ) (p q : PhasePolynomial k) :
    orderedPhaseFieldEmbedding k
      (algebraMap (PhasePolynomial k) (PhaseField k) p /
        algebraMap (PhasePolynomial k) (PhaseField k) q) =
      orderedPolynomialEmbedding k p / orderedPolynomialEmbedding k q := by
  rw [map_div₀, orderedPhaseFieldEmbedding_algebraMap, orderedPhaseFieldEmbedding_algebraMap]

/-- Equality is preserved and reflected, including all rational identities
in the concrete coefficient ring. -/
theorem orderedPhaseEmbedding_eq_iff (k : ℕ) (x y : PhaseCoefficientRing k) :
    orderedPhaseEmbedding k x = orderedPhaseEmbedding k y ↔ x = y :=
  (orderedPhaseEmbedding_injective k).eq_iff

theorem orderedPhaseEmbedding_denominator_ne_zero (k : ℕ) (p : PhasePolynomial k)
    (hp : p ∈ phaseDenominators k) :
    orderedPhaseEmbedding k (phaseDenominatorUnit p hp : PhaseCoefficientRing k) ≠ 0 := by
  exact (orderedPhaseEmbedding k).isUnit_map (phaseDenominatorUnit p hp).isUnit |>.ne_zero

end BaileyKeating.Polynomiality
