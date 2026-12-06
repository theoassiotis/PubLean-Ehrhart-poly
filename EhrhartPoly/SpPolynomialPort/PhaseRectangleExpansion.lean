import EhrhartPoly.SpPolynomialPort.CFKRSNumeratorJets
import EhrhartPoly.SpPolynomialPort.PhaseCollisionNodes
import EhrhartPoly.SpPolynomialPort.FormalRectangleCollision

/-! # Finite even-ray expansion at every repeated phase tuple

All coefficients belong to the concrete phase ring. The finite collision
order and the coefficients multiplying the even rays are independent of N.
No genericity or expansion hypothesis is imposed on the GT sum.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial Finset BaileyKeating.TypeC BaileyKeating.Collision

theorem signedPhaseUnit_encoding (k : ℕ) (i : Fin k) (b : Bool) :
    ∃ w : Fin k → ℤ, orderedPhaseEmbedding k (signedPhaseUnit k i b : PhaseCoefficientRing k) =
      orderedMonomial k w 1 := by
  cases b
  · exact ⟨_,orderedPhaseEmbedding_variable k i⟩
  · exact ⟨_,by rw [signedPhaseUnit,if_pos rfl,orderedPhaseEmbedding_inverseVariable,orderedMonomial_inv]⟩

theorem phaseNumerator_finiteEvenRayJets {k m : ℕ} (block : Fin m → Fin k) (sign : Fin m → Bool) :
    finiteEvenRayJets k (fun N => multiplicativeNumerator N
      (fun j => signedPhaseUnit k (block j) (sign j))) := by
  unfold multiplicativeNumerator clearedRectangleNumerator
  apply finiteEvenRayJets_det
  intro i j
  simp only [Matrix.of_apply]
  obtain ⟨w,hw⟩ := signedPhaseUnit_encoding k (block i) (sign i)
  have h1 : ∀ N, 2*N+2*m-j.val = 2*N+(2*m-j.val) := by
    intro N
    have := j.isLt
    omega
  simp_rw [h1]
  apply finiteEvenRayJets_sub
  · exact finiteEvenRayJets_affinePower k _ _ w hw 2 (2*m-j.val) (by decide)
  · simpa only [zero_mul,zero_add,multiplicativePath] using
      finiteEvenRayJets_affinePower k _ _ w hw 0 j.val (by decide)

def phaseFormalEmbedding (k : ℕ) : PowerSeries (PhaseCoefficientRing k) →+* LaurentSeries (PhaseField k) :=
  (HahnSeries.ofPowerSeries ℤ (PhaseField k)).comp
    (PowerSeries.map (phaseCoefficientAlgebra k).val.toRingHom)

theorem phaseFormalEmbedding_injective (k : ℕ) : Function.Injective (phaseFormalEmbedding k) := by
  intro p q h
  apply PowerSeries.ext
  intro n
  apply Subtype.ext
  have he := congrArg (fun s : LaurentSeries (PhaseField k) => s.coeff (n : ℤ)) h
  change (HahnSeries.ofPowerSeries ℤ (PhaseField k)
    (PowerSeries.map (phaseCoefficientAlgebra k).val.toRingHom p)).coeff (n : ℤ) =
    (HahnSeries.ofPowerSeries ℤ (PhaseField k)
    (PowerSeries.map (phaseCoefficientAlgebra k).val.toRingHom q)).coeff (n : ℤ) at he
  rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_map,PowerSeries.coeff_map] at he
  exact he

def phaseRectangleSequence {k m : ℕ} (block : Fin m → Fin k) (sign : Fin m → Bool)
    (N : ℕ) : OrderedLaurent k :=
  orderedPhaseEmbedding k (rectangleUnitSum N (fun j => signedPhaseUnit k (block j) (sign j)))

/-- The actual rectangular GT expression at arbitrary repeated signed phase
nodes has a finite polynomial-weighted even-ray expansion, at every rank. -/
theorem phaseRectangleSequence_mem_evenRaySpan {k m : ℕ}
    (block : Fin m → Fin k) (sign : Fin m → Bool) :
    phaseRectangleSequence block sign ∈ evenRaySpan k := by
  let a := fun j => signedPhaseUnit k (block j) (sign j)
  let r := multiplicativeCollisionOrder a
  have hu := phaseNodes_collision_leading_unit block sign
  let u : (PhaseCoefficientRing k)ˣ := hu.unit
  have huval : (u : PhaseCoefficientRing k) = (multiplicativeDenominator a).coeff r := hu.unit_spec
  have hsolve (N : ℕ) : rectangleUnitSum N a =
      (u⁻¹ : (PhaseCoefficientRing k)ˣ)*(multiplicativeNumerator N a).coeff r := by
    rw [multiplicative_collision_coefficient (phaseFormalEmbedding k) (phaseFormalEmbedding_injective k),← huval]
    simp
  have h := evenRaySpan_mul (evenRaySpan_const k (u⁻¹ : (PhaseCoefficientRing k)ˣ))
    (phaseNumerator_finiteEvenRayJets block sign r)
  convert h using 1
  funext N
  exact (congrArg (orderedPhaseEmbedding k) (hsolve N)).trans
    ((orderedPhaseEmbedding k).map_mul _ _)

theorem phaseRectangle_constantTerm_eventually_polynomial {k m : ℕ}
    (block : Fin m → Fin k) (sign : Fin m → Bool) :
    ∃ p : ℚ[X], ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      orderedConstantTerm k (phaseRectangleSequence block sign N) = p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := evenRaySpan_constantTerm (phaseRectangleSequence_mem_evenRaySpan block sign)
  exact ⟨p,Filter.eventually_atTop.1 hp⟩

end BaileyKeating.Polynomiality
