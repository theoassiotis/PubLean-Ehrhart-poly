import EhrhartPoly.Unitary.TypeA.CoefficientRing
import EhrhartPoly.SpPolynomialPort.PhaseElementPoleDecomposition

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace EhrhartPoly.Unitary.TypeA
open Polynomial BaileyKeating.Polynomiality

theorem inclusion_injective (k : ℕ) : Function.Injective (inclusion k) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : PhaseCoefficientRing k=>z.val) h

def orderedEmbedding (k : ℕ) : CoefficientRing k →+* OrderedLaurent k :=
  (orderedPhaseEmbedding k).comp (inclusion k)

def outerPolynomialEmbedding (k : ℕ) : Polynomial (CoefficientRing k) →+*
    LaurentSeries (OrderedLaurent k) :=
  (orderedOuterPolynomialEmbedding k).comp (Polynomial.mapRingHom (inclusion k))

theorem outerPolynomialEmbedding_injective (k : ℕ) : Function.Injective (outerPolynomialEmbedding k) :=
  (orderedOuterPolynomialEmbedding_injective k).comp (Polynomial.map_injective (inclusion k) (inclusion_injective k))

def outerFractionEmbedding (k : ℕ) : FractionRing (Polynomial (CoefficientRing k)) →+*
    LaurentSeries (OrderedLaurent k) :=
  IsFractionRing.lift (K := FractionRing (Polynomial (CoefficientRing k))) (outerPolynomialEmbedding_injective k)

theorem outerFractionEmbedding_algebraMap (k : ℕ) (p : Polynomial (CoefficientRing k)) :
    outerFractionEmbedding k (algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) p) =
      outerPolynomialEmbedding k p :=
  IsFractionRing.lift_algebraMap (outerPolynomialEmbedding_injective k) p

theorem outerPolynomialEmbedding_X (k : ℕ) :
    outerPolynomialEmbedding k X = HahnSeries.single 1 1 := by
  change orderedOuterPolynomialEmbedding k (Polynomial.map (inclusion k) X) = _
  rw [Polynomial.map_X,orderedOuterPolynomialEmbedding_X]

theorem outerPolynomialEmbedding_C (k : ℕ) (c : CoefficientRing k) :
    outerPolynomialEmbedding k (C c)=HahnSeries.C (orderedEmbedding k c) := by
  change orderedOuterPolynomialEmbedding k (Polynomial.map (inclusion k) (C c)) = _
  rw [Polynomial.map_C,orderedOuterPolynomialEmbedding_C]
  rfl

/-- The canonical restricted split has the existing global ordered semantics. -/
theorem splitField_compatible (k : ℕ) :
    (outerFractionEmbedding k).comp (splitField k) =
      (orderedPhaseFieldEmbedding (k+1) : PhaseField (k+1) →+* LaurentSeries (OrderedLaurent k)) := by
  apply IsFractionRing.ringHom_ext (A := PhasePolynomial (k+1))
  intro p
  change outerFractionEmbedding k (splitField k (algebraMap _ _ p)) = _
  rw [splitField_algebraMap,outerFractionEmbedding_algebraMap]
  have hsplit := congrArg (orderedOuterPolynomialEmbedding k)
    (RingHom.congr_fun (splitPolynomial_compatible k) p)
  exact hsplit.trans ((RingHom.congr_fun (splitPhasePolynomial_compatible k) p).trans
    (orderedPhaseFieldEmbedding_algebraMap (k+1) p).symm)

/-- Separate the Laurent monomial from the nonzero positive-phase poles. -/
theorem rational_normal_form (k : ℕ) (x : CoefficientRing (k+1)) :
    ∃ (n : ℕ) (p : Polynomial (CoefficientRing k)),
      splitField k x.val =
        (algebraMap (Polynomial (CoefficientRing k)) (FractionRing (Polynomial (CoefficientRing k))) X)^(-(n:ℤ)) *
          (algebraMap _ (FractionRing (Polynomial (CoefficientRing k))) p /
            ∏ i : Fin k, (algebraMap _ (FractionRing (Polynomial (CoefficientRing k)))
              (X-C (phaseVar k i)))^n) := by
  obtain ⟨n,p,h⟩ := common_normal_form k x.val x.property
  refine ⟨n,p,?_⟩
  rw [h]
  simp only [commonDenominator,map_mul,map_prod,mul_pow,Finset.prod_pow,zpow_neg,zpow_natCast,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem ordered_normal_form (k : ℕ) (x : CoefficientRing (k+1)) :
    ∃ (n : ℕ) (p : Polynomial (CoefficientRing k)),
      orderedEmbedding (k+1) x =
        (HahnSeries.single (-(n:ℤ)) 1 : LaurentSeries (OrderedLaurent k)) *
          (outerPolynomialEmbedding k p /
            ∏ i : Fin k, (outerPolynomialEmbedding k (X-C (phaseVar k i)))^n) := by
  obtain ⟨n,p,h⟩ := rational_normal_form k x
  refine ⟨n,p,?_⟩
  have hm := congrArg (outerFractionEmbedding k) h
  rw [map_monomial_fraction] at hm
  simp only [outerFractionEmbedding_algebraMap,outerPolynomialEmbedding_X,outer_monomial_negative_power] at hm
  have hc := RingHom.congr_fun (splitField_compatible k) x.val
  change outerFractionEmbedding k (splitField k x.val) = orderedEmbedding (k+1) x at hc
  exact hc.symm.trans hm

end EhrhartPoly.Unitary.TypeA
