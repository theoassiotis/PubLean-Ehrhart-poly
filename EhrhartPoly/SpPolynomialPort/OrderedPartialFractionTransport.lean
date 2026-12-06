import EhrhartPoly.SpPolynomialPort.OrderedPhaseEmbedding
import EhrhartPoly.SpPolynomialPort.LaurentPoleExtraction

/-! # Transport of concrete phase partial fractions into ordered series

Polynomial evaluation in the outer variable is injective, so it extends
to the univariate fraction field. Applying that field map to the previously
proved partial-fraction identity gives an identity of actual Laurent series.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality

theorem map_partialFraction_identity {F L ι : Type*} [Field F] [Field L]
    (phi : F →+* L) (s : Finset ι) (f q : F) (a b : ι → F)
    (h : f/(∏ i ∈ s, b i) = q + ∑ i ∈ s, a i/b i) :
    phi f/(∏ i ∈ s, phi (b i)) = phi q + ∑ i ∈ s, phi (a i)/phi (b i) := by
  have hm := congrArg phi h
  simpa only [map_div₀, map_prod, map_add, map_sum] using hm

def orderedOuterPolynomialEmbedding (k : ℕ) :
    Polynomial (PhaseCoefficientRing k) →+* LaurentSeries (OrderedLaurent k) :=
  (HahnSeries.ofPowerSeries ℤ (OrderedLaurent k)).comp
    (Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.mapRingHom (orderedPhaseEmbedding k)))

theorem orderedOuterPolynomialEmbedding_coeff (k : ℕ)
    (p : Polynomial (PhaseCoefficientRing k)) (n : ℕ) :
    (orderedOuterPolynomialEmbedding k p).coeff (n : ℤ) =
      orderedPhaseEmbedding k (p.coeff n) := by
  change (HahnSeries.ofPowerSeries ℤ (OrderedLaurent k)
    ((p.map (orderedPhaseEmbedding k) : Polynomial (OrderedLaurent k)) :
      PowerSeries (OrderedLaurent k))).coeff (n : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, Polynomial.coeff_coe, Polynomial.coeff_map]

theorem orderedOuterPolynomialEmbedding_injective (k : ℕ) :
    Function.Injective (orderedOuterPolynomialEmbedding k) := by
  intro p q hpq
  apply Polynomial.ext
  intro n
  apply orderedPhaseEmbedding_injective k
  have h := congrArg (fun f : LaurentSeries (OrderedLaurent k) => f.coeff (n : ℤ)) hpq
  simpa only [orderedOuterPolynomialEmbedding_coeff] using h

theorem orderedOuterPolynomialEmbedding_X (k : ℕ) :
    orderedOuterPolynomialEmbedding k Polynomial.X = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ (OrderedLaurent k)
    (((Polynomial.X : Polynomial (PhaseCoefficientRing k)).map (orderedPhaseEmbedding k) :
      Polynomial (OrderedLaurent k)) : PowerSeries (OrderedLaurent k)) = _
  rw [Polynomial.map_X, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

theorem orderedOuterPolynomialEmbedding_C (k : ℕ) (c : PhaseCoefficientRing k) :
    orderedOuterPolynomialEmbedding k (Polynomial.C c) =
      HahnSeries.C (orderedPhaseEmbedding k c) := by
  change HahnSeries.ofPowerSeries ℤ (OrderedLaurent k)
    (((Polynomial.C c).map (orderedPhaseEmbedding k) : Polynomial (OrderedLaurent k)) :
      PowerSeries (OrderedLaurent k)) = _
  rw [Polynomial.map_C, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]

theorem orderedOuterPolynomialEmbedding_pole_denominator (k : ℕ)
    (lambda : PhaseCoefficientRing k) :
    orderedOuterPolynomialEmbedding k (1-Polynomial.C lambda*Polynomial.X) =
      1-HahnSeries.single 1 (orderedPhaseEmbedding k lambda) := by
  rw [map_sub, map_one, map_mul, orderedOuterPolynomialEmbedding_C,
    orderedOuterPolynomialEmbedding_X, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

def orderedOuterFractionEmbedding (k : ℕ) :
    FractionRing (Polynomial (PhaseCoefficientRing k)) →+*
      LaurentSeries (OrderedLaurent k) :=
  IsFractionRing.lift (K := FractionRing (Polynomial (PhaseCoefficientRing k)))
    (orderedOuterPolynomialEmbedding_injective k)

theorem orderedOuterFractionEmbedding_injective (k : ℕ) :
    Function.Injective (orderedOuterFractionEmbedding k) :=
  (orderedOuterFractionEmbedding k).injective

theorem orderedOuterFractionEmbedding_algebraMap (k : ℕ)
    (p : Polynomial (PhaseCoefficientRing k)) :
    orderedOuterFractionEmbedding k
      (algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) p) =
      orderedOuterPolynomialEmbedding k p :=
  IsFractionRing.lift_algebraMap (orderedOuterPolynomialEmbedding_injective k) p

theorem orderedOuterFractionEmbedding_pole_inverse (k : ℕ)
    (lambda : PhaseCoefficientRing k) (r : ℕ) :
    orderedOuterFractionEmbedding k
      ((algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
        ((1-Polynomial.C lambda*Polynomial.X)^r))⁻¹) =
      laurentPole (orderedPhaseEmbedding k lambda) r := by
  rw [map_inv₀, orderedOuterFractionEmbedding_algebraMap, map_pow,
    orderedOuterPolynomialEmbedding_pole_denominator]
  exact inv_eq_of_mul_eq_one_left (laurentPole_mul_denominator _ r)

/-- The original concrete partial-fraction theorem, now in the ordered
Laurent-series field, with all remainders still in the phase coefficient ring. -/
theorem ordered_phase_partialFractions (k : ℕ) (s : Finset (PhasePoleIndex k))
    (r : PhasePoleIndex k → ℕ) (f : Polynomial (PhaseCoefficientRing k)) :
    ∃ (q : Polynomial (PhaseCoefficientRing k))
      (rem : PhasePoleIndex k → Polynomial (PhaseCoefficientRing k)),
      (∀ i ∈ s, (rem i).degree <
        ((Polynomial.X-Polynomial.C (phasePole k i))^(r i)).degree) ∧
      orderedOuterPolynomialEmbedding k f /
          (∏ i ∈ s, orderedOuterPolynomialEmbedding k
            ((Polynomial.X-Polynomial.C (phasePole k i))^(r i))) =
        orderedOuterPolynomialEmbedding k q +
          ∑ i ∈ s, orderedOuterPolynomialEmbedding k (rem i) /
            orderedOuterPolynomialEmbedding k
              ((Polynomial.X-Polynomial.C (phasePole k i))^(r i)) := by
  obtain ⟨q,rem,hdeg,heq⟩ := phase_partialFractions k s r f
  refine ⟨q,rem,hdeg,?_⟩
  have h := map_partialFraction_identity (orderedOuterFractionEmbedding k) s _ _ _ _ heq
  simpa only [orderedOuterFractionEmbedding_algebraMap] using h

end BaileyKeating.Polynomiality
