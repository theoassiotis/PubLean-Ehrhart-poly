import EhrhartPoly.SpPolynomialPort.BoundedPoleRemainders
import EhrhartPoly.SpPolynomialPort.OrderedPartialFractionTransport

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial

def indexedPhaseUnit (k : ℕ) (i : PhasePoleIndex k) : (PhaseCoefficientRing k)ˣ where
  val := phasePole k i
  inv := phasePole k (reciprocalPhasePole i)
  val_inv := phasePole_mul_reciprocal k i
  inv_val := by rw [mul_comm]; exact phasePole_mul_reciprocal k i

def purePhaseCoefficient (k : ℕ) (i : PhasePoleIndex k)
    (p : Polynomial (PhaseCoefficientRing k)) (r : ℕ) (j : Fin r) :
    PhaseCoefficientRing k :=
  (taylor (phasePole k i) p).coeff j * (-phasePole k (reciprocalPhasePole i))^(r-j.val)

theorem phase_degree_bound (k : ℕ) (i : PhasePoleIndex k)
    (p : Polynomial (PhaseCoefficientRing k)) (r : ℕ)
    (hp : p.degree < ((X-C (phasePole k i))^r).degree) : p.degree < (r : WithBot ℕ) := by
  simpa only [degree_pow, degree_X_sub_C, nsmul_one] using hp

theorem pure_phase_remainder (k : ℕ) (i : PhasePoleIndex k)
    (p : Polynomial (PhaseCoefficientRing k)) (r : ℕ)
    (hp : p.degree < (r : WithBot ℕ)) :
    algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) p /
        algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
          ((X-C (phasePole k i))^r) =
      ∑ j : Fin r,
        algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
          (C (purePhaseCoefficient k i p r j)) /
        algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
          ((1-C (phasePole k (reciprocalPhasePole i))*X)^(r-j.val)) := by
  exact bounded_normalized_pole_remainder p (indexedPhaseUnit k i) r hp

/-- There are no polynomial remainders in the pole terms of this identity. -/
theorem pure_phase_partialFractions (k : ℕ) (s : Finset (PhasePoleIndex k))
    (r : PhasePoleIndex k → ℕ) (f : Polynomial (PhaseCoefficientRing k)) :
    ∃ (q : Polynomial (PhaseCoefficientRing k))
      (B : (i : PhasePoleIndex k) → Fin (r i) → PhaseCoefficientRing k),
      algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) f /
          (∏ i ∈ s, algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
            ((X-C (phasePole k i))^(r i))) =
        algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) q +
          ∑ i ∈ s, ∑ j : Fin (r i),
            algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) (C (B i j)) /
              algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
                ((1-C (phasePole k (reciprocalPhasePole i))*X)^(r i-j.val)) := by
  obtain ⟨q,rem,hdeg,heq⟩ := phase_partialFractions k s r f
  refine ⟨q,fun i j => purePhaseCoefficient k i (rem i) (r i) j,?_⟩
  rw [heq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact pure_phase_remainder k i (rem i) (r i) (phase_degree_bound k i _ _ (hdeg i hi))

theorem ordered_normalized_pole_term (k : ℕ) (B lambda : PhaseCoefficientRing k) (m : ℕ) :
    orderedOuterFractionEmbedding k
      (algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) (C B) /
        algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
          ((1-C lambda*X)^m)) =
      HahnSeries.C (orderedPhaseEmbedding k B) * laurentPole (orderedPhaseEmbedding k lambda) m := by
  rw [div_eq_mul_inv, map_mul, orderedOuterFractionEmbedding_algebraMap,
    orderedOuterPolynomialEmbedding_C, orderedOuterFractionEmbedding_pole_inverse]

theorem map_nestedPole_identity {F L ι : Type*} [Field F] [Field L]
    (phi : F →+* L) (s : Finset ι) (r : ι → ℕ) (f q : F)
    (a b : (i : ι) → Fin (r i) → F)
    (h : f = q+∑ i ∈ s, ∑ j : Fin (r i), a i j/b i j) :
    phi f = phi q+∑ i ∈ s, ∑ j : Fin (r i), phi (a i j/b i j) := by
  have hm := congrArg phi h
  simpa only [map_add, map_sum] using hm

/-- The concrete rational expression is a polynomial plus a finite sum of
the actual repeated-pole series used by the coefficient-extraction theorems. -/
theorem ordered_pure_phase_partialFractions (k : ℕ) (s : Finset (PhasePoleIndex k))
    (r : PhasePoleIndex k → ℕ) (f : Polynomial (PhaseCoefficientRing k)) :
    ∃ (q : Polynomial (PhaseCoefficientRing k))
      (B : (i : PhasePoleIndex k) → Fin (r i) → PhaseCoefficientRing k),
      orderedOuterPolynomialEmbedding k f /
          (∏ i ∈ s, orderedOuterPolynomialEmbedding k ((X-C (phasePole k i))^(r i))) =
        orderedOuterPolynomialEmbedding k q +
          ∑ i ∈ s, ∑ j : Fin (r i),
            HahnSeries.C (orderedPhaseEmbedding k (B i j)) *
              laurentPole (orderedPhaseEmbedding k (phasePole k (reciprocalPhasePole i)))
                (r i-j.val) := by
  obtain ⟨q,B,heq⟩ := pure_phase_partialFractions k s r f
  refine ⟨q,B,?_⟩
  have h := map_nestedPole_identity (orderedOuterFractionEmbedding k) s r _ _ _ _ heq
  simp only [ordered_normalized_pole_term] at h
  simpa only [map_div₀, map_prod, orderedOuterFractionEmbedding_algebraMap] using h

end BaileyKeating.Polynomiality
