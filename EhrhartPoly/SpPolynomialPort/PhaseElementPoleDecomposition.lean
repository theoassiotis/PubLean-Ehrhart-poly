import EhrhartPoly.SpPolynomialPort.RecursiveRationalNormalForm

/-! # Recursive pole decomposition of an arbitrary phase-ring element

The representation is proved for every element of the concrete coefficient
ring. Its coefficients are in the actual lower-dimensional ring and the
monomial shift is fixed independently of any later rank parameter.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial

theorem map_monomial_fraction {F L ι : Type*} [Field F] [Field L] [Fintype ι]
    (phi : F →+* L) (a b : F) (d : ι → F) (n : ℕ) :
    phi (a^(-(n : ℤ))*(b/∏ i, (d i)^n)) =
      (phi a)^(-(n : ℤ))*(phi b/∏ i, (phi (d i))^n) := by
  simp only [map_mul, map_zpow₀, map_div₀, map_prod, map_pow]

theorem outer_monomial_negative_power {K : Type*} [Field K] (n : ℕ) :
    (HahnSeries.single 1 (1 : K) : LaurentSeries K)^(-(n : ℤ)) =
      HahnSeries.single (-(n : ℤ)) 1 := by
  simp only [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow,
    nsmul_eq_mul, mul_one, HahnSeries.inv_single, inv_one]

theorem ordered_recursive_normal_form (k : ℕ) (x : PhaseCoefficientRing (k+1)) :
    ∃ (n : ℕ) (p : Polynomial (PhaseCoefficientRing k)),
      orderedPhaseEmbedding (k+1) x =
        (HahnSeries.single (-(n : ℤ)) 1 : LaurentSeries (OrderedLaurent k)) *
          (orderedOuterPolynomialEmbedding k p /
            ∏ i : PhasePoleIndex k,
              (orderedOuterPolynomialEmbedding k (X-C (phasePole k i)))^n) := by
  obtain ⟨n,p,h⟩ := recursive_rational_normal_form k x
  refine ⟨n,p,?_⟩
  have hm := congrArg (orderedOuterFractionEmbedding k) h
  rw [map_monomial_fraction] at hm
  simp only [orderedOuterFractionEmbedding_algebraMap,
    orderedOuterPolynomialEmbedding_X, outer_monomial_negative_power] at hm
  have hc := RingHom.congr_fun (splitPhaseField_compatible k) x.val
  change orderedOuterFractionEmbedding k (splitPhaseField k x.val) =
    orderedPhaseEmbedding (k+1) x at hc
  exact hc.symm.trans hm

theorem phase_element_pole_decomposition (k : ℕ) (x : PhaseCoefficientRing (k+1)) :
    ∃ (n : ℕ) (q : Polynomial (PhaseCoefficientRing k))
      (B : PhasePoleIndex k → Fin n → PhaseCoefficientRing k),
      (orderedPhaseEmbedding (k+1) x : LaurentSeries (OrderedLaurent k)) =
        (HahnSeries.single (-(n : ℤ)) 1 : LaurentSeries (OrderedLaurent k)) *
          (orderedOuterPolynomialEmbedding k q +
            ((∑ i : PhasePoleIndex k, ∑ j : Fin n,
              (HahnSeries.C (orderedPhaseEmbedding k (B i j)) : LaurentSeries (OrderedLaurent k)) *
                laurentPole (orderedPhaseEmbedding k (phasePole k (reciprocalPhasePole i)))
                  (n-j.val)) : LaurentSeries (OrderedLaurent k))) := by
  classical
  obtain ⟨n,p,h⟩ := ordered_recursive_normal_form k x
  obtain ⟨q,B,hpure⟩ := ordered_pure_phase_partialFractions k Finset.univ (fun _ => n) p
  refine ⟨n,q,B,?_⟩
  have hden : (∏ i : PhasePoleIndex k,
      orderedOuterPolynomialEmbedding k ((X-C (phasePole k i))^n)) =
      ∏ i : PhasePoleIndex k, (orderedOuterPolynomialEmbedding k (X-C (phasePole k i)))^n := by
    simp only [map_pow]
  rw [hden] at hpure
  rw [h, hpure]

end BaileyKeating.Polynomiality
