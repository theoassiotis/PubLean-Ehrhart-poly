import EhrhartPoly.SpPolynomialPort.RecursiveCommonDenominator

/-! # Recursive rational normal form of every concrete phase coefficient

The proof follows algebraic generation of the actual phase ring. It gives
a polynomial numerator over the lower-dimensional phase ring and a power
of a fixed denominator, then separates the Laurent monomial factor.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial

theorem common_power_fraction_add {F : Type*} [Field F] (d a b : F)
    (hd : d ≠ 0) (m n : ℕ) :
    a/d^m+b/d^n = (a*d^n+b*d^m)/d^(m+n) := by
  rw [pow_add]
  field_simp

theorem common_power_fraction_mul {F : Type*} [Field F] (d a b : F) (m n : ℕ) :
    (a/d^m)*(b/d^n) = (a*b)/d^(m+n) := by
  rw [pow_add, mul_div_mul_comm]

theorem inverse_divisor_square {F : Type*} [Field F] (d a b : F)
    (hd : d ≠ 0) (h : d^2 = a*b) : a⁻¹ = b/d^2 := by
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at h
    exact pow_ne_zero 2 hd h
  apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
  rw [h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- Every element of the original phase coefficient algebra has a common
power denominator after splitting the first variable. No normal-form
premise is assumed about that element. -/
theorem recursive_common_normal_form (k : ℕ) (x : PhaseField (k+1))
    (hx : x ∈ phaseCoefficientAlgebra (k+1)) :
    ∃ (n : ℕ) (p : Polynomial (PhaseCoefficientRing k)),
      splitPhaseField k x =
        algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) p /
          (algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
            (recursiveCommonDenominator k))^n := by
  let F := FractionRing (Polynomial (PhaseCoefficientRing k))
  let sigma : Polynomial (PhaseCoefficientRing k) →+* F := algebraMap _ _
  have hd : sigma (recursiveCommonDenominator k) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective _ F).ne
      (recursiveCommonDenominator_ne_zero k)
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨p,hp,h | h⟩
    · refine ⟨0,splitPhasePolynomial k p,?_⟩
      rw [h, splitPhaseField_algebraMap, pow_zero, div_one]
    · obtain ⟨q,hq⟩ := split_denominator_divides_square hp
      refine ⟨2,q,?_⟩
      rw [h, map_inv₀, splitPhaseField_algebraMap]
      apply inverse_divisor_square _ _ _ hd
      have hm := congrArg sigma hq
      simpa only [map_pow, map_mul] using hm
  | algebraMap c =>
    refine ⟨0,C (algebraMap ℚ (PhaseCoefficientRing k) c),?_⟩
    rw [pow_zero, div_one]
    exact RingHom.congr_fun
      (RingHom.ext_rat ((splitPhaseField k).comp (algebraMap ℚ (PhaseField (k+1))))
        (sigma.comp (C.comp (algebraMap ℚ (PhaseCoefficientRing k))))) c
  | add y z _ _ hy hz =>
    obtain ⟨m,p,hp⟩ := hy
    obtain ⟨n,q,hq⟩ := hz
    refine ⟨m+n,p*(recursiveCommonDenominator k)^n+q*(recursiveCommonDenominator k)^m,?_⟩
    rw [map_add, hp, hq, common_power_fraction_add _ _ _ hd]
    simp only [map_add, map_mul, map_pow, sigma, F]
  | mul y z _ _ hy hz =>
    obtain ⟨m,p,hp⟩ := hy
    obtain ⟨n,q,hq⟩ := hz
    refine ⟨m+n,p*q,?_⟩
    rw [map_mul, hp, hq, common_power_fraction_mul, map_mul]

/-- The recursive normal form separates an integral Laurent monomial from
the rational part whose only poles are the permitted nonzero phase poles. -/
theorem recursive_rational_normal_form (k : ℕ) (x : PhaseCoefficientRing (k+1)) :
    ∃ (n : ℕ) (p : Polynomial (PhaseCoefficientRing k)),
      splitPhaseField k x.val =
        (algebraMap (Polynomial (PhaseCoefficientRing k))
          (FractionRing (Polynomial (PhaseCoefficientRing k))) X)^(-(n : ℤ)) *
          (algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) p /
            ∏ i : PhasePoleIndex k,
              (algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
                (X-C (phasePole k i)))^n) := by
  obtain ⟨n,p,h⟩ := recursive_common_normal_form k x.val x.property
  refine ⟨n,p,?_⟩
  rw [h]
  simp only [recursiveCommonDenominator, recursivePoleProduct, map_mul, map_prod,
    mul_pow, Finset.prod_pow, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv_rev]
  ring

end BaileyKeating.Polynomiality
