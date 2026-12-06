import EhrhartPoly.SpPolynomialPort.RecursiveCoefficientRings
import EhrhartPoly.SpPolynomialPort.PurePhasePartialFractions

/-! # A fixed common denominator for recursive phase elimination

The polynomial is X times every permitted monic nonzero pole factor.
Its square is divisible by the split image of every denominator generator.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial

def recursivePoleProduct (k : ℕ) : Polynomial (PhaseCoefficientRing k) :=
  ∏ i : PhasePoleIndex k, (X-C (phasePole k i))

def recursiveCommonDenominator (k : ℕ) : Polynomial (PhaseCoefficientRing k) :=
  X * recursivePoleProduct k

theorem recursiveCommonDenominator_ne_zero (k : ℕ) : recursiveCommonDenominator k ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (phasePole k i))

theorem recursiveCommonDenominator_X_dvd (k : ℕ) :
    (X : Polynomial (PhaseCoefficientRing k)) ∣ recursiveCommonDenominator k :=
  dvd_mul_right X (recursivePoleProduct k)

theorem recursiveCommonDenominator_pole_dvd (k : ℕ) (i : PhasePoleIndex k) :
    X-C (phasePole k i) ∣ recursiveCommonDenominator k := by
  exact (Finset.dvd_prod_of_mem (fun i : PhasePoleIndex k => X-C (phasePole k i))
    (Finset.mem_univ i)).trans (dvd_mul_left (recursivePoleProduct k) X)

theorem divisor_dvd_square {R : Type*} [CommMonoid R] {p d : R} (h : p ∣ d) :
    p ∣ d^2 := h.trans (by rw [pow_two]; exact dvd_mul_right d d)

theorem unit_scaled_divisor {R : Type*} [CommMonoid R] (u : Rˣ) {p d : R}
    (h : p ∣ d) : (u : R)*p ∣ d := by
  have hu : (u : R) ∣ 1 := u.isUnit.dvd
  simpa only [one_mul] using mul_dvd_mul hu h

theorem normalized_linear_dvd (k : ℕ) (i : PhasePoleIndex k) :
    (1-C (phasePole k i)*X : Polynomial (PhaseCoefficientRing k)) ∣
      recursiveCommonDenominator k := by
  have h := recursiveCommonDenominator_pole_dvd k (reciprocalPhasePole i)
  have hu := ((indexedPhaseUnit k i).isUnit.neg.map
    (C : PhaseCoefficientRing k →+* Polynomial (PhaseCoefficientRing k)))
  have hm : C (-phasePole k i)*(X-C (phasePole k (reciprocalPhasePole i))) ∣
      recursiveCommonDenominator k := by
    have hunit : C (-phasePole k i) ∣ 1 := hu.dvd
    simpa only [one_mul] using mul_dvd_mul hunit h
  have hfactor : (1-C (phasePole k i)*X : Polynomial (PhaseCoefficientRing k)) =
      C (-phasePole k i)*(X-C (phasePole k (reciprocalPhasePole i))) := by
    simpa only [indexedPhaseUnit, Units.inv_mk, Units.val_mk, reciprocalPhasePole_involutive k i] using
      normalized_pole_factor (indexedPhaseUnit k (reciprocalPhasePole i))
  rwa [hfactor]

theorem split_denominator_divides_square {k : ℕ} {p : PhasePolynomial (k+1)}
    (hp : p ∈ phaseDenominators (k+1)) :
    splitPhasePolynomial k p ∣ (recursiveCommonDenominator k)^2 := by
  rcases hp with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,hij,rfl⟩
  · refine Fin.cases ?_ (fun a => ?_) i
    · rw [splitPhasePolynomial_head]
      exact divisor_dvd_square (recursiveCommonDenominator_X_dvd k)
    · rw [splitPhasePolynomial_tail]
      exact ((phaseVariableUnit k a).isUnit.map C).dvd
  · refine Fin.cases ?_ (fun a => ?_) i
    · rw [map_sub, map_one, splitPhasePolynomial_head]
      have h := normalized_linear_dvd k (.inl false)
      simp only [phasePole, C_1, one_mul] at h
      exact divisor_dvd_square h
    · rw [map_sub, map_one, splitPhasePolynomial_tail, ← C_1, ← C_sub]
      exact ((phase_one_sub_isUnit k a).map C).dvd
  · refine Fin.cases ?_ (fun a => ?_) i
    · rw [map_add, map_one, splitPhasePolynomial_head]
      have h := normalized_linear_dvd k (.inl true)
      simp only [phasePole, C_neg, C_1] at h
      convert divisor_dvd_square h using 1
      ring
    · rw [map_add, map_one, splitPhasePolynomial_tail, ← C_1, ← C_add]
      exact ((phase_one_add_isUnit k a).map C).dvd
  · refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · rw [map_sub, map_one, map_mul, splitPhasePolynomial_head]
        have h1 := recursiveCommonDenominator_pole_dvd k (.inl false)
        have h2 := recursiveCommonDenominator_pole_dvd k (.inl true)
        have hm := mul_dvd_mul h1 h2
        have hneg := unit_scaled_divisor (-1 : (Polynomial (PhaseCoefficientRing k))ˣ) hm
        convert hneg using 1
        · simp only [phasePole, C_1, C_neg, Units.val_neg, Units.val_one]
          ring
        · exact pow_two (recursiveCommonDenominator k)
      · rw [map_sub, map_one, map_mul, splitPhasePolynomial_head, splitPhasePolynomial_tail]
        have h := normalized_linear_dvd k (.inr (b,false))
        change (1-C (phaseVariable k b)*X) ∣ _ at h
        rw [mul_comm X (C (phaseVariable k b))]
        exact divisor_dvd_square h
    · refine Fin.cases ?_ (fun b => ?_) j
      · rw [map_sub, map_one, map_mul, splitPhasePolynomial_tail, splitPhasePolynomial_head]
        exact divisor_dvd_square (normalized_linear_dvd k (.inr (a,false)))
      · rw [map_sub, map_one, map_mul, splitPhasePolynomial_tail, splitPhasePolynomial_tail,
          ← C_mul, ← C_1, ← C_sub]
        exact ((phase_one_sub_mul_isUnit k a b).map C).dvd
  · revert hij
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b hij => ?_) j
      · intro hij
        exact False.elim (hij rfl)
      · rw [map_sub, splitPhasePolynomial_head, splitPhasePolynomial_tail]
        exact divisor_dvd_square (recursiveCommonDenominator_pole_dvd k (.inr (b,false)))
    · refine Fin.cases ?_ (fun b hij => ?_) j
      · intro hij
        rw [map_sub, splitPhasePolynomial_tail, splitPhasePolynomial_head]
        have h := recursiveCommonDenominator_pole_dvd k (.inr (a,false))
        have hn := unit_scaled_divisor (-1 : (Polynomial (PhaseCoefficientRing k))ˣ) h
        have heq : (C (phaseVariable k a)-X : Polynomial (PhaseCoefficientRing k)) =
            ((-1 : (Polynomial (PhaseCoefficientRing k))ˣ) : Polynomial (PhaseCoefficientRing k))*
              (X-C (phaseVariable k a)) := by
          simp only [Units.val_neg, Units.val_one]
          ring
        rw [heq]
        exact divisor_dvd_square hn
      · rw [map_sub, splitPhasePolynomial_tail, splitPhasePolynomial_tail, ← C_sub]
        exact ((phase_sub_isUnit k a b (fun h => hij (congrArg Fin.succ h))).map C).dvd

end BaileyKeating.Polynomiality
