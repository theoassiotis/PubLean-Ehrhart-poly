import EhrhartPoly.SpPolynomialPort.PhaseCoefficientRing
import EhrhartPoly.SpPolynomialPort.PhasePoleAlgebra
import EhrhartPoly.SpPolynomialPort.PartialFractionCoefficients

/-! # Separation of all phase poles in the localized coefficient ring

The only poles in the next variable are +1, -1, z_i and z_i^(-1).
All their differences are proved to be units in the actual coefficient
ring. Consequently the partial-fraction decomposition remains over that
ring, rather than introducing arbitrary rational-function denominators.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality

private instance phasePolynomialSelfDistribMulAction (k : ℕ) :
    DistribMulAction (Polynomial (PhaseCoefficientRing k))
      (Polynomial (PhaseCoefficientRing k)) := inferInstance

abbrev PhasePoleIndex (k : ℕ) := Bool ⊕ (Fin k × Bool)

def phasePole (k : ℕ) : PhasePoleIndex k → PhaseCoefficientRing k
  | .inl false => 1
  | .inl true => -1
  | .inr (i,false) => phaseVariable k i
  | .inr (i,true) => ((phaseVariableUnit k i)⁻¹ : (PhaseCoefficientRing k)ˣ)

def reciprocalPhasePole {k : ℕ} : PhasePoleIndex k → PhasePoleIndex k
  | .inl b => .inl b
  | .inr (i,b) => .inr (i,!b)

theorem reciprocalPhasePole_involutive (k : ℕ) :
    Function.Involutive (reciprocalPhasePole (k := k)) := by
  intro p
  rcases p with b | ⟨i,b⟩ <;> cases b <;> rfl

theorem phasePole_mul_reciprocal (k : ℕ) (p : PhasePoleIndex k) :
    phasePole k p * phasePole k (reciprocalPhasePole p) = 1 := by
  rcases p with b | ⟨i,b⟩ <;> cases b
  · exact one_mul 1
  · change (-1 : PhaseCoefficientRing k)*(-1) = 1
    rw [neg_mul_neg (1 : PhaseCoefficientRing k) 1, one_mul]
  · exact (phaseVariableUnit k i).mul_inv
  · exact (phaseVariableUnit k i).inv_mul

theorem phasePole_isUnit (k : ℕ) (p : PhasePoleIndex k) : IsUnit (phasePole k p) := by
  rcases p with b | ⟨i,b⟩ <;> cases b
  · exact isUnit_one
  · exact (isUnit_one : IsUnit (1 : PhaseCoefficientRing k)).neg
  · exact (phaseVariableUnit k i).isUnit
  · exact ((phaseVariableUnit k i)⁻¹).isUnit

theorem phase_two_isUnit (k : ℕ) : IsUnit (2 : PhaseCoefficientRing k) := by
  have h := (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map
    (algebraMap ℚ (PhaseCoefficientRing k))
  simpa only [map_ofNat] using h

theorem constant_sub_phasePole_isUnit (k : ℕ) (b : Bool) (i : Fin k) (c : Bool) :
    IsUnit (phasePole k (.inl b)-phasePole k (.inr (i,c))) := by
  cases b <;> cases c
  · exact phase_one_sub_isUnit k i
  · have h : IsUnit (1-(1 : (PhaseCoefficientRing k)ˣ)*
        (phaseVariableUnit k i : PhaseCoefficientRing k)) := by
      simpa only [Units.val_one, one_mul, phaseVariableUnit_val] using phase_one_sub_isUnit k i
    simpa only [phasePole, Units.val_one, one_mul, phaseVariableUnit_val] using
      isUnit_phase_sub_inverse (1 : (PhaseCoefficientRing k)ˣ)
        (phaseVariableUnit k i) h
  · simpa only [phasePole, neg_add, sub_eq_add_neg] using (phase_one_add_isUnit k i).neg
  · have h : IsUnit (1-((-1 : (PhaseCoefficientRing k)ˣ) : PhaseCoefficientRing k)*
        (phaseVariableUnit k i : PhaseCoefficientRing k)) := by
      simpa only [Units.val_neg, Units.val_one, phaseVariableUnit_val, neg_one_mul,
        sub_neg_eq_add] using phase_one_add_isUnit k i
    exact isUnit_phase_sub_inverse (-1) (phaseVariableUnit k i) h

theorem variable_phasePole_sub_isUnit (k : ℕ) (i j : Fin k) (b c : Bool)
    (hij : (i,b) ≠ (j,c)) :
    IsUnit (phasePole k (.inr (i,b))-phasePole k (.inr (j,c))) := by
  cases b <;> cases c
  · exact phase_sub_isUnit k i j (fun h => hij (by rw [h]))
  · exact isUnit_phase_sub_inverse (phaseVariableUnit k i) (phaseVariableUnit k j)
      (phase_one_sub_mul_isUnit k i j)
  · have h := (isUnit_phase_sub_inverse (phaseVariableUnit k j) (phaseVariableUnit k i)
      (phase_one_sub_mul_isUnit k j i)).neg
    simpa only [phasePole, phaseVariableUnit_val, neg_sub] using h
  · exact isUnit_inverse_phase_difference (phaseVariableUnit k i) (phaseVariableUnit k j)
      (phase_sub_isUnit k i j (fun h => hij (by rw [h])))

/-- Complete separation, including constants, reciprocal pairs and self pairs. -/
theorem phasePole_sub_isUnit (k : ℕ) (p q : PhasePoleIndex k) (hpq : p ≠ q) :
    IsUnit (phasePole k p-phasePole k q) := by
  rcases p with b | ⟨i,b⟩ <;> rcases q with c | ⟨j,c⟩
  · cases b <;> cases c
    · exact False.elim (hpq rfl)
    · simpa only [phasePole, sub_neg_eq_add, one_add_one_eq_two] using phase_two_isUnit k
    · convert (phase_two_isUnit k).neg using 1
      simp only [phasePole]
      ring
    · exact False.elim (hpq rfl)
  · exact constant_sub_phasePole_isUnit k b j c
  · simpa only [neg_sub] using (constant_sub_phasePole_isUnit k c i b).neg
  · exact variable_phasePole_sub_isUnit k i j b c (fun h => hpq (congrArg Sum.inr h))

theorem phasePole_injective (k : ℕ) : Function.Injective (phasePole k) := by
  intro p q h
  by_contra hpq
  have hu := phasePole_sub_isUnit k p q hpq
  rw [h,sub_self] at hu
  exact not_isUnit_zero hu

/-- Partial fractions at every subset of phase poles stay in the specified
coefficient ring, at arbitrary multiplicities and for every numerator. -/
theorem phase_partialFractions (k : ℕ) (s : Finset (PhasePoleIndex k))
    (r : PhasePoleIndex k → ℕ) (f : Polynomial (PhaseCoefficientRing k)) :
    ∃ (q : Polynomial (PhaseCoefficientRing k))
      (rem : PhasePoleIndex k → Polynomial (PhaseCoefficientRing k)),
      (∀ i ∈ s, (rem i).degree <
        ((Polynomial.X-Polynomial.C (phasePole k i))^(r i)).degree) ∧
      algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) f /
          (∏ i ∈ s, algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
            ((Polynomial.X-Polynomial.C (phasePole k i))^(r i))) =
        algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) q +
          ∑ i ∈ s, algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k))) (rem i) /
            algebraMap _ (FractionRing (Polynomial (PhaseCoefficientRing k)))
              ((Polynomial.X-Polynomial.C (phasePole k i))^(r i)) := by
  exact partialFractions_unit_separated s (phasePole k) r f
    (fun i _ j _ hij => phasePole_sub_isUnit k i j hij)

end BaileyKeating.Polynomiality
