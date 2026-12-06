import EhrhartPoly.SpPolynomialPort.MultiplicativeCollision
import EhrhartPoly.SpPolynomialPort.OrderedPhaseEmbedding

/-! # Unit root factors at arbitrary repeated inverse-pair phase nodes -/
noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial

section UnitIdentities
variable {A : Type*} [CommRing A]

theorem unit_sub_inverse (u v : Aˣ) :
    (u : A)-(v⁻¹ : Aˣ) = ((u : A)*(v : A)-1)*(v⁻¹ : Aˣ) := by
  simp [sub_mul,mul_assoc]

theorem unit_inverse_sub (u v : Aˣ) :
    (u⁻¹ : Aˣ)-(v : A) = -((u : A)*(v : A)-1)*(u⁻¹ : Aˣ) := by
  calc
    _ = ((v : A)*(u : A)-1)*(-(u⁻¹ : Aˣ)) := by
      simp [sub_mul,mul_assoc]
    _ = _ := by ring

theorem unit_inverse_sub_inverse (u v : Aˣ) :
    (u⁻¹ : Aˣ)-(v⁻¹ : Aˣ) =
      -((u : A)-(v : A))*(u⁻¹ : Aˣ)*(v⁻¹ : Aˣ) := by
  calc
    _ = -((u : A)*(u⁻¹ : Aˣ))*(v⁻¹ : Aˣ) +
        ((v : A)*(v⁻¹ : Aˣ))*(u⁻¹ : Aˣ) := by simp; ring
    _ = _ := by ring

theorem unit_mul_inverse_sub_one (u v : Aˣ) :
    (u : A)*(v⁻¹ : Aˣ)-1 = ((u : A)-(v : A))*(v⁻¹ : Aˣ) := by
  simp [sub_mul]

theorem unit_inverse_mul_sub_one (u v : Aˣ) :
    (u⁻¹ : Aˣ)*(v : A)-1 = -((u : A)-(v : A))*(u⁻¹ : Aˣ) := by
  calc
    _ = ((v : A)-(u : A))*(u⁻¹ : Aˣ) := by simp [sub_mul,mul_comm]
    _ = _ := by ring

theorem unit_inverse_mul_inverse_sub_one (u v : Aˣ) :
    (u⁻¹ : Aˣ)*(v⁻¹ : Aˣ)-1 =
      -((u : A)*(v : A)-1)*(u⁻¹ : Aˣ)*(v⁻¹ : Aˣ) := by
  calc
    _ = (u⁻¹ : Aˣ)*(v⁻¹ : Aˣ) -
        ((u : A)*(u⁻¹ : Aˣ))*((v : A)*(v⁻¹ : Aˣ)) := by simp
    _ = _ := by ring

end UnitIdentities

def signedPhaseUnit (k : ℕ) (i : Fin k) (b : Bool) : (PhaseCoefficientRing k)ˣ :=
  if b then (phaseVariableUnit k i)⁻¹ else phaseVariableUnit k i

theorem phase_mul_sub_one_isUnit (k : ℕ) (i j : Fin k) :
    IsUnit (phaseVariable k i*phaseVariable k j-1) := by
  convert (phase_one_sub_mul_isUnit k i j).neg using 1; ring

theorem phase_sub_zero_or_isUnit (k : ℕ) (i j : Fin k) :
    phaseVariable k i-phaseVariable k j = 0 ∨ IsUnit (phaseVariable k i-phaseVariable k j) := by
  by_cases h : i=j
  · simp [h]
  · exact Or.inr (phase_sub_isUnit k i j h)

theorem signedPhase_sub_zero_or_isUnit (k : ℕ) (i j : Fin k) (b c : Bool) :
    (signedPhaseUnit k i b : PhaseCoefficientRing k)-(signedPhaseUnit k j c : PhaseCoefficientRing k) = 0 ∨
      IsUnit ((signedPhaseUnit k i b : PhaseCoefficientRing k)-(signedPhaseUnit k j c : PhaseCoefficientRing k)) := by
  cases b <;> cases c <;> simp only [signedPhaseUnit,Bool.false_eq_true,if_false,if_true]
  · exact phase_sub_zero_or_isUnit k i j
  · rw [unit_sub_inverse]
    exact Or.inr ((phase_mul_sub_one_isUnit k i j).mul ((phaseVariableUnit k j)⁻¹).isUnit)
  · rw [unit_inverse_sub]
    exact Or.inr ((phase_mul_sub_one_isUnit k i j).neg.mul ((phaseVariableUnit k i)⁻¹).isUnit)
  · rw [unit_inverse_sub_inverse]
    rcases phase_sub_zero_or_isUnit k i j with h | h
    · exact Or.inl (by rw [phaseVariableUnit_val,phaseVariableUnit_val,h]; ring)
    · exact Or.inr ((h.neg.mul ((phaseVariableUnit k i)⁻¹).isUnit).mul ((phaseVariableUnit k j)⁻¹).isUnit)

theorem signedPhase_mul_sub_one_zero_or_isUnit (k : ℕ) (i j : Fin k) (b c : Bool) :
    (signedPhaseUnit k i b : PhaseCoefficientRing k)*(signedPhaseUnit k j c : PhaseCoefficientRing k)-1 = 0 ∨
      IsUnit ((signedPhaseUnit k i b : PhaseCoefficientRing k)*(signedPhaseUnit k j c : PhaseCoefficientRing k)-1) := by
  cases b <;> cases c <;> simp only [signedPhaseUnit,Bool.false_eq_true,if_false,if_true]
  · exact Or.inr (phase_mul_sub_one_isUnit k i j)
  · rw [unit_mul_inverse_sub_one]
    rcases phase_sub_zero_or_isUnit k i j with h | h
    · exact Or.inl (by rw [phaseVariableUnit_val,phaseVariableUnit_val,h,zero_mul])
    · exact Or.inr (h.mul ((phaseVariableUnit k j)⁻¹).isUnit)
  · rw [unit_inverse_mul_sub_one]
    rcases phase_sub_zero_or_isUnit k i j with h | h
    · exact Or.inl (by rw [phaseVariableUnit_val,phaseVariableUnit_val,h]; ring)
    · exact Or.inr (h.neg.mul ((phaseVariableUnit k i)⁻¹).isUnit)
  · rw [unit_inverse_mul_inverse_sub_one]
    exact Or.inr (((phase_mul_sub_one_isUnit k i j).neg.mul
      ((phaseVariableUnit k i)⁻¹).isUnit).mul ((phaseVariableUnit k j)⁻¹).isUnit)

theorem signedPhase_square_sub_one_isUnit (k : ℕ) (i : Fin k) (b : Bool) :
    IsUnit ((signedPhaseUnit k i b : PhaseCoefficientRing k)^2-1) := by
  cases b <;> simp only [signedPhaseUnit,Bool.false_eq_true,if_false,if_true,pow_two]
  · exact phase_mul_sub_one_isUnit k i i
  · rw [unit_inverse_mul_inverse_sub_one]
    exact (((phase_mul_sub_one_isUnit k i i).neg.mul
      ((phaseVariableUnit k i)⁻¹).isUnit).mul ((phaseVariableUnit k i)⁻¹).isUnit)

theorem phaseNodes_collision_leading_unit {k m : ℕ} (block : Fin m → Fin k) (sign : Fin m → Bool) :
    IsUnit ((Collision.multiplicativeDenominator (fun j => signedPhaseUnit k (block j) (sign j))).coeff
      (Collision.multiplicativeCollisionOrder (fun j => signedPhaseUnit k (block j) (sign j)))) := by
  rw [Collision.multiplicativeDenominator_coeff_order]
  apply Collision.multiplicativeResidual_eval_zero_isUnit
  · exact fun j => signedPhase_square_sub_one_isUnit k (block j) (sign j)
  · intro i j _ h
    rcases signedPhase_sub_zero_or_isUnit k (block i) (block j) (sign i) (sign j) with hz | hu
    · exact False.elim (h (sub_eq_zero.mp hz))
    · exact hu
  · intro i j _ h
    rcases signedPhase_mul_sub_one_zero_or_isUnit k (block i) (block j) (sign i) (sign j) with hz | hu
    · exact False.elim (h (sub_eq_zero.mp hz))
    · exact hu

end BaileyKeating.Polynomiality
