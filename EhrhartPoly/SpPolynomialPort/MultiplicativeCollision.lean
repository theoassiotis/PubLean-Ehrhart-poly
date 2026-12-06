import EhrhartPoly.SpPolynomialPort.PhaseCoefficientRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # Finite collision order along a multiplicative affine path

The path has distinct positive integral slopes. Equal and reciprocal
nodes contribute one factor of X each. All residual constant coefficients
are units in the coefficient ring under explicit root-factor conditions.
-/
noncomputable section
namespace BaileyKeating.Collision
open Polynomial Finset
variable {A : Type*} [CommRing A] [Algebra ℚ A]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def multiplicativePath {m : ℕ} (a : Fin m → Aˣ) (i : Fin m) : A[X] :=
  C (a i : A) * (1+C (algebraMap ℚ A (i.val+1))*X)

@[simp] theorem multiplicativePath_eval_zero {m : ℕ} (a : Fin m → Aˣ) (i : Fin m) :
    (multiplicativePath a i).eval 0 = (a i : A) := by simp [multiplicativePath]

def multiplicativeCollisionOrder {m : ℕ} (a : Fin m → Aˣ) : ℕ :=
  ∑ i, ∑ j ∈ Ioi i,
    ((if (a i : A) = a j then 1 else 0) + (if (a i : A)*(a j : A) = 1 then 1 else 0))

def differenceResidual {m : ℕ} (a : Fin m → Aˣ) (i j : Fin m) : A[X] :=
  if (a i : A) = a j then
    C ((a i : A)*algebraMap ℚ A ((i.val+1)-(j.val+1)))
  else multiplicativePath a i-multiplicativePath a j

def reciprocalResidual {m : ℕ} (a : Fin m → Aˣ) (i j : Fin m) : A[X] :=
  if (a i : A)*(a j : A) = 1 then
    C (algebraMap ℚ A ((i.val+1)+(j.val+1))) +
      C (algebraMap ℚ A ((i.val+1)*(j.val+1)))*X
  else multiplicativePath a i*multiplicativePath a j-1

def multiplicativeDenominator {m : ℕ} (a : Fin m → Aˣ) : A[X] :=
  (∏ i, ((multiplicativePath a i)^2-1)) *
    ∏ i, ∏ j ∈ Ioi i,
      ((multiplicativePath a i-multiplicativePath a j)*
        (multiplicativePath a i*multiplicativePath a j-1))

def multiplicativeResidual {m : ℕ} (a : Fin m → Aˣ) : A[X] :=
  (∏ i, ((multiplicativePath a i)^2-1)) *
    ∏ i, ∏ j ∈ Ioi i, differenceResidual a i j*reciprocalResidual a i j

theorem multiplicativeDifference_factor {m : ℕ} (a : Fin m → Aˣ) (i j : Fin m) :
    multiplicativePath a i-multiplicativePath a j =
      X^(if (a i : A) = a j then 1 else 0)*differenceResidual a i j := by
  classical
  by_cases h : (a i : A) = a j
  · simp only [differenceResidual,if_pos h,pow_one,multiplicativePath,map_sub,map_mul]
    rw [h]
    ring
  · simp [differenceResidual,h]

theorem multiplicativeReciprocal_factor {m : ℕ} (a : Fin m → Aˣ) (i j : Fin m) :
    multiplicativePath a i*multiplicativePath a j-1 =
      X^(if (a i : A)*(a j : A) = 1 then 1 else 0)*reciprocalResidual a i j := by
  classical
  by_cases h : (a i : A)*(a j : A) = 1
  · simp only [reciprocalResidual,h,if_true,pow_one,multiplicativePath]
    have hc : C (a i : A)*C (a j : A) = (1 : A[X]) := by rw [← C_mul,h,C_1]
    calc
      _ = (C (a i : A)*C (a j : A))*
          ((1+C (algebraMap ℚ A (i.val+1))*X)*(1+C (algebraMap ℚ A (j.val+1))*X))-1 := by ring
      _ = _ := by rw [hc]; simp only [map_add,map_mul]; ring
  · simp [reciprocalResidual,h]

theorem multiplicativeDenominator_factor {m : ℕ} (a : Fin m → Aˣ) :
    multiplicativeDenominator a = X^multiplicativeCollisionOrder a*multiplicativeResidual a := by
  classical
  unfold multiplicativeDenominator multiplicativeResidual multiplicativeCollisionOrder
  simp_rw [multiplicativeDifference_factor,multiplicativeReciprocal_factor]
  simp_rw [mul_mul_mul_comm,← pow_add,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

theorem multiplicativeResidual_eval_zero_isUnit {m : ℕ} (a : Fin m → Aˣ)
    (hsquare : ∀ i, IsUnit ((a i : A)^2-1))
    (hdiff : ∀ i j, i < j → (a i : A) ≠ a j → IsUnit ((a i : A)-(a j : A)))
    (hrecip : ∀ i j, i < j → (a i : A)*(a j : A) ≠ 1 → IsUnit ((a i : A)*(a j : A)-1)) :
    IsUnit ((multiplicativeResidual a).eval 0) := by
  classical
  simp only [multiplicativeResidual,eval_mul,eval_prod,eval_sub,eval_pow,eval_one,
    multiplicativePath_eval_zero]
  apply IsUnit.mul (IsUnit.prod_univ_iff.mpr hsquare)
  apply IsUnit.prod_univ_iff.mpr
  intro i
  apply IsUnit.prod_iff.mpr
  intro j hj
  have hij := Finset.mem_Ioi.mp hj
  apply IsUnit.mul
  · by_cases h : (a i : A) = a j
    · simp only [differenceResidual,h,if_true,eval_C]
      apply (a j).isUnit.mul
      apply IsUnit.map
      apply isUnit_iff_ne_zero.mpr
      have hv : i.val < j.val := hij
      exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt (show i.val+1 < j.val+1 by omega)))
    · simpa [differenceResidual,h] using hdiff i j hij h
  · by_cases h : (a i : A)*(a j : A) = 1
    · simp only [reciprocalResidual,h,if_true,eval_add,eval_C,eval_mul,eval_X,
        mul_zero,add_zero]
      apply IsUnit.map
      apply isUnit_iff_ne_zero.mpr
      positivity
    · simpa [reciprocalResidual,h] using hrecip i j hij h

theorem multiplicativeDenominator_coeff_lower {m : ℕ} (a : Fin m → Aˣ)
    {n : ℕ} (hn : n < multiplicativeCollisionOrder a) :
    (multiplicativeDenominator a).coeff n = 0 := by
  rw [multiplicativeDenominator_factor,coeff_X_pow_mul']
  simp [Nat.not_le_of_lt hn]

theorem multiplicativeDenominator_coeff_order {m : ℕ} (a : Fin m → Aˣ) :
    (multiplicativeDenominator a).coeff (multiplicativeCollisionOrder a) =
      (multiplicativeResidual a).eval 0 := by
  rw [multiplicativeDenominator_factor,coeff_X_pow_mul']
  simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_eval_zero]

end BaileyKeating.Collision
