import EhrhartPoly.SpPolynomialPort.MultiplicativeCollision

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Collision
open Polynomial Finset BaileyKeating.Collision
variable {A : Type*} [CommRing A] [Algebra ℚ A]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Type-A denominator, with descending-power alternant orientation. -/
def vandermondeProduct {n : ℕ} (x : Fin n → A) : A :=
  ∏ i, ∏ j ∈ Ioi i, (x i-x j)

def collisionOrder {n : ℕ} (a : Fin n → Aˣ) : ℕ :=
  ∑ i, ∑ j ∈ Ioi i, if (a i : A) = a j then 1 else 0

def residual {n : ℕ} (a : Fin n → Aˣ) : A[X] :=
  ∏ i, ∏ j ∈ Ioi i, differenceResidual a i j

theorem vandermondePath_factor {n : ℕ} (a : Fin n → Aˣ) :
    vandermondeProduct (multiplicativePath a) = X^collisionOrder a * residual a := by
  unfold vandermondeProduct collisionOrder residual
  simp_rw [multiplicativeDifference_factor,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem residual_eval_zero_isUnit {n : ℕ} (a : Fin n → Aˣ)
    (hdiff : ∀ i j, i<j → (a i:A)≠a j → IsUnit ((a i:A)-(a j:A))) :
    IsUnit ((residual a).eval 0) := by
  classical
  simp only [residual,eval_prod]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  apply IsUnit.prod_iff.mpr
  intro j hj
  have hij := Finset.mem_Ioi.mp hj
  by_cases h : (a i:A)=a j
  · simp only [differenceResidual,h,if_true,eval_C]
    apply (a j).isUnit.mul
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    have hv : i.val<j.val := hij
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt (show i.val+1<j.val+1 by omega)))
  · simpa [differenceResidual,h] using hdiff i j hij h

/-- A cleared identity determines the regular value from one finite numerator jet. -/
theorem coefficient_of_cleared_identity {n : ℕ} (a : Fin n → Aˣ)
    (f numerator : A[X])
    (h : vandermondeProduct (multiplicativePath a)*f=numerator) :
    numerator.coeff (collisionOrder a)=(residual a).eval 0*f.eval 0 := by
  rw [←h,vandermondePath_factor,mul_assoc,coeff_X_pow_mul']
  simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul]

end EhrhartPoly.Unitary.Collision
