import EhrhartPoly.Unitary.Interior
import Mathlib.Algebra.BigOperators.Pi

/-! A finite integral-coefficient halfspace presentation of the actual source
region. This asserts neither integral vertices nor an Ehrhart theorem. -/
set_option autoImplicit false
namespace EhrhartPoly.Unitary.Polytope
open Elimination Finset

/-- The source inequality form over any ring, retaining the same coordinate cases. -/
def ringShapeForm {A : Type*} [Ring A] (m : ℕ) (p : ℤ → ℤ → A) : InequalityIndex m → A
  | Sum.inl (upper,c) => if upper then p c.val.1 c.val.2 - 1 else -p c.val.1 c.val.2
  | Sum.inr (mirror,upper,c) =>
    let t := c.val.val.1
    let i := c.val.val.2
    let j := if mirror then 2*(m:ℤ)-t else t
    let j' := if mirror then 2*(m:ℤ)-t-1 else t+1
    if upper then p j i - p j' i else p j' (i+1) - p j i

/-- Reconstruction uses integer arithmetic and coefficient-one constraints. -/
noncomputable def integerConstraintForm (k q : ℕ) (hq : 0 < q)
    (r : InequalityIndex (k*q)) (v : FreeIndex k q hq → ℤ) : ℤ :=
  ringShapeForm (k*q) (fullData (reconstruct k q hq (1 : ℤ) v)) r

theorem shapeForm_intCast (m : ℕ) (p : ℤ → ℤ → ℤ) (r : InequalityIndex m) :
    shapeForm m (fun j i => (p j i : ℝ)) r = ((ringShapeForm m p r : ℤ) : ℝ) := by
  rcases r with ⟨b,c⟩ | ⟨mirror,b,c⟩
  · cases b <;> simp [shapeForm, ringShapeForm]
  · cases mirror <;> cases b <;> simp [shapeForm, ringShapeForm]

/-- The real affine constraint agrees with integer reconstruction on integer vectors. -/
theorem constraintForm_intCast (k q : ℕ) (hq : 0 < q)
    (r : InequalityIndex (k*q)) (v : FreeIndex k q hq → ℤ) :
    constraintForm k q hq r (fun i => (v i : ℝ)) = (integerConstraintForm k q hq r v : ℝ) := by
  have hr := reconstruct_intCast k q hq (1 : ℤ) v
  simp only [Int.cast_one] at hr
  unfold constraintForm integerConstraintForm
  rw [hr, fullData_intCast]
  exact shapeForm_intCast (k*q) _ r

/-- Subtracting the constant term of the affine constraint gives a real linear map. -/
noncomputable def constraintLinearMap (k q : ℕ) (hq : 0 < q) (r : InequalityIndex (k*q)) :
    (FreeIndex k q hq → ℝ) →ₗ[ℝ] ℝ where
  toFun v := constraintForm k q hq r v - constraintForm k q hq r 0
  map_add' u v := by
    have h₁ := constraintForm_mix k q hq r u v (1/2) (1/2) (by norm_num)
    have h₂ := constraintForm_mix k q hq r (u+v) 0 (1/2) (1/2) (by norm_num)
    have he : (1/2 : ℝ) • (u+v) + (1/2 : ℝ) • (0 : FreeIndex k q hq → ℝ) =
        (1/2 : ℝ) • u + (1/2 : ℝ) • v := by simp [smul_add]
    rw [he] at h₂
    linarith
  map_smul' a v := by
    have h := constraintForm_mix k q hq r v 0 a (1-a) (by ring)
    simp only [smul_zero, add_zero] at h
    change constraintForm k q hq r (a • v) - constraintForm k q hq r 0 =
      a * (constraintForm k q hq r v - constraintForm k q hq r 0)
    rw [h]
    ring

/-- Finite-coordinate affine expansion in the standard unit vectors. -/
theorem constraintForm_expansion (k q : ℕ) (hq : 0 < q) (r : InequalityIndex (k*q))
    (v : FreeIndex k q hq → ℝ) :
    constraintForm k q hq r v = constraintForm k q hq r 0 +
      ∑ i, v i * (constraintForm k q hq r (Pi.single i 1) - constraintForm k q hq r 0) := by
  classical
  have h := congrArg (constraintLinearMap k q hq r) (pi_eq_sum_univ' v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change constraintForm k q hq r v - constraintForm k q hq r 0 =
    ∑ i, v i * (constraintForm k q hq r (Pi.single i 1) - constraintForm k q hq r 0) at h
  linarith

/-- Integral normal vectors obtained by evaluating reconstructed integer unit vectors. -/
noncomputable def constraintCoefficients (k q : ℕ) (hq : 0 < q) :
    InequalityIndex (k*q) → FreeIndex k q hq → ℤ := by
  classical
  exact fun r i => integerConstraintForm k q hq r (Pi.single i 1) -
    integerConstraintForm k q hq r 0

/-- Integral right-hand sides are the negatives of the constant terms. -/
noncomputable def constraintConstants (k q : ℕ) (hq : 0 < q) : InequalityIndex (k*q) → ℤ :=
  fun r => -integerConstraintForm k q hq r 0

private theorem constraintForm_zero_cast (k q : ℕ) (hq : 0 < q) (r : InequalityIndex (k*q)) :
    constraintForm k q hq r 0 = (integerConstraintForm k q hq r 0 : ℝ) := by
  have h := constraintForm_intCast k q hq r 0
  have he : (fun i => ((0 : FreeIndex k q hq → ℤ) i : ℝ)) =
      (0 : FreeIndex k q hq → ℝ) := by funext i; simp
  rw [he] at h
  exact h

private theorem constraintForm_single_cast (k q : ℕ) (hq : 0 < q)
    (r : InequalityIndex (k*q)) (i : FreeIndex k q hq) :
    constraintForm k q hq r (Pi.single i 1) =
      (integerConstraintForm k q hq r (Pi.single i 1) : ℝ) := by
  classical
  have he : (fun j => ((Pi.single (M := fun _ => ℤ) i 1 j : ℤ) : ℝ)) = Pi.single i (1 : ℝ) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  rw [← he]
  exact constraintForm_intCast k q hq r (Pi.single i 1)

/-- Each real source constraint has the explicit integral affine expansion. -/
theorem constraintForm_integral_expansion (k q : ℕ) (hq : 0 < q)
    (r : InequalityIndex (k*q)) (v : FreeIndex k q hq → ℝ) :
    constraintForm k q hq r v =
      (∑ i, (constraintCoefficients k q hq r i : ℝ) * v i) - (constraintConstants k q hq r : ℝ) := by
  classical
  rw [constraintForm_expansion]
  simp_rw [constraintForm_single_cast, constraintForm_zero_cast]
  simp only [constraintCoefficients, constraintConstants, Int.cast_sub, Int.cast_neg]
  rw [sub_neg_eq_add, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- The actual source region is the intersection of finitely many integral halfspaces. -/
theorem region_integral_halfspaces (k q : ℕ) (hq : 0 < q) :
    region k q hq = {v | ∀ r : InequalityIndex (k*q),
      (∑ i, (constraintCoefficients k q hq r i : ℝ) * v i) ≤ (constraintConstants k q hq r : ℝ)} := by
  rw [← weak_constraintRegion_eq]
  ext v
  change (∀ r, constraintForm k q hq r v ≤ 0) ↔ _
  simp_rw [constraintForm_integral_expansion]
  constructor
  · intro h r
    have hr := h r
    linarith
  · intro h r
    have hr := h r
    linarith

/-- Existence of a finite integral-coefficient H-system in the actual free coordinates. -/
theorem region_exists_integral_halfspaces (k q : ℕ) (hq : 0 < q) :
    ∃ (A : InequalityIndex (k*q) → FreeIndex k q hq → ℤ)
      (b : InequalityIndex (k*q) → ℤ),
      region k q hq = {v | ∀ r, (∑ i, (A r i : ℝ) * v i) ≤ (b r : ℝ)} :=
  ⟨constraintCoefficients k q hq, constraintConstants k q hq, region_integral_halfspaces k q hq⟩

end EhrhartPoly.Unitary.Polytope
