import EhrhartPoly.Reuse.UnitaryPositiveEhrhart
import EhrhartPoly.Unitary.InteriorLattice
import EhrhartPoly.Geometry.GenericFanDirection

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Polytope
open Elimination Finset BaileyKeating.Ehrhart
open scoped Pointwise

/-- Linear defining forms of the actual homogenized source region. -/
def coneForm (k q : ℕ) (hq : 0 < q) (r : Option (InequalityIndex (k*q)))
    (x : Option (FreeIndex k q hq) → ℝ) : ℝ :=
  -integerLinearForm (homogeneousRows k q hq r) x

theorem coneForm_nonpos_iff (k q : ℕ) (hq : 0 < q) (x : Option (FreeIndex k q hq) → ℝ) :
    (∀ r, coneForm k q hq r x ≤ 0) ↔ x ∈ ehrhartCone k q hq := by
  rw [mem_ehrhartCone_iff, homogeneous_iff_rows]
  simp only [coneForm, integerLinearForm_apply, neg_nonpos]

theorem coneForm_none (k q : ℕ) (hq : 0 < q) (x : Option (FreeIndex k q hq) → ℝ) :
    coneForm k q hq none x = -x none := by
  rw [coneForm,integerLinearForm_apply,homogeneousRows_none]

theorem coneForm_some_one (k q : ℕ) (hq : 0 < q) (r : InequalityIndex (k*q))
    (u : FreeIndex k q hq → ℝ) :
    coneForm k q hq (some r) (fun c : Option (FreeIndex k q hq) => c.elim 1 u) = constraintForm k q hq r u := by
  rw [coneForm,integerLinearForm_apply,homogeneousRows_some,constraintForm_integral_expansion]
  simp only [Option.elim_none,Option.elim_some,mul_one]
  ring

theorem continuous_coneForm (k q : ℕ) (hq : 0 < q) (r : Option (InequalityIndex (k*q))) :
    Continuous (coneForm k q hq r) :=
  (integerLinearForm (homogeneousRows k q hq r)).continuous_of_finiteDimensional.neg

theorem coneForm_mix (k q : ℕ) (hq : 0 < q) (r : Option (InequalityIndex (k*q)))
    (x y : Option (FreeIndex k q hq) → ℝ) (a b : ℝ) :
    coneForm k q hq r (a • x + b • y) = a*coneForm k q hq r x + b*coneForm k q hq r y := by
  simp only [coneForm,map_add,map_smul,smul_eq_mul]
  ring

/-- An actual positive-height strict feasible point, not a full-span assumption. -/
theorem strict_cone_point (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∀ r, coneForm k q hq r (fun c : Option (FreeIndex k q hq) => c.elim 1 (strictPoint k q hq)) < 0 := by
  intro r
  cases r with
  | none => rw [coneForm_none]; norm_num
  | some r =>
    rw [coneForm_some_one]
    exact ((shapeForms_neg_iff (k*q) _).2 (strictPoint_strict k q hk hq)) r

/-- Ordinary interior of the homogenized cone is exactly its strict linear inequalities. -/
theorem ehrhartCone_interior (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    interior (ehrhartCone k q hq : Set _) = Geometry.strictRegion (coneForm k q hq) := by
  have heq : Geometry.weakRegion (coneForm k q hq) = (ehrhartCone k q hq : Set _) := by
    ext x
    exact coneForm_nonpos_iff k q hq x
  rw [← heq]
  exact Geometry.interior_weakRegion_eq_strictRegion (coneForm k q hq)
    (continuous_coneForm k q hq) (fun r x y a b _ => coneForm_mix k q hq r x y a b)
    (fun c : Option (FreeIndex k q hq) => c.elim 1 (strictPoint k q hq)) (strict_cone_point k q hk hq)

/-- At height one the cone interior is exactly the already proved source region interior. -/
theorem mem_cone_interior_one_iff (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (u : FreeIndex k q hq → ℝ) :
    (fun c : Option (FreeIndex k q hq) => c.elim 1 u) ∈ interior (ehrhartCone k q hq : Set _) ↔ u ∈ interior (region k q hq) := by
  rw [ehrhartCone_interior k q hk hq,region_interior k q hk hq]
  constructor
  · intro hx
    apply (shapeForms_neg_iff (k*q) _).1
    intro r
    change constraintForm k q hq r u < 0
    rw [← coneForm_some_one k q hq r u]
    exact hx (some r)
  · intro hu r
    cases r with
    | none => rw [coneForm_none]; norm_num
    | some r => rw [coneForm_some_one]; exact ((shapeForms_neg_iff (k*q) _).2 hu) r

/-- Cone and source interiors at a positive height have the same exact dilation. -/
theorem mem_cone_interior_height_iff (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (a : ℝ) (ha : 0 < a) (u : FreeIndex k q hq → ℝ) :
    (fun c : Option (FreeIndex k q hq) => c.elim a u) ∈ interior (ehrhartCone k q hq : Set _) ↔
      u ∈ a • interior (region k q hq) := by
  let v := a⁻¹ • u
  have hu : a • v = u := smul_inv_smul₀ ha.ne' u
  have hx : (fun c : Option (FreeIndex k q hq) => c.elim a u) = a • (fun c : Option (FreeIndex k q hq) => c.elim 1 v) := by
    funext c
    cases c with
    | none => simp
    | some i => change u i = a*v i; simpa only [Pi.smul_apply,smul_eq_mul] using (congrFun hu i).symm
  have hscale : (fun c : Option (FreeIndex k q hq) => c.elim a u) ∈ interior (ehrhartCone k q hq : Set _) ↔
      (fun c : Option (FreeIndex k q hq) => c.elim 1 v) ∈ interior (ehrhartCone k q hq : Set _) := by
    rw [ehrhartCone_interior k q hk hq,hx]
    change (∀ r, coneForm k q hq r (a • (fun c : Option (FreeIndex k q hq) => c.elim 1 v)) < 0) ↔ _
    have hs (r) : coneForm k q hq r (a • (fun c : Option (FreeIndex k q hq) => c.elim 1 v)) =
        a * coneForm k q hq r (fun c : Option (FreeIndex k q hq) => c.elim 1 v) := by
      simp only [coneForm,map_smul,smul_eq_mul]
      ring
    simp_rw [hs]
    exact forall_congr' (fun r => smul_neg_iff_of_pos_left ha)
  rw [hscale,mem_cone_interior_one_iff k q hk hq]
  constructor
  · intro hv
    exact ⟨v,hv,hu⟩
  · rintro ⟨w,hw,hwU⟩
    have hvw : v = w := by
      dsimp [v]
      rw [← hwU, inv_smul_smul₀ ha.ne']
    rwa [hvw]

end EhrhartPoly.Unitary.Polytope
