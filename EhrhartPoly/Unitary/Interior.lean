import EhrhartPoly.Unitary.Polytope
import EhrhartPoly.Unitary.StrictPoint
import EhrhartPoly.Geometry.FiniteAffine

/-! Exact Euclidean interior in the actual finite source free coordinates.
The finite list of affine inequalities includes bounds at every reconstructed
coordinate and both directions in both folded GT halves. A proved strict point
ensures that weak inequalities characterize the closure and strict inequalities
the interior. This is independent of any Ehrhart theorem. -/
namespace EhrhartPoly.Unitary.Polytope
open Elimination Set

abbrev HalfIndex (m : ℕ) := {c : FullIndex m // c.val.1 < (m:ℤ)}
noncomputable instance (m : ℕ) : Fintype (HalfIndex m) := Fintype.ofFinite _

/-- Bounds and the two orientations in each of the two interlacing halves. -/
abbrev InequalityIndex (m : ℕ) := (Bool × FullIndex m) ⊕ (Bool × Bool × HalfIndex m)

def shapeForm (m : ℕ) (p : RealData) : InequalityIndex m → ℝ
  | Sum.inl (upper,c) => if upper then p c.val.1 c.val.2 - 1 else -p c.val.1 c.val.2
  | Sum.inr (mirror,upper,c) =>
    let t := c.val.val.1
    let i := c.val.val.2
    let j := if mirror then 2*(m:ℤ)-t else t
    let j' := if mirror then 2*(m:ℤ)-t-1 else t+1
    if upper then p j i - p j' i else p j' (i+1) - p j i

private def halfIndex {m : ℕ} {t i : ℤ} (ht : 1 ≤ t) (htm : t < (m:ℤ))
    (hi : 1 ≤ i) (hit : i ≤ t) : HalfIndex m :=
  ⟨⟨(t,i), cell_left ht htm.le hi hit⟩, htm⟩

private theorem half_conditions {m : ℕ} (c : HalfIndex m) :
    1 ≤ c.val.val.1 ∧ c.val.val.1 < (m:ℤ) ∧
      1 ≤ c.val.val.2 ∧ c.val.val.2 ≤ c.val.val.1 := by
  have hw := c.val.property.2.2.2
  rw [width_left c.property.le] at hw
  exact ⟨c.val.property.1,c.property,c.val.property.2.2.1,hw⟩

theorem shapeForms_nonpos_iff (m : ℕ) (p : RealData) :
    (∀ r : InequalityIndex m, shapeForm m p r ≤ 0) ↔ RealShape (m:ℤ) 1 p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j i hc
      let c : FullIndex m := ⟨(j,i),hc⟩
      have h0 := h (Sum.inl (false,c))
      have h1 := h (Sum.inl (true,c))
      dsimp [shapeForm,c] at h0 h1
      constructor <;> linarith
    · intro t i ht htm hi hit
      let c := halfIndex ht htm hi hit
      have h0 := h (Sum.inr (false,false,c))
      have h1 := h (Sum.inr (false,true,c))
      dsimp [shapeForm,c,halfIndex] at h0 h1
      constructor <;> linarith
    · intro t i ht htm hi hit
      let c := halfIndex ht htm hi hit
      have h0 := h (Sum.inr (true,false,c))
      have h1 := h (Sum.inr (true,true,c))
      dsimp [shapeForm,c,halfIndex] at h0 h1
      constructor <;> linarith
  · intro h r
    rcases r with ⟨b,c⟩ | ⟨mirror,b,c⟩
    · have hc := h.1 c.val.1 c.val.2 c.property
      cases b <;> dsimp [shapeForm] <;> linarith
    · obtain ⟨ht,htm,hi,hit⟩ := half_conditions c
      have hL := h.2.1 c.val.val.1 c.val.val.2 ht htm hi hit
      have hR := h.2.2 c.val.val.1 c.val.val.2 ht htm hi hit
      cases mirror <;> cases b <;> dsimp [shapeForm] <;> linarith

theorem shapeForms_neg_iff (m : ℕ) (p : RealData) :
    (∀ r : InequalityIndex m, shapeForm m p r < 0) ↔ RealStrictShape (m:ℤ) 1 p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j i hc
      let c : FullIndex m := ⟨(j,i),hc⟩
      have h0 := h (Sum.inl (false,c))
      have h1 := h (Sum.inl (true,c))
      dsimp [shapeForm,c] at h0 h1
      constructor <;> linarith
    · intro t i ht htm hi hit
      let c := halfIndex ht htm hi hit
      have h0 := h (Sum.inr (false,false,c))
      have h1 := h (Sum.inr (false,true,c))
      dsimp [shapeForm,c,halfIndex] at h0 h1
      constructor <;> linarith
    · intro t i ht htm hi hit
      let c := halfIndex ht htm hi hit
      have h0 := h (Sum.inr (true,false,c))
      have h1 := h (Sum.inr (true,true,c))
      dsimp [shapeForm,c,halfIndex] at h0 h1
      constructor <;> linarith
  · intro h r
    rcases r with ⟨b,c⟩ | ⟨mirror,b,c⟩
    · have hc := h.1 c.val.1 c.val.2 c.property
      cases b <;> dsimp [shapeForm] <;> linarith
    · obtain ⟨ht,htm,hi,hit⟩ := half_conditions c
      have hL := h.2.1 c.val.val.1 c.val.val.2 ht htm hi hit
      have hR := h.2.2 c.val.val.1 c.val.val.2 ht htm hi hit
      cases mirror <;> cases b <;> dsimp [shapeForm] <;> linarith

theorem continuous_shapeForm (m : ℕ) (r : InequalityIndex m) :
    Continuous (fun p : RealData => shapeForm m p r) := by
  rcases r with ⟨b,c⟩ | ⟨mirror,b,c⟩
  · cases b <;> dsimp [shapeForm] <;> fun_prop
  · cases mirror <;> cases b <;> dsimp [shapeForm] <;> fun_prop

theorem shapeForm_mix (m : ℕ) (r : InequalityIndex m) (p q : RealData)
    (a b : ℝ) (hab : a+b=1) :
    shapeForm m (a • p+b • q) r = a*shapeForm m p r + b*shapeForm m q r := by
  rcases r with ⟨c,i⟩ | ⟨mirror,c,i⟩
  · cases c <;> simp only [shapeForm, Bool.false_eq_true, ite_false, ite_true,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith [hab]
  · cases mirror <;> cases c <;> simp only [shapeForm, Bool.false_eq_true, ite_false, ite_true,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

noncomputable def constraintForm (k q : ℕ) (hq : 0 < q)
    (r : InequalityIndex (k*q)) (v : FreeIndex k q hq → ℝ) : ℝ :=
  shapeForm (k*q) (fullData (reconstruct k q hq 1 v)) r

theorem continuous_constraintForm (k q : ℕ) (hq : 0 < q) (r : InequalityIndex (k*q)) :
    Continuous (constraintForm k q hq r) :=
  (continuous_shapeForm (k*q) r).comp
    ((continuous_fullData (k*q)).comp (continuous_reconstruct k q hq 1))

theorem constraintForm_mix (k q : ℕ) (hq : 0 < q) (r : InequalityIndex (k*q))
    (u v : FreeIndex k q hq → ℝ) (a b : ℝ) (hab : a+b=1) :
    constraintForm k q hq r (a • u+b • v) =
      a*constraintForm k q hq r u + b*constraintForm k q hq r v := by
  unfold constraintForm
  rw [reconstruct_mix k q hq 1 u v a b hab, fullData_mix]
  exact shapeForm_mix (k*q) r _ _ a b hab

theorem weak_constraintRegion_eq (k q : ℕ) (hq : 0 < q) :
    Geometry.weakRegion (constraintForm k q hq) = region k q hq := by
  ext v
  exact shapeForms_nonpos_iff (k*q) (fullData (reconstruct k q hq 1 v))

theorem strict_constraintRegion_eq (k q : ℕ) (hq : 0 < q) :
    Geometry.strictRegion (constraintForm k q hq) =
      {v | RealStrictShape ((k*q:ℕ):ℤ) 1 (fullData (reconstruct k q hq 1 v))} := by
  ext v
  exact shapeForms_neg_iff (k*q) (fullData (reconstruct k q hq 1 v))

/-- The actual source interior is precisely strict bounds and strict interlacing. -/
theorem region_interior (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    interior (region k q hq) =
      {v | RealStrictShape ((k*q:ℕ):ℤ) 1 (fullData (reconstruct k q hq 1 v))} := by
  rw [← weak_constraintRegion_eq, ← strict_constraintRegion_eq]
  exact Geometry.interior_weakRegion_eq_strictRegion (constraintForm k q hq)
    (continuous_constraintForm k q hq)
    (fun r u v a b hab => constraintForm_mix k q hq r u v a b hab)
    (strictPoint k q hq)
    ((shapeForms_neg_iff (k*q) _).2 (strictPoint_strict k q hk hq))

theorem region_interior_nonempty (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (interior (region k q hq)).Nonempty := by
  rw [region_interior k q hk hq]
  exact ⟨strictPoint k q hq, strictPoint_strict k q hk hq⟩

end EhrhartPoly.Unitary.Polytope
