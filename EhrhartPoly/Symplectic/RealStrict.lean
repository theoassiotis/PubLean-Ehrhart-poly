import EhrhartPoly.Symplectic.FreeCoordinates
import EhrhartPoly.Symplectic.Counting
import EhrhartPoly.Symplectic.Polytope
import EhrhartPoly.Geometry.FiniteAffine
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Strict real symplectic constraints in the exact zero-based source chart.
Strict bounds apply only to actual cells; padding remains zero. No Haar identity,
Ehrhart theorem or assumed relative-interior statement is used. -/
set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Symplectic
open BaileyKeating

structure StrictRealReducedPattern (m : ℕ) (L : ℝ) (x : RealGrid) : Prop where
  padding : ∀ r j, ¬FreeCell m r j → x r j = 0
  bounds : ∀ r j, FreeCell m r j → 0 < x r j ∧ x r j < L
  lower_up : ∀ r j, r+1 < m → 2*j ≤ r → x r j < x (r+1) j
  lower_down : ∀ r j, r+1 < m → 2*(j+1) ≤ r+1 → x (r+1) (j+1) < x r j
  upper_up : ∀ r j, r+1 < m → 2*j ≤ r → x (BaileyKeating.mirror m r) j < x (BaileyKeating.mirror m (r+1)) j
  upper_down : ∀ r j, r+1 < m → 2*(j+1) ≤ r+1 →
    x (BaileyKeating.mirror m (r+1)) (j+1) < x (BaileyKeating.mirror m r) j

/-- Weakening also covers empty cell domains when the height is nonnegative. -/
theorem StrictRealReducedPattern.weaken {m : ℕ} {L : ℝ} {x : RealGrid}
    (h : StrictRealReducedPattern m L x) (hL : 0 ≤ L) : RealReducedPattern m L x := by
  refine ⟨h.padding, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j
    by_cases hc : FreeCell m r j
    · exact (h.bounds r j hc).1.le
    · rw [h.padding r j hc]
  · intro r j
    by_cases hc : FreeCell m r j
    · exact (h.bounds r j hc).2.le
    · rw [h.padding r j hc]
      exact hL
  · intro r j hr hj; exact (h.lower_up r j hr hj).le
  · intro r j hr hj; exact (h.lower_down r j hr hj).le
  · intro r j hr hj; exact (h.upper_up r j hr hj).le
  · intro r j hr hj; exact (h.upper_down r j hr hj).le

theorem StrictRealReducedPattern.smul {m : ℕ} {L : ℝ} {x : RealGrid}
    (h : StrictRealReducedPattern m L x) (a : ℝ) (ha : 0 < a) :
    StrictRealReducedPattern m (a*L) (a • x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j hc
    change a*x r j = 0
    rw [h.padding r j hc, mul_zero]
  · intro r j hc
    exact ⟨mul_pos ha (h.bounds r j hc).1, mul_lt_mul_of_pos_left (h.bounds r j hc).2 ha⟩
  · intro r j hr hj; exact mul_lt_mul_of_pos_left (h.lower_up r j hr hj) ha
  · intro r j hr hj; exact mul_lt_mul_of_pos_left (h.lower_down r j hr hj) ha
  · intro r j hr hj; exact mul_lt_mul_of_pos_left (h.upper_up r j hr hj) ha
  · intro r j hr hj; exact mul_lt_mul_of_pos_left (h.upper_down r j hr hj) ha

def strictSourceRegion {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (L : ℝ) : Set (SourceFreeCell k q → ℝ) :=
  {u | StrictRealReducedPattern (2*(k*q)) L (extendCellVector (sourceReconstruct hk hq u))}

theorem strictSourceRegion_subset_sourceRealRegion {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (L : ℝ) (hL : 0 ≤ L) : strictSourceRegion hk hq L ⊆ sourceRealRegion hk hq L :=
  fun _ h => h.weaken hL

/-- Forgetting strictness retains the complete native balances. -/
def weakenStrictPattern {N k q : ℕ} (p : StrictPattern N k q) : WeakPattern N k q where
  val := p.val
  outside := p.outside
  bounds j i hc := ⟨(p.bounds j i hc).1.le, (p.bounds j i hc).2.le⟩
  forward := p.forward.weak
  reverse := p.reverse.weak
  balance := p.balance

private theorem strictHalf_nat (m : ℕ) (p : PatternData) (h : HalfInterlaces true m p) :
    (∀ r c : ℕ, r+1 < 2*m → 2*c ≤ r →
      p ((r : ℤ)+1) ((c : ℤ)+1) < p ((r : ℤ)+2) ((c : ℤ)+1)) ∧
    (∀ r c : ℕ, r+1 < 2*m → 2*(c+1) ≤ r+1 →
      p ((r : ℤ)+2) ((c : ℤ)+2) < p ((r : ℤ)+1) ((c : ℤ)+1)) := by
  constructor
  · intro r c hr hc
    let t := r/2+1
    have ht : 1 ≤ t := by dsimp [t]; omega
    by_cases he : r%2=0
    · have htm : t ≤ m := by dsimp [t]; omega
      have hrow₁ : (r : ℤ)+1 = 2*t-1 := by dsimp [t]; omega
      have hrow₂ : (r : ℤ)+2 = 2*t := by dsimp [t]; omega
      rw [hrow₁,hrow₂]
      exact h.1 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)
    · have htm : t < m := by dsimp [t]; omega
      have hrow₁ : (r : ℤ)+1 = 2*t := by dsimp [t]; omega
      have hrow₂ : (r : ℤ)+2 = 2*t+1 := by dsimp [t]; omega
      rw [hrow₁,hrow₂]
      exact (h.2.2 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)).2
  · intro r c hr hc
    let t := r/2+1
    have ht : 1 ≤ t := by dsimp [t]; omega
    by_cases he : r%2=0
    · have htm : t ≤ m := by dsimp [t]; omega
      have hrow₁ : (r : ℤ)+1 = 2*t-1 := by dsimp [t]; omega
      have hrow₂ : (r : ℤ)+2 = 2*t := by dsimp [t]; omega
      rw [hrow₁,hrow₂]
      have hh : p (2*t) (((c : ℤ)+1)+1) < p (2*t-1) ((c : ℤ)+1) :=
        h.2.1 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)
      convert hh using 1 <;> congr 1 <;> omega
    · have htm : t < m := by dsimp [t]; omega
      have hrow₁ : (r : ℤ)+1 = 2*t := by dsimp [t]; omega
      have hrow₂ : (r : ℤ)+2 = 2*t+1 := by dsimp [t]; omega
      rw [hrow₁,hrow₂]
      have hh : p (2*t+1) (((c : ℤ)+1)+1) < p (2*t) ((c : ℤ)+1) :=
        (h.2.2 t ht htm ((c : ℤ)+1) (by omega) (by dsimp [t]; omega)).1
      convert hh using 1 <;> congr 1 <;> omega

def strictPatternRealGrid {N k q : ℕ} (p : StrictPattern N k q) : RealGrid :=
  fun r c => (p.val ((r : ℤ)+1) ((c : ℤ)+1) : ℝ)

/-- Every actual strict native pattern gives the exact strict real reduced shape. -/
theorem strictPatternRealGrid_strict {N k q : ℕ} (p : StrictPattern N k q) :
    StrictRealReducedPattern (2*(k*q)) N (strictPatternRealGrid p) := by
  have hf := strictHalf_nat (k*q) p.val p.forward
  have hr := strictHalf_nat (k*q) (mirrorData (k*q) p.val) p.reverse
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c hc
    simp [strictPatternRealGrid, p.outside _ _ ((patternCell_freeCell_iff (k*q) r c).not.mpr hc)]
  · intro r c hc
    have hb := p.bounds _ _ ((patternCell_freeCell_iff (k*q) r c).mpr hc)
    simp only [patternLE, ite_true] at hb
    dsimp [strictPatternRealGrid]
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · intro r c hrow hcol
    have hh := hf.1 r c hrow hcol
    have he : p.val ((r : ℤ)+1) ((c : ℤ)+1) < p.val (((r+1 : ℕ) : ℤ)+1) ((c : ℤ)+1) := by
      convert hh using 1 <;> congr 1 <;> omega
    dsimp [strictPatternRealGrid]
    exact_mod_cast he
  · intro r c hrow hcol
    have hh := hf.2 r c hrow hcol
    have he : p.val (((r+1 : ℕ) : ℤ)+1) (((c+1 : ℕ) : ℤ)+1) < p.val ((r : ℤ)+1) ((c : ℤ)+1) := by
      convert hh using 1 <;> congr 1 <;> omega
    dsimp [strictPatternRealGrid]
    exact_mod_cast he
  · intro r c hrow hcol
    have hh := hr.1 r c hrow hcol
    dsimp [mirrorData] at hh
    have he : p.val ((BaileyKeating.mirror (2*(k*q)) r : ℤ)+1) ((c : ℤ)+1) <
        p.val ((BaileyKeating.mirror (2*(k*q)) (r+1) : ℤ)+1) ((c : ℤ)+1) := by
      convert hh using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega
    dsimp [strictPatternRealGrid]
    exact_mod_cast he
  · intro r c hrow hcol
    have hh := hr.2 r c hrow hcol
    dsimp [mirrorData] at hh
    have he : p.val ((BaileyKeating.mirror (2*(k*q)) (r+1) : ℤ)+1) (((c+1 : ℕ) : ℤ)+1) <
        p.val ((BaileyKeating.mirror (2*(k*q)) r : ℤ)+1) ((c : ℤ)+1) := by
      convert hh using 1 <;> congr 1 <;> simp only [BaileyKeating.mirror] <;> omega
    dsimp [strictPatternRealGrid]
    exact_mod_cast he

/-- Literal free coordinates of a strict native pattern, still integer-valued. -/
def strictCoordinates {N k q : ℕ} (hk : 0 < k) (hq : 0 < q) (p : StrictPattern N k q) :
    SourceFreeCell k q → ℤ := (weakPatternFreeEquiv N k q hk hq (weakenStrictPattern p)).val

theorem strictCoordinates_reconstruct {N k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (p : StrictPattern N k q) (r c : ℕ) :
    extendCellVector (sourceReconstruct hk hq (strictCoordinates hk hq p)) r c =
      p.val ((r : ℤ)+1) ((c : ℤ)+1) := by
  have h := weakPatternFreeEquiv_symm_val N k q hk hq
    (weakPatternFreeEquiv N k q hk hq (weakenStrictPattern p)) r c
  rw [(weakPatternFreeEquiv N k q hk hq).symm_apply_apply] at h
  exact h.symm

theorem strictCoordinates_real_grid {N k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (p : StrictPattern N k q) :
    extendCellVector (sourceReconstruct hk hq (fun c => (strictCoordinates hk hq p c : ℝ))) =
      strictPatternRealGrid p := by
  rw [Polytope.reconstructedGrid_intCast]
  funext r c
  rw [strictCoordinates_reconstruct]
  rfl

/-- Strict native patterns satisfy the exact source real strict inequalities after projection. -/
theorem strictCoordinates_mem_strictSourceRegion {N k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (p : StrictPattern N k q) :
    (fun c => (strictCoordinates hk hq p c : ℝ)) ∈ strictSourceRegion hk hq (N : ℝ) := by
  change StrictRealReducedPattern _ _ _
  rw [strictCoordinates_real_grid]
  exact strictPatternRealGrid_strict p

theorem sourceReconstruct_real_smul {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (a : ℝ) (u : SourceFreeCell k q → ℝ) :
    sourceReconstruct hk hq (a • u) = a • sourceReconstruct hk hq u := by
  have h := congrArg (fun v : balancedCellSubmodule ℝ k q => v.val)
    ((sourceBalancedLinearEquiv (R := ℝ) hk hq).map_smul a u)
  exact h

theorem strictSourceRegion_smul {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {L : ℝ} {u : SourceFreeCell k q → ℝ} (h : u ∈ strictSourceRegion hk hq L)
    (a : ℝ) (ha : 0 < a) : a • u ∈ strictSourceRegion hk hq (a*L) := by
  change StrictRealReducedPattern _ _ _
  rw [sourceReconstruct_real_smul, extendCellVector_smul]
  exact h.smul a ha

/-- Corrected source shift applied to the proved all-zero weak pattern. -/
def shiftedZeroPattern (k q : ℕ) : StrictPattern (2*(k*q)+1) k q := by
  simpa only [zero_add] using patternShiftEquiv 0 k q (zeroPattern 0 k q)

/-- A concrete strict feasible point: project the shifted zero pattern and divide by its height. -/
def strictPoint (k q : ℕ) (hk : 0 < k) (hq : 0 < q) : SourceFreeCell k q → ℝ :=
  (((2*(k*q)+1 : ℕ) : ℝ))⁻¹ •
    (fun c => (strictCoordinates hk hq (shiftedZeroPattern k q) c : ℝ))

theorem strictPoint_strict (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    strictPoint k q hk hq ∈ strictSourceRegion hk hq 1 := by
  have ha : 0 < (((2*(k*q)+1 : ℕ) : ℝ)) := by positivity
  have h := strictCoordinates_mem_strictSourceRegion hk hq (shiftedZeroPattern k q)
  have hs := strictSourceRegion_smul hk hq h (((2*(k*q)+1 : ℕ) : ℝ))⁻¹ (inv_pos.mpr ha)
  simpa only [strictPoint, inv_mul_cancel₀ (ne_of_gt ha)] using hs

theorem strictPoint_mem_region (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    strictPoint k q hk hq ∈ Polytope.region k q hk hq :=
  strictSourceRegion_subset_sourceRealRegion hk hq 1 zero_le_one (strictPoint_strict k q hk hq)

theorem strictSourceRegion_nonempty (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (strictSourceRegion hk hq 1).Nonempty := ⟨strictPoint k q hk hq, strictPoint_strict k q hk hq⟩

/-- Finite lower-half up edges; the same indices enumerate their reflected edges. -/
abbrev UpEdgeIndex (m : ℕ) := {c : Fin m × Fin m // c.1.val+1 < m ∧ 2*c.2.val ≤ c.1.val}
abbrev DownEdgeIndex (m : ℕ) := {c : Fin m × Fin m // c.1.val+1 < m ∧ 2*(c.2.val+1) ≤ c.1.val+1}

instance (m : ℕ) : Fintype (UpEdgeIndex m) := Fintype.ofFinite _
instance (m : ℕ) : Fintype (DownEdgeIndex m) := Fintype.ofFinite _

abbrev SourceInequalityIndex (m : ℕ) :=
  (Bool × ReducedCell m) ⊕ (Bool × (UpEdgeIndex m ⊕ DownEdgeIndex m))

/-- All bounds and all four edge orientations, as affine forms with right-hand side zero. -/
def sourceShapeForm (m : ℕ) (x : RealGrid) : SourceInequalityIndex m → ℝ
  | Sum.inl (upper,c) => if upper then x c.val.1.val c.val.2.val-1 else -x c.val.1.val c.val.2.val
  | Sum.inr (mir,Sum.inl c) =>
    if mir then x (BaileyKeating.mirror m c.val.1.val) c.val.2.val -
      x (BaileyKeating.mirror m (c.val.1.val+1)) c.val.2.val
    else x c.val.1.val c.val.2.val - x (c.val.1.val+1) c.val.2.val
  | Sum.inr (mir,Sum.inr c) =>
    if mir then x (BaileyKeating.mirror m (c.val.1.val+1)) (c.val.2.val+1) -
      x (BaileyKeating.mirror m c.val.1.val) c.val.2.val
    else x (c.val.1.val+1) (c.val.2.val+1) - x c.val.1.val c.val.2.val

private def upEdgeIndex (m r j : ℕ) (hr : r+1 < m) (hj : 2*j ≤ r) : UpEdgeIndex m :=
  ⟨(⟨r,by omega⟩,⟨j,by omega⟩),hr,hj⟩
private def downEdgeIndex (m r j : ℕ) (hr : r+1 < m) (hj : 2*(j+1) ≤ r+1) : DownEdgeIndex m :=
  ⟨(⟨r,by omega⟩,⟨j,by omega⟩),hr,hj⟩

/-- The finite forms are exactly the actual weak source-shape inequalities. -/
theorem sourceForms_nonpos_iff (m : ℕ) (x : RealGrid)
    (hp : ∀ r j, ¬FreeCell m r j → x r j = 0) :
    (∀ a : SourceInequalityIndex m, sourceShapeForm m x a ≤ 0) ↔ RealReducedPattern m 1 x := by
  constructor
  · intro h
    refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r j
      by_cases hc : FreeCell m r j
      · let c := reducedCellOfFree hc
        have hh := h (Sum.inl (false,c))
        dsimp [sourceShapeForm,c,reducedCellOfFree] at hh
        linarith
      · rw [hp r j hc]
    · intro r j
      by_cases hc : FreeCell m r j
      · let c := reducedCellOfFree hc
        have hh := h (Sum.inl (true,c))
        dsimp [sourceShapeForm,c,reducedCellOfFree] at hh
        linarith
      · rw [hp r j hc]
        norm_num
    · intro r j hr hj
      have hh := h (Sum.inr (false,Sum.inl (upEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,upEdgeIndex] at hh
      linarith
    · intro r j hr hj
      have hh := h (Sum.inr (false,Sum.inr (downEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,downEdgeIndex] at hh
      linarith
    · intro r j hr hj
      have hh := h (Sum.inr (true,Sum.inl (upEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,upEdgeIndex] at hh
      linarith
    · intro r j hr hj
      have hh := h (Sum.inr (true,Sum.inr (downEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,downEdgeIndex] at hh
      linarith
  · intro h a
    rcases a with ⟨b,c⟩ | ⟨mir,c⟩
    · have hn := h.nonneg c.val.1.val c.val.2.val
      have hb := h.bound c.val.1.val c.val.2.val
      cases b <;> dsimp [sourceShapeForm] <;> linarith
    · rcases c with c | c
      · have h₁ := h.lower_up c.val.1.val c.val.2.val c.property.1 c.property.2
        have h₂ := h.upper_up c.val.1.val c.val.2.val c.property.1 c.property.2
        cases mir <;> dsimp [sourceShapeForm] <;> linarith
      · have h₁ := h.lower_down c.val.1.val c.val.2.val c.property.1 c.property.2
        have h₂ := h.upper_down c.val.1.val c.val.2.val c.property.1 c.property.2
        cases mir <;> dsimp [sourceShapeForm] <;> linarith

/-- The strict versions of exactly the same forms are the actual strict source shape. -/
theorem sourceForms_neg_iff (m : ℕ) (x : RealGrid)
    (hp : ∀ r j, ¬FreeCell m r j → x r j = 0) :
    (∀ a : SourceInequalityIndex m, sourceShapeForm m x a < 0) ↔ StrictRealReducedPattern m 1 x := by
  constructor
  · intro h
    refine ⟨hp, ?_, ?_, ?_, ?_, ?_⟩
    · intro r j hc
      let c := reducedCellOfFree hc
      have h₀ := h (Sum.inl (false,c))
      have h₁ := h (Sum.inl (true,c))
      dsimp [sourceShapeForm,c,reducedCellOfFree] at h₀ h₁
      constructor <;> linarith
    · intro r j hr hj
      have hh := h (Sum.inr (false,Sum.inl (upEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,upEdgeIndex] at hh
      linarith
    · intro r j hr hj
      have hh := h (Sum.inr (false,Sum.inr (downEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,downEdgeIndex] at hh
      linarith
    · intro r j hr hj
      have hh := h (Sum.inr (true,Sum.inl (upEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,upEdgeIndex] at hh
      linarith
    · intro r j hr hj
      have hh := h (Sum.inr (true,Sum.inr (downEdgeIndex m r j hr hj)))
      dsimp [sourceShapeForm,downEdgeIndex] at hh
      linarith
  · intro h a
    rcases a with ⟨b,c⟩ | ⟨mir,c⟩
    · have hb := h.bounds c.val.1.val c.val.2.val c.property
      cases b <;> dsimp [sourceShapeForm] <;> linarith
    · rcases c with c | c
      · have h₁ := h.lower_up c.val.1.val c.val.2.val c.property.1 c.property.2
        have h₂ := h.upper_up c.val.1.val c.val.2.val c.property.1 c.property.2
        cases mir <;> dsimp [sourceShapeForm] <;> linarith
      · have h₁ := h.lower_down c.val.1.val c.val.2.val c.property.1 c.property.2
        have h₂ := h.upper_down c.val.1.val c.val.2.val c.property.1 c.property.2
        cases mir <;> dsimp [sourceShapeForm] <;> linarith

/-- Real reconstruction as an ordinary linear map on the exact free-coordinate space. -/
def sourceReconstructionLinear (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (SourceFreeCell k q → ℝ) →ₗ[ℝ] CellVector (2*(k*q)) ℝ :=
  (balancedCellSubmodule ℝ k q).subtype.comp (sourceBalancedLinearEquiv (R := ℝ) hk hq).toLinearMap

@[simp] theorem sourceReconstructionLinear_apply (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (u : SourceFreeCell k q → ℝ) : sourceReconstructionLinear k q hk hq u = sourceReconstruct hk hq u := rfl

@[fun_prop] theorem continuous_sourceReconstruct_real (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Continuous (sourceReconstruct (R := ℝ) hk hq) :=
  (sourceReconstructionLinear k q hk hq).continuous_of_finiteDimensional

theorem sourceReconstruct_real_mix (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (a b : ℝ) (u v : SourceFreeCell k q → ℝ) :
    sourceReconstruct hk hq (a • u+b • v) = a • sourceReconstruct hk hq u+b • sourceReconstruct hk hq v := by
  change sourceReconstructionLinear k q hk hq (a • u+b • v) =
    a • sourceReconstructionLinear k q hk hq u+b • sourceReconstructionLinear k q hk hq v
  rw [map_add,map_smul,map_smul]

/-- Every listed source form is affine on real reduced data. -/
theorem sourceShapeForm_mix (m : ℕ) (r : SourceInequalityIndex m) (x y : RealGrid)
    (a b : ℝ) (hab : a+b=1) :
    sourceShapeForm m (a • x+b • y) r = a*sourceShapeForm m x r+b*sourceShapeForm m y r := by
  rcases r with ⟨c,i⟩ | ⟨mir,c⟩
  · cases c <;> simp only [sourceShapeForm, Bool.false_eq_true, ite_false, ite_true,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> nlinarith [hab]
  · rcases c with c | c
    · cases mir <;> simp only [sourceShapeForm, Bool.false_eq_true, ite_false, ite_true,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    · cases mir <;> simp only [sourceShapeForm, Bool.false_eq_true, ite_false, ite_true,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The exact finite list of inequalities after source pivot reconstruction. -/
def sourceConstraintForm (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (r : SourceInequalityIndex (2*(k*q))) (u : SourceFreeCell k q → ℝ) : ℝ :=
  sourceShapeForm (2*(k*q)) (extendCellVector (sourceReconstruct hk hq u)) r

theorem continuous_sourceConstraintForm (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (r : SourceInequalityIndex (2*(k*q))) : Continuous (sourceConstraintForm k q hk hq r) := by
  change Continuous (fun u => sourceShapeForm (2*(k*q)) (extendCellVector (sourceReconstruct hk hq u)) r)
  rcases r with ⟨c,i⟩ | ⟨mir,c⟩
  · cases c <;> dsimp [sourceShapeForm] <;> fun_prop
  · rcases c with c | c
    · cases mir <;> dsimp [sourceShapeForm] <;> fun_prop
    · cases mir <;> dsimp [sourceShapeForm] <;> fun_prop

theorem sourceConstraintForm_mix (k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (r : SourceInequalityIndex (2*(k*q))) (u v : SourceFreeCell k q → ℝ)
    (a b : ℝ) (hab : a+b=1) :
    sourceConstraintForm k q hk hq r (a • u+b • v) =
      a*sourceConstraintForm k q hk hq r u+b*sourceConstraintForm k q hk hq r v := by
  unfold sourceConstraintForm
  rw [sourceReconstruct_real_mix,extendCellVector_linear]
  exact sourceShapeForm_mix (2*(k*q)) r _ _ a b hab

theorem weak_sourceConstraintRegion_eq (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    EhrhartPoly.Geometry.weakRegion (sourceConstraintForm k q hk hq) = sourceRealRegion hk hq 1 := by
  ext u
  exact sourceForms_nonpos_iff (2*(k*q)) _ (extendCellVector_padding _)

theorem strict_sourceConstraintRegion_eq (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    EhrhartPoly.Geometry.strictRegion (sourceConstraintForm k q hk hq) = strictSourceRegion hk hq 1 := by
  ext u
  exact sourceForms_neg_iff (2*(k*q)) _ (extendCellVector_padding _)

/-- Actual Euclidean interior in the exact free-coordinate space is given by strict source inequalities. -/
theorem sourceRealRegion_interior (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    interior (sourceRealRegion hk hq 1) = strictSourceRegion hk hq 1 := by
  rw [← weak_sourceConstraintRegion_eq k q hk hq, ← strict_sourceConstraintRegion_eq k q hk hq]
  exact EhrhartPoly.Geometry.interior_weakRegion_eq_strictRegion (sourceConstraintForm k q hk hq)
    (continuous_sourceConstraintForm k q hk hq)
    (fun r u v a b hab => sourceConstraintForm_mix k q hk hq r u v a b hab)
    (strictPoint k q hk hq)
    ((sourceForms_neg_iff (2*(k*q)) _ (extendCellVector_padding _)).mpr (strictPoint_strict k q hk hq))

/-- The source region has a genuine ambient interior point. -/
theorem sourceRealRegion_interior_nonempty (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (interior (sourceRealRegion hk hq 1)).Nonempty := by
  rw [sourceRealRegion_interior]
  exact strictSourceRegion_nonempty k q hk hq

theorem region_interior (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    interior (Polytope.region k q hk hq) = strictSourceRegion hk hq 1 :=
  sourceRealRegion_interior k q hk hq

end EhrhartPoly.Symplectic
