import EhrhartPoly.Unitary.Polytope
import EhrhartPoly.Unitary.Shift

set_option autoImplicit false

/-! An actual strict feasible point for the source reduced-coordinate region.
The point is obtained by the proved translation of a zero-height integer pattern,
then normalized to height one. No assertion about topological interior is made here. -/

namespace EhrhartPoly.Unitary
open Elimination
open scoped Pointwise

def weakenStrictPattern {m N : ℤ} (p : Pattern true m N) : Pattern false m N where
  val := p.val
  outside := p.outside
  bounds j i hcell := ⟨le_of_lt (p.bounds j i hcell).1, le_of_lt (p.bounds j i hcell).2⟩
  interlaces := p.interlaces_le

def weakenStrictUP {N k q : ℕ} (p : StrictUP N k q) : UP N k q :=
  ⟨weakenStrictPattern p.val, p.property⟩

theorem realStrictShape_le {m : ℤ} {N : ℝ} {p : RealData} (h : RealStrictShape m N p) :
    RealShape m N p := by
  refine ⟨?_, ?_, ?_⟩
  · intro j i hcell
    exact ⟨(h.1 j i hcell).1.le, (h.1 j i hcell).2.le⟩
  · intro t i ht htm hi hit
    exact ⟨(h.2.1 t i ht htm hi hit).1.le, (h.2.1 t i ht htm hi hit).2.le⟩
  · intro t i ht htm hi hit
    exact ⟨(h.2.2 t i ht htm hi hit).1.le, (h.2.2 t i ht htm hi hit).2.le⟩

theorem realStrictShape_smul_iff (m : ℤ) (a N : ℝ) (ha : 0 < a) (p : RealData) :
    RealStrictShape m (a * N) (a • p) ↔ RealStrictShape m N p := by
  constructor
  · rintro ⟨hb, hL, hR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j i hcell
      have h := hb j i hcell
      change 0 < a * p j i ∧ a * p j i < a * N at h
      refine ⟨?_, (mul_lt_mul_iff_right₀ ha).mp h.2⟩
      exact (mul_lt_mul_iff_right₀ ha).mp (by simpa only [mul_zero] using h.1)
    · intro t i ht htm hi hit
      have h := hL t i ht htm hi hit
      exact ⟨(mul_lt_mul_iff_right₀ ha).mp h.1, (mul_lt_mul_iff_right₀ ha).mp h.2⟩
    · intro t i ht htm hi hit
      have h := hR t i ht htm hi hit
      exact ⟨(mul_lt_mul_iff_right₀ ha).mp h.1, (mul_lt_mul_iff_right₀ ha).mp h.2⟩
  · rintro ⟨hb, hL, hR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j i hcell
      have h := hb j i hcell
      exact ⟨mul_pos ha h.1, mul_lt_mul_of_pos_left h.2 ha⟩
    · intro t i ht htm hi hit
      have h := hL t i ht htm hi hit
      exact ⟨mul_lt_mul_of_pos_left h.1 ha, mul_lt_mul_of_pos_left h.2 ha⟩
    · intro t i ht htm hi hit
      have h := hR t i ht htm hi hit
      exact ⟨mul_lt_mul_of_pos_left h.1 ha, mul_lt_mul_of_pos_left h.2 ha⟩

theorem int_strictShape_cast_iff (m N : ℤ) (p : Data) :
    ((∀ j i, Cell m j i → 0 < p j i ∧ p j i < N) ∧
      Interlaces m p (fun a b => a < b)) ↔
    RealStrictShape m (N : ℝ) (fun j i => (p j i : ℝ)) := by
  simp only [RealStrictShape, RealInterlaces, Interlaces, Int.cast_pos, Int.cast_lt]

theorem strictPattern_realStrictShape {m N : ℤ} (p : Pattern true m N) :
    RealStrictShape m (N : ℝ) (fun j i => (p.val j i : ℝ)) :=
  (int_strictShape_cast_iff m N p.val).1 ⟨p.bounds, p.interlaces⟩

def strictCoordinates {N k q : ℕ} (hq : 0 < q) (p : StrictUP N k q) : FreeIndex k q hq → ℤ :=
  fun i => restrictData (m := k * q) p.val.val i

theorem reconstruct_strictCoordinates {N k q : ℕ} (hq : 0 < q) (p : StrictUP N k q) :
    fullData (reconstruct k q hq (N : ℝ) (fun i => (strictCoordinates hq p i : ℝ))) =
      fun j i => (p.val.val j i : ℝ) := by
  have hZ : reconstruct k q hq (N : ℤ) (strictCoordinates hq p) =
      restrictData (m := k * q) p.val.val := reconstruct_UP N k q hq (weakenStrictUP p)
  have hcast := reconstruct_intCast k q hq (N : ℤ) (strictCoordinates hq p)
  simp only [Int.cast_natCast] at hcast
  rw [hcast, Polytope.fullData_intCast, hZ, fullData_restrict p.val.val p.val.outside]

/-- The source translation applied to a proved zero-height pattern supplies strict integer data. -/
def canonicalStrictUP (k q : ℕ) (hq : 0 < q) : StrictUP (2 * k * q) k q := by
  simpa only [zero_add] using shiftUP 0 k q hq (gtUPEquiv 0 k q hq (canonicalGT 0 k q))

/-- Explicit normalized free coordinates of the translated zero-height pattern. -/
noncomputable def strictPoint (k q : ℕ) (hq : 0 < q) : FreeIndex k q hq → ℝ :=
  (((2 * k * q : ℕ) : ℝ))⁻¹ •
    (fun i => (strictCoordinates hq (canonicalStrictUP k q hq) i : ℝ))

theorem strictPoint_strict (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    RealStrictShape ((k * q : ℕ) : ℤ) 1 (fullData (reconstruct k q hq 1 (strictPoint k q hq))) := by
  have hheight : 0 < ((2 * k * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) hk) hq
  have ha : 0 < (((2 * k * q : ℕ) : ℝ))⁻¹ := inv_pos.mpr hheight
  have hscale : (((2 * k * q : ℕ) : ℝ))⁻¹ * ((2 * k * q : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ hheight.ne'
  have hstrict : RealStrictShape ((k * q : ℕ) : ℤ) ((2 * k * q : ℕ) : ℝ)
      (fullData (reconstruct k q hq ((2 * k * q : ℕ) : ℝ)
        (fun i => (strictCoordinates hq (canonicalStrictUP k q hq) i : ℝ)))) := by
    rw [reconstruct_strictCoordinates]
    simpa only [Int.cast_natCast, Nat.cast_mul, Int.cast_mul, Nat.cast_ofNat, Int.cast_ofNat] using
      strictPattern_realStrictShape (canonicalStrictUP k q hq).val
  unfold strictPoint
  rw [← hscale, Polytope.reconstruct_smul, Polytope.fullData_smul]
  exact (realStrictShape_smul_iff _ _ _ ha _).2 hstrict

theorem strictPoint_mem_region (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    strictPoint k q hq ∈ Polytope.region k q hq :=
  realStrictShape_le (strictPoint_strict k q hk hq)

theorem exists_strictPoint (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    ∃ v : FreeIndex k q hq → ℝ,
      RealStrictShape ((k * q : ℕ) : ℤ) 1 (fullData (reconstruct k q hq 1 v)) :=
  ⟨strictPoint k q hq, strictPoint_strict k q hk hq⟩

end EhrhartPoly.Unitary
