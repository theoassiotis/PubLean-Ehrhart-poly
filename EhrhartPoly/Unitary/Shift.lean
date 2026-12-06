import EhrhartPoly.Unitary.Diamond
import EhrhartPoly.Unitary.Envelope

/-! The explicit translation in Proposition3.2 of arXiv:2111.07879v2.
This file first verifies coordinate arithmetic, strictness, and row balances.
The inverse uses the interlacing envelope to recover the endpoint bounds. -/
namespace EhrhartPoly.Unitary
open Finset

theorem cell_left {m t i : ℤ} (ht : 1 ≤ t) (htm : t ≤ m)
    (hi : 1 ≤ i) (hit : i ≤ t) : Cell m t i := by
  unfold Cell
  rw [width_left htm]
  omega

theorem cell_right {m t i : ℤ} (ht : 1 ≤ t) (htm : t ≤ m)
    (hi : 1 ≤ i) (hit : i ≤ t) : Cell m (2*m-t) i := by
  unfold Cell
  rw [width_right (by omega : m ≤ 2*m-t)]
  omega

theorem offset_left {m t i : ℤ} (h : t ≤ m) : offset m t i = m+t+1-2*i := by
  rw [offset_eq_width, width_left h]

theorem offset_right {m t i : ℤ} (h : t ≤ m) :
    offset m (2*m-t) i = m+t+1-2*i := by
  rw [offset_eq_width, width_right (by omega : m ≤ 2*m-t)]
  omega

theorem shift_interlaces {m : ℤ} {p : Data}
    (h : Interlaces m p (fun a b => a ≤ b)) :
    Interlaces m (shiftData m p) (fun a b => a < b) := by
  constructor
  · intro t i ht htm hi hit
    have hp := h.1 t i ht htm hi hit
    have h0 := cell_left ht (by omega : t ≤ m) hi hit
    have h1 := cell_left (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m) hi (by omega : i ≤ t+1)
    have h2 := cell_left (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m)
      (by omega : 1 ≤ i+1) (by omega : i+1 ≤ t+1)
    simp only [shiftData, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
    rw [offset_left (by omega : t+1 ≤ m), offset_left (by omega : t ≤ m),
      offset_left (by omega : t+1 ≤ m)]
    omega
  · intro t i ht htm hi hit
    have hp := h.2 t i ht htm hi hit
    have h0 := cell_right ht (by omega : t ≤ m) hi hit
    have h1 := cell_right (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m) hi (by omega : i ≤ t+1)
    have h2 := cell_right (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m)
      (by omega : 1 ≤ i+1) (by omega : i+1 ≤ t+1)
    have he : 2*m-(t+1) = 2*m-t-1 := by omega
    rw [he] at h1 h2
    simp only [shiftData, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
    have hδ0 := offset_right (i := i) (by omega : t ≤ m)
    have hδ1 := offset_right (i := i) (by omega : t+1 ≤ m)
    have hδ2 := offset_right (i := i+1) (by omega : t+1 ≤ m)
    rw [he] at hδ1 hδ2
    rw [hδ0, hδ1, hδ2]
    omega

theorem unshift_interlaces {m : ℤ} {p : Data}
    (h : Interlaces m p (fun a b => a < b)) :
    Interlaces m (unshiftData m p) (fun a b => a ≤ b) := by
  constructor
  · intro t i ht htm hi hit
    have hp := h.1 t i ht htm hi hit
    have h0 := cell_left ht (by omega : t ≤ m) hi hit
    have h1 := cell_left (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m) hi (by omega : i ≤ t+1)
    have h2 := cell_left (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m)
      (by omega : 1 ≤ i+1) (by omega : i+1 ≤ t+1)
    simp only [unshiftData, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
    rw [offset_left (by omega : t+1 ≤ m), offset_left (by omega : t ≤ m),
      offset_left (by omega : t+1 ≤ m)]
    omega
  · intro t i ht htm hi hit
    have hp := h.2 t i ht htm hi hit
    have h0 := cell_right ht (by omega : t ≤ m) hi hit
    have h1 := cell_right (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m) hi (by omega : i ≤ t+1)
    have h2 := cell_right (by omega : 1 ≤ t+1) (by omega : t+1 ≤ m)
      (by omega : 1 ≤ i+1) (by omega : i+1 ≤ t+1)
    have he : 2*m-(t+1) = 2*m-t-1 := by omega
    rw [he] at h1 h2
    simp only [unshiftData, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
    have hδ0 := offset_right (i := i) (by omega : t ≤ m)
    have hδ1 := offset_right (i := i) (by omega : t+1 ≤ m)
    have hδ2 := offset_right (i := i+1) (by omega : t+1 ≤ m)
    rw [he] at hδ1 hδ2
    rw [hδ0, hδ1, hδ2]
    omega

/-- Every integer row receives total increment m times its width. -/
theorem sum_offset (m j : ℤ) (hr : 0 ≤ width m j) :
    (∑ i ∈ Icc 1 (width m j), offset m j i) = m * width m j := by
  let r := width m j
  have he : (∑ i ∈ Icc 1 r, offset m j i) =
      ∑ i ∈ Icc 1 r, (2*m-offset m j i) := by
    apply sum_bij (fun i _ => r-i+1)
    · intro i hi; simp only [mem_Icc] at hi ⊢; omega
    · intro i hi l hl hEq; omega
    · intro i hi; refine ⟨r-i+1, ?_, by omega⟩
      simp only [mem_Icc] at hi ⊢; omega
    · intro i hi
      rw [offset_eq_width, offset_eq_width]
      dsimp [r]
      omega
  have hcard : ((Icc (1:ℤ) r).card : ℤ) = r := by
    simp [Int.card_Icc, show 0 ≤ r by exact hr]
  rw [sum_sub_distrib] at he
  simp only [sum_const, nsmul_eq_mul] at he
  rw [hcard] at he
  dsimp [r] at he
  nlinarith

theorem shift_rowSum {m j : ℤ} (p : Data) (hj : 1 ≤ j) (hjm : j ≤ 2*m-1) :
    rowSum m (shiftData m p) j = rowSum m p j + m * width m j := by
  have hr : 0 ≤ width m j := by
    by_cases h : j ≤ m
    · rw [width_left h]; omega
    · rw [width_right (by omega : m ≤ j)]; omega
  unfold rowSum
  have he : (∑ i ∈ Icc 1 (width m j), shiftData m p j i) =
      ∑ i ∈ Icc 1 (width m j), (p j i + offset m j i) := by
    apply sum_congr rfl
    intro i hi
    exact ite_eq_left ⟨hj,hjm,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩
  rw [he, sum_add_distrib, sum_offset m j hr]

theorem unshift_rowSum {m j : ℤ} (p : Data) (hj : 1 ≤ j) (hjm : j ≤ 2*m-1) :
    rowSum m (unshiftData m p) j = rowSum m p j - m * width m j := by
  have hr : 0 ≤ width m j := by
    by_cases h : j ≤ m
    · rw [width_left h]; omega
    · rw [width_right (by omega : m ≤ j)]; omega
  unfold rowSum
  have he : (∑ i ∈ Icc 1 (width m j), unshiftData m p j i) =
      ∑ i ∈ Icc 1 (width m j), (p j i - offset m j i) := by
    apply sum_congr rfl
    intro i hi
    exact ite_eq_left ⟨hj,hjm,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩
  rw [he, sum_sub_distrib, sum_offset m j hr]

/-- Weak bounds become strict after the source translation. -/
def shiftPattern {m N : ℤ} (p : Pattern false m N) : Pattern true m (N+2*m) where
  val := shiftData m p.val
  outside j i h := ite_eq_right h
  bounds := by
    intro j i hc
    have hp := p.bounds j i hc
    have hδ := offset_bounds hc
    simp only [Rel, Bool.false_eq_true, ite_false] at hp
    simp only [Rel, ite_true, shiftData, ite_eq_left hc]
    omega
  interlaces := by
    simpa only [Interlaces, Rel, Bool.false_eq_true, ite_false, ite_true] using
      shift_interlaces (by simpa only [Interlaces, Rel, Bool.false_eq_true, ite_false] using p.interlaces)

/-- Strictness recovers weak bounds after subtracting the source offsets. -/
def unshiftPattern {m L : ℤ} (hm : 0 < m) (p : Pattern true m L) :
    Pattern false m (L-2*m) where
  val := unshiftData m p.val
  outside j i h := ite_eq_right h
  bounds := by
    have hI : Interlaces m (unshiftData m p.val) (fun a b => a ≤ b) :=
      unshift_interlaces (by simpa only [Interlaces, Rel, ite_true] using p.interlaces)
    have hc1 : Cell m m 1 := cell_left (by omega) le_rfl le_rfl (by omega)
    have hcm : Cell m m m := cell_left (by omega) le_rfl (by omega) le_rfl
    have hb1 := p.bounds m 1 hc1
    have hbm := p.bounds m m hcm
    simp only [Rel, ite_true] at hb1 hbm
    have hlow : 0 ≤ unshiftData m p.val m m := by
      simp only [unshiftData, ite_eq_left hcm, offset_left (le_refl m)]
      omega
    have hupp : unshiftData m p.val m 1 ≤ L-2*m := by
      simp only [unshiftData, ite_eq_left hc1, offset_left (le_refl m)]
      omega
    intro j i hc
    simpa only [Rel, Bool.false_eq_true, ite_false] using
      interlacing_envelope hm hI hlow hupp j i hc
  interlaces := by
    simpa only [Interlaces, Rel, Bool.false_eq_true, ite_false] using
      unshift_interlaces (by simpa only [Interlaces, Rel, ite_true] using p.interlaces)

theorem strictPattern_min_height {m L : ℤ} (hm : 0 < m) (p : Pattern true m L) :
    2*m ≤ L := by
  have hc : Cell m m 1 := cell_left (by omega) le_rfl le_rfl (by omega)
  have h := (unshiftPattern hm p).bounds m 1 hc
  simp only [Rel, Bool.false_eq_true, ite_false] at h
  omega

theorem constraint_row {k q l : ℕ} (hq : 0 < q) (hl : 1 ≤ l) (hlk : l < k) :
    1 ≤ (2*l*q : ℤ) ∧ (2*l*q : ℤ) ≤ 2*(k*q)-1 := by
  have hp : 0 < l*q := Nat.mul_pos (by omega) hq
  have ht : l*q < k*q := Nat.mul_lt_mul_of_pos_right hlk hq
  have hp' : (0:ℤ) < (l:ℤ)*q := by exact_mod_cast hp
  have ht' : (l:ℤ)*q < (k:ℤ)*q := by exact_mod_cast ht
  constructor <;> nlinarith

theorem shift_balanced {N k q : ℕ} (hq : 0 < q) {p : Data} (h : Balanced N k q p) :
    Balanced (N+2*k*q) k q (shiftData (k*q) p) := by
  intro l hl hlk
  have hr := constraint_row hq hl hlk
  have hb := h l hl hlk
  rw [shift_rowSum p hr.1 hr.2]
  push_cast
  push_cast at hb
  nlinarith

theorem unshift_balanced {N k q : ℕ} (hq : 0 < q) {p : Data}
    (h : Balanced (N+2*k*q) k q p) :
    Balanced N k q (unshiftData (k*q) p) := by
  intro l hl hlk
  have hr := constraint_row hq hl hlk
  have hb := h l hl hlk
  rw [unshift_rowSum p hr.1 hr.2]
  push_cast at hb ⊢
  nlinarith

/-- Forward map of Proposition3.2, retaining the source diamond coordinates. -/
def shiftUP (N k q : ℕ) (hq : 0 < q) (p : UP N k q) : StrictUP (N+2*k*q) k q := by
  refine ⟨⟨shiftData (k*q) p.val.val, ?_, ?_, ?_⟩, ?_⟩
  · intro j i h; exact ite_eq_right h
  · intro j i hc
    have h := (shiftPattern p.val).bounds j i hc
    simpa only [shiftPattern, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h
  · exact (shiftPattern p.val).interlaces
  · exact shift_balanced hq p.property

/-- Subtracting the offsets gives the inverse, including its endpoint bounds. -/
def unshiftUP (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (p : StrictUP (N+2*k*q) k q) : UP N k q := by
  have hm : (0:ℤ) < (k:ℤ)*q := by exact_mod_cast Nat.mul_pos hk hq
  refine ⟨⟨unshiftData (k*q) p.val.val, ?_, ?_, ?_⟩, ?_⟩
  · intro j i h; exact ite_eq_right h
  · intro j i hc
    have h := (unshiftPattern hm p.val).bounds j i hc
    simpa only [unshiftPattern, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      mul_assoc, add_sub_cancel_right] using h
  · exact (unshiftPattern hm p.val).interlaces
  · exact unshift_balanced hq p.property

/-- Proposition3.2: an actual equivalence, without reciprocity or polynomial inputs. -/
def upShiftEquiv (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    UP N k q ≃ StrictUP (N+2*k*q) k q where
  toFun := shiftUP N k q hq
  invFun := unshiftUP N k q hk hq
  left_inv p := by
    apply Subtype.ext
    apply Pattern.ext
    funext j i
    by_cases hc : Cell (k*q) j i
    · simp only [unshiftUP, shiftUP, unshiftData, shiftData, ite_eq_left hc]
      omega
    · simp only [unshiftUP, shiftUP, unshiftData, ite_eq_right hc, p.val.outside j i hc]
  right_inv p := by
    apply Subtype.ext
    apply Pattern.ext
    funext j i
    by_cases hc : Cell (k*q) j i
    · simp only [unshiftUP, shiftUP, unshiftData, shiftData, ite_eq_left hc]
      omega
    · simp only [unshiftUP, shiftUP, shiftData, ite_eq_right hc, p.val.outside j i hc]

/-- The strict diamond has no point below the source threshold 2kq. -/
theorem strictUP_isEmpty (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hN : N < 2*k*q) : IsEmpty (StrictUP N k q) := by
  refine ⟨fun p => ?_⟩
  have hm : (0:ℤ) < (k:ℤ)*q := by exact_mod_cast Nat.mul_pos hk hq
  have h := strictPattern_min_height hm p.val
  have hN' : (N:ℤ) < 2*(k:ℤ)*q := by exact_mod_cast hN
  nlinarith

end EhrhartPoly.Unitary
