import EhrhartPoly.Symplectic.ShiftBalance

/-! Internal total-function presentation of Definition 2.25 and the corrected
Proposition 4.2 of arXiv:2111.07879v2. Rows and columns remain one-based;
coordinates outside the finite diamond are stored as zero. -/
set_option autoImplicit false
namespace EhrhartPoly.Symplectic
open Finset

abbrev PatternData := ℤ → ℤ → ℤ

def PatternCell (m : ℕ) (j i : ℤ) : Prop :=
  1 ≤ j ∧ j ≤ 4*m-1 ∧ 1 ≤ i ∧ i ≤ rowWidth m j

instance (m : ℕ) (j i : ℤ) : Decidable (PatternCell m j i) := by
  unfold PatternCell; infer_instance

def patternLE (strict : Bool) (a b : ℤ) : Prop := if strict then a < b else a ≤ b

/-- The four adjacent interlacings in a symplectic GT half. -/
def HalfInterlaces (strict : Bool) (m : ℕ) (p : PatternData) : Prop :=
  (∀ t : ℕ, 1 ≤ t → t ≤ m → ∀ i : ℤ, 1 ≤ i → i ≤ t →
    patternLE strict (p (2*t-1) i) (p (2*t) i)) ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ m → ∀ i : ℤ, 1 ≤ i → i < t →
    patternLE strict (p (2*t) (i+1)) (p (2*t-1) i)) ∧
  (∀ t : ℕ, 1 ≤ t → t < m → ∀ i : ℤ, 1 ≤ i → i ≤ t →
    patternLE strict (p (2*t+1) (i+1)) (p (2*t) i) ∧
    patternLE strict (p (2*t) i) (p (2*t+1) i))

def mirrorData (m : ℕ) (p : PatternData) : PatternData := fun j i => p (4*m-j) i

/-- Equations (7)--(9), retaining both halves and the odd-k central constraint. -/
def Balanced (k q : ℕ) (p : PatternData) : Prop :=
  (∀ i : ℕ, 1 ≤ i → i ≤ k/2 →
    (∑ j ∈ Icc ((2*i-2)*q+1) ((2*i-1)*q), forwardBracket (k*q) p j) =
      ∑ j ∈ Icc ((2*i-1)*q+1) (2*i*q), forwardBracket (k*q) p j) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ k/2 →
    (∑ j ∈ Icc ((2*i-2)*q+1) ((2*i-1)*q), reverseBracket (k*q) p j) =
      ∑ j ∈ Icc ((2*i-1)*q+1) (2*i*q), reverseBracket (k*q) p j) ∧
  (Odd k → (∑ j ∈ Icc ((k-1)*q+1) (k*q), forwardBracket (k*q) p j) =
    ∑ j ∈ Icc ((k-1)*q+1) (k*q), reverseBracket (k*q) p j)

structure SourcePattern (strict : Bool) (N k q : ℕ) where
  val : PatternData
  outside : ∀ j i, ¬PatternCell (k*q) j i → val j i = 0
  bounds : ∀ j i, PatternCell (k*q) j i →
    patternLE strict 0 (val j i) ∧ patternLE strict (val j i) N
  forward : HalfInterlaces strict (k*q) val
  reverse : HalfInterlaces strict (k*q) (mirrorData (k*q) val)
  balance : Balanced k q val

@[ext] theorem SourcePattern.ext {s : Bool} {N k q : ℕ} {p r : SourcePattern s N k q}
    (h : p.val = r.val) : p = r := by cases p; cases r; cases h; rfl

abbrev WeakPattern (N k q : ℕ) := SourcePattern false N k q
abbrev StrictPattern (N k q : ℕ) := SourcePattern true N k q

def shiftData (m : ℕ) (p : PatternData) : PatternData :=
  fun j i => if PatternCell m j i then p j i + delta m j i else 0

def unshiftData (m : ℕ) (p : PatternData) : PatternData :=
  fun j i => if PatternCell m j i then p j i - delta m j i else 0

theorem cell_mirror (m : ℕ) (j i : ℤ) :
    PatternCell m (4*m-j) i ↔ PatternCell m j i := by
  unfold PatternCell
  rw [rowWidth_mirror]
  omega

private theorem cell_even (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m)
    (i : ℤ) (hi : 1 ≤ i) (hit : i ≤ t) : PatternCell m (2*t) i := by
  unfold PatternCell
  rw [rowWidth_even m t htm]
  omega

private theorem cell_odd (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m)
    (i : ℤ) (hi : 1 ≤ i) (hit : i ≤ t) : PatternCell m (2*t-1) i := by
  unfold PatternCell
  rw [rowWidth_odd m t htm]
  omega

private theorem delta_even (m t : ℕ) (htm : t ≤ m) (i : ℤ) :
    delta m (2*t) i = 2*(t : ℤ)+2-2*i := by
  unfold delta
  rw [abs_of_nonneg (by omega)]
  ring

private theorem delta_odd (m t : ℕ) (htm : t ≤ m) (i : ℤ) :
    delta m (2*t-1) i = 2*(t : ℤ)+1-2*i := by
  unfold delta
  rw [abs_of_nonneg (by omega)]
  ring

private theorem delta_nextodd (m t : ℕ) (htm : t < m) (i : ℤ) :
    delta m (2*t+1) i = 2*(t : ℤ)+3-2*i := by
  unfold delta
  rw [abs_of_nonneg (by omega)]
  ring

private theorem cell_nextodd (m t : ℕ) (ht : 1 ≤ t) (htm : t < m)
    (i : ℤ) (hi : 1 ≤ i) (hit : i ≤ (t : ℤ)+1) : PatternCell m (2*t+1) i := by
  have h := cell_odd m (t+1) (by omega) (by omega) i hi (by push_cast; omega)
  convert h using 1; push_cast; ring

def CellTranslate (m : ℕ) (p r : PatternData) : Prop :=
  ∀ j i, PatternCell m j i → r j i = p j i + delta m j i

private theorem edge_one_iff (m t : ℕ) (p r : PatternData) (h : CellTranslate m p r)
    (ht : 1 ≤ t) (htm : t ≤ m) (i : ℤ) (hi : 1 ≤ i) (hit : i ≤ t) :
    patternLE true (r (2*t-1) i) (r (2*t) i) ↔
      patternLE false (p (2*t-1) i) (p (2*t) i) := by
  rw [h _ _ (cell_odd m t ht htm i hi hit), h _ _ (cell_even m t ht htm i hi hit),
    delta_odd m t htm, delta_even m t htm]
  simp only [patternLE, Bool.false_eq_true, ite_false, ite_true]
  omega

private theorem edge_two_iff (m t : ℕ) (p r : PatternData) (h : CellTranslate m p r)
    (ht : 1 ≤ t) (htm : t ≤ m) (i : ℤ) (hi : 1 ≤ i) (hit : i < t) :
    patternLE true (r (2*t) (i+1)) (r (2*t-1) i) ↔
      patternLE false (p (2*t) (i+1)) (p (2*t-1) i) := by
  rw [h _ _ (cell_even m t ht htm (i+1) (by omega) (by omega)),
    h _ _ (cell_odd m t ht htm i hi (by omega)), delta_even m t htm, delta_odd m t htm]
  simp only [patternLE, Bool.false_eq_true, ite_false, ite_true]
  omega

private theorem edge_three_iff (m t : ℕ) (p r : PatternData) (h : CellTranslate m p r)
    (ht : 1 ≤ t) (htm : t < m) (i : ℤ) (hi : 1 ≤ i) (hit : i ≤ t) :
    (patternLE true (r (2*t+1) (i+1)) (r (2*t) i) ∧
      patternLE true (r (2*t) i) (r (2*t+1) i)) ↔
    (patternLE false (p (2*t+1) (i+1)) (p (2*t) i) ∧
      patternLE false (p (2*t) i) (p (2*t+1) i)) := by
  rw [h _ _ (cell_nextodd m t ht htm (i+1) (by omega) (by omega)),
    h _ _ (cell_even m t ht (by omega) i hi hit),
    h _ _ (cell_nextodd m t ht htm i hi (by omega)), delta_nextodd m t htm,
    delta_even m t (by omega), delta_nextodd m t htm]
  simp only [patternLE, Bool.false_eq_true, ite_false, ite_true]
  omega

/-- Corrected unit edge increments turn weak interlacing into strict interlacing. -/
theorem halfInterlaces_translate_iff (m : ℕ) (p r : PatternData) (h : CellTranslate m p r) :
    HalfInterlaces true m r ↔ HalfInterlaces false m p := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t ht htm i hi hit
      exact (edge_one_iff m t p r h ht htm i hi hit).mp (h₁ t ht htm i hi hit)
    · intro t ht htm i hi hit
      exact (edge_two_iff m t p r h ht htm i hi hit).mp (h₂ t ht htm i hi hit)
    · intro t ht htm i hi hit
      exact (edge_three_iff m t p r h ht htm i hi hit).mp (h₃ t ht htm i hi hit)
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t ht htm i hi hit
      exact (edge_one_iff m t p r h ht htm i hi hit).mpr (h₁ t ht htm i hi hit)
    · intro t ht htm i hi hit
      exact (edge_two_iff m t p r h ht htm i hi hit).mpr (h₂ t ht htm i hi hit)
    · intro t ht htm i hi hit
      exact (edge_three_iff m t p r h ht htm i hi hit).mpr (h₃ t ht htm i hi hit)

theorem CellTranslate.mirror {m : ℕ} {p r : PatternData} (h : CellTranslate m p r) :
    CellTranslate m (mirrorData m p) (mirrorData m r) := by
  intro j i hi
  dsimp [mirrorData]
  rw [h _ _ ((cell_mirror m j i).mpr hi), delta_mirror]

theorem cellTranslate_shiftData (m : ℕ) (p : PatternData) :
    CellTranslate m p (shiftData m p) := by intro j i hi; simp [shiftData, hi]

theorem cellTranslate_unshiftData (m : ℕ) (p : PatternData) :
    CellTranslate m (unshiftData m p) p := by intro j i hi; simp [unshiftData, hi]

private theorem integer_chain (f : ℤ → ℤ) (a b : ℤ) (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → f (i+1) ≤ f i) : f b ≤ f a := by
  have aux : ∀ j, a ≤ j → j ≤ b → f j ≤ f a := by
    apply Int.leInduction
    · intro _; exact le_rfl
    · intro j hj ih hjb
      exact le_trans (hstep j hj (by omega)) (ih (by omega))
  exact aux b hab le_rfl

/-- Weak adjacent interlacings imply the row-signature inequalities. -/
theorem half_row_decreasing (m t : ℕ) (p : PatternData) (h : HalfInterlaces false m p)
    (ht : 1 ≤ t) (htm : t ≤ m) (i : ℤ) (hi : 1 ≤ i) (hit : i < t) :
    p (2*t-1) (i+1) ≤ p (2*t-1) i ∧ p (2*t) (i+1) ≤ p (2*t) i := by
  have h₁ := h.1 t ht htm i hi (by omega)
  have h₂ := h.2.1 t ht htm i hi hit
  have h₃ := h.1 t ht htm (i+1) (by omega) (by omega)
  simp only [patternLE, Bool.false_eq_true, ite_false] at h₁ h₂ h₃
  omega

private theorem half_firstcol_upper (m t : ℕ) (p : PatternData)
    (h : HalfInterlaces false m p) (ht : 1 ≤ t) (htm : t ≤ m) :
    p (2*t) 1 ≤ p (2*m) 1 := by
  have aux : ∀ s : ℕ, t ≤ s → s ≤ m → p (2*t) 1 ≤ p (2*s) 1 := by
    intro s hts
    induction s, hts using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ s hts ih =>
      intro hsm
      have h₁ := (h.2.2 s (by omega) (by omega) 1 (by omega) (by omega)).2
      have h₂ := h.1 (s+1) (by omega) hsm 1 (by omega) (by omega)
      have he : (2 : ℤ)*((s+1 : ℕ) : ℤ)-1 = 2*s+1 := by omega
      rw [he] at h₂
      simp only [patternLE, Bool.false_eq_true, ite_false] at h₁ h₂
      exact le_trans (ih (by omega)) (le_trans h₁ h₂)
  exact aux m htm le_rfl

private theorem half_row_bounds (m t : ℕ) (p : PatternData) (B : ℤ)
    (h : HalfInterlaces false m p) (ht : 1 ≤ t) (htm : t ≤ m)
    (hbottom : 0 ≤ p (2*t-1) t) (htop : p (2*m) 1 ≤ B)
    (i : ℤ) (hi : 1 ≤ i) (hit : i ≤ t) :
    (0 ≤ p (2*t-1) i ∧ p (2*t-1) i ≤ B) ∧ (0 ≤ p (2*t) i ∧ p (2*t) i ≤ B) := by
  have hoddlast := integer_chain (p (2*t-1)) i t hit
    (by intro a ha hat; exact (half_row_decreasing m t p h ht htm a (by omega) hat).1)
  have hevenfirst := integer_chain (p (2*t)) 1 i hi
    (by intro a ha hai; exact (half_row_decreasing m t p h ht htm a ha (by omega)).2)
  have hmiddle := h.1 t ht htm i hi hit
  simp only [patternLE, Bool.false_eq_true, ite_false] at hmiddle
  have hu := half_firstcol_upper m t p h ht htm
  omega

private theorem half_cell_cases (m : ℕ) (j i : ℤ) (hj : 1 ≤ j) (hjm : j ≤ 2*m)
    (_hi : 1 ≤ i) (hiw : i ≤ rowWidth m j) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ i ≤ t ∧ (j = 2*t-1 ∨ j = 2*t) := by
  let t : ℕ := ((j+1)/2).toNat
  have ht : 1 ≤ t ∧ t ≤ m := by dsimp [t]; omega
  have hpar : j = 2*(t : ℤ)-1 ∨ j = 2*t := by dsimp [t]; omega
  refine ⟨t, ht.1, ht.2, ?_, hpar⟩
  rcases hpar with hpar | hpar
  · rw [hpar, rowWidth_odd m t ht.2] at hiw
    exact hiw
  · rw [hpar, rowWidth_even m t ht.2] at hiw
    exact hiw

private theorem half_bounds (m : ℕ) (p : PatternData) (B : ℤ)
    (h : HalfInterlaces false m p)
    (hbottom : ∀ t : ℕ, 1 ≤ t → t ≤ m → 0 ≤ p (2*t-1) t)
    (htop : p (2*m) 1 ≤ B) (j i : ℤ) (hj : 1 ≤ j) (hjm : j ≤ 2*m)
    (hi : 1 ≤ i) (hiw : i ≤ rowWidth m j) : 0 ≤ p j i ∧ p j i ≤ B := by
  obtain ⟨t, ht, htm, hit, hpar⟩ := half_cell_cases m j i hj hjm hi hiw
  have hb := half_row_bounds m t p B h ht htm (hbottom t ht htm) htop i hi hit
  rcases hpar with rfl | rfl
  · exact hb.1
  · exact hb.2

private theorem cell_of_row_mem (m : ℕ) (j i : ℤ) (hi : i ∈ Icc 1 (rowWidth m j)) :
    PatternCell m j i := by
  have h₁ := le_abs_self (2*(m : ℤ)-j)
  have h₂ := neg_le_abs (2*(m : ℤ)-j)
  simp only [mem_Icc] at hi
  unfold PatternCell rowWidth at *
  omega

theorem CellTranslate.rowSum {m : ℕ} {p r : PatternData} (h : CellTranslate m p r) (j : ℤ) :
    rowSum m r j = rowSum m p j + rowSum m (delta m) j := by
  unfold EhrhartPoly.Symplectic.rowSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  exact h j i (cell_of_row_mem m j i hi)

theorem CellTranslate.brackets {m : ℕ} {p r : PatternData} (h : CellTranslate m p r)
    (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    forwardBracket m r t = forwardBracket m p t ∧
    reverseBracket m r t = reverseBracket m p t := by
  have hf := forwardBracket_delta m t ht htm
  have hr := reverseBracket_delta m t ht htm
  unfold forwardBracket reverseBracket at *
  rw [h.rowSum, h.rowSum, h.rowSum, h.rowSum, h.rowSum, h.rowSum]
  omega

private theorem balanced_of_brackets_eq (k q : ℕ) (p r : PatternData)
    (hf : ∀ t : ℕ, 1 ≤ t → t ≤ k*q → forwardBracket (k*q) r t = forwardBracket (k*q) p t)
    (hr : ∀ t : ℕ, 1 ≤ t → t ≤ k*q → reverseBracket (k*q) r t = reverseBracket (k*q) p t)
    (hp : Balanced k q p) : Balanced k q r := by
  have hfs : ∀ a b : ℕ, 1 ≤ a → b ≤ k*q →
      (∑ j ∈ Icc a b, forwardBracket (k*q) r j) = ∑ j ∈ Icc a b, forwardBracket (k*q) p j := by
    intro a b ha hb
    apply sum_congr rfl
    intro j hj
    simp only [mem_Icc] at hj
    exact hf j (by omega) (by omega)
  have hrs : ∀ a b : ℕ, 1 ≤ a → b ≤ k*q →
      (∑ j ∈ Icc a b, reverseBracket (k*q) r j) = ∑ j ∈ Icc a b, reverseBracket (k*q) p j := by
    intro a b ha hb
    apply sum_congr rfl
    intro j hj
    simp only [mem_Icc] at hj
    exact hr j (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hik
    have hmax : 2*i*q ≤ k*q := Nat.mul_le_mul_right q (by omega)
    have hmid : (2*i-1)*q ≤ k*q := le_trans (Nat.mul_le_mul_right q (by omega)) hmax
    rw [hfs _ _ (by omega) hmid, hfs _ _ (by omega) hmax]
    exact hp.1 i hi hik
  · intro i hi hik
    have hmax : 2*i*q ≤ k*q := Nat.mul_le_mul_right q (by omega)
    have hmid : (2*i-1)*q ≤ k*q := le_trans (Nat.mul_le_mul_right q (by omega)) hmax
    rw [hrs _ _ (by omega) hmid, hrs _ _ (by omega) hmax]
    exact hp.2.1 i hi hik
  · intro hk
    rw [hfs _ _ (by omega) le_rfl, hrs _ _ (by omega) le_rfl]
    exact hp.2.2 hk

/-- Corrected cell translation preserves the full source constraints (7)--(9). -/
theorem CellTranslate.balanced_iff {k q : ℕ} {p r : PatternData}
    (h : CellTranslate (k*q) p r) : Balanced k q r ↔ Balanced k q p := by
  constructor
  · exact balanced_of_brackets_eq k q r p
      (fun t ht htm => ((h.brackets t ht htm).1).symm)
      (fun t ht htm => ((h.brackets t ht htm).2).symm)
  · exact balanced_of_brackets_eq k q p r
      (fun t ht htm => (h.brackets t ht htm).1)
      (fun t ht htm => (h.brackets t ht htm).2)

private theorem half_bounds_of_strict_translate (m : ℕ) (B : ℤ) (p r : PatternData)
    (hm : 0 < m) (h : CellTranslate m p r) (hp : HalfInterlaces false m p)
    (hr : ∀ j i, PatternCell m j i → 0 < r j i ∧ r j i < B+2*m+1)
    (j i : ℤ) (hj : 1 ≤ j) (hjm : j ≤ 2*m) (hi : 1 ≤ i) (hiw : i ≤ rowWidth m j) :
    0 ≤ p j i ∧ p j i ≤ B := by
  have hbottom : ∀ t : ℕ, 1 ≤ t → t ≤ m → 0 ≤ p (2*t-1) t := by
    intro t ht htm
    have hc := cell_odd m t ht htm t (by omega) le_rfl
    have hb := (hr _ _ hc).1
    rw [h _ _ hc, delta_odd m t htm] at hb
    omega
  have htop : p (2*m) 1 ≤ B := by
    have hc := cell_even m m hm le_rfl 1 (by omega) (by omega)
    have hb := (hr _ _ hc).2
    rw [h _ _ hc, delta_even m m le_rfl] at hb
    omega
  exact half_bounds m p B hp hbottom htop j i hj hjm hi hiw

/-- Inverse bounds follow from strict positivity, strict upper bounds, and interlacing. -/
theorem bounds_of_strict_translate (m : ℕ) (B : ℤ) (p r : PatternData)
    (h : CellTranslate m p r) (hp : HalfInterlaces false m p)
    (hp' : HalfInterlaces false m (mirrorData m p))
    (hr : ∀ j i, PatternCell m j i → 0 < r j i ∧ r j i < B+2*m+1)
    (j i : ℤ) (hc : PatternCell m j i) : 0 ≤ p j i ∧ p j i ≤ B := by
  have hm : 0 < m := by
    have hd := delta_bounds m j i hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    omega
  have hjlo := hc.1
  have hjhi := hc.2.1
  by_cases hj : j ≤ 2*m
  · exact half_bounds_of_strict_translate m B p r hm h hp hr j i hc.1 hj hc.2.2.1 hc.2.2.2
  · have hmirror : ∀ a b, PatternCell m a b →
        0 < mirrorData m r a b ∧ mirrorData m r a b < B+2*m+1 := by
      intro a b hab
      exact hr _ _ ((cell_mirror m a b).mpr hab)
    have hiw : i ≤ rowWidth m (4*m-j) := by rw [rowWidth_mirror]; exact hc.2.2.2
    have hb := half_bounds_of_strict_translate m B (mirrorData m p) (mirrorData m r)
      hm h.mirror hp' hmirror (4*m-j) i (by omega) (by omega) hc.2.2.1 hiw
    have he : (4 : ℤ)*m-(4*m-j) = j := by ring
    simpa only [mirrorData, he] using hb

/-- The forward corrected shift on the full source pattern, including every balance. -/
def shiftPattern (N k q : ℕ) (p : WeakPattern N k q) : StrictPattern (N+2*(k*q)+1) k q where
  val := shiftData (k*q) p.val
  outside j i hi := by simp [shiftData, hi]
  bounds j i hi := by
    have hp := p.bounds j i hi
    have hd := delta_bounds (k*q) j i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    simp only [patternLE, Bool.false_eq_true, ite_false] at hp
    simp only [patternLE, ite_true, shiftData, ite_eq_left hi]
    push_cast
    omega
  forward := (halfInterlaces_translate_iff (k*q) p.val _ (cellTranslate_shiftData _ _)).mpr p.forward
  reverse := (halfInterlaces_translate_iff (k*q) _ _ (cellTranslate_shiftData _ _).mirror).mpr p.reverse
  balance := (cellTranslate_shiftData (k*q) p.val).balanced_iff.mpr p.balance

/-- Subtracting the corrected shift restores weak bounds and all source constraints. -/
def unshiftPattern (N k q : ℕ) (p : StrictPattern (N+2*(k*q)+1) k q) : WeakPattern N k q where
  val := unshiftData (k*q) p.val
  outside j i hi := by simp [unshiftData, hi]
  bounds j i hi := by
    have h := cellTranslate_unshiftData (k*q) p.val
    have hf := (halfInterlaces_translate_iff (k*q) _ _ h).mp p.forward
    have hr := (halfInterlaces_translate_iff (k*q) _ _ h.mirror).mp p.reverse
    apply bounds_of_strict_translate (k*q) N _ p.val h hf hr _ j i hi
    intro a b hab
    have hb := p.bounds a b hab
    simp only [patternLE, ite_true] at hb
    push_cast at hb
    exact hb
  forward := (halfInterlaces_translate_iff (k*q) _ _ (cellTranslate_unshiftData _ _)).mp p.forward
  reverse := (halfInterlaces_translate_iff (k*q) _ _ (cellTranslate_unshiftData _ _).mirror).mp p.reverse
  balance := (cellTranslate_unshiftData (k*q) p.val).balanced_iff.mp p.balance

/-- Corrected Proposition 4.2 on the complete source-pattern representation. -/
def patternShiftEquiv (N k q : ℕ) : WeakPattern N k q ≃ StrictPattern (N+2*(k*q)+1) k q where
  toFun := shiftPattern N k q
  invFun := unshiftPattern N k q
  left_inv p := by
    apply SourcePattern.ext
    funext j i
    by_cases hc : PatternCell (k*q) j i
    · simp [unshiftPattern, shiftPattern, unshiftData, shiftData, hc]
    · simp [unshiftPattern, unshiftData, hc, p.outside j i hc]
  right_inv p := by
    apply SourcePattern.ext
    funext j i
    by_cases hc : PatternCell (k*q) j i
    · simp [unshiftPattern, shiftPattern, unshiftData, shiftData, hc]
    · simp [shiftPattern, shiftData, hc, p.outside j i hc]

/-- A nonempty strict source pattern needs height at least 2kq+1. -/
theorem strictPattern_height_min (N k q : ℕ) (hm : 0 < k*q) (p : StrictPattern N k q) :
    2*(k*q)+1 ≤ N := by
  let r := unshiftData (k*q) p.val
  have h := cellTranslate_unshiftData (k*q) p.val
  have hf := (halfInterlaces_translate_iff (k*q) r p.val h).mp p.forward
  have hr := (halfInterlaces_translate_iff (k*q) _ _ h.mirror).mp p.reverse
  have hb : ∀ j i, PatternCell (k*q) j i →
      0 < p.val j i ∧ p.val j i < ((N : ℤ)-2*(k*q)-1)+2*(k*q)+1 := by
    intro j i hc
    have hh := p.bounds j i hc
    simp only [patternLE, ite_true] at hh
    constructor
    · exact hh.1
    · omega
  have hc := cell_even (k*q) (k*q) hm le_rfl 1 (by omega) (by omega)
  have hx := bounds_of_strict_translate (k*q) ((N : ℤ)-2*(k*q)-1) r p.val h hf hr hb
    (2*(k*q)) 1 hc
  omega

/-- Strict patterns are absent at every positive-width height below the threshold. -/
theorem strictPattern_isEmpty (N k q : ℕ) (hm : 0 < k*q) (hN : N ≤ 2*(k*q)) :
    IsEmpty (StrictPattern N k q) := by
  refine ⟨fun p => ?_⟩
  have h := strictPattern_height_min N k q hm p
  omega

/-- Strict adjacent inequalities imply the underlying weak half-pattern. -/
theorem HalfInterlaces.weak {m : ℕ} {p : PatternData} (h : HalfInterlaces true m p) :
    HalfInterlaces false m p := by
  rcases h with ⟨h₁, h₂, h₃⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht htm i hi hit
    exact le_of_lt (h₁ t ht htm i hi hit)
  · intro t ht htm i hi hit
    exact le_of_lt (h₂ t ht htm i hi hit)
  · intro t ht htm i hi hit
    exact ⟨le_of_lt (h₃ t ht htm i hi hit).1, le_of_lt (h₃ t ht htm i hi hit).2⟩

private theorem rowWidth_le (m : ℕ) (j : ℤ) : rowWidth m j ≤ m := by
  have hd := abs_nonneg (2*(m : ℤ)-j)
  unfold rowWidth
  omega

/-- The actual finite set of one-based diamond coordinates. -/
def PatternCellIndex (m : ℕ) := {x : ℤ × ℤ // PatternCell m x.1 x.2}

private def cellCode (m : ℕ) (x : PatternCellIndex m) :
    ↥(Icc (1 : ℤ) (4*m-1)) × ↥(Icc (1 : ℤ) (m : ℤ)) :=
  (⟨x.val.1, mem_Icc.mpr ⟨x.property.1, x.property.2.1⟩⟩,
   ⟨x.val.2, mem_Icc.mpr ⟨x.property.2.2.1,
     le_trans x.property.2.2.2 (rowWidth_le m x.val.1)⟩⟩)

instance (m : ℕ) : Finite (PatternCellIndex m) := by
  apply Finite.of_injective (cellCode m)
  intro x y h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)

private def SourcePattern.code {s : Bool} {N k q : ℕ} (p : SourcePattern s N k q) :
    PatternCellIndex (k*q) → ↥(Icc (0 : ℤ) (N : ℤ)) := fun x =>
  ⟨p.val x.val.1 x.val.2, by
    have hb := p.bounds x.val.1 x.val.2 x.property
    apply mem_Icc.mpr
    cases s <;> simp only [patternLE, Bool.false_eq_true, ite_false, ite_true] at hb <;> omega⟩

/-- Both weak and strict source-pattern sets are finite, by coding their actual cells. -/
instance (s : Bool) (N k q : ℕ) : Finite (SourcePattern s N k q) := by
  apply Finite.of_injective (@SourcePattern.code s N k q)
  intro p r h
  apply SourcePattern.ext
  funext j i
  by_cases hc : PatternCell (k*q) j i
  · exact congrArg Subtype.val (congrFun h (⟨(j,i),hc⟩ : PatternCellIndex (k*q)))
  · rw [p.outside j i hc, r.outside j i hc]

/-- The corrected bijection transports the two complete finite pattern counts. -/
theorem pattern_shift_card (N k q : ℕ) :
    Nat.card (WeakPattern N k q) = Nat.card (StrictPattern (N+2*(k*q)+1) k q) :=
  Nat.card_congr (patternShiftEquiv N k q)

/-- The equivalence acts by the corrected source formula on each actual cell. -/
theorem patternShiftEquiv_apply_val (N k q : ℕ) (p : WeakPattern N k q) (j i : ℤ)
    (hc : PatternCell (k*q) j i) :
    (patternShiftEquiv N k q p).val j i =
      p.val j i + (2*((k*q : ℕ) : ℤ)+2-2*i-|2*((k*q : ℕ) : ℤ)-j|) := by
  simp [patternShiftEquiv, shiftPattern, shiftData, hc, delta]

/-- The inverse equivalence subtracts the same corrected source shift. -/
theorem patternShiftEquiv_symm_val (N k q : ℕ) (p : StrictPattern (N+2*(k*q)+1) k q)
    (j i : ℤ) (hc : PatternCell (k*q) j i) :
    ((patternShiftEquiv N k q).symm p).val j i =
      p.val j i - (2*((k*q : ℕ) : ℤ)+2-2*i-|2*((k*q : ℕ) : ℤ)-j|) := by
  simp [patternShiftEquiv, unshiftPattern, unshiftData, hc, delta]

/-- The strict finite pattern count vanishes below the positive-width threshold. -/
theorem strictPattern_card_zero (N k q : ℕ) (hm : 0 < k*q) (hN : N ≤ 2*(k*q)) :
    Nat.card (StrictPattern N k q) = 0 := by
  let : IsEmpty (StrictPattern N k q) := strictPattern_isEmpty N k q hm hN
  simp

end EhrhartPoly.Symplectic
