import EhrhartPoly.Unitary.SourceChecks
import EhrhartPoly.Unitary.GTBridge
import Moments.LinearConstraints
import Moments.RealRegions

set_option autoImplicit false

/-! The exact pivot deletion of arXiv:2111.07879v2 Definition 2.15, printed p.9.
One first-column coordinate is eliminated from every constrained row.
The reconstruction uses coefficient-one integer equations and no division. -/

namespace EhrhartPoly.Unitary
namespace Elimination
open Finset

abbrev FullIndex (m : ℕ) := {c : ℤ × ℤ // Cell (m : ℤ) c.1 c.2}

noncomputable instance fullIndexFintype (m : ℕ) : Fintype (FullIndex m) := by
  classical
  apply Fintype.ofFinset (p := {c : ℤ × ℤ | Cell (m : ℤ) c.1 c.2})
    (((Icc 1 (2 * (m : ℤ) - 1)) ×ˢ (Icc 1 (m : ℤ))).filter
      (fun c : ℤ × ℤ => Cell (m : ℤ) c.1 c.2))
  intro c
  simp only [mem_filter, mem_product, mem_Icc, Set.mem_ofPred_eq]
  constructor
  · exact And.right
  · intro hc
    have hw : width (m : ℤ) c.1 ≤ (m : ℤ) := by
      unfold width
      exact sub_le_self _ (abs_nonneg _)
    exact ⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2.trans hw⟩, hc⟩

abbrev Constraint (k : ℕ) := Fin (k - 1)

def constraintRow (q : ℕ) (l : ℕ) : ℤ := 2 * ((l + 1 : ℕ) : ℤ) * (q : ℤ)

def constraintWeight (k q : ℕ) (l : Constraint k) : ℕ :=
  q * min (l.val + 1) (k - (l.val + 1))

theorem constraintRow_injective (k q : ℕ) (hq : 0 < q) :
    Function.Injective (fun l : Constraint k => constraintRow q l.val) := by
  intro l l' h
  apply Fin.ext
  unfold constraintRow at h
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have h' := mul_right_cancel₀ hqz h
  omega

theorem constraintRow_cell (k q : ℕ) (hq : 0 < q) (l : Constraint k) :
    Cell ((k : ℤ) * (q : ℤ)) (constraintRow q l.val) 1 := by
  have hl : 1 ≤ l.val + 1 := by omega
  have hlk : l.val + 1 < k := by have := l.isLt; omega
  have hlz : 1 ≤ ((l.val + 1 : ℕ) : ℤ) := by exact_mod_cast hl
  have hlkz : ((l.val + 1 : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast hlk
  have hqz : 0 < (q : ℤ) := by exact_mod_cast hq
  have hmul := mul_lt_mul_of_pos_right hlkz hqz
  have hmin : 0 < min (l.val + 1) (k - (l.val + 1)) := by omega
  refine ⟨?_, ?_, by omega, ?_⟩
  · unfold constraintRow
    nlinarith
  · unfold constraintRow
    nlinarith
  · rw [constraintRow, constraint_width (by omega : l.val + 1 ≤ k)]
    have hminz : 0 < ((min (l.val + 1) (k - (l.val + 1)) : ℕ) : ℤ) := by
      exact_mod_cast hmin
    nlinarith

def pivot (k q : ℕ) (hq : 0 < q) (l : Constraint k) : FullIndex (k * q) :=
  ⟨(constraintRow q l.val, 1), constraintRow_cell k q hq l⟩

noncomputable def label (k q : ℕ) (c : FullIndex (k * q)) : Option (Constraint k) :=
  if h : ∃ l : Constraint k, c.val.1 = constraintRow q l.val then some h.choose else none

theorem label_eq_some_iff (k q : ℕ) (hq : 0 < q) (c : FullIndex (k * q)) (l : Constraint k) :
    label k q c = some l ↔ c.val.1 = constraintRow q l.val := by
  classical
  unfold label
  split_ifs with h
  · constructor
    · intro heq
      have heq' : h.choose = l := Option.some.inj heq
      simpa only [heq'] using h.choose_spec
    · intro hl
      have heq : h.choose = l :=
        constraintRow_injective k q hq (h.choose_spec.symm.trans hl)
      simp only [heq]
  · constructor
    · intro heq
      cases heq
    · intro hl
      exact False.elim (h ⟨l, hl⟩)

noncomputable def constraintSystem (k q : ℕ) (hq : 0 < q) :
    Moments.Elimination.System (FullIndex (k * q)) (Constraint k) where
  label := label k q
  pivot := pivot k q hq
  label_pivot l := (label_eq_some_iff k q hq _ l).2 rfl

abbrev FreeIndex (k q : ℕ) (hq : 0 < q) := (constraintSystem k q hq).Free

theorem mem_fibre_iff (k q : ℕ) (hq : 0 < q) (c : FullIndex (k * q)) (l : Constraint k) :
    c ∈ (constraintSystem k q hq).fibre l ↔ c.val.1 = constraintRow q l.val := by
  rw [Moments.Elimination.System.mem_fibre]
  exact label_eq_some_iff k q hq c l

/-- Exactly the coordinates `(1, 2lq)` of the source are deleted (our pairs are row first). -/
theorem free_iff (k q : ℕ) (hq : 0 < q) (c : FullIndex (k * q)) :
    (∀ l, (constraintSystem k q hq).pivot l ≠ c) ↔
      ∀ l : Constraint k, c.val ≠ (constraintRow q l.val, 1) := by
  constructor
  · intro h l heq
    apply h l
    apply Subtype.ext
    exact heq.symm
  · intro h l heq
    apply h l
    exact (congrArg Subtype.val heq).symm

theorem constraint_width_eq_twice_weight (k q : ℕ) (l : Constraint k) :
    width ((k : ℤ) * (q : ℤ)) (constraintRow q l.val) =
      2 * (constraintWeight k q l : ℤ) := by
  rw [constraintRow, constraint_width (by have := l.isLt; omega : l.val + 1 ≤ k)]
  simp only [constraintWeight, Nat.cast_mul]
  ring

/-- Extend finite full coordinates by zero outside the diamond. -/
def fullData {A : Type*} [Zero A] {m : ℕ} (x : FullIndex m → A) : ℤ → ℤ → A :=
  fun j i => if h : Cell (m : ℤ) j i then x ⟨(j, i), h⟩ else 0

@[simp] theorem fullData_at {A : Type*} [Zero A] {m : ℕ}
    (x : FullIndex m → A) (c : FullIndex m) : fullData x c.val.1 c.val.2 = x c := by
  simp only [fullData, dite_eq_left c.property]

def fullRowSum {A : Type*} [AddCommMonoid A] {m : ℕ} (x : FullIndex m → A) (j : ℤ) : A :=
  ∑ i ∈ Icc 1 (width (m : ℤ) j), fullData x j i

theorem fibreSum_eq_fullRowSum {A : Type*} [AddCommGroup A]
    (k q : ℕ) (hq : 0 < q) (x : FullIndex (k * q) → A) (l : Constraint k) :
    (constraintSystem k q hq).fibreSum x l = fullRowSum x (constraintRow q l.val) := by
  classical
  unfold Moments.Elimination.System.fibreSum fullRowSum
  apply sum_bij (fun c _ => c.val.2)
  · intro c hc
    have hrow := (mem_fibre_iff k q hq c l).1 hc
    have hcell := c.property
    rw [hrow] at hcell
    exact mem_Icc.mpr hcell.2.2
  · intro c hc c' hc' heq
    have hrow := (mem_fibre_iff k q hq c l).1 hc
    have hrow' := (mem_fibre_iff k q hq c' l).1 hc'
    apply Subtype.ext
    exact Prod.ext (hrow.trans hrow'.symm) heq
  · intro i hi
    have hi' := mem_Icc.mp hi
    have hrow := constraintRow_cell k q hq l
    let c : FullIndex (k * q) :=
      ⟨(constraintRow q l.val, i), ⟨hrow.1, hrow.2.1, hi'.1, hi'.2⟩⟩
    exact ⟨c, (mem_fibre_iff k q hq c l).2 rfl, rfl⟩
  · intro c hc
    have hrow := (mem_fibre_iff k q hq c l).1 hc
    have h := fullData_at x c
    rw [hrow] at h
    exact h.symm

noncomputable def reconstruct {A : Type*} [Ring A]
    (k q : ℕ) (hq : 0 < q) (N : A) (v : FreeIndex k q hq → A) : FullIndex (k * q) → A :=
  (constraintSystem k q hq).fill (fun l => N * (constraintWeight k q l : A)) v

@[simp] theorem reconstruct_free {A : Type*} [Ring A]
    (k q : ℕ) (hq : 0 < q) (N : A) (v : FreeIndex k q hq → A) (i : FreeIndex k q hq) :
    reconstruct k q hq N v i = v i :=
  (constraintSystem k q hq).fill_free _ v i

/-- Formula (4): the deleted coordinate is the prescribed half-width minus the other entries. -/
theorem reconstruct_pivot {A : Type*} [Ring A]
    (k q : ℕ) (hq : 0 < q) (N : A) (v : FreeIndex k q hq → A) (l : Constraint k) :
    reconstruct k q hq N v (pivot k q hq l) =
      N * (constraintWeight k q l : A) -
        (constraintSystem k q hq).fibreSum ((constraintSystem k q hq).extend v) l :=
  (constraintSystem k q hq).fill_pivot _ v l

theorem fullRowSum_reconstruct {A : Type*} [Ring A]
    (k q : ℕ) (hq : 0 < q) (N : A) (v : FreeIndex k q hq → A) (l : Constraint k) :
    fullRowSum (reconstruct k q hq N v) (constraintRow q l.val) =
      N * (constraintWeight k q l : A) := by
  rw [← fibreSum_eq_fullRowSum k q hq]
  exact (constraintSystem k q hq).fibreSum_fill _ v l

theorem reconstruct_restrict {A : Type*} [Ring A]
    (k q : ℕ) (hq : 0 < q) (N : A) (x : FullIndex (k * q) → A)
    (hx : ∀ l : Constraint k, fullRowSum x (constraintRow q l.val) =
      N * (constraintWeight k q l : A)) :
    reconstruct k q hq N (fun i => x i) = x := by
  apply (constraintSystem k q hq).fill_restrict
  intro l
  rw [fibreSum_eq_fullRowSum]
  exact hx l

/-- The same coefficient-one reconstruction commutes with casting integer coordinates to reals. -/
theorem reconstruct_intCast (k q : ℕ) (hq : 0 < q) (N : ℤ) (v : FreeIndex k q hq → ℤ) :
    reconstruct k q hq (N : ℝ) (fun i => (v i : ℝ)) =
      fun i => ((reconstruct k q hq N v i : ℤ) : ℝ) := by
  have h := (constraintSystem k q hq).fill_map (Int.castAddHom ℝ)
    (fun l => N * (constraintWeight k q l : ℤ)) v
  simpa only [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast, reconstruct] using h

theorem mem_fibre_erase_pivot_iff (k q : ℕ) (hq : 0 < q)
    (c : FullIndex (k * q)) (l : Constraint k) :
    c ∈ ((constraintSystem k q hq).fibre l).erase (pivot k q hq l) ↔
      c.val.1 = constraintRow q l.val ∧ c.val.2 ≠ 1 := by
  classical
  rw [mem_erase, mem_fibre_iff]
  constructor
  · rintro ⟨hne, hrow⟩
    refine ⟨hrow, ?_⟩
    intro hcol
    apply hne
    apply Subtype.ext
    exact Prod.ext hrow hcol
  · rintro ⟨hrow, hcol⟩
    refine ⟨?_, hrow⟩
    intro heq
    exact hcol (congrArg (fun x : FullIndex (k * q) => x.val.2) heq)

theorem reconstruct_pivot_sum_erase {A : Type*} [Ring A]
    (k q : ℕ) (hq : 0 < q) (N : A) (v : FreeIndex k q hq → A) (l : Constraint k) :
    reconstruct k q hq N v (pivot k q hq l) = N * (constraintWeight k q l : A) -
      ∑ c ∈ ((constraintSystem k q hq).fibre l).erase (pivot k q hq l),
        reconstruct k q hq N v c := by
  classical
  have hm : pivot k q hq l ∈ (constraintSystem k q hq).fibre l :=
    (mem_fibre_iff k q hq _ l).2 rfl
  have hs : (∑ c ∈ ((constraintSystem k q hq).fibre l).erase (pivot k q hq l),
      reconstruct k q hq N v c) + reconstruct k q hq N v (pivot k q hq l) =
        N * (constraintWeight k q l : A) := by
    rw [sum_erase_add _ _ hm]
    exact (constraintSystem k q hq).fibreSum_fill _ v l
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hs)

theorem reconstruct_integral (k q : ℕ) (hq : 0 < q) (N : ℤ) (v : FreeIndex k q hq → ℤ)
    (i : FullIndex (k * q)) :
    ∃ z : ℤ, reconstruct k q hq (N : ℝ) (fun j => (v j : ℝ)) i = (z : ℝ) :=
  ⟨reconstruct k q hq N v i, congrFun (reconstruct_intCast k q hq N v) i⟩

abbrev SquareIndex (m : ℕ) := ↥(Icc (1 : ℤ) (m : ℤ)) × ↥(Icc (1 : ℤ) (m : ℤ))

private theorem fullIndex_free {m : ℕ} (c : FullIndex m) :
    ¬c.val.2 + max 0 (c.val.1 - (m : ℤ)) ≤ c.val.1 - (m : ℤ) ∧
      ¬(m : ℤ) < c.val.2 + max 0 (c.val.1 - (m : ℤ)) := by
  rcases c.property with ⟨hj, hjm, hi, hiw⟩
  by_cases hleft : c.val.1 ≤ (m : ℤ)
  · rw [width_left hleft] at hiw
    rw [max_eq_left (by omega : c.val.1 - (m : ℤ) ≤ 0)]
    omega
  · rw [width_right (by omega : (m : ℤ) ≤ c.val.1)] at hiw
    rw [max_eq_right (by omega : 0 ≤ c.val.1 - (m : ℤ))]
    omega

def squareCoordinates (m : ℕ) (c : FullIndex m) : SquareIndex m := by
  let f := c.val.2 + max 0 (c.val.1 - (m : ℤ))
  have hs := Moments.free_square (stripGT_triangle c.property)
    (fullIndex_free c).1 (fullIndex_free c).2
  exact (⟨(m : ℤ) - f + 1, mem_Icc.mpr ⟨hs.1, hs.2.1⟩⟩,
    ⟨(m : ℤ) - c.val.1 + f, mem_Icc.mpr hs.2.2⟩)

def squareToFull (m : ℕ) (s : SquareIndex m) : FullIndex m := by
  have ha := mem_Icc.mp s.1.property
  have hb := mem_Icc.mp s.2.property
  have hs : Moments.Square (m : ℤ) s.1.val s.2.val := ⟨ha.1, ha.2, hb.1, hb.2⟩
  exact ⟨(2 * (m : ℤ) - s.1.val - s.2.val + 1,
      (m : ℤ) - s.1.val + 1 - max 0 (2 * (m : ℤ) - s.1.val - s.2.val + 1 - (m : ℤ))),
    restoreGT_cell (Moments.free_triangle hs) (by omega) (by omega)⟩

/-- The diamond has exactly the square's `m²` coordinates. -/
def fullIndexSquareEquiv (m : ℕ) : FullIndex m ≃ SquareIndex m where
  toFun := squareCoordinates m
  invFun := squareToFull m
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp [squareCoordinates, squareToFull] <;> omega
  right_inv s := by
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [squareCoordinates, squareToFull] <;> omega

theorem card_fullIndex (m : ℕ) : Fintype.card (FullIndex m) = m ^ 2 := by
  have hc : Fintype.card ↥(Icc (1 : ℤ) (m : ℤ)) = m := by
    rw [Fintype.card_coe, Int.card_Icc]
    simp
  rw [Fintype.card_congr (fullIndexSquareEquiv m), Fintype.card_prod, hc]
  exact (pow_two m).symm

/-- The actual number of source free coordinates in Definition 2.15. -/
theorem card_freeIndex (k q : ℕ) (hq : 0 < q) :
    Fintype.card (FreeIndex k q hq) = (k * q) ^ 2 - (k - 1) := by
  rw [Moments.Elimination.System.card_free, card_fullIndex, Fintype.card_fin]

def restrictData {m : ℕ} (p : Data) : FullIndex m → ℤ := fun c => p c.val.1 c.val.2

theorem fullData_restrict {m : ℕ} (p : Data)
    (houtside : ∀ j i : ℤ, ¬Cell (m : ℤ) j i → p j i = 0) :
    fullData (restrictData (m := m) p) = p := by
  funext j i
  unfold fullData
  split_ifs with hcell
  · rfl
  · exact (houtside j i hcell).symm

theorem fullRowSum_restrict {m : ℕ} (p : Data) {j : ℤ}
    (hj : 1 ≤ j) (hjm : j ≤ 2 * (m : ℤ) - 1) :
    fullRowSum (restrictData (m := m) p) j = rowSum (m : ℤ) p j := by
  unfold fullRowSum rowSum
  apply sum_congr rfl
  intro i hi
  have hcell : Cell (m : ℤ) j i := ⟨hj, hjm, (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
  simp only [fullData, dite_eq_left hcell, restrictData]

/-- The doubled integer source equations are exactly the coefficient-one fibre equations. -/
theorem balanced_iff_fullRowSums (N k q : ℕ) (hq : 0 < q) (p : Data) :
    Balanced N k q p ↔ ∀ l : Constraint k,
      fullRowSum (restrictData (m := k * q) p) (constraintRow q l.val) =
        (N : ℤ) * (constraintWeight k q l : ℤ) := by
  constructor
  · intro h l
    have hcell := constraintRow_cell k q hq l
    rw [fullRowSum_restrict p hcell.1 hcell.2.1]
    have hlk : l.val + 1 < k := by have := l.isLt; omega
    have hs := h (l.val + 1) (by omega) hlk
    change 2 * rowSum ((k : ℤ) * (q : ℤ)) p (constraintRow q l.val) =
      (N : ℤ) * width ((k : ℤ) * (q : ℤ)) (constraintRow q l.val) at hs
    rw [constraint_width_eq_twice_weight] at hs
    simp only [Nat.cast_mul]
    nlinarith
  · intro h l hl hlk
    let l' : Constraint k := ⟨l - 1, by omega⟩
    have heq : l'.val + 1 = l := by dsimp [l']; omega
    have hcell := constraintRow_cell k q hq l'
    have hs := h l'
    rw [fullRowSum_restrict p hcell.1 hcell.2.1] at hs
    have hw := constraint_width_eq_twice_weight k q l'
    simp only [constraintRow, heq, Nat.cast_mul] at hs hw
    change 2 * rowSum ((k : ℤ) * (q : ℤ)) p (2 * (l : ℤ) * (q : ℤ)) =
      (N : ℤ) * width ((k : ℤ) * (q : ℤ)) (2 * (l : ℤ) * (q : ℤ))
    rw [hw]
    nlinarith

theorem reconstruct_UP (N k q : ℕ) (hq : 0 < q) (p : UP N k q) :
    reconstruct k q hq (N : ℤ) (fun i => restrictData (m := k * q) p.val.val i) =
      restrictData (m := k * q) p.val.val := by
  apply reconstruct_restrict
  exact (balanced_iff_fullRowSums N k q hq p.val.val).1 p.property

/-- The explicit free integer coordinates satisfying exactly the source bounds and interlacing. -/
def IntegerAdmissible (N k q : ℕ) (hq : 0 < q) (v : FreeIndex k q hq → ℤ) : Prop :=
  (∀ c : FullIndex (k * q),
    0 ≤ reconstruct k q hq (N : ℤ) v c ∧ reconstruct k q hq (N : ℤ) v c ≤ (N : ℤ)) ∧
  Interlaces ((k : ℤ) * (q : ℤ)) (fullData (reconstruct k q hq (N : ℤ) v))
    (fun a b => a ≤ b)

abbrev IntegerFreePoints (N k q : ℕ) (hq : 0 < q) :=
  {v : FreeIndex k q hq → ℤ // IntegerAdmissible N k q hq v}

def upToFree (N k q : ℕ) (hq : 0 < q) (p : UP N k q) : IntegerFreePoints N k q hq := by
  refine ⟨fun i => restrictData (m := k * q) p.val.val i, ?_⟩
  unfold IntegerAdmissible
  rw [reconstruct_UP N k q hq p]
  constructor
  · intro c
    exact p.val.bounds c.val.1 c.val.2 c.property
  · rw [fullData_restrict p.val.val p.val.outside]
    exact p.val.interlaces

noncomputable def freeToUP (N k q : ℕ) (hq : 0 < q) (v : IntegerFreePoints N k q hq) :
    UP N k q := by
  let x := reconstruct k q hq (N : ℤ) v.val
  let p : Pattern false ((k : ℤ) * (q : ℤ)) (N : ℤ) := {
    val := fullData x
    outside := by intro j i hcell; exact dite_eq_right hcell
    bounds := by
      intro j i hcell
      have h := v.property.1 (⟨(j, i), hcell⟩ : FullIndex (k * q))
      have hcell' : Cell ((k * q : ℕ) : ℤ) j i := by simpa only [Nat.cast_mul] using hcell
      change 0 ≤ fullData x j i ∧ fullData x j i ≤ (N : ℤ)
      simpa only [fullData, dite_eq_left hcell', x] using h
    interlaces := v.property.2 }
  refine ⟨p, ?_⟩
  apply (balanced_iff_fullRowSums N k q hq p.val).2
  intro l
  have heq : restrictData p.val = x := by
    funext c
    exact fullData_at x c
  rw [heq]
  exact fullRowSum_reconstruct k q hq (N : ℤ) v.val l

/-- Source Definition 2.15 deletes precisely the pivots and reconstructs every one uniquely. -/
noncomputable def upFreeEquiv (N k q : ℕ) (hq : 0 < q) :
    UP N k q ≃ IntegerFreePoints N k q hq where
  toFun := upToFree N k q hq
  invFun := freeToUP N k q hq
  left_inv p := by
    apply Subtype.ext
    apply Pattern.ext
    change fullData (reconstruct k q hq (N : ℤ)
      (fun i => restrictData (m := k * q) p.val.val i)) = p.val.val
    rw [reconstruct_UP N k q hq p]
    exact fullData_restrict p.val.val p.val.outside
  right_inv v := by
    apply Subtype.ext
    funext i
    change fullData (reconstruct k q hq (N : ℤ) v.val) i.val.val.1 i.val.val.2 = v.val i
    rw [fullData_at]
    exact reconstruct_free k q hq (N : ℤ) v.val i

end Elimination
end EhrhartPoly.Unitary
