import EhrhartPoly.Unitary.Schur.Patterns
import Moments.SchurExpansion

/-! # The actual rectangular tableau sum as an ordinary GT weight sum

The source tableau convention is the literal `Moments.Tableaux.Rect`, with
zero-based labels and m rows of length N. This module only changes the storage
of its already proved one-based GT correspondence to the zero-based Type-A grid.
-/

set_option autoImplicit false
noncomputable section

namespace EhrhartPoly.Unitary.Schur
open Finset

/-- The source rectangle `(N^m,0^m)` padded to its full alphabet size `2*m`. -/
def rectSignature (m N : ℕ) : Signature (2 * m) N := by
  refine ⟨fun j => ⟨if j.val < m then N else 0, by split_ifs <;> omega⟩, ?_⟩
  intro i j hij
  change (if j.val < m then N else 0) ≤ (if i.val < m then N else 0)
  have : i.val ≤ j.val := hij
  split_ifs <;> omega

@[simp] theorem rectSignature_val (m N : ℕ) (j : Fin (2 * m)) :
    ((rectSignature m N).val j).val = if j.val < m then N else 0 := rfl

/-- Change the existing source GT pattern's one-based integer indices to
zero-based natural indices. No inequalities or boundary entries are added. -/
def ofSourcePattern {m N : ℕ} (p : Moments.Pattern m N) : Pattern (rectSignature m N) := by
  refine ⟨fun r j => (p.val (r + 1) (j + 1)).toNat, ?_⟩
  constructor
  · intro r j hc
    have hz := p.outside (r + 1) (j + 1) (by unfold Moments.Triangle; omega)
    rw [hz]
    rfl
  · intro r j hr hj
    have h := (p.interlace (r + 1) (j + 1) (by omega) (by omega) (by omega)).2
    have he : ((r + 1 : ℕ) : ℤ) + 1 = ((r + 1 + 1 : ℕ) : ℤ) := by omega
    simpa only [Nat.cast_add, Nat.cast_one] using Int.toNat_le_toNat h
  · intro r j hr hj
    have h := (p.interlace (r + 1) (j + 1) (by omega) (by omega) (by omega)).1
    simpa only [Nat.cast_add, Nat.cast_one] using Int.toNat_le_toNat h
  · intro j
    have htop := p.top ((j.val : ℤ) + 1) (by omega) (by have := j.isLt; omega)
    have hm : 0 < m := by have := j.isLt; omega
    have he : (((2 * m - 1 : ℕ) : ℤ) + 1) = 2 * (m : ℤ) := by omega
    change (p.val (((2 * m - 1 : ℕ) : ℤ) + 1) ((j.val : ℤ) + 1)).toNat = _
    rw [he, htop, rectSignature_val]
    split_ifs <;> simp_all

/-- Restore the source's integer indices and its exact triangular zero padding. -/
def toSourcePattern {m N : ℕ} (p : Pattern (rectSignature m N)) : Moments.Pattern m N where
  val r c := if Moments.Triangle m r c then (p.val (r - 1).toNat (c - 1).toNat : ℤ) else 0
  outside r c h := ite_eq_right h
  nonneg r c h := by rw [ite_eq_left h]; positivity
  decreasing r c hc hcr hr := by
    have ht : Moments.Triangle m r c := by unfold Moments.Triangle; omega
    have ht' : Moments.Triangle m r (c + 1) := by unfold Moments.Triangle; omega
    rw [ite_eq_left ht, ite_eq_left ht']
    have h := p.property.row_decreasing (r := (r - 1).toNat) (j := (c - 1).toNat)
      (by omega) (by omega)
    have he : (c + 1 - 1).toNat = (c - 1).toNat + 1 := by omega
    rw [he]
    exact_mod_cast h
  interlace r c hc hcr hr := by
    have ht : Moments.Triangle m r c := by unfold Moments.Triangle; omega
    have ht1 : Moments.Triangle m (r + 1) c := by unfold Moments.Triangle; omega
    have ht2 : Moments.Triangle m (r + 1) (c + 1) := by unfold Moments.Triangle; omega
    rw [ite_eq_left ht, ite_eq_left ht1, ite_eq_left ht2]
    have he1 : (r + 1 - 1).toNat = (r - 1).toNat + 1 := by omega
    have he2 : (c + 1 - 1).toNat = (c - 1).toNat + 1 := by omega
    rw [he1, he2]
    constructor
    · exact_mod_cast p.property.down (r - 1).toNat (c - 1).toNat (by omega) (by omega)
    · exact_mod_cast p.property.up (r - 1).toNat (c - 1).toNat (by omega) (by omega)
  top c hc hcm := by
    have ht : Moments.Triangle m (2 * m) c := by unfold Moments.Triangle; omega
    rw [ite_eq_left ht]
    have he : (2 * (m : ℤ) - 1).toNat = 2 * m - 1 := by omega
    rw [he, p.property.top ⟨(c - 1).toNat, by omega⟩, rectSignature_val]
    split_ifs <;> simp_all <;> omega

theorem toSource_ofSource {m N : ℕ} (p : Moments.Pattern m N) :
    toSourcePattern (ofSourcePattern p) = p := by
  apply Moments.Pattern.ext
  funext r c
  change (if Moments.Triangle m r c then
    ((p.val (((r - 1).toNat : ℤ) + 1) (((c - 1).toNat : ℤ) + 1)).toNat : ℤ) else 0) = _
  by_cases ht : Moments.Triangle m r c
  · rw [ite_eq_left ht]
    have er : ((r - 1).toNat : ℤ) + 1 = r := by rcases ht with ⟨_,_,_⟩; omega
    have ec : ((c - 1).toNat : ℤ) + 1 = c := by rcases ht with ⟨_,_,_⟩; omega
    rw [er, ec, Int.toNat_of_nonneg (p.nonneg r c ht)]
  · rw [ite_eq_right ht, p.outside r c ht]

theorem ofSource_toSource {m N : ℕ} (p : Pattern (rectSignature m N)) :
    ofSourcePattern (toSourcePattern p) = p := by
  apply Subtype.ext
  funext r j
  change (if Moments.Triangle m ((r : ℤ) + 1) ((j : ℤ) + 1) then
    (p.val (((r : ℤ) + 1 - 1).toNat) (((j : ℤ) + 1 - 1).toNat) : ℤ) else 0).toNat = _
  simp only [add_sub_cancel_right, Int.toNat_natCast]
  by_cases ht : Moments.Triangle m ((r : ℤ) + 1) ((j : ℤ) + 1)
  · rw [ite_eq_left ht, Int.toNat_natCast]
  · rw [ite_eq_right ht]
    have hc : ¬(r < 2 * m ∧ j ≤ r) := by
      unfold Moments.Triangle at ht
      omega
    rw [p.property.padding r j hc]
    rfl

def sourcePatternEquiv (m N : ℕ) :
    Moments.Pattern m N ≃ Pattern (rectSignature m N) where
  toFun := ofSourcePattern
  invFun := toSourcePattern
  left_inv := toSource_ofSource
  right_inv := ofSource_toSource

/-- The coordinate change preserves the literal source row sums. -/
theorem rowSum_ofSourcePattern {m N : ℕ} (p : Moments.Pattern m N) (r : ℕ)
    (hr : r ≤ 2 * m) :
    (rowSum (ofSourcePattern p).val r : ℤ) = Moments.rowSum p.val r := by
  cases r with
  | zero => simp [rowSum, Moments.rowSum]
  | succ r =>
    unfold rowSum Moments.rowSum
    rw [Nat.cast_sum]
    apply sum_bij (fun (j : ℕ) (_ : j ∈ range (r + 1)) => (j : ℤ) + 1)
    · intro j hj
      have hj' := mem_range.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj k hk he
      omega
    · intro c hc
      refine ⟨(c - 1).toNat, mem_range.mpr (by have := mem_Icc.mp hc; omega), ?_⟩
      have := mem_Icc.mp hc
      omega
    · intro j hj
      change ((p.val ((r + 1 : ℕ) : ℤ) ((j : ℤ) + 1)).toNat : ℤ) = _
      exact Int.toNat_of_nonneg (p.nonneg _ _ (by
        have hj' := mem_range.mp hj
        unfold Moments.Triangle
        omega))

/-- The GT exponent of a label is exactly the cardinality of its tableau fibre. -/
theorem weight_tableau {m N : ℕ} (T : Moments.Tableaux.Rect m N) (j : Fin (2 * m)) :
    weight (ofSourcePattern T.toPattern).val j.val =
      ((univ.filter (fun c : Fin m × Fin N => T.entry c.1 c.2 = j)).card : ℤ) := by
  unfold weight
  rw [rowSum_ofSourcePattern _ _ (by have := j.isLt; omega),
    rowSum_ofSourcePattern _ _ (by have := j.isLt; omega),
    T.rowSum_eq_countBefore _ (by have := j.isLt; omega),
    T.rowSum_eq_countBefore _ (by have := j.isLt; omega)]
  have hb := T.countBefore_add_block (lo := j.val) (hi := j.val + 1) (by omega)
  have hf : T.blockContent j.val (j.val + 1) =
      (univ.filter (fun c : Fin m × Fin N => T.entry c.1 c.2 = j)).card := by
    unfold Moments.Tableaux.Rect.blockContent
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  rw [hf] at hb
  have hb' : (T.countBefore (j.val + 1) : ℤ) = (T.countBefore j.val : ℤ) +
      ((univ.filter (fun c : Fin m × Fin N => T.entry c.1 c.2 = j)).card : ℤ) := by
    exact_mod_cast hb
  omega

/-- The full actual source tableau/ordinary-GT correspondence. -/
def tableauPatternEquiv (m N : ℕ) :
    Moments.Tableaux.Rect m N ≃ Pattern (rectSignature m N) :=
  (Moments.Tableaux.rectPatternEquiv m N).trans (sourcePatternEquiv m N)

/-- The correspondence preserves each monomial, over any field. -/
theorem patternMonomial_tableau {K : Type*} [Field K] {m N : ℕ}
    (T : Moments.Tableaux.Rect m N) (x : Fin (2 * m) → Kˣ) :
    patternMonomial (tableauPatternEquiv m N T) x =
      ∏ c : Fin m × Fin N, (x (T.entry c.1 c.2) : K) := by
  change (∏ j, (x j : K) ^ weight (ofSourcePattern T.toPattern).val j.val) = _
  simp_rw [weight_tableau, zpow_natCast]
  rw [← prod_fiberwise' univ (fun c : Fin m × Fin N => T.entry c.1 c.2)
    (fun j => (x j : K))]
  apply prod_congr rfl
  intro j _
  rw [prod_const]

/-- The ordinary GT sum is the literal source tableau sum, with its original
alphabet and rectangle dimensions. -/
theorem gtSchur_eq_tableau_sum {K : Type*} [Field K] (m N : ℕ)
    (x : Fin (2 * m) → Kˣ) :
    gtSchur (rectSignature m N) x =
      ∑ T : Moments.Tableaux.Rect m N,
        ∏ c : Fin m × Fin N, (x (T.entry c.1 c.2) : K) := by
  unfold gtSchur
  symm
  apply Fintype.sum_equiv (tableauPatternEquiv m N)
  intro T
  exact (patternMonomial_tableau T x).symm

theorem rectSchur_eq_gtSchur (m N : ℕ) (x : Fin (2 * m) → ℂˣ) :
    Moments.Tableaux.rectSchur m N (fun j => (x j : ℂ)) =
      gtSchur (rectSignature m N) x := by
  exact (gtSchur_eq_tableau_sum m N x).symm

end EhrhartPoly.Unitary.Schur
