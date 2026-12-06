import EhrhartPoly.Unitary.Envelope
import Moments.Sums

set_option autoImplicit false

namespace EhrhartPoly.Unitary
open Finset

/-- Remove the forced initial `N` entries and final zero entries of each full GT row. -/
def stripGT (m : ℤ) (p : Moments.Data) : Data := fun j i =>
  if Cell m j i then p j (i + max 0 (j - m)) else 0

theorem stripGT_left (m : ℤ) (p : Moments.Data) {j i : ℤ}
    (hj : 1 ≤ j) (hjm : j ≤ m) (hi : 1 ≤ i) (hij : i ≤ j) :
    stripGT m p j i = p j i := by
  have hcell : Cell m j i := by
    refine ⟨hj, by omega, hi, ?_⟩
    rw [width_left hjm]
    exact hij
  simp only [stripGT, ite_eq_left hcell, max_eq_left (by omega : j - m ≤ 0), add_zero]

theorem stripGT_right (m : ℤ) (p : Moments.Data) {j i : ℤ}
    (hjm : m ≤ j) (hj : j ≤ 2 * m - 1) (hi : 1 ≤ i) (hij : i ≤ 2 * m - j) :
    stripGT m p j i = p j (i + (j - m)) := by
  have hcell : Cell m j i := by
    refine ⟨by omega, hj, hi, ?_⟩
    rw [width_right hjm]
    exact hij
  simp only [stripGT, ite_eq_left hcell, max_eq_right (by omega : 0 ≤ j - m)]

theorem stripGT_triangle {m j i : ℤ} (hcell : Cell m j i) :
    Moments.Triangle m j (i + max 0 (j - m)) := by
  rcases hcell with ⟨hj, hjm, hi, hiw⟩
  unfold Moments.Triangle
  by_cases hleft : j ≤ m
  · rw [width_left hleft] at hiw
    rw [max_eq_left (by omega : j - m ≤ 0)]
    omega
  · rw [width_right (by omega : m ≤ j)] at hiw
    rw [max_eq_right (by omega : 0 ≤ j - m)]
    omega

/-- Full GT interlacing restricts to the two interlacing halves of the diamond. -/
theorem stripGT_interlaces {m N : ℤ} (p : Moments.Pattern m N) :
    Interlaces m (stripGT m p.val) (fun a b => a ≤ b) := by
  constructor
  · intro t i ht htm hi hit
    rw [stripGT_left m p.val (by omega) (by omega) (by omega) (by omega),
      stripGT_left m p.val ht (by omega) hi hit,
      stripGT_left m p.val (by omega) (by omega) hi (by omega)]
    exact p.interlace t i hi hit (by omega)
  · intro t i ht htm hi hit
    rw [stripGT_right m p.val (by omega) (by omega) (by omega) (by omega),
      stripGT_right m p.val (by omega) (by omega) hi (by omega),
      stripGT_right m p.val (by omega) (by omega) hi (by omega)]
    have h₁ := p.interlace (2 * m - t - 1) (i + m - t - 1)
      (by omega) (by omega) (by omega)
    have h₂ := p.interlace (2 * m - t - 1) (i + m - t)
      (by omega) (by omega) (by omega)
    constructor
    · convert h₂.2 using 1 <;> congr 1 <;> omega
    · convert h₁.1 using 1 <;> congr 1 <;> omega

/-- Prefix stripping produces an unconstrained bounded diamond, including `N = 0`. -/
def stripGTPattern {m N : ℤ} (p : Moments.Pattern m N) (hN : 0 ≤ N) : Pattern false m N where
  val := stripGT m p.val
  outside := by intro j i hcell; exact ite_eq_right hcell
  bounds := by
    intro j i hcell
    simpa only [Rel, Bool.false_eq_true, ↓reduceIte, stripGT, ite_eq_left hcell] using
      (p.rigidity hN (stripGT_triangle hcell)).1
  interlaces := by
    change Interlaces m (stripGT m p.val) (fun a b => a ≤ b)
    exact stripGT_interlaces p

theorem stripGT_rowSum_left {m : ℤ} (p : Moments.Data) {j : ℤ}
    (hj : 1 ≤ j) (hjm : j ≤ m) :
    rowSum m (stripGT m p) j = Moments.rowSum p j := by
  unfold rowSum Moments.rowSum
  rw [width_left hjm]
  apply sum_congr rfl
  intro i hi
  exact stripGT_left m p hj hjm (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

theorem stripGT_rowSum_right {m N : ℤ} (p : Moments.Pattern m N) (hN : 0 ≤ N)
    {j : ℤ} (hjm : m ≤ j) (hj : j ≤ 2 * m - 1) :
    Moments.rowSum p.val j = (j - m) * N + rowSum m (stripGT m p.val) j := by
  have ht : 0 ≤ 2 * m - j := by omega
  have htm : 2 * m - j ≤ m := by omega
  have hs : rowSum m (stripGT m p.val) j =
      Moments.northwest (Moments.extract m p.val) (2 * m - j) := by
    unfold rowSum Moments.northwest
    rw [width_right hjm]
    apply sum_bij (fun i _ => 2 * m - j - i + 1)
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi i' hi' heq
      omega
    · intro i hi
      refine ⟨2 * m - j - i + 1, ?_, by omega⟩
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi
      have hi' := mem_Icc.mp hi
      have hsquare : Moments.Square m (2 * m - j - i + 1)
          (2 * m - j - (2 * m - j - i + 1) + 1) := by
        unfold Moments.Square
        omega
      rw [stripGT_right m p.val hjm hj hi'.1 hi'.2]
      simp only [Moments.extract, ite_eq_left hsquare]
      congr 1 <;> omega
  have hp := p.upper_sum hN ht htm
  have hj' : 2 * m - (2 * m - j) = j := by omega
  have hprefix : m - (2 * m - j) = j - m := by omega
  simpa only [hj', hprefix, ← hs] using hp

/-- The omitted prefix is exactly the forced `N` block; no row-sum information is lost. -/
theorem stripGT_rowSum {m N : ℤ} (p : Moments.Pattern m N) (hN : 0 ≤ N)
    {j : ℤ} (hj : 1 ≤ j) (hjm : j ≤ 2 * m - 1) :
    Moments.rowSum p.val j =
      max 0 (j - m) * N + rowSum m (stripGT m p.val) j := by
  by_cases hleft : j ≤ m
  · rw [max_eq_left (by omega : j - m ≤ 0), zero_mul, zero_add,
      stripGT_rowSum_left p.val hj hleft]
  · rw [max_eq_right (by omega : 0 ≤ j - m)]
    exact stripGT_rowSum_right p hN (by omega) hjm

/-- Restore the forced initial `N` block, final zero block, and fixed top row. -/
def restoreGT (m N : ℤ) (p : Data) : Moments.Data := fun r c =>
  if Moments.Triangle m r c then
    if c ≤ r - m then N else if m < c then 0 else p r (c - max 0 (r - m))
  else 0

theorem restoreGT_stripGT {m N : ℤ} (p : Moments.Pattern m N) (hN : 0 ≤ N) :
    restoreGT m N (stripGT m p.val) = p.val := by
  funext r c
  by_cases htri : Moments.Triangle m r c
  · simp only [restoreGT, ite_eq_left htri]
    have hrigid := p.rigidity hN htri
    split_ifs with hprefix hzero
    · exact (hrigid.2.1 hprefix).symm
    · exact (hrigid.2.2 hzero).symm
    · have hcell : Cell m r (c - max 0 (r - m)) := by
        rcases htri with ⟨hc, hcr, hrm⟩
        by_cases hrleft : r ≤ m
        · rw [max_eq_left (by omega : r - m ≤ 0), sub_zero]
          exact ⟨by omega, by omega, hc, by rw [width_left hrleft]; exact hcr⟩
        · rw [max_eq_right (by omega : 0 ≤ r - m)]
          refine ⟨by omega, by omega, by omega, ?_⟩
          rw [width_right (by omega : m ≤ r)]
          omega
      simp only [stripGT, ite_eq_left hcell, sub_add_cancel]
  · simp only [restoreGT, ite_eq_right htri, p.outside r c htri]

theorem stripGT_injective {m N : ℤ} (hN : 0 ≤ N) :
    Function.Injective (fun p : Moments.Pattern m N => stripGT m p.val) := by
  intro p q hpq
  change stripGT m p.val = stripGT m q.val at hpq
  apply Moments.Pattern.ext
  rw [← restoreGT_stripGT p hN, ← restoreGT_stripGT q hN, hpq]

theorem stripGT_balanced {N k q : ℕ} (hq : 0 < q) (p : Moments.GT N k q) :
    Balanced N k q (stripGT (k * q) p.val.val) := by
  intro l hl hlk
  have hli : 1 ≤ (l : ℤ) := by exact_mod_cast hl
  have hlki : (l : ℤ) < (k : ℤ) := by exact_mod_cast hlk
  have hqi : 0 < (q : ℤ) := by exact_mod_cast hq
  have hmul : (l : ℤ) * (q : ℤ) < (k : ℤ) * (q : ℤ) :=
    mul_lt_mul_of_pos_right hlki hqi
  have hj : 1 ≤ 2 * (l : ℤ) * (q : ℤ) := by nlinarith
  have hjm : 2 * (l : ℤ) * (q : ℤ) ≤ 2 * ((k : ℤ) * (q : ℤ)) - 1 := by nlinarith
  have hfull := p.property l hl (by omega)
  have hsum := stripGT_rowSum p.val (Nat.cast_nonneg N) hj hjm
  push_cast at hfull
  change 2 * rowSum ((k : ℤ) * (q : ℤ)) (stripGT ((k : ℤ) * (q : ℤ)) p.val.val)
      (2 * (l : ℤ) * (q : ℤ)) =
    (N : ℤ) * width ((k : ℤ) * (q : ℤ)) (2 * (l : ℤ) * (q : ℤ))
  by_cases hleft : 2 * (l : ℤ) * (q : ℤ) ≤ (k : ℤ) * (q : ℤ)
  · rw [max_eq_left (by omega)] at hsum
    rw [width_left hleft]
    nlinarith [hsum, hfull]
  · rw [max_eq_right (by omega)] at hsum
    rw [width_right (by omega)]
    nlinarith [hsum, hfull]

/-- The equation-(6) full GT patterns map to the exact Definition-2.13 diamonds. -/
def gtToUP (N k q : ℕ) (hq : 0 < q) (p : Moments.GT N k q) : UP N k q :=
  ⟨stripGTPattern p.val (Nat.cast_nonneg N), stripGT_balanced hq p⟩

theorem gtToUP_injective (N k q : ℕ) (hq : 0 < q) :
    Function.Injective (gtToUP N k q hq) := by
  intro p p' hpq
  apply Subtype.ext
  apply stripGT_injective (Nat.cast_nonneg N)
  exact congrArg (fun p : UP N k q => p.val.val) hpq

theorem restoreGT_cell {m r c : ℤ} (htri : Moments.Triangle m r c)
    (hprefix : ¬c ≤ r - m) (hzero : ¬m < c) :
    Cell m r (c - max 0 (r - m)) := by
  rcases htri with ⟨hc, hcr, hrm⟩
  by_cases hrleft : r ≤ m
  · rw [max_eq_left (by omega : r - m ≤ 0), sub_zero]
    exact ⟨by omega, by omega, hc, by rw [width_left hrleft]; exact hcr⟩
  · rw [max_eq_right (by omega : 0 ≤ r - m)]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [width_right (by omega : m ≤ r)]
    omega

theorem restoreGT_bounds {m N : ℤ} (p : Pattern false m N) (hN : 0 ≤ N)
    {r c : ℤ} (htri : Moments.Triangle m r c) :
    0 ≤ restoreGT m N p.val r c ∧ restoreGT m N p.val r c ≤ N := by
  simp only [restoreGT, ite_eq_left htri]
  split_ifs with hn hz
  · exact ⟨hN, le_rfl⟩
  · exact ⟨le_rfl, hN⟩
  · exact p.bounds r _ (restoreGT_cell htri hn hz)

theorem restoreGT_top (m N : ℤ) (p : Data) {c : ℤ}
    (hc : 1 ≤ c) (hcm : c ≤ 2 * m) :
    restoreGT m N p (2 * m) c = if c ≤ m then N else 0 := by
  have htri : Moments.Triangle m (2 * m) c := ⟨hc, hcm, le_rfl⟩
  simp only [restoreGT, ite_eq_left htri]
  by_cases h : c ≤ m
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h]

theorem restoreGT_interlace {m N : ℤ} (p : Pattern false m N) (hN : 0 ≤ N)
    {r c : ℤ} (hc : 1 ≤ c) (hcr : c ≤ r) (hr : r < 2 * m) :
    restoreGT m N p.val (r + 1) (c + 1) ≤ restoreGT m N p.val r c ∧
    restoreGT m N p.val r c ≤ restoreGT m N p.val (r + 1) c := by
  have ht : Moments.Triangle m r c := ⟨hc, hcr, by omega⟩
  have ht₁ : Moments.Triangle m (r + 1) c := ⟨hc, by omega, by omega⟩
  have ht₂ : Moments.Triangle m (r + 1) (c + 1) := ⟨by omega, by omega, by omega⟩
  have hb := restoreGT_bounds p hN ht
  have hb₁ := restoreGT_bounds p hN ht₁
  have hb₂ := restoreGT_bounds p hN ht₂
  have hI : Interlaces m p.val (fun a b => a ≤ b) := p.interlaces
  constructor
  · by_cases hn : c + 1 ≤ r + 1 - m
    · have hn' : c ≤ r - m := by omega
      simp only [restoreGT, ite_eq_left ht₂, ite_eq_left ht, ite_eq_left hn, ite_eq_left hn']
      exact le_rfl
    · by_cases hz : m < c + 1
      · simpa only [restoreGT, ite_eq_left ht₂, ite_eq_right hn, ite_eq_left hz] using hb.1
      · by_cases hn' : c ≤ r - m
        · simpa only [restoreGT, ite_eq_left ht, ite_eq_left hn'] using hb₂.2
        · have hz' : ¬m < c := by omega
          simp only [restoreGT, ite_eq_left ht₂, ite_eq_left ht, ite_eq_right hn, ite_eq_right hn',
            ite_eq_right hz, ite_eq_right hz']
          by_cases hleft : r < m
          · rw [max_eq_left (by omega : r + 1 - m ≤ 0),
              max_eq_left (by omega : r - m ≤ 0)]
            simpa only [sub_zero] using (hI.1 r c (by omega) hleft hc hcr).1
          · rw [max_eq_right (by omega : 0 ≤ r + 1 - m),
              max_eq_right (by omega : 0 ≤ r - m)]
            have h := (hI.2 (2 * m - r - 1) (c - r + m)
              (by omega) (by omega) (by omega) (by omega)).2
            convert h using 1 <;> congr 1 <;> omega
  · by_cases hn : c ≤ r - m
    · have hn' : c ≤ r + 1 - m := by omega
      simp only [restoreGT, ite_eq_left ht, ite_eq_left ht₁, ite_eq_left hn, ite_eq_left hn']
      exact le_rfl
    · by_cases hz : m < c
      · simpa only [restoreGT, ite_eq_left ht, ite_eq_right hn, ite_eq_left hz] using hb₁.1
      · by_cases hn' : c ≤ r + 1 - m
        · simpa only [restoreGT, ite_eq_left ht₁, ite_eq_left hn'] using hb.2
        · simp only [restoreGT, ite_eq_left ht, ite_eq_left ht₁, ite_eq_right hn, ite_eq_right hn', ite_eq_right hz]
          by_cases hleft : r < m
          · rw [max_eq_left (by omega : r + 1 - m ≤ 0),
              max_eq_left (by omega : r - m ≤ 0)]
            simpa only [sub_zero] using (hI.1 r c (by omega) hleft hc hcr).2
          · rw [max_eq_right (by omega : 0 ≤ r + 1 - m),
              max_eq_right (by omega : 0 ≤ r - m)]
            have h := (hI.2 (2 * m - r - 1) (c - r + m - 1)
              (by omega) (by omega) (by omega) (by omega)).1
            convert h using 1 <;> congr 1 <;> omega

/-- Restore the fixed rectangular top and both forced triangular regions. -/
def restoreGTPattern {m N : ℤ} (p : Pattern false m N) (hN : 0 ≤ N) :
    Moments.Pattern m N where
  val := restoreGT m N p.val
  outside := by intro r c htri; exact ite_eq_right htri
  nonneg := by intro r c htri; exact (restoreGT_bounds p hN htri).1
  interlace := by intro r c hc hcr hr; exact restoreGT_interlace p hN hc hcr hr
  top := by intro c hc hcm; exact restoreGT_top m N p.val hc hcm
  decreasing := by
    intro r c hc hcr hr
    by_cases he : r = 2 * m
    · subst r
      rw [restoreGT_top m N p.val (by omega) (by omega), restoreGT_top m N p.val hc (by omega)]
      split_ifs <;> omega
    · have h₁ := restoreGT_interlace p hN hc (by omega : c ≤ r) (by omega : r < 2 * m)
      have h₂ := restoreGT_interlace p hN (by omega : 1 ≤ c + 1)
        (by omega : c + 1 ≤ r) (by omega : r < 2 * m)
      exact h₂.2.trans h₁.1

theorem stripGT_restoreGT {m N : ℤ} (p : Pattern false m N) :
    stripGT m (restoreGT m N p.val) = p.val := by
  funext j i
  by_cases hcell : Cell m j i
  · simp only [stripGT, ite_eq_left hcell]
    have htri := stripGT_triangle hcell
    have hfree : ¬ i + max 0 (j - m) ≤ j - m ∧ ¬m < i + max 0 (j - m) := by
      rcases hcell with ⟨hj, hjm, hi, hiw⟩
      by_cases hleft : j ≤ m
      · rw [width_left hleft] at hiw
        rw [max_eq_left (by omega : j - m ≤ 0)]
        omega
      · rw [width_right (by omega : m ≤ j)] at hiw
        rw [max_eq_right (by omega : 0 ≤ j - m)]
        omega
    simp only [restoreGT, ite_eq_left htri, ite_eq_right hfree.1, ite_eq_right hfree.2, add_sub_cancel_right]
  · simp only [stripGT, ite_eq_right hcell, p.outside j i hcell]

/-- Unconstrained rectangular-top GT arrays and bounded diamonds have the same data. -/
def gtDiamondBaseEquiv (m N : ℤ) (hN : 0 ≤ N) :
    Moments.Pattern m N ≃ Pattern false m N where
  toFun p := stripGTPattern p hN
  invFun p := restoreGTPattern p hN
  left_inv p := Moments.Pattern.ext (restoreGT_stripGT p hN)
  right_inv p := Pattern.ext (stripGT_restoreGT p)

theorem restoreGT_constraints {N k q : ℕ} (hq : 0 < q) (p : UP N k q) :
    ∀ l : ℕ, 1 ≤ l → l ≤ k →
      Moments.rowSum (restoreGT (k * q) N p.val.val) (2 * l * q) = (N * l * q : ℕ) := by
  intro l hl hlk
  let p' := restoreGTPattern p.val (Nat.cast_nonneg N)
  have hstrip : stripGT (k * q) p'.val = p.val.val := stripGT_restoreGT p.val
  have hqi : 0 < (q : ℤ) := by exact_mod_cast hq
  have hli : 1 ≤ (l : ℤ) := by exact_mod_cast hl
  have hlki : (l : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlk
  change Moments.rowSum p'.val (2 * (l : ℤ) * (q : ℤ)) = _
  push_cast
  by_cases heq : l = k
  · subst l
    have htop := p'.upper_sum (Nat.cast_nonneg N) (t := 0) le_rfl
      (by positivity : 0 ≤ (k : ℤ) * (q : ℤ))
    have htop' : Moments.rowSum p'.val (2 * ((k : ℤ) * (q : ℤ))) =
        ((k : ℤ) * (q : ℤ)) * (N : ℤ) := by
      simpa [Moments.northwest] using htop
    calc
      _ = ((k : ℤ) * (q : ℤ)) * (N : ℤ) := by
        convert htop' using 1
        congr 1
        ring
      _ = _ := by ring
  · have hlt : l < k := by omega
    have hmul : (l : ℤ) * (q : ℤ) < (k : ℤ) * (q : ℤ) :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hqi
    have hj : 1 ≤ 2 * (l : ℤ) * (q : ℤ) := by nlinarith
    have hjm : 2 * (l : ℤ) * (q : ℤ) ≤ 2 * ((k : ℤ) * (q : ℤ)) - 1 := by nlinarith
    have hsum := stripGT_rowSum p' (Nat.cast_nonneg N) hj hjm
    rw [hstrip] at hsum
    have hbalanced := p.property l hl hlt
    change 2 * rowSum ((k : ℤ) * (q : ℤ)) p.val.val (2 * (l : ℤ) * (q : ℤ)) =
      (N : ℤ) * width ((k : ℤ) * (q : ℤ)) (2 * (l : ℤ) * (q : ℤ)) at hbalanced
    by_cases hleft : 2 * (l : ℤ) * (q : ℤ) ≤ (k : ℤ) * (q : ℤ)
    · rw [max_eq_left (by omega)] at hsum
      rw [width_left hleft] at hbalanced
      nlinarith [hsum, hbalanced]
    · rw [max_eq_right (by omega)] at hsum
      rw [width_right (by omega)] at hbalanced
      nlinarith [hsum, hbalanced]

/-- Restore the full GT pattern and all equation-(6) row constraints. -/
def upToGT (N k q : ℕ) (hq : 0 < q) (p : UP N k q) : Moments.GT N k q :=
  ⟨restoreGTPattern p.val (Nat.cast_nonneg N), restoreGT_constraints hq p⟩

/-- Explicit correspondence asserted immediately before equation (6). -/
def gtUPEquiv (N k q : ℕ) (hq : 0 < q) : Moments.GT N k q ≃ UP N k q where
  toFun := gtToUP N k q hq
  invFun := upToGT N k q hq
  left_inv p := by
    apply Subtype.ext
    apply Moments.Pattern.ext
    exact restoreGT_stripGT p.val (Nat.cast_nonneg N)
  right_inv p := by
    apply Subtype.ext
    apply Pattern.ext
    exact stripGT_restoreGT p.val

theorem gt_up_count (N k q : ℕ) (hq : 0 < q) :
    Nat.card (Moments.GT N k q) = Nat.card (UP N k q) :=
  Nat.card_congr (gtUPEquiv N k q hq)

end EhrhartPoly.Unitary
