import Moments.Counting
import EhrhartPoly.Reuse.Unitary

set_option autoImplicit false

namespace EhrhartPoly.Unitary
open Finset
open scoped Pointwise

/-- The balanced step pattern, with the upstream outside-zero convention. -/
def canonicalPattern (N m : ℕ) : Moments.Pattern m N where
  val r c := if Moments.Triangle m r c ∧ 2*c ≤ r then N else 0
  outside r c h := by simp [h]
  nonneg r c _ := by split_ifs <;> positivity
  decreasing r c hc hcr hr := by
    have hN : (0 : ℤ) ≤ N := by positivity
    split_ifs with h₁ h₂ h₂
    · rfl
    · exfalso; apply h₂; constructor
      · unfold Moments.Triangle; omega
      · omega
    · exact hN
    · rfl
  interlace r c hc hcr hr := by
    have hN : (0 : ℤ) ≤ N := by positivity
    constructor
    · split_ifs with h₁ h₂ h₂
      · rfl
      · exfalso; apply h₂; constructor
        · unfold Moments.Triangle; omega
        · omega
      · exact hN
      · rfl
    · split_ifs with h₁ h₂ h₂
      · rfl
      · exfalso; apply h₂; constructor
        · unfold Moments.Triangle; omega
        · omega
      · exact hN
      · rfl
  top c hc hcm := by
    have ht : Moments.Triangle m (2*(m : ℤ)) c := ⟨hc, hcm, le_rfl⟩
    simp only [ht, true_and]
    by_cases h : c ≤ (m : ℤ)
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]

private theorem step_sum (N t : ℕ) :
    (∑ c ∈ Icc (1 : ℤ) (2*(t : ℤ)), if 2*c ≤ 2*(t : ℤ) then (N : ℤ) else 0) =
      (N : ℤ) * t := by
  have he : (∑ c ∈ Icc (1 : ℤ) (2*(t : ℤ)),
      if 2*c ≤ 2*(t : ℤ) then (N : ℤ) else 0) =
      ∑ c ∈ Icc (1 : ℤ) (t : ℤ), (N : ℤ) := by
    calc
      _ = ∑ c ∈ Icc (1 : ℤ) (t : ℤ),
          if 2*c ≤ 2*(t : ℤ) then (N : ℤ) else 0 := by
        symm
        apply sum_subset (by intro c hc; simp only [mem_Icc] at *; omega)
        intro c hc hnot
        simp only [mem_Icc] at hc hnot
        rw [ite_eq_right (by omega)]
      _ = _ := by
        apply sum_congr rfl
        intro c hc
        simp only [mem_Icc] at hc
        rw [ite_eq_left (by omega)]
  rw [he]
  simp [Int.card_Icc, mul_comm]

/-- A Gelfand--Tsetlin pattern satisfying every moment row constraint. -/
def canonicalGT (N k q : ℕ) : Moments.GT N k q := by
  refine ⟨canonicalPattern N (k*q), ?_⟩
  intro j hj hjk
  have ht : (j : ℤ)*q ≤ (k : ℤ)*q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) (by positivity)
  have he : Moments.rowSum (canonicalPattern N (k*q)).val (2*j*q) =
      ∑ c ∈ Icc (1 : ℤ) (2*((j*q : ℕ) : ℤ)),
        if 2*c ≤ 2*((j*q : ℕ) : ℤ) then (N : ℤ) else 0 := by
    unfold Moments.rowSum canonicalPattern
    push_cast
    have hr : (2 : ℤ)*j*q = 2*((j : ℤ)*q) := by ring
    rw [hr]
    apply sum_congr rfl
    intro c hc
    simp only [mem_Icc] at hc
    have htri : Moments.Triangle ((k : ℤ)*q) (2*((j : ℤ)*q)) c := by
      unfold Moments.Triangle
      omega
    simp only [htri, true_and]
  rw [he, step_sum]
  push_cast
  ring

/-- The constructor uses the stated threshold at every integer coordinate. -/
@[simp] theorem canonicalGT_val (N k q : ℕ) (r c : ℤ) :
    (canonicalGT N k q).val.val r c =
      if Moments.Triangle (k*q) r c ∧ 2*c ≤ r then (N : ℤ) else 0 := by
  simp [canonicalGT, canonicalPattern, Nat.cast_mul]

/-- The finite GT set is nonempty for all natural endpoints. -/
theorem gt_card_pos (N k q : ℕ) : 0 < Nat.card (Moments.GT N k q) := by
  let : Nonempty (Moments.GT N k q) := ⟨canonicalGT N k q⟩
  exact Nat.card_pos

theorem arrays_card_pos (N k q : ℕ) : 0 < Nat.card (Moments.Arrays N k q) := by
  rw [← Nat.card_congr (EhrhartPoly.Reuse.gtArrayEquiv N k q)]
  exact gt_card_pos N k q

/-- Positive dilation and row width give a nonempty upstream lattice set. -/
theorem lattice_card_pos (N k q : ℕ) (hN : 0 < N) (hq : 0 < q) :
    0 < Nat.card (Moments.Lattice.LatticePoints N k q hq) := by
  rw [← Nat.card_congr (EhrhartPoly.Reuse.gtLatticeEquiv N k q hN hq)]
  exact gt_card_pos N k q

/-- Every entry of a pattern with zero top row vanishes. -/
theorem zeroGT_val (k q : ℕ) (p : Moments.GT 0 k q) (r c : ℤ) :
    p.val.val r c = 0 := by
  by_cases ht : Moments.Triangle (k*q) r c
  · have hb := p.val.rigidity (by norm_num) ht
    exact le_antisymm hb.1.2 hb.1.1
  · exact p.val.outside r c ht

/-- The zero-height GT set has exactly one element, including rank-zero cases. -/
theorem gt_card_zero (k q : ℕ) : Nat.card (Moments.GT 0 k q) = 1 := by
  let : Nonempty (Moments.GT 0 k q) := ⟨canonicalGT 0 k q⟩
  let : Subsingleton (Moments.GT 0 k q) := ⟨by
    intro x y
    apply Subtype.ext
    apply Moments.Pattern.ext
    funext r c
    rw [zeroGT_val k q x, zeroGT_val k q y]⟩
  exact Nat.card_unique

theorem arrays_card_zero (k q : ℕ) : Nat.card (Moments.Arrays 0 k q) = 1 := by
  rw [← Nat.card_congr (EhrhartPoly.Reuse.gtArrayEquiv 0 k q)]
  exact gt_card_zero k q

/-- A GT witness at N = 1 supplies a point of the actual upstream region. -/
theorem region_nonempty (k q : ℕ) (hq : 0 < q) :
    (Moments.Lattice.region k q hq).Nonempty := by
  let z := EhrhartPoly.Reuse.gtLatticeEquiv 1 k q (by omega) hq (canonicalGT 1 k q)
  refine ⟨fun i => (z.val i : ℝ), ?_⟩
  simpa only [Nat.cast_one, one_smul] using z.property

/-- Literal zero dilation of the nonempty region has exactly one lattice point. -/
theorem lattice_card_zero (k q : ℕ) (hq : 0 < q) :
    Nat.card (Moments.Lattice.LatticePoints 0 k q hq) = 1 := by
  obtain ⟨u, hu⟩ := region_nonempty k q hq
  let z : Moments.Lattice.LatticePoints 0 k q hq :=
    ⟨0, u, hu, by ext i; simp⟩
  let : Nonempty (Moments.Lattice.LatticePoints 0 k q hq) := ⟨z⟩
  let : Subsingleton (Moments.Lattice.LatticePoints 0 k q hq) := ⟨by
    intro x y
    apply Subtype.ext
    funext i
    obtain ⟨v, hv, hvx⟩ := x.property
    obtain ⟨w, hw, hwy⟩ := y.property
    have hxi := congrFun hvx i
    have hyi := congrFun hwy i
    simp only [Nat.cast_zero, zero_smul, Pi.zero_apply] at hxi hyi
    exact_mod_cast hxi.symm.trans hyi⟩
  exact Nat.card_unique

/-- All nonnegative dilations contain a lattice point when the row width is positive. -/
theorem lattice_card_pos_all (N k q : ℕ) (hq : 0 < q) :
    0 < Nat.card (Moments.Lattice.LatticePoints N k q hq) := by
  by_cases hN : 0 < N
  · exact lattice_card_pos N k q hN hq
  · have hzero : N = 0 := by omega
    subst N
    rw [lattice_card_zero k q hq]
    omega

end EhrhartPoly.Unitary
