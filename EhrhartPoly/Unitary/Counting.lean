import EhrhartPoly.Unitary.GTBridge
import EhrhartPoly.Unitary.Nonempty
import EhrhartPoly.Unitary.Shift

/-! Finite pattern counts needed by §§3.1–3.2, without Ehrhart reciprocity. -/
namespace EhrhartPoly.Unitary

theorem up_card_pos (N k q : ℕ) (hq : 0 < q) : 0 < Nat.card (UP N k q) := by
  rw [← gt_up_count N k q hq]
  exact gt_card_pos N k q

theorem up_card_zero (k q : ℕ) (hq : 0 < q) : Nat.card (UP 0 k q) = 1 := by
  rw [← gt_up_count 0 k q hq]
  exact gt_card_zero k q

theorem strictUP_card_shift (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (StrictUP (N+2*k*q) k q) = Nat.card (UP N k q) :=
  (Nat.card_congr (upShiftEquiv N k q hk hq)).symm

theorem strictUP_card_eq_zero_below (N k q : ℕ) (hk : 0 < k) (hq : 0 < q)
    (hN : N < 2*k*q) : Nat.card (StrictUP N k q) = 0 := by
  let := strictUP_isEmpty N k q hk hq hN
  exact Nat.card_of_isEmpty

/-- Strict patterns exist exactly at and beyond the geometric threshold 2kq. -/
theorem strictUP_card_pos_iff (N k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    0 < Nat.card (StrictUP N k q) ↔ 2*k*q ≤ N := by
  constructor
  · intro h
    by_contra hN
    rw [strictUP_card_eq_zero_below N k q hk hq (by omega)] at h
    omega
  · intro hN
    have he : N - 2*k*q + 2*k*q = N := Nat.sub_add_cancel hN
    rw [← he, strictUP_card_shift (N-2*k*q) k q hk hq]
    exact up_card_pos (N-2*k*q) k q hq

/-- At the first possible positive dilation the strict pattern is unique. -/
theorem strictUP_card_threshold (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    Nat.card (StrictUP (2*k*q) k q) = 1 := by
  simpa using (strictUP_card_shift 0 k q hk hq).trans (up_card_zero k q hq)

end EhrhartPoly.Unitary
