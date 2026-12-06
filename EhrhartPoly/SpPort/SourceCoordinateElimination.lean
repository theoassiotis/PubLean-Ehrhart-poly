import EhrhartPoly.SpPort.SourceBalanceForms

/-! # Integral reconstruction from the source paper's free coordinates -/

noncomputable section
namespace BaileyKeating
open Finset
variable {R : Type*} [CommRing R] {k β : ℕ}

/-- Cumulative raw balances determine the internal pivots; the normalized total
 determines the final pivot. No division is used. -/
def sourcePivotValues (hk : 0 < k) (hβ : 0 < β) (u : SourceFreeCell k β → R) :
    Option (Fin (k-1)) → R
  | none => -cellTotalBalanceLinear R k β (sourceAssemble hk hβ u 0)
  | some j => ∑ i ∈ range (j.val+1), cellBalanceLinear R k β i (sourceAssemble hk hβ u 0)

def sourceReconstruct (hk : 0 < k) (hβ : 0 < β) (u : SourceFreeCell k β → R) :
    CellVector (2*(k*β)) R := sourceAssemble hk hβ u (sourcePivotValues hk hβ u)

@[simp] theorem sourceRestrict_reconstruct (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) : sourceRestrict (sourceReconstruct hk hβ u) = u :=
  sourceRestrict_assemble hk hβ u _

theorem sourcePivotValues_boundary (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) (n : ℕ) (hn : n<k) :
    boundaryValue (sourcePivotValues hk hβ u) n =
      ∑ i ∈ range n, cellBalanceLinear R k β i (sourceAssemble hk hβ u 0) := by
  by_cases hz : n=0
  · subst n
    simp only [boundaryValue_zero, range_zero, sum_empty]
  · have hp : 0<n ∧ n<k := ⟨by omega, hn⟩
    simp only [boundaryValue, dif_pos hp, sourcePivotValues, Nat.sub_add_cancel (by omega : 1≤n)]

theorem sourceReconstruct_balanced [IsDomain R] [CharZero R]
    (hk : 0 < k) (hβ : 0 < β) (u : SourceFreeCell k β → R) :
    ArrayBalanced k β (extendCellVector (sourceReconstruct hk hβ u)) := by
  apply (arrayBalanced_normalized_iff hk hβ _ (extendCellVector_padding _)).mpr
  constructor
  · intro i hi
    rw [← cellBalanceLinear_apply]
    change cellBalanceLinear R k β i (sourceAssemble hk hβ u (sourcePivotValues hk hβ u)) = 0
    rw [sourceAssemble_balance hk hβ u _ i hi,
      sourcePivotValues_boundary hk hβ u i (by omega),
      sourcePivotValues_boundary hk hβ u (i+1) hi, sum_range_succ]
    ring
  · rw [← cellTotalBalanceLinear_apply]
    change cellTotalBalanceLinear R k β (sourceAssemble hk hβ u (sourcePivotValues hk hβ u)) = 0
    rw [sourceAssemble_totalBalance hk hβ]
    exact add_neg_cancel _

theorem sourceAssemble_balanced_pivots [IsDomain R] [CharZero R]
    (hk : 0 < k) (hβ : 0 < β) (u : SourceFreeCell k β → R)
    (z : Option (Fin (k-1)) → R)
    (hz : ArrayBalanced k β (extendCellVector (sourceAssemble hk hβ u z))) :
    z = sourcePivotValues hk hβ u := by
  have hn := (arrayBalanced_normalized_iff hk hβ _ (extendCellVector_padding _)).mp hz
  have ht : cellTotalBalanceLinear R k β (sourceAssemble hk hβ u 0) + z none = 0 := by
    rw [← sourceAssemble_totalBalance hk hβ, cellTotalBalanceLinear_apply]
    exact hn.2
  have hb (n : ℕ) (hnk : n<k) : boundaryValue z n =
      ∑ i ∈ range n, cellBalanceLinear R k β i (sourceAssemble hk hβ u 0) := by
    induction n with
    | zero => simp only [boundaryValue_zero, range_zero, sum_empty]
    | succ n ih =>
      have hi : n+1<k := hnk
      have he := hn.1 n hi
      rw [← cellBalanceLinear_apply] at he
      rw [sourceAssemble_balance hk hβ u z n hi, ih (by omega)] at he
      rw [sum_range_succ]
      linear_combination -he
  funext j
  cases j with
  | none => change z none = -cellTotalBalanceLinear R k β (sourceAssemble hk hβ u 0); linear_combination ht
  | some j =>
    have h := hb (j.val+1) (by have := j.isLt; omega)
    rw [boundaryValue_succ] at h
    exact h

theorem sourceReconstruct_restrict [IsDomain R] [CharZero R]
    (hk : 0 < k) (hβ : 0 < β) (v : CellVector (2*(k*β)) R)
    (hv : ArrayBalanced k β (extendCellVector v)) :
    sourceReconstruct hk hβ (sourceRestrict v) = v := by
  have ha := sourceAssemble_restrict hk hβ v
  have hb : ArrayBalanced k β (extendCellVector
      (sourceAssemble hk hβ (sourceRestrict v) (fun i => v (balancePivotCell hk hβ i)))) := by
    rw [ha]
    exact hv
  have hz := sourceAssemble_balanced_pivots hk hβ (sourceRestrict v) _ hb
  rw [sourceReconstruct, ← hz, ha]

abbrev BalancedCellVectors (R : Type*) [CommRing R] (k β : ℕ) :=
  {v : CellVector (2*(k*β)) R // ArrayBalanced k β (extendCellVector v)}

/-- The source coordinate projection is an equivalence over both integers and reals. -/
def sourceBalancedEquiv [IsDomain R] [CharZero R] (hk : 0 < k) (hβ : 0 < β) :
    (SourceFreeCell k β → R) ≃ BalancedCellVectors R k β where
  toFun u := ⟨sourceReconstruct hk hβ u, sourceReconstruct_balanced hk hβ u⟩
  invFun v := sourceRestrict v.val
  left_inv := sourceRestrict_reconstruct hk hβ
  right_inv v := Subtype.ext (sourceReconstruct_restrict hk hβ v.val v.property)

end BaileyKeating
