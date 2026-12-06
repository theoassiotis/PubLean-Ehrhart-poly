import EhrhartPoly.SpPort.SourceCoordinateSplit

/-! # The triangular balance system in the paper's pivot coordinates -/

noncomputable section
namespace BaileyKeating
open Finset
variable {R : Type*} [CommRing R] {k β : ℕ}

def cellBalanceLinear (R : Type*) [CommRing R] (k β i : ℕ) :
    CellVector (2*(k*β)) R →ₗ[R] R :=
  (arrayBalanceLinear R β i).comp (extendCellLinear R (2*(k*β)))

def cellTotalBalanceLinear (R : Type*) [CommRing R] (k β : ℕ) :
    CellVector (2*(k*β)) R →ₗ[R] R :=
  (arrayTotalBalanceLinear R k β).comp (extendCellLinear R (2*(k*β)))

@[simp] theorem cellBalanceLinear_apply (i : ℕ) (v : CellVector (2*(k*β)) R) :
    cellBalanceLinear R k β i v = arrayBalance (extendCellVector v) β i := by simp [cellBalanceLinear]

@[simp] theorem cellTotalBalanceLinear_apply (v : CellVector (2*(k*β)) R) :
    cellTotalBalanceLinear R k β v = arrayTotalBalance (extendCellVector v) k β := by simp [cellTotalBalanceLinear]

def boundaryValue (z : Option (Fin (k-1)) → R) (n : ℕ) : R := by
  classical
  exact if h : 0<n ∧ n<k then z (some ⟨n-1, by omega⟩) else 0

@[simp] theorem boundaryValue_zero (z : Option (Fin (k-1)) → R) : boundaryValue z 0 = 0 := by
  simp [boundaryValue]

@[simp] theorem boundaryValue_succ (z : Option (Fin (k-1)) → R) (j : Fin (k-1)) :
    boundaryValue z (j.val+1) = z (some j) := by
  have h : 0<j.val+1 ∧ j.val+1<k := by have := j.isLt; omega
  simp [boundaryValue, h]

theorem sum_boundary_delta (z : Option (Fin (k-1)) → R) (n : ℕ) :
    (∑ j : Fin (k-1), if n=j.val+1 then z (some j) else 0) = boundaryValue z n := by
  classical
  by_cases h : 0<n ∧ n<k
  · let j : Fin (k-1) := ⟨n-1, by omega⟩
    rw [boundaryValue, dif_pos h]
    trans (if n=j.val+1 then z (some j) else 0)
    · apply Finset.sum_eq_single j
      · intro i _ hij
        rw [if_neg]
        intro he
        apply hij
        apply Fin.ext
        dsimp [j]
        omega
      · simp
    · rw [if_pos (by dsimp [j]; omega)]
  · rw [boundaryValue, dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro he
    apply h
    have := j.isLt
    omega

theorem cellBalance_single_some (hk : 0 < k) (hβ : 0 < β) (i : ℕ)
    (j : Fin (k-1)) (a : R) :
    cellBalanceLinear R k β i (Pi.single (balancePivotCell hk hβ (some j)) a) =
      (if i=j.val+1 then a else 0)-(if i+1=j.val+1 then a else 0) := by
  rw [cellBalanceLinear_apply, extendCellVector_single]
  change arrayBalance (arraySingle (4*((j.val+1)*β)-1)
    (min (2*((j.val+1)*β)) (2*((k-(j.val+1))*β))-1) a) β i = _
  apply arrayBalance_boundary_single _ _ _ _ hβ (by omega)
  have hp : 0 < (j.val+1)*β := Nat.mul_pos (by omega) hβ
  have hm := min_le_left (2*((j.val+1)*β)) (2*((k-(j.val+1))*β))
  omega

theorem cellTotalBalance_single_some (hk : 0 < k) (hβ : 0 < β)
    (j : Fin (k-1)) (a : R) :
    cellTotalBalanceLinear R k β (Pi.single (balancePivotCell hk hβ (some j)) a) = 0 := by
  rw [cellTotalBalanceLinear_apply, extendCellVector_single]
  change arrayTotalBalance (arraySingle (4*((j.val+1)*β)-1)
    (min (2*((j.val+1)*β)) (2*((k-(j.val+1))*β))-1) a) k β = _
  apply arrayTotalBalance_boundary_single _ _ _ _ hβ (by omega)
  have hp : 0 < (j.val+1)*β := Nat.mul_pos (by omega) hβ
  have hm := min_le_left (2*((j.val+1)*β)) (2*((k-(j.val+1))*β))
  omega

theorem cellBalance_single_none (hk : 0 < k) (hβ : 0 < β) (i : ℕ)
    (hi : i+1<k) (a : R) :
    cellBalanceLinear R k β i (Pi.single (balancePivotCell hk hβ none) a) = 0 := by
  rw [cellBalanceLinear_apply, extendCellVector_single]
  change arrayBalance (arraySingle (4*(k*β)-2) 0 a) β i = _
  rw [arrayBalance_final_single _ _ _ hk hβ (by omega), if_neg (by omega), mul_zero]

theorem cellTotalBalance_single_none (hk : 0 < k) (hβ : 0 < β) (a : R) :
    cellTotalBalanceLinear R k β (Pi.single (balancePivotCell hk hβ none) a) = a := by
  rw [cellTotalBalanceLinear_apply, extendCellVector_single]
  exact arrayTotalBalance_final_single k β hk hβ a

theorem sourceAssemble_balance (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) (z : Option (Fin (k-1)) → R) (i : ℕ) (hi : i+1<k) :
    cellBalanceLinear R k β i (sourceAssemble hk hβ u z) =
      cellBalanceLinear R k β i (sourceAssemble hk hβ u 0) +
        boundaryValue z i - boundaryValue z (i+1) := by
  classical
  rw [sourceAssemble_decomposition hk hβ u z, map_add, map_sum, Fintype.sum_option]
  simp only [cellBalance_single_none hk hβ i hi, cellBalance_single_some hk hβ,
    Finset.sum_sub_distrib, sum_boundary_delta]
  ring

theorem sourceAssemble_totalBalance (hk : 0 < k) (hβ : 0 < β)
    (u : SourceFreeCell k β → R) (z : Option (Fin (k-1)) → R) :
    cellTotalBalanceLinear R k β (sourceAssemble hk hβ u z) =
      cellTotalBalanceLinear R k β (sourceAssemble hk hβ u 0) + z none := by
  classical
  rw [sourceAssemble_decomposition hk hβ u z, map_add, map_sum, Fintype.sum_option]
  simp only [cellTotalBalance_single_none hk hβ, cellTotalBalance_single_some hk hβ,
    Finset.sum_const_zero, add_zero]

end BaileyKeating
