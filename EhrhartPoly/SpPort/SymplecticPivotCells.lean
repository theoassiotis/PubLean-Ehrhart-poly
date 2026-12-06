import EhrhartPoly.SpPort.ReducedCellCardinality

/-! # The exact determined and free coordinate sets in the paper's symplectic polytope -/

noncomputable section
namespace BaileyKeating

/-- Exactly the last entry on each internal `4*n*beta` row and on the final row. -/
def IsBalancePivot (k β : ℕ) (c : ReducedCell (2*(k*β))) : Prop :=
  (c.val.1.val = 4*(k*β)-2 ∧ c.val.2.val = 0) ∨
  ∃ n, 0 < n ∧ n < k ∧ c.val.1.val = 4*(n*β)-1 ∧
    c.val.2.val = min (2*(n*β)) (2*((k-n)*β))-1

/-- The paper's free coordinate set `S`, in the established zero-based cell coordinates. -/
def SourceFreeCell (k β : ℕ) := {c : ReducedCell (2*(k*β)) // ¬ IsBalancePivot k β c}

noncomputable instance (k β : ℕ) : Fintype (SourceFreeCell k β) := by
  classical
  unfold SourceFreeCell
  infer_instance

variable {k β n : ℕ}

theorem boundary_pivot_free (hβ : 0 < β) (hn : 0 < n) (hnk : n < k) :
    FreeCell (2*(k*β)) (4*(n*β)-1) (min (2*(n*β)) (2*((k-n)*β))-1) := by
  have ha : 0 < n*β := Nat.mul_pos hn hβ
  have hb : 0 < (k-n)*β := Nat.mul_pos (by omega) hβ
  have hs : k*β = n*β+(k-n)*β := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  have hm1 := min_le_left (2*(n*β)) (2*((k-n)*β))
  have hm2 := min_le_right (2*(n*β)) (2*((k-n)*β))
  have hm0 : 0 < min (2*(n*β)) (2*((k-n)*β)) := lt_min (by omega) (by omega)
  unfold FreeCell
  omega

def boundaryPivot (hβ : 0 < β) (hn : 0 < n) (hnk : n < k) : ReducedCell (2*(k*β)) :=
  reducedCellOfFree (boundary_pivot_free hβ hn hnk)

def finalPivot (hk : 0 < k) (hβ : 0 < β) : ReducedCell (2*(k*β)) :=
  reducedCellOfFree (r := 4*(k*β)-2) (j := 0)
    (by have h := Nat.mul_pos hk hβ; unfold FreeCell; omega)

def balancePivotCell (hk : 0 < k) (hβ : 0 < β) : Option (Fin (k-1)) → ReducedCell (2*(k*β))
  | none => finalPivot hk hβ
  | some i => boundaryPivot hβ (n := i.val+1) (by omega) (by have := i.isLt; omega)

theorem balancePivotCell_injective (hk : 0 < k) (hβ : 0 < β) :
    Function.Injective (balancePivotCell hk hβ) := by
  intro a b h
  have hr := congrArg (fun c : ReducedCell (2*(k*β)) => c.val.1.val) h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      change 4*(k*β)-2 = 4*((j.val+1)*β)-1 at hr
      have hp := Nat.mul_pos hk hβ
      have hj : 0 < (j.val+1)*β := Nat.mul_pos (by omega) hβ
      omega
  | some i =>
    cases b with
    | none =>
      change 4*((i.val+1)*β)-1 = 4*(k*β)-2 at hr
      have hp := Nat.mul_pos hk hβ
      have hi : 0 < (i.val+1)*β := Nat.mul_pos (by omega) hβ
      omega
    | some j =>
      change 4*((i.val+1)*β)-1 = 4*((j.val+1)*β)-1 at hr
      have hi : 0 < (i.val+1)*β := Nat.mul_pos (by omega) hβ
      have hj : 0 < (j.val+1)*β := Nat.mul_pos (by omega) hβ
      have he : (i.val+1)*β = (j.val+1)*β := by omega
      have hv : i.val+1 = j.val+1 := Nat.eq_of_mul_eq_mul_right hβ he
      congr 1
      exact Fin.ext (by omega)

theorem isBalancePivot_iff_mem_range (hk : 0 < k) (hβ : 0 < β)
    (c : ReducedCell (2*(k*β))) :
    IsBalancePivot k β c ↔ c ∈ Set.range (balancePivotCell hk hβ) := by
  constructor
  · rintro (⟨hr, hj⟩ | ⟨n, hn, hnk, hr, hj⟩)
    · refine ⟨none, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · exact hr.symm
      · exact hj.symm
    · refine ⟨some ⟨n-1, by omega⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · change 4*((n-1+1)*β)-1 = _
        rw [Nat.sub_add_cancel hn]
        exact hr.symm
      · change min (2*((n-1+1)*β)) (2*((k-(n-1+1))*β))-1 = _
        rw [Nat.sub_add_cancel hn]
        exact hj.symm
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some i =>
      exact Or.inr ⟨i.val+1, by omega, by have := i.isLt; omega, rfl, rfl⟩

end BaileyKeating
