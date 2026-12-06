import EhrhartPoly.SpPort.RealReducedLinear
import Mathlib.Topology.Algebra.Order.Field

/-! # The compact convex real region on all reduced-array coordinates -/

noncomputable section
namespace BaileyKeating
open Finset Set

/-- The continuous reduced arrays with all original homogeneous balance equations.
The `k` pivot coordinates have not yet been eliminated. -/
def realReducedRegion (k β : ℕ) (L : ℝ) : Set (CellVector (2*(k*β)) ℝ) :=
  {v | RealReducedPattern (2*(k*β)) L (extendCellVector v) ∧
    RealBalanced k β (extendCellVector v)}

@[fun_prop] theorem continuous_extendCellVector (m r j : ℕ) :
    Continuous (fun v : CellVector m ℝ => extendCellVector v r j) := by
  by_cases hc : FreeCell m r j
  · simpa only [extendCellVector, dif_pos hc] using
      (continuous_apply (reducedCellOfFree hc) : Continuous (fun v : CellVector m ℝ => v _))
  · simp only [extendCellVector, dif_neg hc]
    exact continuous_const

@[fun_prop] theorem continuous_realRowSum_extend (m t : ℕ) :
    Continuous (fun v : CellVector m ℝ => realRowSum (extendCellVector v) t) := by
  unfold realRowSum
  apply continuous_finsetSum
  intro j _
  exact continuous_extendCellVector m (t-1) j

@[fun_prop] theorem continuous_realWeight_extend (m j : ℕ) :
    Continuous (fun v : CellVector m ℝ => realWeight (extendCellVector v) j) := by
  unfold realWeight
  exact ((continuous_realRowSum_extend m (2*j)).sub
    (continuous_const.mul (continuous_realRowSum_extend m (2*j-1)))).add
      (continuous_realRowSum_extend m (2*j-2))

@[fun_prop] theorem continuous_realBlock_extend (m a β : ℕ) :
    Continuous (fun v : CellVector m ℝ => realBlock (extendCellVector v) a β) := by
  unfold realBlock
  apply continuous_finsetSum
  intro t _
  exact continuous_realWeight_extend m (a+t+1)

theorem realReducedPattern_iff (m : ℕ) (L : ℝ) (x : RealGrid) :
    RealReducedPattern m L x ↔
      (∀ r j, ¬ FreeCell m r j → x r j = 0) ∧ (∀ r j, 0 ≤ x r j) ∧
      (∀ r j, x r j ≤ L) ∧
      (∀ r j, r+1 < m → 2*j ≤ r → x r j ≤ x (r+1) j) ∧
      (∀ r j, r+1 < m → 2*(j+1) ≤ r+1 → x (r+1) (j+1) ≤ x r j) ∧
      (∀ r j, r+1 < m → 2*j ≤ r → x (mirror m r) j ≤ x (mirror m (r+1)) j) ∧
      (∀ r j, r+1 < m → 2*(j+1) ≤ r+1 → x (mirror m (r+1)) (j+1) ≤ x (mirror m r) j) := by
  constructor
  · intro h
    exact ⟨h.padding, h.nonneg, h.bound, h.lower_up, h.lower_down, h.upper_up, h.upper_down⟩
  · rintro ⟨hp, hn, hb, hlu, hld, huu, hud⟩
    exact ⟨hp, hn, hb, hlu, hld, huu, hud⟩

theorem isClosed_forall_predicate {X : Type*} [TopologicalSpace X] {ι : Sort*}
    {p : ι → X → Prop} (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  simpa only [Set.setOf_forall] using isClosed_iInter h

theorem isClosed_realReducedRegion (k β : ℕ) (L : ℝ) : IsClosed (realReducedRegion k β L) := by
  simp only [realReducedRegion, realReducedPattern_iff, RealBalanced, Set.setOf_and]
  refine IsClosed.inter ?_ ?_
  · refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))
    · exact isClosed_forall_predicate (fun r => isClosed_forall_predicate (fun j =>
        isClosed_forall_predicate (fun _ => isClosed_eq (continuous_extendCellVector _ r j) continuous_const)))
    · exact isClosed_forall_predicate (fun r => isClosed_forall_predicate (fun j =>
        isClosed_le continuous_const (continuous_extendCellVector _ r j)))
    · exact isClosed_forall_predicate (fun r => isClosed_forall_predicate (fun j =>
        isClosed_le (continuous_extendCellVector _ r j) continuous_const))
    · exact isClosed_forall_predicate (fun r => isClosed_forall_predicate (fun j =>
        isClosed_forall_predicate (fun _ => isClosed_forall_predicate (fun _ =>
          isClosed_le (continuous_extendCellVector _ r j) (continuous_extendCellVector _ (r+1) j)))))
    · exact isClosed_forall_predicate (fun r => isClosed_forall_predicate (fun j =>
        isClosed_forall_predicate (fun _ => isClosed_forall_predicate (fun _ =>
          isClosed_le (continuous_extendCellVector _ (r+1) (j+1)) (continuous_extendCellVector _ r j)))))
    · exact isClosed_forall_predicate (fun r => isClosed_forall_predicate (fun j =>
        isClosed_forall_predicate (fun _ => isClosed_forall_predicate (fun _ =>
          isClosed_le (continuous_extendCellVector _ (mirror _ r) j)
            (continuous_extendCellVector _ (mirror _ (r+1)) j)))))
    · exact isClosed_forall_predicate (fun r => isClosed_forall_predicate (fun j =>
        isClosed_forall_predicate (fun _ => isClosed_forall_predicate (fun _ =>
          isClosed_le (continuous_extendCellVector _ (mirror _ (r+1)) (j+1))
            (continuous_extendCellVector _ (mirror _ r) j)))))
  · exact isClosed_forall_predicate (fun i => isClosed_forall_predicate (fun _ =>
      isClosed_eq (continuous_realBlock_extend _ (2*i*β) β)
        (continuous_realBlock_extend _ ((2*i+1)*β) β)))

theorem realReducedRegion_subset_cube (k β : ℕ) (L : ℝ) :
    realReducedRegion k β L ⊆ Set.Icc 0 (fun _ => L) := by
  intro v hv
  constructor
  · intro c
    change 0 ≤ v c
    simpa only [extendCellVector_cell] using hv.1.nonneg c.val.1.val c.val.2.val
  · intro c
    simpa only [extendCellVector_cell] using hv.1.bound c.val.1.val c.val.2.val

theorem isCompact_realReducedRegion (k β : ℕ) (L : ℝ) : IsCompact (realReducedRegion k β L) :=
  isCompact_Icc.of_isClosed_subset (isClosed_realReducedRegion k β L) (realReducedRegion_subset_cube k β L)

theorem convex_realReducedRegion (k β : ℕ) (L : ℝ) : Convex ℝ (realReducedRegion k β L) := by
  intro v hv w hw a b ha hb hab
  constructor
  · rw [extendCellVector_linear]
    exact hv.1.convex_combination hw.1 a b ha hb hab
  · rw [extendCellVector_linear]
    exact hv.2.linear hw.2 a b

theorem zero_mem_realReducedRegion (k β : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    0 ∈ realReducedRegion k β L := by
  rw [realReducedRegion, Set.mem_setOf_eq, extendCellVector_zero]
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r j _; rfl
    · intro r j; exact le_refl 0
    · intro r j; exact hL
    · intro r j _ _; exact le_refl 0
    · intro r j _ _; exact le_refl 0
    · intro r j _ _; exact le_refl 0
    · intro r j _ _; exact le_refl 0
  · simp [RealBalanced, realBlock, realWeight, realRowSum]

end BaileyKeating
