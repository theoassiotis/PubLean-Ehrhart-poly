import EhrhartPoly.SpPort.SourceRealRegion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Strict inequalities give an open neighborhood in the free coordinates -/

noncomputable section
namespace BaileyKeating
open Set

/-- The strict source inequalities, indexed finitely; no balance equation is imposed here. -/
def strictCellRegion (m : ℕ) (L : ℝ) : Set (CellVector m ℝ) :=
  {v | (∀ c, 0<v c ∧ v c<L) ∧
    (∀ r j : Fin m, r.val+1<m → 2*j.val≤r.val →
      extendCellVector v r.val j.val < extendCellVector v (r.val+1) j.val) ∧
    (∀ r j : Fin m, r.val+1<m → 2*(j.val+1)≤r.val+1 →
      extendCellVector v (r.val+1) (j.val+1) < extendCellVector v r.val j.val) ∧
    (∀ r j : Fin m, r.val+1<m → 2*j.val≤r.val →
      extendCellVector v (mirror m r.val) j.val < extendCellVector v (mirror m (r.val+1)) j.val) ∧
    (∀ r j : Fin m, r.val+1<m → 2*(j.val+1)≤r.val+1 →
      extendCellVector v (mirror m (r.val+1)) (j.val+1) < extendCellVector v (mirror m r.val) j.val)}

theorem isOpen_forall_finite_predicate {X : Type*} [TopologicalSpace X] {ι : Sort*}
    [Finite ι] {p : ι → X → Prop} (h : ∀ i, IsOpen {x | p i x}) : IsOpen {x | ∀ i, p i x} := by
  simpa only [Set.setOf_forall] using isOpen_iInter_of_finite h

theorem isOpen_strictCellRegion (m : ℕ) (L : ℝ) : IsOpen (strictCellRegion m L) := by
  simp only [strictCellRegion, Set.setOf_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
  · exact isOpen_forall_finite_predicate (fun c =>
      (isOpen_lt continuous_const (continuous_apply c)).inter
        (isOpen_lt (continuous_apply c) continuous_const))
  · exact isOpen_forall_finite_predicate (fun r => isOpen_forall_finite_predicate (fun j =>
      isOpen_forall_finite_predicate (fun _ => isOpen_forall_finite_predicate (fun _ =>
        isOpen_lt (continuous_extendCellVector m r.val j.val)
          (continuous_extendCellVector m (r.val+1) j.val)))))
  · exact isOpen_forall_finite_predicate (fun r => isOpen_forall_finite_predicate (fun j =>
      isOpen_forall_finite_predicate (fun _ => isOpen_forall_finite_predicate (fun _ =>
        isOpen_lt (continuous_extendCellVector m (r.val+1) (j.val+1))
          (continuous_extendCellVector m r.val j.val)))))
  · exact isOpen_forall_finite_predicate (fun r => isOpen_forall_finite_predicate (fun j =>
      isOpen_forall_finite_predicate (fun _ => isOpen_forall_finite_predicate (fun _ =>
        isOpen_lt (continuous_extendCellVector m (mirror m r.val) j.val)
          (continuous_extendCellVector m (mirror m (r.val+1)) j.val)))))
  · exact isOpen_forall_finite_predicate (fun r => isOpen_forall_finite_predicate (fun j =>
      isOpen_forall_finite_predicate (fun _ => isOpen_forall_finite_predicate (fun _ =>
        isOpen_lt (continuous_extendCellVector m (mirror m (r.val+1)) (j.val+1))
          (continuous_extendCellVector m (mirror m r.val) j.val)))))

theorem strictCellRegion_pattern {m : ℕ} {L : ℝ} {v : CellVector m ℝ}
    (hL : 0≤L) (hv : v ∈ strictCellRegion m L) :
    RealReducedPattern m L (extendCellVector v) := by
  refine ⟨extendCellVector_padding v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j
    by_cases hc : FreeCell m r j
    · rw [extendCellVector, dif_pos hc]
      exact (hv.1 (reducedCellOfFree hc)).1.le
    · rw [extendCellVector_padding v r j hc]
  · intro r j
    by_cases hc : FreeCell m r j
    · rw [extendCellVector, dif_pos hc]
      exact (hv.1 (reducedCellOfFree hc)).2.le
    · rw [extendCellVector_padding v r j hc]
      exact hL
  · intro r j hr hj
    exact (hv.2.1 ⟨r, by omega⟩ ⟨j, by omega⟩ hr hj).le
  · intro r j hr hj
    exact (hv.2.2.1 ⟨r, by omega⟩ ⟨j, by omega⟩ hr hj).le
  · intro r j hr hj
    exact (hv.2.2.2.1 ⟨r, by omega⟩ ⟨j, by omega⟩ hr hj).le
  · intro r j hr hj
    exact (hv.2.2.2.2 ⟨r, by omega⟩ ⟨j, by omega⟩ hr hj).le

variable {k β : ℕ}

def sourceReconstructLinear (hk : 0<k) (hβ : 0<β) :
    (SourceFreeCell k β → ℝ) →ₗ[ℝ] CellVector (2*(k*β)) ℝ :=
  (balancedCellSubmodule ℝ k β).subtype.comp (sourceBalancedLinearEquiv hk hβ).toLinearMap

@[simp] theorem sourceReconstructLinear_apply (hk : 0<k) (hβ : 0<β)
    (u : SourceFreeCell k β → ℝ) : sourceReconstructLinear hk hβ u = sourceReconstruct hk hβ u := rfl

@[fun_prop] theorem continuous_sourceReconstruct (hk : 0<k) (hβ : 0<β) :
    Continuous (sourceReconstruct hk hβ : (SourceFreeCell k β → ℝ) → CellVector (2*(k*β)) ℝ) :=
  (sourceReconstructLinear hk hβ).continuous_of_finiteDimensional

/-- An open subset of the paper's region, after reconstruction of every pivot. -/
def strictSourceRegion (hk : 0<k) (hβ : 0<β) (L : ℝ) : Set (SourceFreeCell k β → ℝ) :=
  sourceReconstruct hk hβ ⁻¹' strictCellRegion (2*(k*β)) L

theorem isOpen_strictSourceRegion (hk : 0<k) (hβ : 0<β) (L : ℝ) :
    IsOpen (strictSourceRegion hk hβ L) :=
  (isOpen_strictCellRegion _ L).preimage (continuous_sourceReconstruct hk hβ)

theorem strictSourceRegion_subset (hk : 0<k) (hβ : 0<β) (L : ℝ) (hL : 0≤L) :
    strictSourceRegion hk hβ L ⊆ sourceRealRegion hk hβ L :=
  fun _ hu => strictCellRegion_pattern hL hu

end BaileyKeating
