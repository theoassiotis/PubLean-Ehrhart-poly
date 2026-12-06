import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Basic

/-! # Avoiding finitely many proper real subspaces inside an open set -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Set
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem properSubmodule_dense_compl (W : Submodule ℝ E) (hW : W ≠ ⊤) :
    Dense (W : Set E)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hne
  exact hW (W.eq_top_of_nonempty_interior' hne)

theorem exists_avoiding_submodules (F : Finset I) (W : I → Submodule ℝ E)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i ∈ F, W i ≠ ⊤ → y ∉ W i := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨y,hy⟩ := hne
    exact ⟨y,hy,by simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true]⟩
  | @insert i F hi ih =>
    by_cases hW : W i=⊤
    · obtain ⟨y,hy,havoid⟩ := ih hU hne
      refine ⟨y,hy,fun j hj hjW => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hjW hW).elim
      · exact havoid j hj hjW
    · have hnew : IsOpen (U ∩ (W i : Set E)ᶜ) :=
        hU.inter (W i).closed_of_finiteDimensional.isOpen_compl
      have hnewne : (U ∩ (W i : Set E)ᶜ).Nonempty := by
        obtain ⟨y,hyW,hyU⟩ := (properSubmodule_dense_compl (W i) hW).exists_mem_open hU hne
        exact ⟨y,hyU,hyW⟩
      obtain ⟨y,hy,havoid⟩ := ih hnew hnewne
      refine ⟨y,hy.1,fun j hj hjW => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hy.2
      · exact havoid j hj hjW

end BaileyKeating.Ehrhart
