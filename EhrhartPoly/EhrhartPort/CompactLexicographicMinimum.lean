import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Lexicographic minima of compact finite-dimensional sets

Compactness gives a coordinatewise lexicographic minimum by successive
minimization of continuous coordinate projections. No continuity of the
lexicographic order itself is asserted or needed.
-/
noncomputable section
namespace BaileyKeating.Ehrhart

def finLexLess {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∃ j, (∀ i, i<j → x i=y i) ∧ x j<y j

theorem finLexLess_head {n : ℕ} (x y : Fin (n+1) → ℝ) (hxy : x 0<y 0) : finLexLess x y := by
  refine ⟨0,?_,hxy⟩
  intro i hi
  change i.val<0 at hi
  omega

theorem finLexLess_tail {n : ℕ} (x y : Fin (n+1) → ℝ) (h0 : x 0=y 0)
    (hxy : finLexLess (fun i => x i.succ) (fun i => y i.succ)) : finLexLess x y := by
  obtain ⟨j,hj,hlt⟩ := hxy
  refine ⟨j.succ,?_,hlt⟩
  intro i
  refine Fin.cases (fun _ => h0) (fun l hl => hj l (Fin.succ_lt_succ_iff.mp hl)) i

theorem finLex_eq_of_not_lt {n : ℕ} (x y : Fin n → ℝ)
    (hxy : ¬ finLexLess x y) (hyx : ¬ finLexLess y x) : x=y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have h0 : x 0=y 0 := le_antisymm
      (le_of_not_gt (fun h => hyx (finLexLess_head y x h)))
      (le_of_not_gt (fun h => hxy (finLexLess_head x y h)))
    have ht := ih (fun i => x i.succ) (fun i => y i.succ)
      (fun h => hxy (finLexLess_tail x y h0 h))
      (fun h => hyx (finLexLess_tail y x h0.symm h))
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

theorem compact_exists_finLex_minimum {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ finLexLess y x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    refine ⟨x,hx,fun _ _ h => ?_⟩
    obtain ⟨j,_⟩ := h
    exact Fin.elim0 j
  | succ n ih =>
    obtain ⟨x,hx,hmin⟩ := hs.exists_isMinOn hne (continuous_apply (0 : Fin (n+1))).continuousOn
    let s0 := s ∩ {y | y 0=x 0}
    have hs0 : IsCompact s0 := hs.inter_right
      (isClosed_eq (continuous_apply (0 : Fin (n+1))) continuous_const)
    let tail : (Fin (n+1) → ℝ) → Fin n → ℝ := fun y i => y i.succ
    have htail : Continuous tail := continuous_pi (fun i => continuous_apply i.succ)
    have hT : IsCompact (tail '' s0) := hs0.image htail
    have hTne : (tail '' s0).Nonempty := ⟨tail x,⟨x,⟨hx,rfl⟩,rfl⟩⟩
    obtain ⟨t,ht,hlex⟩ := ih hT hTne
    obtain ⟨z,hz,hzt⟩ := ht
    refine ⟨z,hz.1,fun y hy h => ?_⟩
    obtain ⟨j,he,hlt⟩ := h
    revert he hlt
    refine Fin.cases ?_ (fun i => ?_) j
    · intro _ hlt
      have hymin := hmin hy
      change x 0 ≤ y 0 at hymin
      have hz0 : z 0=x 0 := hz.2
      linarith only [hymin,hz0,hlt]
    · intro he hlt
      have hy0 : y 0=x 0 := (he 0 (by simp)).trans hz.2
      have hyT : tail y ∈ tail '' s0 := ⟨y,⟨hy,hy0⟩,rfl⟩
      apply hlex (tail y) hyT
      refine ⟨i,?_,?_⟩
      · intro l hl
        rw [← congrFun hzt l]
        exact he l.succ (Fin.succ_lt_succ_iff.mpr hl)
      · rw [← congrFun hzt i]
        exact hlt

end BaileyKeating.Ehrhart
