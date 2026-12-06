import EhrhartPoly.EhrhartPort.DirectionalConePieces
import EhrhartPoly.EhrhartPort.HalfOpenCoefficient

/-! # Directional pieces in nonnegative coefficient coordinates -/
noncomputable section
namespace BaileyKeating.Ehrhart

theorem halfOpenCoefficient_decide (x y : ℝ) :
    halfOpenCoefficient (decide (y < 0)) x ↔ 0 ≤ x ∧ (y < 0 → 0 < x) := by
  by_cases hy : y < 0
  · simp only [hy,decide_true,halfOpenCoefficient,if_true,true_implies]
    exact ⟨fun h => ⟨h.le,h⟩,fun h => h.2⟩
  · simp only [hy,decide_false,halfOpenCoefficient,Bool.false_eq_true,if_false,false_implies,and_true]

theorem exists_nonnegative_directional_coefficients {I : Type*} [Fintype I]
    (x y : I → ℝ) :
    (∀ i, halfOpenCoefficient (decide (y i < 0)) (x i)) ↔
      0 ≤ x ∧ ∃ t : ℝ, 0 < t ∧ 0 ≤ x+t • y := by
  classical
  constructor
  · intro h
    have hx : 0 ≤ x := fun i => ((halfOpenCoefficient_decide _ _).mp (h i)).1
    let F := Finset.univ.filter (fun i => y i < 0)
    obtain ⟨t,ht,hbound⟩ := finite_positive_perturbation F x y (fun i hi =>
      ((halfOpenCoefficient_decide _ _).mp (h i)).2 (Finset.mem_filter.mp hi).2)
    refine ⟨hx,t,ht,fun i => ?_⟩
    change 0 ≤ x i+t*y i
    by_cases hy : y i < 0
    · have he := hbound i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hy⟩)
      rw [abs_of_neg hy] at he
      linarith only [he]
    · exact add_nonneg (hx i) (mul_nonneg ht.le (le_of_not_gt hy))
  · rintro ⟨hx,t,ht,hxy⟩ i
    apply (halfOpenCoefficient_decide _ _).mpr
    refine ⟨hx i,fun hy => ?_⟩
    have hi := hxy i
    change 0 ≤ x i+t*y i at hi
    have hneg := mul_neg_of_pos_of_neg ht hy
    linarith only [hi,hneg]

end BaileyKeating.Ehrhart
