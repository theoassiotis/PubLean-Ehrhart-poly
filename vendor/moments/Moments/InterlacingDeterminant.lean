import Moments.TrapezoidBase
import Moments.Andreief

namespace Moments.ContinuousGT
open Matrix Finset MeasureTheory
noncomputable section
open scoped Classical

/-- For ordered points and ordered disjoint adjacent intervals, only the
identity matching can contribute to the determinant expansion. -/
theorem det_interlacing_indicator {n : ℕ} (z : Row (n+1)) (a : Row n)
    (hz : Monotone z) (ha : Monotone a) :
    Matrix.det (fun i j : Fin n => if z i.castSucc<a j ∧ a j<z i.succ then (1:ℝ) else 0) =
      ∏ i : Fin n, if z i.castSucc<a i ∧ a i<z i.succ then (1:ℝ) else 0 := by
  rw [DeterminantIntegration.det_columns_general]
  rw [sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ hσ hn
    have hp : (∏ i : Fin n, if z i.castSucc<a (σ i) ∧ a (σ i)<z i.succ then (1:ℝ) else 0)=0 := by
      by_contra hne
      have hm (i : Fin n) : z i.castSucc<a (σ i) ∧ a (σ i)<z i.succ := by
        have hi := (prod_ne_zero_iff.mp hne) i (mem_univ i)
        split_ifs at hi with h
        · exact h
        · exact (hi rfl).elim
      have hmono : StrictMono σ := by
        intro i j hij
        by_contra hbad
        have hσle : σ j≤σ i := le_of_not_gt hbad
        have hA := ha hσle
        have hzle : z i.succ≤z j.castSucc := hz (by
          change i.val+1≤j.val
          exact hij)
        have hi := (hm i).2
        have hj := (hm j).1
        linarith
      have hr : Set.range (σ : Fin n → Fin n)=Set.range (id : Fin n → Fin n) := by
        rw [σ.surjective.range_eq]
        simp
      have he := (hmono.range_inj_of_wellFoundedLT strictMono_id).mp hr
      apply hn
      apply Equiv.ext
      exact congrFun he
    rw [hp,mul_zero]
  · intro hn
    exact (hn (mem_univ _)).elim

end
end Moments.ContinuousGT
