import Moments.TrapezoidBase
import Moments.VandermondeIntegration

namespace Moments.ContinuousGT
open Set Finset MeasureTheory
noncomputable section

/-- The exact product of factorials in equation (8). -/
def gtNormalizer (n : ℕ) : ℝ := ∏ j : Fin n, (j.val.factorial:ℝ)

 theorem gtNormalizer_succ (n : ℕ) :
    gtNormalizer (n+1)=gtNormalizer n*(n.factorial:ℝ) := by
  simp only [gtNormalizer,Fin.prod_univ_castSucc,Fin.val_castSucc,Fin.val_last]

 theorem gtNormalizer_pos (n : ℕ) : 0<gtNormalizer n := by
  apply prod_pos
  intro i hi
  exact_mod_cast Nat.factorial_pos i.val

/-- Equation (8): the actual internal-coordinate GT volume equals the
Vandermonde determinant divided by the paper's factorial normalization. -/
theorem gtVolume_vandermonde {n : ℕ} (z : Row (n+1)) (hz : Chamber z) :
    gtVolume z=(Matrix.vandermonde z).det/gtNormalizer (n+1) := by
  induction n with
  | zero =>
    rw [gtVolume_one]
    simp [gtNormalizer,Matrix.det_fin_one,Matrix.vandermonde_apply]
  | succ n ih =>
    rw [gtVolume_recursion]
    calc
      _ = ∫ y : Row (n+1) in Set.Icc (fun i => z i.castSucc) (fun i => z i.succ),
          (Matrix.vandermonde y).det/gtNormalizer (n+1) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        exact ih y (interlaces_chamber ((interlaces_iff_mem_Icc y z).mpr hy))
      _ = (∫ y : Row (n+1) in Set.Icc (fun i => z i.castSucc) (fun i => z i.succ),
          (Matrix.vandermonde y).det)/gtNormalizer (n+1) := integral_div _ _
      _ = _ := by
        rw [DeterminantIntegration.integral_vandermonde_interlacing z hz,gtNormalizer_succ (n+1)]
        ring

end
end Moments.ContinuousGT
