import Moments.VandermondeIntegration
import Mathlib.Data.Fin.Rev

namespace Moments.DeterminantIntegration
open Matrix Finset
noncomputable section

/-- Subtract the following row, retaining the last row. -/
def nextDifferenceRows {n : ℕ} {R : Type*} [Sub R]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Fin.lastCases (A (Fin.last n)) (fun i => A i.castSucc-A i.succ)

 theorem det_nextDifferenceRows {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    (nextDifferenceRows A).det=A.det := by
  have he : differenceRows (A.submatrix Fin.revPerm id)=
      (nextDifferenceRows A).submatrix Fin.revPerm id := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [differenceRows,nextDifferenceRows,Matrix.submatrix_apply,Fin.revPerm]
    · simp [differenceRows,nextDifferenceRows,Matrix.submatrix_apply,Fin.revPerm,
        Fin.rev_succ,Fin.rev_castSucc]
  have h := det_differenceRows (A.submatrix Fin.revPerm id)
  rw [he,Matrix.det_permute,Matrix.det_permute] at h
  have hn : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (n+1))) : ℤ):ℝ)≠0 := by
    exact_mod_cast (Units.ne_zero (Equiv.Perm.sign Fin.revPerm))
  exact mul_left_cancel₀ hn h

/-- A final column of ones turns the determinant into consecutive differences
of the other rows. This is the dimension-reduction step for spline determinants. -/
theorem det_bordered_ones {n : ℕ} (F : Fin (n+1) → Fin n → ℝ) :
    Matrix.det (fun i => Fin.lastCases (1:ℝ) (fun j => F i j)) =
      Matrix.det (fun i j : Fin n => F i.castSucc j-F i.succ j) := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i => Fin.lastCases 1 (fun j => F i j)
  rw [← det_nextDifferenceRows A,Matrix.det_succ_column _ (Fin.last n),Fin.sum_univ_castSucc]
  have hz (i : Fin n) : nextDifferenceRows A i.castSucc (Fin.last n)=0 := by
    simp [nextDifferenceRows,A]
  simp only [hz,mul_zero,zero_mul,sum_const_zero,zero_add]
  have hl : nextDifferenceRows A (Fin.last n) (Fin.last n)=1 := by simp [nextDifferenceRows,A]
  rw [hl,mul_one]
  simp only [Fin.val_last]
  rw [show n+n=2*n by omega,pow_mul,neg_one_sq,one_pow,one_mul]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply,Fin.succAbove_last,nextDifferenceRows,A]

end
end Moments.DeterminantIntegration
