import Moments.PositiveHankel

namespace Moments.Hankel
open Matrix Finset
noncomputable section

/-- Differentiation of the monomial basis, with zero-based indices. -/
def lowering (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i.val=j.val+1 then (i.val:ℂ) else 0

def degrees (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (i.val:ℂ))

def endpointZero (n : ℕ) (i : Fin n) : ℂ := if i.val=0 then 1 else 0

def endpointOne (n : ℕ) : Fin n → ℂ := fun _ => 1

 theorem lowering_mul_gram (n : ℕ) (t : ℂ) (i j : Fin n) :
    (lowering n*gram n t) i j=(i.val:ℂ)*positiveMoment (i.val+j.val-1) t := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : i.val=0
  · simp [lowering,hi]
  · let a : Fin n := ⟨i.val-1,by omega⟩
    rw [sum_eq_single a]
    · have ha : i.val=a.val+1 := by dsimp [a]; omega
      have hp : a.val+j.val=i.val+j.val-1 := by dsimp [a]; omega
      simp only [lowering,ite_eq_left ha,gram,hp]
    · intro b hb hba
      have hn : ¬i.val=b.val+1 := by
        intro h
        apply hba
        apply Fin.ext
        dsimp [a]
        omega
      simp [lowering,hn]
    · simp

 theorem gram_mul_lowering_transpose (n : ℕ) (t : ℂ) (i j : Fin n) :
    (gram n t*(lowering n).transpose) i j=(j.val:ℂ)*positiveMoment (i.val+j.val-1) t := by
  have he : gram n t*(lowering n).transpose=(lowering n*gram n t).transpose := by
    rw [Matrix.transpose_mul,gram_symmetric]
  rw [he]
  simpa only [Matrix.transpose_apply,Nat.add_comm] using lowering_mul_gram n t j i

 theorem positiveMoment_boundary_pred (p : ℕ) (hp : 0<p) (t : ℂ) :
    (p:ℂ)*positiveMoment (p-1) t-t*positiveMoment p t=Complex.exp (-t) := by
  have h := positiveMoment_boundary_succ (p-1) t
  have he : p-1+1=p := by omega
  have heC : ((p-1:ℕ):ℂ)+1=(p:ℂ) := by exact_mod_cast he
  simpa only [he,heC] using h

/-- Integration by parts for all pairs of monomials, including both endpoint
boundary contributions. -/
theorem gram_boundary_derivative (n : ℕ) (t : ℂ) :
    lowering n*gram n t+gram n t*(lowering n).transpose-t • gram n t=
      Complex.exp (-t) • Matrix.vecMulVec (endpointOne n) (endpointOne n)-
        Matrix.vecMulVec (endpointZero n) (endpointZero n) := by
  classical
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,endpointOne,one_mul,mul_one,gram]
  rw [lowering_mul_gram,gram_mul_lowering_transpose]
  by_cases hp : i.val+j.val=0
  · have hi : i.val=0 := by omega
    have hj : j.val=0 := by omega
    simp only [endpointZero,hi,hj,ite_true,Nat.cast_zero,zero_mul,zero_add,
      mul_one,Nat.zero_sub]
    simpa only [zero_sub,neg_mul] using positiveMoment_boundary_zero t
  · have h := positiveMoment_boundary_pred (i.val+j.val) (by omega) t
    have hz : endpointZero n i*endpointZero n j=0 := by
      by_cases hi : i.val=0
      · have hj : j.val≠0 := by omega
        simp [endpointZero,hi,hj]
      · simp [endpointZero,hi]
    rw [hz,sub_zero]
    push_cast at h
    linear_combination h

/-- The x times integration-by-parts identity. -/
theorem gram_boundary_degree (n : ℕ) (t : ℂ) :
    degrees n*gram n t+gram n t*degrees n+gram n t-t • shiftedGram n t=
      Complex.exp (-t) • Matrix.vecMulVec (endpointOne n) (endpointOne n) := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,endpointOne,one_mul,mul_one,degrees,Matrix.diagonal_mul,
    Matrix.mul_diagonal,gram,shiftedGram]
  have h := positiveMoment_boundary_succ (i.val+j.val) t
  push_cast at h
  linear_combination h

 theorem lowering_trace (n : ℕ) : (lowering n).trace=0 := by
  apply sum_eq_zero
  intro i hi
  change (if i.val=i.val+1 then (i.val:ℂ) else 0)=0
  rw [if_neg (by omega)]

 theorem degrees_trace (n : ℕ) : 2*(degrees n).trace+(n:ℂ)=(n:ℂ)^2 := by
  have hs : ∀ n : ℕ,2*(∑ i : Fin n,(i.val:ℂ))+(n:ℂ)=(n:ℂ)^2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_add,Nat.cast_one]
      linear_combination ih
  simpa only [degrees,Matrix.trace,Matrix.diag,Matrix.diagonal_apply_eq] using hs n

end
end Moments.Hankel
