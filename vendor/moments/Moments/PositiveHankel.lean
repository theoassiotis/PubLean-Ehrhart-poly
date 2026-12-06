import Moments.HankelBoundaryMoments
import Moments.MatrixDifferentiation

namespace Moments.Hankel
open Matrix Finset
noncomputable section

/-- Positive-power moments, used for the finite Gram-matrix proof of Painlevé. -/
def positiveMoment (p : ℕ) (t : ℂ) : ℂ := (-1:ℂ)^p*laplaceMoment p t

def gram (n : ℕ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => positiveMoment (i.val+j.val) t

def shiftedGram (n : ℕ) (t : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => positiveMoment (i.val+j.val+1) t

 theorem positiveMoment_hasDerivAt (p : ℕ) (t : ℂ) :
    HasDerivAt (positiveMoment p) (-positiveMoment (p+1) t) t := by
  convert (laplaceMoment_hasDerivAt p t).const_mul ((-1:ℂ)^p) using 1 <;> first
  | rfl
  | (unfold positiveMoment; rw [pow_succ]; ring)

 theorem positiveMoment_boundary_zero (t : ℂ) :
    -t*positiveMoment 0 t=Complex.exp (-t)-1 := by
  simp only [positiveMoment,pow_zero,one_mul]
  linear_combination -(parameter_mul_moment_zero t)

 theorem positiveMoment_boundary_succ (p : ℕ) (t : ℂ) :
    ((p:ℂ)+1)*positiveMoment p t-t*positiveMoment (p+1) t=Complex.exp (-t) := by
  have h := parameter_mul_moment_succ p t
  have hs : (-1:ℂ)^p*(-1:ℂ)^p=1 := by rw [← mul_pow]; norm_num
  unfold positiveMoment
  simp only [pow_succ] at h ⊢
  linear_combination (-1:ℂ)^p*h+Complex.exp (-t)*hs

 theorem gram_symmetric (n : ℕ) (t : ℂ) : (gram n t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [gram,Nat.add_comm]

 theorem gram_det (n : ℕ) (t : ℂ) : (gram n t).det=hankelDet n t := by
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => laplaceMoment (i.val+j.val) t
  have he : gram n t=(fun i j => (-1:ℂ)^i.val*((-1:ℂ)^j.val*A i j)) := by
    funext i j
    simp only [gram,positiveMoment,A,pow_add]
    ring
  rw [he]
  have hrow : Matrix.det (fun i j : Fin n => (-1:ℂ)^i.val*((-1:ℂ)^j.val*A i j))=
      (∏ i : Fin n,(-1:ℂ)^i.val)*Matrix.det (fun i j : Fin n => (-1:ℂ)^j.val*A i j) :=
    Matrix.det_mul_column _ _
  rw [hrow]
  have hcol : Matrix.det (fun i j : Fin n => (-1:ℂ)^j.val*A i j)=
      (∏ j : Fin n,(-1:ℂ)^j.val)*A.det := Matrix.det_mul_row _ _
  rw [hcol]
  have hs : (∏ i : Fin n,(-1:ℂ)^i.val)*(∏ i : Fin n,(-1:ℂ)^i.val)=1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc,hs,one_mul]
  rfl

 theorem gram_entry_hasDerivAt (n : ℕ) (t : ℂ) (i j : Fin n) :
    HasDerivAt (fun z => gram n z i j) (-(shiftedGram n t) i j) t :=
  positiveMoment_hasDerivAt _ t

end
end Moments.Hankel
