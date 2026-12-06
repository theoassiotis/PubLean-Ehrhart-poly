import Moments.MatrixDifferentiation
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Moments.MatrixCalculus
open Matrix Finset Filter
open scoped Topology
noncomputable section

 theorem differentiableAt_det {n : ℕ} (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℂ) (hA : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) t) :
    DifferentiableAt ℂ (fun z => (A z).det) t :=
  (hasDerivAt_det A (fun i j => deriv (fun z => A z i j) t) t
    (fun i j => (hA i j).hasDerivAt)).differentiableAt

 theorem differentiableAt_adjugate_entry {n : ℕ} (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℂ) (hA : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) t) (i j : Fin n) :
    DifferentiableAt ℂ (fun z => (A z).adjugate i j) t := by
  simp_rw [Matrix.adjugate_apply]
  apply differentiableAt_det
  intro k l
  by_cases hk : k=j
  · subst k
    simpa only [Matrix.updateRow_self] using differentiableAt_const (((Pi.single i (1:ℂ)):Fin n → ℂ) l)
  · simpa only [Matrix.updateRow_ne hk] using hA k l

 theorem differentiableAt_inv_entry {n : ℕ} (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℂ) (hA : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) t)
    (hd : (A t).det≠0) (i j : Fin n) :
    DifferentiableAt ℂ (fun z => (A z)⁻¹ i j) t := by
  have he (z : ℂ) : (A z)⁻¹ i j=((A z).det)⁻¹*(A z).adjugate i j := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  simp_rw [he]
  exact ((differentiableAt_det A t hA).inv hd).mul
    (differentiableAt_adjugate_entry A t hA i j)

/-- The inverse derivative follows by differentiating A A⁻¹=1 on the open
invertibility locus and solving the resulting finite matrix equation. -/
theorem hasDerivAt_inv_entry {n : ℕ} (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (B i j) t)
    (hd : (A t).det≠0) (i j : Fin n) :
    HasDerivAt (fun z => (A z)⁻¹ i j) (-((A t)⁻¹*B*(A t)⁻¹) i j) t := by
  classical
  let Q := (A t)⁻¹
  let R : Matrix (Fin n) (Fin n) ℂ := fun k l => deriv (fun z => (A z)⁻¹ k l) t
  have hR (k l : Fin n) : HasDerivAt (fun z => (A z)⁻¹ k l) (R k l) t :=
    (differentiableAt_inv_entry A t (fun k l => (hA k l).differentiableAt) hd k l).hasDerivAt
  have hne : ∀ᶠ z in 𝓝 t,(A z).det≠0 :=
    (differentiableAt_det A t (fun k l => (hA k l).differentiableAt)).continuousAt.eventually_ne hd
  have hEq : B*Q+A t*R=0 := by
    ext k l
    have hprod := HasDerivAt.fun_sum (u:=univ) (fun s _ => (hA k s).mul (hR s l))
    have hc : HasDerivAt (fun z : ℂ => (A z*(A z)⁻¹) k l) 0 t := by
      apply (hasDerivAt_const t ((1:Matrix (Fin n) (Fin n) ℂ) k l)).congr_of_eventuallyEq
      filter_upwards [hne] with z hz
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz)]
    have he := hprod.unique hc
    simpa only [Matrix.mul_apply,Matrix.add_apply,Matrix.zero_apply,Finset.sum_add_distrib,
      Q] using he
  have hQA : Q*A t=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  have hsolve : R=-(Q*B*Q) := by
    have h := congrArg (fun C => Q*C) hEq
    rw [Matrix.mul_add,← Matrix.mul_assoc Q (A t),hQA,Matrix.one_mul,Matrix.mul_zero] at h
    apply eq_neg_of_add_eq_zero_left
    simpa only [Matrix.mul_assoc,add_comm] using h
  have he := congrArg (fun C : Matrix (Fin n) (Fin n) ℂ => C i j) hsolve
  simpa only [he,Matrix.neg_apply,Q] using hR i j

end
end Moments.MatrixCalculus
