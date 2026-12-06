import Moments.TrapezoidSplineExpression
import Moments.InterlacingDeterminant

namespace Moments.Splines
open Finset MeasureTheory ContinuousGT
noncomputable section
open scoped Classical

 theorem splineOn_pair (u v : ℝ) (huv : u<v) (t : ℝ) :
    splineOn 0 {u,v} t=if u≤t ∧ t<v then (v-u)⁻¹ else 0 := by
  have hne : u≠v := huv.ne
  have he0 : ({u,v} : Finset ℝ).erase u={v} := by ext x; simp only [mem_erase,mem_insert,mem_singleton]; aesop
  have he1 : ({u,v} : Finset ℝ).erase v={u} := by ext x; simp only [mem_erase,mem_insert,mem_singleton]; aesop
  have hd0 : denominatorOn {u,v} id u=u-v := by unfold denominatorOn; rw [he0,prod_singleton]; rfl
  have hd1 : denominatorOn {u,v} id v=v-u := by unfold denominatorOn; rw [he1,prod_singleton]; rfl
  have he : splineOn 0 {u,v} t=(if t<u then (u-v)⁻¹ else 0)+(if t<v then (v-u)⁻¹ else 0) := by
    simp only [splineOn,sum_pair hne,Nat.cast_zero,zero_add,one_mul,pow_zero,one_div,hd0,hd1,id_eq]
  rw [he]
  by_cases ht : t<u
  · have htv : t<v := ht.trans huv
    simp only [if_pos ht,if_pos htv,not_le.mpr ht,false_and,ite_false]
    rw [show u-v= -(v-u) by ring,inv_neg]
    ring
  · by_cases htv : t<v
    · simp [ht,htv,le_of_not_gt ht]
    · simp [ht,htv]

 theorem trapezoidNormalizer_one (m : ℕ) : trapezoidNormalizer m 1=1 := by
  simp [trapezoidNormalizer,gtNormalizer]

/-- Almost every bottom row avoids all fixed top-row knots. -/
theorem ae_avoid_knots {m q : ℕ} (z : Fin q → ℝ) :
    ∀ᵐ a : Row m, ∀ i j,a i≠z j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  simpa only [volume_pi] using Measure.ae_eval_ne (fun _ : Fin m => (volume : Measure ℝ)) i (z j)

/-- Initial case of the spline-volume induction: no internal rows. Endpoint
values are excluded only on a finite union of null coordinate hyperplanes. -/
theorem trapezoidVolume_zero_eq_spline_ae {m : ℕ} (z : Row (m+1)) (hz : StrictMono z) :
    ∀ᵐ a : Row m, Chamber a →
      trapezoidVolume (d := 0) z a=trapezoidSplineExpression m 0 z a := by
  filter_upwards [ae_avoid_knots z] with a havoid
  intro ha
  have he : (fun i j : Fin m => splineOn 0 (knotWindow z i.val 2) (a j)) =
      Matrix.of (fun i j : Fin m => (z i.succ-z i.castSucc)⁻¹*
        (if z i.castSucc<a j ∧ a j<z i.succ then (1:ℝ) else 0)) := by
    funext i j
    rw [knotWindow_two z i.val (by have := i.isLt; omega)]
    change splineOn 0 {z i.castSucc,z i.succ} (a j)=_
    rw [splineOn_pair _ _ (hz (Fin.castSucc_lt_succ (i := i)))]
    have hcut : (z i.castSucc≤a j ∧ a j<z i.succ) ↔
        (z i.castSucc<a j ∧ a j<z i.succ) := by
      have hn := havoid j i.castSucc
      constructor
      · intro h
        exact ⟨lt_of_le_of_ne h.1 hn.symm,h.2⟩
      · intro h
        exact ⟨h.1.le,h.2⟩
    simp only [hcut,Matrix.of_apply]
    split_ifs <;> simp
  rw [trapezoidVolume_zero]
  unfold trapezoidSplineExpression
  rw [trapezoidNormalizer_one,div_one,he,Matrix.det_mul_column,
    spanProduct_step (m := m) (gap := 0),spanProduct_zero,mul_one]
  have hp : (∏ i : Fin m, (z i.succ-z i.castSucc))*
      (∏ i : Fin m, (z i.succ-z i.castSucc)⁻¹)=1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hz (Fin.castSucc_lt_succ (i := i))).ne')
  change (if Interlaces a z then (1:ℝ) else 0)=
    (∏ i : Fin m, (z i.succ-z i.castSucc))*
      ((∏ i : Fin m, (z i.succ-z i.castSucc)⁻¹)*_)
  rw [← mul_assoc,hp,one_mul,ContinuousGT.det_interlacing_indicator z a hz.monotone ha]
  have hcut (i : Fin m) : (z i.castSucc<a i ∧ a i<z i.succ) ↔
      (z i.castSucc≤a i ∧ a i≤z i.succ) := by
    have h0 := havoid i i.castSucc
    have h1 := havoid i i.succ
    constructor
    · intro h; exact ⟨h.1.le,h.2.le⟩
    · intro h; exact ⟨lt_of_le_of_ne h.1 h0.symm,lt_of_le_of_ne h.2 h1⟩
  simp_rw [hcut]
  by_cases h : Interlaces a z
  · simp only [if_pos h,if_pos (h _),prod_const_one]
  · rw [if_neg h]
    symm
    have hi : ∃ i, ¬(z i.castSucc≤a i ∧ a i≤z i.succ) := by
      simpa only [Interlaces,not_forall] using h
    obtain ⟨i,hi⟩ := hi
    exact prod_eq_zero (mem_univ i) (if_neg hi)

end
end Moments.Splines
