import Moments.BSplineNormalization

namespace Moments.Splines
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- Barycentric denominators for an arbitrary finite knot set. -/
def denominatorOn (s : Finset ι) (y : ι → ℝ) (i : ι) : ℝ :=
  ∏ j∈s.erase i, (y i-y j)

def dividedSum (s : Finset ι) (y f : ι → ℝ) : ℝ :=
  ∑ i∈s, f i/denominatorOn s y i

 theorem denominatorOn_ne_zero (s : Finset ι) (y : ι → ℝ) (hy : Set.InjOn y s) {i : ι} (hi : i∈s) :
    denominatorOn s y i≠0 := by
  unfold denominatorOn
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he => (mem_erase.mp hj).1 (hy hi (mem_erase.mp hj).2 he).symm)

 theorem denominatorOn_erase (s : Finset ι) (y : ι → ℝ) {i a : ι} (ha : a∈s) (hia : i≠a) :
    denominatorOn s y i=(y i-y a)*denominatorOn (s.erase a) y i := by
  unfold denominatorOn
  have he : (s.erase a).erase i=(s.erase i).erase a := by ext j; simp [and_left_comm,and_assoc,and_comm]
  rw [he]
  exact (mul_prod_erase (s.erase i) (fun j => y i-y j) (mem_erase.mpr ⟨hia.symm,ha⟩)).symm

 theorem sum_erase_as_sum (s : Finset ι) (a : ι) (f : ι → ℝ) :
    (∑ i∈s.erase a,f i)=∑ i∈s,if i=a then 0 else f i := by
  have he : s.erase a=s.filter (fun i => i≠a) := by ext i; simp [and_comm]
  rw [he,sum_filter]
  apply sum_congr rfl
  intro i hi
  split_ifs <;> simp_all

/-- Adjacent knot sets satisfy the divided-difference recursion. This is the
algebraic identity behind the integral recurrence for consecutive B-splines. -/
theorem dividedSum_erase_difference (s : Finset ι) (y f : ι → ℝ) (hy : Set.InjOn y s)
    {a b : ι} (ha : a∈s) (hb : b∈s) (hab : a≠b) :
    dividedSum (s.erase a) y f-dividedSum (s.erase b) y f=
      (y b-y a)*dividedSum s y f := by
  unfold dividedSum
  rw [sum_erase_as_sum,sum_erase_as_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hD := denominatorOn_ne_zero s y hy hi
  by_cases hia : i=a
  · subst i
    rw [if_pos rfl,if_neg hab]
    have hDb := denominatorOn_ne_zero (s.erase b) y (hy.mono (erase_subset _ _))
      (mem_erase.mpr ⟨hab,ha⟩)
    rw [denominatorOn_erase s y hb hab]
    have hneq : y a-y b≠0 := sub_ne_zero.mpr (fun he => hab (hy ha hb he))
    field_simp [hDb,hneq]
    <;> ring
  by_cases hib : i=b
  · subst i
    rw [if_neg hab.symm,if_pos rfl]
    have hDa := denominatorOn_ne_zero (s.erase a) y (hy.mono (erase_subset _ _))
      (mem_erase.mpr ⟨hab.symm,hb⟩)
    have hneq : y b-y a≠0 := sub_ne_zero.mpr (fun he => hab.symm (hy hb ha he))
    rw [denominatorOn_erase s y ha hab.symm]
    field_simp [hDa,hneq]
    <;> ring
  · rw [if_neg hia,if_neg hib]
    have hDa := denominatorOn_ne_zero (s.erase a) y (hy.mono (erase_subset _ _)) (mem_erase.mpr ⟨hia,hi⟩)
    have hDb := denominatorOn_ne_zero (s.erase b) y (hy.mono (erase_subset _ _)) (mem_erase.mpr ⟨hib,hi⟩)
    have heA := denominatorOn_erase s y ha hia
    have heB := denominatorOn_erase s y hb hib
    field_simp
    linear_combination (f i * denominatorOn (s.erase b) y i)*heA -
      (f i * denominatorOn (s.erase a) y i)*heB

end
end Moments.Splines
