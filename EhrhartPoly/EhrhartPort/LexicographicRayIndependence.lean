import EhrhartPoly.EhrhartPort.RayCoefficientMinimum
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Minimal ray representations have independent positive support

A nonzero kernel direction supported on positive coefficients permits
two-sided perturbation. One of the two perturbations is lexicographically
smaller, contradicting minimality.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset

theorem sum_subtype_extend_zero {I M : Type*} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : {i // p i} → M) :
    (∑ i, if hi : p i then f ⟨i,hi⟩ else 0) = ∑ i : {i // p i}, f i := by
  classical
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero,add_zero]
  let e : {i : I // i ∈ Finset.univ.filter p} ≃ {i : I // p i} :=
    Equiv.subtypeEquivRight (by intro i; simp)
  exact e.sum_comp f

theorem finite_positive_perturbation {I : Type*} (s : Finset I) (c d : I → ℝ)
    (hc : ∀ i ∈ s, 0 < c i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε*|d i| < c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true]⟩
  | @insert i s hi ih =>
    obtain ⟨ε,hε,he⟩ := exists_pos_mul_lt (hc i (Finset.mem_insert_self _ _)) |d i|
    obtain ⟨η,hη,hηc⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    refine ⟨min ε η,lt_min hε hη,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (mul_le_mul_of_nonneg_right (min_le_left ε η) (abs_nonneg _)).trans_lt
        (by simpa only [mul_comm] using he)
    · exact (mul_le_mul_of_nonneg_right (min_le_right ε η) (abs_nonneg _)).trans_lt (hηc j hj)

theorem nonnegative_two_sided_perturbation {n : ℕ} (c d : Fin n → ℝ)
    (hc : 0 ≤ c) (hd : ∀ i, c i=0 → d i=0) :
    ∃ ε : ℝ, 0 < ε ∧ 0 ≤ c+ε • d ∧ 0 ≤ c-ε • d := by
  classical
  let S := Finset.univ.filter (fun i => 0 < c i)
  obtain ⟨ε,hε,hbound⟩ := finite_positive_perturbation S c d (fun i hi => (Finset.mem_filter.mp hi).2)
  have hb (i : Fin n) : 0 ≤ c i+ε*d i ∧ 0 ≤ c i-ε*d i := by
    by_cases hi : 0 < c i
    · have he : |ε*d i| < c i := by
        rw [abs_mul,abs_of_pos hε]
        exact hbound i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      have he' := abs_lt.mp he
      constructor <;> linarith only [he'.1,he'.2]
    · have hci : c i=0 := le_antisymm (le_of_not_gt hi) (hc i)
      rw [hci,hd i hci,mul_zero,add_zero,sub_zero]
      exact ⟨le_rfl,le_rfl⟩
  exact ⟨ε,hε,(fun i => (hb i).1),(fun i => (hb i).2)⟩

theorem finLex_minimum_midpoint {n : ℕ} (c a b : Fin n → ℝ)
    (he : a+b=c+c) (ha : ¬ finLexLess a c) (hb : ¬ finLexLess b c) : a=c := by
  by_contra hne
  have hca : finLexLess c a := by
    by_contra hca
    exact hne (finLex_eq_of_not_lt a c ha hca)
  obtain ⟨j,hj,hlt⟩ := hca
  apply hb
  refine ⟨j,fun i hi => ?_,?_⟩
  · have he_i := congrFun he i
    change a i+b i=c i+c i at he_i
    linarith only [he_i,hj i hi]
  · have he_j := congrFun he j
    change a j+b j=c j+c j at he_j
    linarith only [he_j,hlt]

theorem lex_minimum_kernel_zero {κ : Type*} {n : ℕ}
    (v : Fin n → κ → ℝ) (c d : Fin n → ℝ) (hc : 0 ≤ c)
    (hd : rayFamilyLinearMap v d=0) (hsupport : ∀ i, c i=0 → d i=0)
    (hmin : ∀ b ∈ rayCoefficientFiber v (rayFamilyLinearMap v c), ¬ finLexLess b c) : d=0 := by
  obtain ⟨ε,hε,ha,hb⟩ := nonnegative_two_sided_perturbation c d hc hsupport
  have hfa : c+ε • d ∈ rayCoefficientFiber v (rayFamilyLinearMap v c) :=
    ⟨ha,by rw [map_add,map_smul,hd,smul_zero,add_zero]⟩
  have hfb : c-ε • d ∈ rayCoefficientFiber v (rayFamilyLinearMap v c) :=
    ⟨hb,by rw [map_sub,map_smul,hd,smul_zero,sub_zero]⟩
  have he := finLex_minimum_midpoint c (c+ε • d) (c-ε • d) (by module)
    (hmin _ hfa) (hmin _ hfb)
  funext i
  have hei := congrFun he i
  change c i+ε*d i=c i at hei
  have hz : ε*d i=0 := by linarith only [hei]
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hε)

/-- The positively used rays in a minimal representation are independent. -/
theorem lex_minimum_positive_support_independent {κ : Type*} {n : ℕ}
    (v : Fin n → κ → ℝ) (c : Fin n → ℝ) (hc : 0 ≤ c)
    (hmin : ∀ b ∈ rayCoefficientFiber v (rayFamilyLinearMap v c), ¬ finLexLess b c) :
    LinearIndependent ℝ (fun i : {i : Fin n // 0 < c i} => v i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro r hr i
  let d : Fin n → ℝ := fun i => if hi : 0 < c i then r ⟨i,hi⟩ else 0
  have hmap : rayFamilyLinearMap v d=0 := by
    rw [rayFamilyLinearMap_apply]
    have he (j : Fin n) : d j • v j =
        if hj : 0 < c j then r ⟨j,hj⟩ • v j else 0 := by
      by_cases hj : 0 < c j
      · simp only [d,dif_pos hj]
      · simp only [d,dif_neg hj,zero_smul]
    simp_rw [he]
    exact (sum_subtype_extend_zero (fun j : Fin n => 0 < c j)
      (fun j => r j • v j.val)).trans hr
  have hd := lex_minimum_kernel_zero v c d hc hmap (fun j hj => by simp [d,hj]) hmin
  have hi := congrFun hd i.val
  simpa only [d,dif_pos i.property,Pi.zero_apply] using hi

end BaileyKeating.Ehrhart
