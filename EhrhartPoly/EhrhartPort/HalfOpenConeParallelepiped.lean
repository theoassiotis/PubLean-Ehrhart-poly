import EhrhartPoly.EhrhartPort.HalfOpenConeDecomposition
import EhrhartPoly.EhrhartPort.SimplicialConeParallelepiped

/-! # Finiteness and strict height bounds for partially open boxes

At least one closed cone facet gives a strict upper bound on box height.
This is the condition that makes the Ehrhart constituents valid at zero.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι κ : Type*} [Fintype ι]

theorem halfOpenParallelepiped_coordinate_bound (A : Matrix κ ι ℤ) (o : ι → Bool)
    {z : κ → ℤ} (hz : z ∈ halfOpenParallelepiped A o) (j : κ) :
    |z j| ≤ ∑ i, |A j i| := by
  obtain ⟨t,ht,he⟩ := hz
  have hj := congrFun he j
  change (∑ i, (A j i : ℝ)*t i)=(z j : ℝ) at hj
  have hbound : |(z j : ℝ)| ≤ ∑ i, |(A j i : ℝ)| := by
    rw [← hj]
    calc
      _ ≤ ∑ i, |(A j i : ℝ)*t i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (halfOpenBoxCoefficient_nonneg (ht i))]
        exact mul_le_of_le_one_right (abs_nonneg _) (halfOpenBoxCoefficient_le_one (ht i))
  exact_mod_cast hbound

theorem halfOpenParallelepiped_finite [Fintype κ] (A : Matrix κ ι ℤ) (o : ι → Bool) :
    (halfOpenParallelepiped A o).Finite := by
  let B : κ → ℤ := fun j => ∑ i, |A j i|
  apply (Set.Finite.pi (fun j => Set.finite_Icc (-B j) (B j))).subset
  intro z hz j _
  exact abs_le.mp (halfOpenParallelepiped_coordinate_bound A o hz j)

instance halfOpenParallelepiped_finiteType [Fintype κ] (A : Matrix κ ι ℤ) (o : ι → Bool) :
    Finite (halfOpenParallelepiped A o) := (halfOpenParallelepiped_finite A o).to_subtype

instance halfOpenParallelepiped_fintype [Fintype κ] (A : Matrix κ ι ℤ) (o : ι → Bool) :
    Fintype (halfOpenParallelepiped A o) := Fintype.ofFinite _

theorem halfOpenParallelepiped_height_bounds (A : Matrix κ ι ℤ) (o : ι → Bool)
    (height : κ) (h : ℕ) (hh : 0 < h) (hheight : ∀ i, A height i=(h : ℤ))
    (hclosed : ∃ i, o i=false) {z : κ → ℤ} (hz : z ∈ halfOpenParallelepiped A o) :
    0 ≤ z height ∧ z height < (h : ℤ)*Fintype.card ι := by
  obtain ⟨t,ht,he⟩ := hz
  have hj := congrFun he height
  change (∑ i, (A height i : ℝ)*t i)=(z height : ℝ) at hj
  simp only [hheight,Int.cast_natCast] at hj
  have hlow : 0 ≤ (z height : ℝ) := by
    rw [← hj]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (halfOpenBoxCoefficient_nonneg (ht i)))
  have hupp : (z height : ℝ) < (h : ℝ)*Fintype.card ι := by
    rw [← hj]
    calc
      _ < ∑ _i : ι, (h : ℝ) := by
        apply Finset.sum_lt_sum
        · intro i _
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (halfOpenBoxCoefficient_le_one (ht i))
        · obtain ⟨i,hi⟩ := hclosed
          have hti := ht i
          rw [hi] at hti
          exact ⟨i,Finset.mem_univ i,mul_lt_of_lt_one_right (by exact_mod_cast hh) hti.2⟩
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  exact ⟨by exact_mod_cast hlow,by exact_mod_cast hupp⟩

end BaileyKeating.Ehrhart
