import EhrhartPoly.EhrhartPort.SimplicialConeDecomposition
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-! # Finiteness and height of the fundamental parallelepiped

The strict height bound is independent of the counted dilation rank.
It is exactly the bound needed by the all-rank periodic-pole formula.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι κ : Type*} [Fintype ι]

theorem fundamentalParallelepiped_coordinate_bound (A : Matrix κ ι ℤ)
    {z : κ → ℤ} (hz : z ∈ fundamentalParallelepiped A) (j : κ) :
    |z j| ≤ ∑ i, |A j i| := by
  obtain ⟨t,ht,he⟩ := hz
  have hj := congrFun he j
  change (∑ i, (A j i : ℝ)*t i) = (z j : ℝ) at hj
  have hbound : |(z j : ℝ)| ≤ ∑ i, |(A j i : ℝ)| := by
    rw [← hj]
    calc
      _ ≤ ∑ i, |(A j i : ℝ)*t i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (ht i).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (ht i).2.le
  exact_mod_cast hbound

theorem fundamentalParallelepiped_finite [Fintype κ] (A : Matrix κ ι ℤ) :
    (fundamentalParallelepiped A).Finite := by
  let B : κ → ℤ := fun j => ∑ i, |A j i|
  apply (Set.Finite.pi (fun j => Set.finite_Icc (-B j) (B j))).subset
  intro z hz j _
  exact abs_le.mp (fundamentalParallelepiped_coordinate_bound A hz j)

instance fundamentalParallelepiped_finiteType [Fintype κ] (A : Matrix κ ι ℤ) :
    Finite (fundamentalParallelepiped A) :=
  (fundamentalParallelepiped_finite A).to_subtype

instance fundamentalParallelepiped_fintype [Fintype κ] (A : Matrix κ ι ℤ) :
    Fintype (fundamentalParallelepiped A) := Fintype.ofFinite _

theorem integerCombination_height (A : Matrix κ ι ℤ) (height : κ) (h : ℕ)
    (hheight : ∀ i, A height i = (h : ℤ)) (n : ι → ℕ) :
    integerCombination A n height = (h : ℤ)*(∑ i, n i : ℕ) := by
  simp only [integerCombination,Matrix.mulVec,dotProduct,hheight,← Finset.mul_sum,Nat.cast_sum]

theorem fundamentalParallelepiped_height_bounds [Nonempty ι]
    (A : Matrix κ ι ℤ) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i = (h : ℤ))
    {z : κ → ℤ} (hz : z ∈ fundamentalParallelepiped A) :
    0 ≤ z height ∧ z height < (h : ℤ)*Fintype.card ι := by
  obtain ⟨t,ht,he⟩ := hz
  have hj := congrFun he height
  change (∑ i, (A height i : ℝ)*t i) = (z height : ℝ) at hj
  simp only [hheight,Int.cast_natCast] at hj
  have hlow : 0 ≤ (z height : ℝ) := by
    rw [← hj]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (ht i).1)
  have hupp : (z height : ℝ) < (h : ℝ)*Fintype.card ι := by
    rw [← hj]
    calc
      _ < ∑ _i : ι, (h : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        exact mul_lt_of_lt_one_right (by exact_mod_cast hh) (ht i).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  exact ⟨by exact_mod_cast hlow,by exact_mod_cast hupp⟩

end BaileyKeating.Ehrhart
