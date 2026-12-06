import Moments.TwoCutCoordinates
import Moments.VandermondeSlice

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT Slices
open scoped Classical
noncomputable section

 theorem gtBlockKernel_two_zero (β : ℕ) (hβ : 0<β) (a : CutRows 2 β hβ) :
    gtBlockKernel 2 β hβ a 0=gtVolume (twoCutsEquiv β hβ a) := by
  have hl : ((0 : Fin 2).val+1)*(2*β)≤2*β := by simp
  unfold gtBlockKernel
  rw [dif_pos hl,trapezoidVolume_empty_bottom (by simp)]
  congr 1

 theorem gtBlockKernel_two_one (β : ℕ) (hβ : 0<β) (a : CutRows 2 β hβ) :
    gtBlockKernel 2 β hβ a 1=gtVolume (twoCutsEquiv β hβ a) := by
  have hl : ¬((1 : Fin 2).val+1)*(2*β)≤2*β := by norm_num; omega
  have hr : 2*β≤(1 : Fin 2).val*(2*β) := by simp
  unfold gtBlockKernel
  rw [dif_neg hl,dif_pos hr,trapezoidVolume_empty_bottom (by simp)]
  congr 1

 theorem two_gtBlockKernel_product (β : ℕ) (hβ : 0<β) (a : CutRows 2 β hβ) :
    (∏ b : Fin 2,gtBlockKernel 2 β hβ a b)=gtVolume (twoCutsEquiv β hβ a)^2 := by
  rw [Fin.prod_univ_two,gtBlockKernel_two_zero,gtBlockKernel_two_one,pow_two]

/-- The k=2 coefficient is the squared full-GT volume on the normalized middle
sum slice. This is the ordered version of the first formula in §4.3. -/
theorem leadingCoefficient_two_ordered_GT (β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient 2 β hβ=
      ∫ z : Row ((2*β-1)+1),if UnitChamber z then gtVolume z^2 else 0
        ∂sumMeasure (2*β-1) (β:ℝ) := by
  rw [proposition_4_1]
  calc
    _ = ∫ a : CutRows 2 β hβ,if UnitChamber (twoCutsEquiv β hβ a)
        then gtVolume (twoCutsEquiv β hβ a)^2 else 0
        ∂Measure.pi (fun s => chainRowMeasure 2 β hβ
          (Chain.cutLevel 2 (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s)) := by
      apply integral_congr_ae
      filter_upwards [] with a
      rw [two_gtBlockKernel_product]
      have hu := twoCutsEquiv_unit β hβ a
      by_cases hs : ∀ s,UnitChamber (a s)
      · rw [if_pos hs,if_pos (hu.mp hs)]
      · rw [if_neg hs,if_neg (fun h => hs (hu.mpr h))]
    _ = _ := (twoCutsEquiv_preserving β hβ).integral_comp'
      (fun z : Row ((2*β-1)+1) => if UnitChamber z then gtVolume z^2 else 0)

 theorem leadingCoefficient_two_ordered_vandermonde (β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient 2 β hβ=
      (1/(gtNormalizer ((2*β-1)+1))^2)*
        ∫ z : Row ((2*β-1)+1),if UnitChamber z then vandermondeSquared ((2*β-1)+1) z else 0
          ∂sumMeasure (2*β-1) (β:ℝ) := by
  rw [leadingCoefficient_two_ordered_GT,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : UnitChamber z
  · rw [if_pos hz,if_pos hz,gtVolume_vandermonde z hz.1]
    unfold vandermondeSquared
    rw [div_pow,div_eq_mul_inv]
    ring
  · rw [if_neg hz,if_neg hz,mul_zero]

/-- The full-cube Vandermonde slice identity in §4.3. The row count is
(2β-1)+1=2β by two_row_count, and gtNormalizer(2β)=G(1+2β) at integers. The
factor (2β)! is proved by slice-measure Weyl symmetrization. -/
theorem leadingCoefficient_two_cube_vandermonde (β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient 2 β hβ=
      (∫ z : Row ((2*β-1)+1),cubeVandermonde ((2*β-1)+1) z
        ∂sumMeasure (2*β-1) (β:ℝ)) /
          ((((2*β-1)+1).factorial:ℝ)*(gtNormalizer ((2*β-1)+1))^2) := by
  rw [vandermonde_slice_symmetrization,leadingCoefficient_two_ordered_vandermonde]
  have hf : ((((2*β-1)+1).factorial:ℝ))≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg : gtNormalizer ((2*β-1)+1)≠0 := ne_of_gt (gtNormalizer_pos _)
  field_simp

end
end Moments.Pyramid
