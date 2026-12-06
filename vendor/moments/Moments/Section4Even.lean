import Moments.PyramidChamberIntegral
import Moments.BlockSplineFormulas

namespace Moments.Pyramid
open Finset MeasureTheory ContinuousGT
open scoped Classical
noncomputable section

 theorem even_left_bound (l β : ℕ) (b : Fin (2*l)) (hb : b.val<l) :
    (b.val+1)*(2*β)≤(2*l)*β := by
  have h := Nat.mul_le_mul_right (2*β) (show b.val+1≤l by omega)
  nlinarith

 theorem even_right_bound (l β : ℕ) (b : Fin (2*l)) (hb : ¬b.val<l) :
    (2*l)*β≤b.val*(2*β) := by
  have h := Nat.mul_le_mul_right (2*β) (show l≤b.val by omega)
  nlinarith

/-- In the even case every block is one of the two ordinary trapezoid chains.
The first and last blocks have an empty bottom row and hence are Vol^{2β}. -/
def evenBlockKernel (l β : ℕ) (hβ : 0<β) (a : CutRows (2*l) β hβ) (b : Fin (2*l)) : ℝ :=
  if hb : b.val<l then
    trapezoidVolume (leftTop (2*l) β hβ a b (even_left_bound l β b hb))
      (leftBottom (2*l) β hβ a b (even_left_bound l β b hb))
  else
    trapezoidVolume (rightTop (2*l) β hβ a b (even_right_bound l β b hb))
      (rightBottom (2*l) β hβ a b (even_right_bound l β b hb))

 theorem blockVolume_even (l β : ℕ) (hβ : 0<β) (a : CutRows (2*l) β hβ)
    (ha : ∀ s,UnitChamber (a s)) (b : Fin (2*l)) :
    blockVolume (2*l) β hβ a b=evenBlockKernel l β hβ a b := by
  unfold evenBlockKernel
  split_ifs with hb
  · exact blockVolume_left (2*l) β hβ a b _ (leftTop_bounds (2*l) β hβ a ha b _)
  · exact blockVolume_right (2*l) β hβ a b _ (rightTop_bounds (2*l) β hβ a ha b _)

/-- Proposition 4.1 for even k=2l, in absolute zero-based cut coordinates.
Each cut has its proved coordinate-slice measure and the middle cut occurs
once. The integrand is a product of the literal continuous GT volumes. -/
theorem proposition_4_1_even (l β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient (2*l) β hβ =
      ∫ a : CutRows (2*l) β hβ,
        if (∀ s,UnitChamber (a s)) then ∏ b : Fin (2*l),evenBlockKernel l β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure (2*l) β hβ
          (Chain.cutLevel (2*l) (2*β) (by omega) s)) := by
  rw [leadingCoefficient_eq_chamberBlockIntegral]
  apply integral_congr_ae
  filter_upwards [] with a
  by_cases ha : ∀ s,UnitChamber (a s)
  · rw [if_pos ha,if_pos ha]
    apply prod_congr rfl
    intro b hb
    exact blockVolume_even l β hβ a ha b
  · rw [if_neg ha,if_neg ha]

end
end Moments.Pyramid
