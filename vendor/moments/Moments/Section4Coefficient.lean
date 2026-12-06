import Moments.PyramidCentralRegion
import Moments.Section4Even

namespace Moments.Pyramid
open Finset MeasureTheory ContinuousGT
open scoped Classical
noncomputable section

/-- The only block crossing the middle has k=2b+1. Positivity of β is exactly
what permits cancelling the common row-spacing factor in this identification. -/
theorem crossing_block_odd (k β : ℕ) (hβ : 0<β) (b : Fin k)
    (hl : ¬(b.val+1)*(2*β)≤k*β) (hr : ¬k*β≤b.val*(2*β)) : k=2*b.val+1 := by
  have hL : k<2*(b.val+1) := by
    by_contra h
    have hm := Nat.mul_le_mul_right β (show 2*(b.val+1)≤k by omega)
    have he : (b.val+1)*(2*β)=(2*(b.val+1))*β := by ring
    exact hl (by rw [he]; exact hm)
  have hR : 2*b.val<k := by
    by_contra h
    have hm := Nat.mul_le_mul_right β (show k≤2*b.val by omega)
    have he : b.val*(2*β)=(2*b.val)*β := by ring
    exact hr (by rw [he]; exact hm)
  omega

/-- The GT-volume factor corresponding to one successive pair of selected
cuts. Outside the middle it is an ordinary GT trapezoid; the odd crossing block
is the bounded up/down kernel. Empty bottom rows give the standard GT volumes. -/
def gtBlockKernel (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k) : ℝ :=
  if hl : (b.val+1)*(2*β)≤k*β then
    trapezoidVolume (leftTop k β hβ a b hl) (leftBottom k β hβ a b hl)
  else if hr : k*β≤b.val*(2*β) then
    trapezoidVolume (rightTop k β hβ a b hr) (rightBottom k β hβ a b hr)
  else
    centralKernel (d := β-1)
      (centralBottomLeft k β hβ a b (crossing_block_odd k β hβ b hl hr))
      (centralBottomRight k β hβ a b (crossing_block_odd k β hβ b hl hr))

 theorem blockVolume_eq_gtBlockKernel (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,UnitChamber (a s)) (b : Fin k) :
    blockVolume k β hβ a b=gtBlockKernel k β hβ a b := by
  unfold gtBlockKernel
  split_ifs with hl hr
  · exact blockVolume_left k β hβ a b hl (leftTop_bounds k β hβ a ha b hl)
  · exact blockVolume_right k β hβ a b hr (rightTop_bounds k β hβ a ha b hr)
  · exact blockVolume_central_kernel k β hβ a b (crossing_block_odd k β hβ b hl hr)

/-- Proposition 4.1, for arbitrary k and positive β, in a single absolute-row
coordinate system. The bounded Weyl chambers, all k-1 distinct normalized delta
slices, and every GT-volume factor are explicit. The odd central kernel retains
the [0,1] top-row bounds required by the original coefficient polytope. -/
theorem proposition_4_1 (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,UnitChamber (a s)) then ∏ b : Fin k,gtBlockKernel k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) := by
  rw [leadingCoefficient_eq_chamberBlockIntegral]
  apply integral_congr_ae
  filter_upwards [] with a
  by_cases ha : ∀ s,UnitChamber (a s)
  · rw [if_pos ha,if_pos ha]
    apply prod_congr rfl
    intro b hb
    exact blockVolume_eq_gtBlockKernel k β hβ a ha b
  · rw [if_neg ha,if_neg ha]

end
end Moments.Pyramid
