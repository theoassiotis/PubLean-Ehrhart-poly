import Moments.PyramidStrictCuts
import Moments.ExplicitGTVolumes

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT Splines
open scoped Classical
noncomputable section

/-- A separate explicit coefficient integrand: only Vandermonde determinants,
interlacing indicators, normalized B-spline determinants, and the bounded top
integral remain. This definition contains no GT-volume terms. -/
def splineBlockKernel (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k) : ℝ :=
  if hl : (b.val+1)*(2*β)≤k*β then
    explicitGTVolume (leftTop k β hβ a b hl) (leftBottom k β hβ a b hl)
  else if hr : k*β≤b.val*(2*β) then
    explicitGTVolume (rightTop k β hβ a b hr) (rightBottom k β hβ a b hr)
  else
    explicitCentralKernel (d := β-1)
      (centralBottomLeft k β hβ a b (crossing_block_odd k β hβ b hl hr))
      (centralBottomRight k β hβ a b (crossing_block_odd k β hβ b hl hr))

 theorem gtBlockKernel_eq_spline (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,UnitChamber (a s)) (hs : ∀ s,StrictMono (a s)) (b : Fin k) :
    gtBlockKernel k β hβ a b=splineBlockKernel k β hβ a b := by
  unfold gtBlockKernel splineBlockKernel
  split_ifs with hl hr
  · apply trapezoidVolume_eq_explicit _ (leftTop_strict k β hβ a hs b hl)
    exact leftCut_chamber k β hβ a (fun s => (ha s).1) _ _ _
  · apply trapezoidVolume_eq_explicit _ (rightTop_strict k β hβ a hs b hr)
    exact rightCut_chamber k β hβ a (fun s => (ha s).1) _ _ _
  · apply centralKernel_eq_explicit
    · exact leftCut_chamber k β hβ a (fun s => (ha s).1) _ _ _
    · exact rightCut_chamber k β hβ a (fun s => (ha s).1) _ _ _

/-- The §4.1 coefficient formula with the §4.2 Vandermonde/B-spline formulas
substituted and all normalization constants retained. Slice-null chamber
boundaries justify the substitution for every positive β, including β=1; k=1
has an empty product of cut measures and no delta constraints. -/
theorem leadingCoefficient_eq_splineIntegral (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,UnitChamber (a s)) then ∏ b : Fin k,splineBlockKernel k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ
          (Chain.cutLevel k (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s)) := by
  rw [proposition_4_1]
  apply integral_congr_ae
  filter_upwards [cutRows_ae_strict k β hβ] with a hs
  by_cases ha : ∀ s,UnitChamber (a s)
  · rw [if_pos ha,if_pos ha]
    apply prod_congr rfl
    intro b hb
    exact gtBlockKernel_eq_spline k β hβ a ha (fun s => hs s (ha s).1) b
  · rw [if_neg ha,if_neg ha]

end
end Moments.Pyramid
