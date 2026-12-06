import Moments.PyramidCutChambers
import Moments.PyramidRightTrapezoid

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
open scoped Classical
noncomputable section

/-- The coefficient integral can be restricted to exactly the bounded Weyl
chambers displayed in Proposition 4.1. -/
theorem leadingCoefficient_eq_chamberBlockIntegral (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,UnitChamber (a s)) then ∏ b : Fin k,blockVolume k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) := by
  rw [leadingCoefficient_eq_cutIntegral]
  apply integral_congr_ae
  filter_upwards [] with a
  by_cases ha : ∀ s,UnitChamber (a s)
  · rw [if_pos ha]
    have he (v : (b : Fin k) → BlockRows k β hβ b) :
        Shape (joinCutRows k β hβ a v) ↔
          Chain.Shape k (2*β) (ChainRow k β) (chainBounds k β) (chainEdge k β)
            (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v) :=
      shape_iff_chainShape k β _
    simp_rw [he]
    have hi := Chain.integral_shape_eq_blockVolumes k (2*β) (by omega) (ChainRow k β)
      (chainBounds k β) (chainEdge k β) (fun _ => volume) a
      (fun b => (blockRegion_closed k β hβ a b).measurableSet)
    have hb : ∀ s,chainBounds k β (Chain.cutLevel k (2*β) (by omega) s) (a s) := fun s => (ha s).2
    rw [if_pos hb] at hi
    exact hi
  · rw [if_neg ha]
    apply integral_eq_zero_of_ae
    filter_upwards [] with v
    exact if_neg (fun hx => ha (fun s => cutUnitChamber_of_shape k β hβ a v hx s))

 theorem castRow_bounds {n p : ℕ} (h : n=p) (x : Row n)
    (hx : ∀ i,0≤x i ∧ x i≤1) : ∀ i,0≤castRow h x i ∧ castRow h x i≤1 :=
  fun i => hx (Fin.cast h.symm i)

 theorem leftCut_bounds (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,UnitChamber (a s)) (j : ℕ) (hjk : j<k) (hl : j*(2*β)≤k*β) :
    ∀ i,0≤leftCut k β hβ a j hjk hl i ∧ leftCut k β hβ a j hjk hl i≤1 := by
  unfold leftCut
  split_ifs with hj
  · intro i
    exact ⟨le_rfl,zero_le_one⟩
  · exact castRow_bounds _ _ (ha _).2

 theorem rightCut_bounds (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,UnitChamber (a s)) (j : ℕ) (hjk : j<k) (hl : j*(2*β)≤k*β) :
    ∀ i,0≤rightCut k β hβ a j hjk hl i ∧ rightCut k β hβ a j hjk hl i≤1 := by
  unfold rightCut
  split_ifs with hj
  · intro i
    exact ⟨le_rfl,zero_le_one⟩
  · exact castRow_bounds _ _ (ha _).2

 theorem leftTop_bounds (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,UnitChamber (a s)) (b : Fin k) (hl : (b.val+1)*(2*β)≤k*β) :
    ∀ i,0≤leftTop k β hβ a b hl i ∧ leftTop k β hβ a b hl i≤1 :=
  castRow_bounds _ _ (leftCut_bounds k β hβ a ha _ _ _)

 theorem rightTop_bounds (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,UnitChamber (a s)) (b : Fin k) (hr : k*β≤b.val*(2*β)) :
    ∀ i,0≤rightTop k β hβ a b hr i ∧ rightTop k β hβ a b hr i≤1 :=
  castRow_bounds _ _ (rightCut_bounds k β hβ a ha _ _ _)

end
end Moments.Pyramid
