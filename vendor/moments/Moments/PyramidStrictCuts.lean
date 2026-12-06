import Moments.PyramidSliceMeasureMap
import Moments.Section4Coefficient

namespace Moments.Pyramid
open MeasureTheory ContinuousGT
noncomputable section

 theorem rowSliceMeasure_ae_strict (k β : ℕ) (hβ : 0<β) (r : Level (k*β))
    (hr : ∃ s : Lattice.Diagonal k,selectedLevel k β hβ s=r) :
    ∀ᵐ x ∂rowSliceMeasure k β hβ r,Chamber x → StrictMono x := by
  obtain ⟨s,hs⟩ := hr
  subst r
  exact rowSliceMeasure_selected_ae_strict k β hβ s

 theorem chainCutMeasure_ae_strict (k β : ℕ) (hβ : 0<β) (s : Lattice.Diagonal k) :
    ∀ᵐ x ∂chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s),Chamber x → StrictMono x :=
  rowSliceMeasure_ae_strict k β hβ _ ⟨s,(chainLevel_cut k β hβ s).symm⟩

/-- All constrained cut rows may simultaneously be taken in chamber interiors,
under their actual product of slice measures. -/
theorem cutRows_ae_strict (k β : ℕ) (hβ : 0<β) :
    ∀ᵐ a : CutRows k β hβ ∂Measure.pi (fun s => chainRowMeasure k β hβ
      (Chain.cutLevel k (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s)), ∀ s,Chamber (a s) → StrictMono (a s) := by
  apply ae_all_iff.mpr
  intro s
  exact (Measure.quasiMeasurePreserving_eval (fun s => chainRowMeasure k β hβ
    (Chain.cutLevel k (2*β) (Nat.mul_pos (Nat.succ_pos 1) hβ) s)) s).ae (chainCutMeasure_ae_strict k β hβ s)

 theorem leftCut_chamber (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,Chamber (a s)) (j : ℕ) (hjk : j<k) (hl : j*(2*β)≤k*β) :
    Chamber (leftCut k β hβ a j hjk hl) := by
  unfold leftCut
  split_ifs
  · intro i j hij
    exact le_rfl
  · exact castRow_chamber _ _ (ha _)

 theorem rightCut_chamber (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,Chamber (a s)) (j : ℕ) (hjk : j<k) (hl : j*(2*β)≤k*β) :
    Chamber (rightCut k β hβ a j hjk hl) := by
  unfold rightCut
  split_ifs
  · intro i j hij
    exact le_rfl
  · exact castRow_chamber _ _ (ha _)

 theorem leftCut_strict (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,StrictMono (a s)) (j : ℕ) (hj : 0<j) (hjk : j<k) (hl : j*(2*β)≤k*β) :
    StrictMono (leftCut k β hβ a j hjk hl) := by
  unfold leftCut
  split_ifs with he
  · omega
  · exact castRow_strictMono _ _ (ha _)

 theorem rightCut_strict (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,StrictMono (a s)) (j : ℕ) (hj : 0<j) (hjk : j<k) (hl : j*(2*β)≤k*β) :
    StrictMono (rightCut k β hβ a j hjk hl) := by
  unfold rightCut
  split_ifs with he
  · omega
  · exact castRow_strictMono _ _ (ha _)

 theorem leftTop_strict (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,StrictMono (a s)) (b : Fin k) (hl : (b.val+1)*(2*β)≤k*β) :
    StrictMono (leftTop k β hβ a b hl) :=
  castRow_strictMono _ _ (leftCut_strict k β hβ a ha _ (by omega) _ _)

 theorem rightTop_strict (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ)
    (ha : ∀ s,StrictMono (a s)) (b : Fin k) (hr : k*β≤b.val*(2*β)) :
    StrictMono (rightTop k β hβ a b hr) :=
  castRow_strictMono _ _ (rightCut_strict k β hβ a ha _ (by have := b.isLt; omega) _ _)

end
end Moments.Pyramid
