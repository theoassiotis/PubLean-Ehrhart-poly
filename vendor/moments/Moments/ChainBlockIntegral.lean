import Moments.ChainLocality

namespace Moments.Chain
open Set Finset MeasureTheory
open scoped Classical
noncomputable section

variable (k h : ℕ) (hh : 0<h) (X : Level k h → Type*)
variable [∀ r,MeasurableSpace (X r)] [∀ r,Zero (X r)]
variable (B : (r : Level k h) → X r → Prop)
variable (E : (r : EdgeIndex k h) → X r.val → X (nextLevel k h r) → Prop)

/-- Actual independent-coordinate volume of one conditional block. -/
def blockVolume (μ : (b : Fin k) → Measure (InteriorBlock k h hh X b))
    (a : Cuts k h hh X) (b : Fin k) : ℝ :=
  (μ b {v | BlockShape k h hh X B E a b v}).toReal

/-- After the cut rows are fixed, the internal volume is the product of its
block volumes. Measurability is explicit; applications also prove each factor
finite from its coordinate bounds. -/
theorem integral_shape_eq_blockVolumes
    (μ : (b : Fin k) → Measure (InteriorBlock k h hh X b)) [∀ b,SigmaFinite (μ b)]
    (a : Cuts k h hh X)
    (hm : ∀ b,MeasurableSet {v | BlockShape k h hh X B E a b v}) :
    (∫ v,if Shape k h X B E (joinRows k h hh X a v) then (1:ℝ) else 0 ∂Measure.pi μ)=
      if (∀ s,B (cutLevel k h hh s) (a s))
      then ∏ b,blockVolume k h hh X B E μ a b else 0 := by
  classical
  simp_rw [shape_iff_blocks]
  by_cases ha : ∀ s,B (cutLevel k h hh s) (a s)
  · have hpoint (v : (b : Fin k) → InteriorBlock k h hh X b) :
        (if (∀ s,B (cutLevel k h hh s) (a s)) ∧
          (∀ b,BlockShape k h hh X B E a b (v b)) then (1:ℝ) else 0)=
        (if ∀ b,BlockShape k h hh X B E a b (v b) then (1:ℝ) else 0) := by
      by_cases hv : ∀ b,BlockShape k h hh X B E a b (v b)
      · rw [if_pos ⟨ha,hv⟩,if_pos hv]
      · rw [if_neg (fun hp => hv hp.2),if_neg hv]
    simp_rw [hpoint]
    rw [if_pos ha]
    have he : (fun v : (b : Fin k) → InteriorBlock k h hh X b =>
        if ∀ b,BlockShape k h hh X B E a b (v b) then (1:ℝ) else 0)=
        (univ.pi (fun b => {v | BlockShape k h hh X B E a b v})).indicator (fun _ => (1:ℝ)) := by
      funext v
      simp only [Set.indicator,mem_univ_pi,mem_setOf_eq]
    rw [he]
    have hi := integral_indicator_one (μ := Measure.pi μ) (MeasurableSet.univ_pi hm)
    simpa only [Pi.one_def,Measure.real,Measure.pi_pi,ENNReal.toReal_prod,blockVolume] using hi
  · rw [if_neg ha]
    apply integral_eq_zero_of_ae
    filter_upwards [] with v
    exact if_neg (fun hp => ha hp.1)

end
end Moments.Chain
