import Moments.PyramidChainShape

namespace Moments.Pyramid
open Set Finset MeasureTheory ContinuousGT
open scoped Classical
noncomputable section

 theorem rowEntry_continuous (n c : ℕ) : Continuous (fun x : Row n => rowEntry x c) := by
  unfold rowEntry
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

 theorem chainBounds_closed (k β : ℕ) (r : Chain.Level k (2*β)) :
    IsClosed {x | chainBounds k β r x} := by
  simp only [chainBounds,setOf_forall,setOf_and]
  exact isClosed_iInter (fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const))

 theorem chainEdge_closed (k β : ℕ) (r : Chain.EdgeIndex k (2*β)) :
    IsClosed {p : ChainRow k β r.val × ChainRow k β (Chain.nextLevel k (2*β) r) |
      chainEdge k β r p.1 p.2} := by
  unfold chainEdge
  split_ifs
  · simp only [setOf_forall,setOf_and]
    exact isClosed_iInter (fun c => isClosed_iInter (fun hc =>
      (isClosed_le ((rowEntry_continuous _ c).comp continuous_snd)
        ((rowEntry_continuous _ c).comp continuous_fst)).inter
      (isClosed_le ((rowEntry_continuous _ c).comp continuous_fst)
        ((rowEntry_continuous _ (c+1)).comp continuous_snd))))
  · simp only [setOf_forall,setOf_and]
    exact isClosed_iInter (fun c => isClosed_iInter (fun hc =>
      (isClosed_le ((rowEntry_continuous _ c).comp continuous_fst)
        ((rowEntry_continuous _ c).comp continuous_snd)).inter
      (isClosed_le ((rowEntry_continuous _ c).comp continuous_snd)
        ((rowEntry_continuous _ (c+1)).comp continuous_fst))))

/-- Direct region of a conditional block, with all its entry bounds and
adjacent interlacings. -/
def blockRegion (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k) :
    Set (BlockRows k β hβ b) :=
  {v | Chain.BlockShape k (2*β) (by omega) (ChainRow k β)
    (chainBounds k β) (chainEdge k β) a b v}

 theorem blockRegion_closed (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k) :
    IsClosed (blockRegion k β hβ a b) :=
  Chain.blockShape_closed k (2*β) (by omega) (ChainRow k β)
    (chainBounds k β) (chainEdge k β) (chainBounds_closed k β) (chainEdge_closed k β) a b

 theorem blockRegion_subset_cube (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k) :
    blockRegion k β hβ a b⊆Icc (0 : BlockRows k β hβ b) 1 := by
  intro v hv
  constructor <;> intro t i
  · exact (hv.1 t i).1
  · exact (hv.1 t i).2

 theorem blockRegion_compact (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k) :
    IsCompact (blockRegion k β hβ a b) :=
  isCompact_Icc.of_isClosed_subset (blockRegion_closed k β hβ a b)
    (blockRegion_subset_cube k β hβ a b)

/-- Finite actual volume, measured in the block's independent row coordinates. -/
def blockVolume (k β : ℕ) (hβ : 0<β) (a : CutRows k β hβ) (b : Fin k) : ℝ :=
  (volume (blockRegion k β hβ a b)).toReal

/-- General-k coefficient disintegration into a product of finite conditional
block volumes. The cut measures have already been identified with the paper's
normalized delta slices. -/
theorem leadingCoefficient_eq_blockIntegral (k β : ℕ) (hβ : 0<β) :
    Lattice.leadingCoefficient k β hβ =
      ∫ a : CutRows k β hβ,
        if (∀ s,chainBounds k β (Chain.cutLevel k (2*β) (by omega) s) (a s))
        then ∏ b : Fin k,blockVolume k β hβ a b else 0
        ∂Measure.pi (fun s => chainRowMeasure k β hβ (Chain.cutLevel k (2*β) (by omega) s)) := by
  rw [leadingCoefficient_eq_cutIntegral]
  apply integral_congr_ae
  filter_upwards [] with a
  have he (v : (b : Fin k) → BlockRows k β hβ b) :
      Shape (joinCutRows k β hβ a v) ↔
        Chain.Shape k (2*β) (ChainRow k β) (chainBounds k β) (chainEdge k β)
          (Chain.joinRows k (2*β) (by omega) (ChainRow k β) a v) :=
    shape_iff_chainShape k β _
  simp_rw [he]
  exact Chain.integral_shape_eq_blockVolumes k (2*β) (by omega) (ChainRow k β)
    (chainBounds k β) (chainEdge k β) (fun _ => volume) a
    (fun b => (blockRegion_closed k β hβ a b).measurableSet)

end
end Moments.Pyramid
