import Moments.TrapezoidBase

namespace Moments.ContinuousGT
open Set MeasureTheory
noncomputable section
open scoped Classical

 theorem unitChamber_closed (n : ℕ) : IsClosed {z : Row n | UnitChamber z} := by
  unfold UnitChamber Chamber Monotone
  simp only [setOf_and,setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro hij
    exact isClosed_le (continuous_apply i) (continuous_apply j)
  · apply isClosed_iInter
    intro i
    exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)

 theorem joint_trapezoid_closed {m d : ℕ} (a : Row m) :
    IsClosed {p : Row (m+d+1) × Interior m d | p.2∈Trapezoid p.1 a} := by
  change IsClosed {p : Row (m+d+1) × Interior m d |
    ∀ r, m≤r → r<m+d+1 → Interlaces (rowAt a p.1 p.2 r) (rowAt a p.1 p.2 (r+1))}
  simp only [setOf_forall]
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro hr
  apply isClosed_iInter
  intro ht
  apply (isClosed_interlaces r).preimage (f := fun p : Row (m+d+1) × Interior m d =>
    (rowAt a p.1 p.2 r,rowAt a p.1 p.2 (r+1)))
  exact ((rowAt_continuous r).comp (continuous_const.prodMk continuous_id)).prodMk
    ((rowAt_continuous (r+1)).comp (continuous_const.prodMk continuous_id))

/-- The central up/down polytope, retaining the top-row [0,1] bounds from
V_(k,β). This is the bounded kernel needed in the odd case of Proposition 4.1. -/
def centralRegion {m d : ℕ} (a b : Row m) :
    Set (Row (m+d+1) × (Interior m d × Interior m d)) :=
  {p | UnitChamber p.1 ∧ p.2.1∈Trapezoid p.1 a ∧ p.2.2∈Trapezoid p.1 b}

 theorem centralRegion_closed {m d : ℕ} (a b : Row m) :
    IsClosed (centralRegion (d := d) a b) := by
  exact ((unitChamber_closed _).preimage continuous_fst).inter
    (((joint_trapezoid_closed a).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      ((joint_trapezoid_closed b).preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

 theorem centralRegion_compact {m d : ℕ} (a b : Row m) :
    IsCompact (centralRegion (d := d) a b) := by
  apply (isCompact_Icc : IsCompact (Set.Icc
    (0 : Row (m+d+1) × (Interior m d × Interior m d)) 1)).of_isClosed_subset
      (centralRegion_closed a b)
  intro p hp
  have ha := trapezoid_bounds hp.2.1 hp.1.2
  have hb := trapezoid_bounds hp.2.2 hp.1.2
  exact ⟨⟨fun i => (hp.1.2 i).1,⟨fun j i => (ha j i).1,fun j i => (hb j i).1⟩⟩,
    ⟨fun i => (hp.1.2 i).2,⟨fun j i => (ha j i).2,fun j i => (hb j i).2⟩⟩⟩

/-- Actual finite volume of the bounded central polytope. -/
def centralVolume {m d : ℕ} (a b : Row m) : ℝ :=
  (volume (centralRegion (d := d) a b)).toReal

/-- Bounded integration is essential here; fixing bottom rows does not bound
an otherwise free top row. -/
def centralKernel {m d : ℕ} (a b : Row m) : ℝ :=
  ∫ z : Row (m+d+1) in {z | UnitChamber z},
    trapezoidVolume z a*trapezoidVolume z b

 theorem centralVolume_eq_kernel {m d : ℕ} (a b : Row m) :
    centralVolume (d := d) a b=centralKernel (d := d) a b := by
  have hi : Integrable ((centralRegion (d := d) a b).indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const ((centralRegion_compact a b).measure_lt_top.ne)).integrable_indicator
      (centralRegion_closed a b).measurableSet
  calc
    _ = ∫ p : Row (m+d+1) × (Interior m d × Interior m d),
        (centralRegion a b).indicator (fun _ => (1:ℝ)) p := by
      simpa only [centralVolume,Measure.real,Pi.one_def] using
        (integral_indicator_one (μ := volume) (centralRegion_closed a b).measurableSet).symm
    _ = ∫ z : Row (m+d+1), ∫ v : Interior m d × Interior m d,
        (centralRegion a b).indicator (fun _ => (1:ℝ)) (z,v) := integral_prod _ hi
    _ = ∫ z : Row (m+d+1), if UnitChamber z then
        trapezoidVolume z a*trapezoidVolume z b else 0 := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : UnitChamber z
      · simp only [if_pos hz]
        have he (v : Interior m d × Interior m d) :
            (centralRegion a b).indicator (fun _ => (1:ℝ)) (z,v)=
            (Trapezoid z a).indicator (fun _ => (1:ℝ)) v.1*
              (Trapezoid z b).indicator (fun _ => (1:ℝ)) v.2 := by
          simp only [Set.indicator,centralRegion,mem_setOf_eq,hz,true_and]
          split_ifs <;> simp_all
        simp_rw [he]
        rw [Measure.volume_eq_prod (Interior m d) (Interior m d),integral_prod_mul,← trapezoidVolume_eq_integral,← trapezoidVolume_eq_integral]
      · have he (v : Interior m d × Interior m d) : (z,v)∉centralRegion a b := fun h => hz h.1
        simp only [if_neg hz,Set.indicator_of_notMem (he _),integral_zero]
    _ = _ := by
      unfold centralKernel
      rw [← integral_indicator (unitChamber_closed _).measurableSet]
      rfl

 theorem centralVolume_nonneg {m d : ℕ} (a b : Row m) : 0≤centralVolume (d := d) a b :=
  ENNReal.toReal_nonneg

end
end Moments.ContinuousGT
