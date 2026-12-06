import Moments.RealRegions

namespace Moments.Lattice
open Finset Set
noncomputable section

 theorem sum_int_ones {t : ℤ} (ht : 0 ≤ t) : (∑ _i ∈ Finset.Icc 1 t, (1:ℤ)) = t := by
  simp [Int.card_Icc, max_eq_left ht]

/-- Each constrained diagonal has twice its prescribed mass at N=1. -/
theorem fibre_card (k β : ℕ) (hβ : 0 < β) (s : Diagonal k) :
    ((paperSystem k β hβ).fibre s).card = (2*weight k β s).toNat := by
  have hs := diagonal_range s
  have hjk : s.val+1 ≤ k := by omega
  have hb : (0:ℤ) < β := by exact_mod_cast hβ
  have hz : (0:ℤ) ≤ s.val := by positivity
  have hlev := level_bounds hβ s
  have he : (((paperSystem k β hβ).fibre s).card:ℤ) = 2*weight k β s := by
    by_cases h : 2*(s.val+1) ≤ k
    · have hhalf : 2*((s.val:ℤ)+1) ≤ k := by exact_mod_cast h
      have ht : level β s ≤ (k:ℤ)*β := by dsimp [level]; nlinarith
      have hf := fibre_northwest hβ (fun _ _ => 1) s ht
      have hm : min (s.val+1) (k-(s.val+1)) = s.val+1 := by omega
      have ht0 : 0 ≤ level β s := by omega
      simpa [Elimination.System.fibreSum, northwest, sum_int_ones ht0,
        weight, hm, level, Nat.cast_mul, Nat.cast_add, mul_assoc, mul_left_comm] using hf
    · have hhalf : (k:ℤ) ≤ 2*((s.val:ℤ)+1) := by exact_mod_cast (show k ≤ 2*(s.val+1) by omega)
      have ht : (k:ℤ)*β ≤ level β s := by dsimp [level]; nlinarith
      have hf := fibre_southeast hβ (fun _ _ => 1) s ht
      have hm : min (s.val+1) (k-(s.val+1)) = k-(s.val+1) := by omega
      have ht0 : 0 ≤ 2*((k:ℤ)*β)-level β s := by omega
      simp only [Elimination.System.fibreSum, southeast] at hf
      simp only [sum_const, nsmul_eq_mul, mul_one, sum_int_ones ht0] at hf
      rw [hf]
      simp only [weight, hm, Nat.cast_mul, Nat.cast_sub hjk, Nat.cast_add, Nat.cast_one, level]
      ring
  exact_mod_cast congrArg Int.toNat he

 theorem fibre_skew_sum (k β : ℕ) (hβ : 0 < β) (s : Diagonal k) :
    (∑ q ∈ (paperSystem k β hβ).fibre s, (((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ))) = 0 := by
  classical
  let S := paperSystem k β hβ
  have hm (q : Cell ((k:ℤ)*β)) : q ∈ S.fibre s ↔ q.swap ∈ S.fibre s := by
    simp only [S, Elimination.System.mem_fibre, paperSystem, label_eq_some hβ]
    change (q.1:ℤ)+(q.2:ℤ)=_ ↔ (q.2:ℤ)+(q.1:ℤ)=_
    rw [add_comm]
  have he : (∑ q ∈ S.fibre s, (((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ))) =
      ∑ q ∈ S.fibre s, -(((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ)) := by
    apply sum_bij (fun q _ => q.swap)
    · intro q hq; exact (hm q).mp hq
    · intro q hq r hr he; exact Prod.swap_injective he
    · intro q hq; exact ⟨q.swap,(hm q).mp hq,rfl⟩
    · intro q hq; dsimp; ring
  rw [sum_neg_distrib] at he
  linarith

/-- Strict inequalities specify an open subset of the constraint affine space. -/
def StrictShape {m : ℤ} (x : Cell m → ℝ) : Prop :=
  (∀ q, 0 < x q ∧ x q < 1) ∧
  (∀ q r, (q.2:ℤ)=(r.2:ℤ) → (q.1:ℤ)+1=(r.1:ℤ) → x q < x r) ∧
  (∀ q r, (q.1:ℤ)=(r.1:ℤ) → (q.2:ℤ)+1=(r.2:ℤ) → x r < x q)

 theorem StrictShape.shape {m : ℤ} {x : Cell m → ℝ} (h : StrictShape x) : Shape (1:ℝ) x :=
  ⟨fun q => ⟨(h.1 q).1.le,(h.1 q).2.le⟩,
    fun q r hj hi => (h.2.1 q r hj hi).le, fun q r hi hj => (h.2.2 q r hi hj).le⟩

 theorem strictShape_open (m : ℤ) : IsOpen {x : Cell m → ℝ | StrictShape x} := by
  change IsOpen ({x : Cell m → ℝ | ∀ q, 0 < x q ∧ x q < 1} ∩
    ({x : Cell m → ℝ | ∀ q r, (q.2:ℤ)=(r.2:ℤ) → (q.1:ℤ)+1=(r.1:ℤ) → x q < x r} ∩
    {x : Cell m → ℝ | ∀ q r, (q.1:ℤ)=(r.1:ℤ) → (q.2:ℤ)+1=(r.2:ℤ) → x r < x q}))
  apply IsOpen.inter
  · simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun q => (isOpen_lt continuous_const (continuous_apply q)).inter
      (isOpen_lt (continuous_apply q) continuous_const))
  · apply IsOpen.inter <;> simp only [setOf_forall]
    · exact isOpen_iInter_of_finite (fun q => isOpen_iInter_of_finite (fun r =>
        isOpen_iInter_of_finite (fun _ => isOpen_iInter_of_finite (fun _ =>
          isOpen_lt (continuous_apply q) (continuous_apply r)))))
    · exact isOpen_iInter_of_finite (fun q => isOpen_iInter_of_finite (fun r =>
        isOpen_iInter_of_finite (fun _ => isOpen_iInter_of_finite (fun _ =>
          isOpen_lt (continuous_apply r) (continuous_apply q)))))

/-- A small increasing/decreasing slope, with zero skew sum on every anti-diagonal. -/
def centerFull (k β : ℕ) (q : Cell ((k:ℤ)*β)) : ℝ :=
  1/2 + (1/(4*((k:ℝ)*β+1))) * (((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ))

 theorem center_fibres (k β : ℕ) (hβ : 0 < β) (s : Diagonal k) :
    (paperSystem k β hβ).fibreSum (centerFull k β) s = (weight k β s:ℝ) := by
  have hw : 0 ≤ weight k β s := by unfold weight; positivity
  have hcard : (((paperSystem k β hβ).fibre s).card:ℝ) = 2*(weight k β s:ℝ) := by
    have hc := fibre_card k β hβ s
    have hz : (((paperSystem k β hβ).fibre s).card:ℤ) = 2*weight k β s := by
      rw [hc, Int.toNat_of_nonneg (by positivity)]
    exact_mod_cast hz
  simp only [Elimination.System.fibreSum, centerFull, sum_add_distrib, ← mul_sum,
    fibre_skew_sum, mul_zero, add_zero, sum_const, nsmul_eq_mul, hcard]
  ring

 theorem center_strict (k β : ℕ) : StrictShape (centerFull k β) := by
  let m : ℝ := (k:ℝ)*β
  let δ : ℝ := 1/(4*(m+1))
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : δ*(4*(m+1)) = 1 := by dsimp [δ]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have hi := mem_Icc.mp q.1.property
    have hj := mem_Icc.mp q.2.property
    have hi0 : (1:ℝ) ≤ (q.1:ℤ) := by exact_mod_cast hi.1
    have hj0 : (1:ℝ) ≤ (q.2:ℤ) := by exact_mod_cast hj.1
    have him : ((q.1:ℤ):ℝ) ≤ m := by dsimp [m]; exact_mod_cast hi.2
    have hjm : ((q.2:ℤ):ℝ) ≤ m := by dsimp [m]; exact_mod_cast hj.2
    have hu := mul_le_mul_of_nonneg_left (sub_le_sub him hj0) hd.le
    have hl := mul_le_mul_of_nonneg_left (sub_le_sub hi0 hjm) hd.le
    change 0 < 1/2+δ*(((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ)) ∧
      1/2+δ*(((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ)) < 1
    constructor <;> nlinarith
  · intro q r hj hi
    have hje : ((q.2:ℤ):ℝ) = ((r.2:ℤ):ℝ) := by exact_mod_cast hj
    have hie : ((q.1:ℤ):ℝ)+1 = ((r.1:ℤ):ℝ) := by exact_mod_cast hi
    unfold centerFull
    change 1/2+δ*(((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ)) < 1/2+δ*(((r.1:ℤ):ℝ)-((r.2:ℤ):ℝ))
    nlinarith
  · intro q r hi hj
    have hie : ((q.1:ℤ):ℝ) = ((r.1:ℤ):ℝ) := by exact_mod_cast hi
    have hje : ((q.2:ℤ):ℝ)+1 = ((r.2:ℤ):ℝ) := by exact_mod_cast hj
    unfold centerFull
    change 1/2+δ*(((r.1:ℤ):ℝ)-((r.2:ℤ):ℝ)) < 1/2+δ*(((q.1:ℤ):ℝ)-((q.2:ℤ):ℝ))
    nlinarith

/-- The reduced polytope has an interior ball in its full independent-coordinate space. -/
theorem region_contains_ball (k β : ℕ) (hβ : 0 < β) :
    ∃ c : Free k β hβ → ℝ, ∃ r : ℝ, 0 < r ∧ Metric.closedBall c r ⊆ region k β hβ := by
  let S := paperSystem k β hβ
  let c : Free k β hβ → ℝ := fun i => centerFull k β i.val
  let U : Set (Free k β hβ → ℝ) :=
    {v | StrictShape (S.fill (fun s => (weight k β s:ℝ)) v)}
  have hopen : IsOpen U := (strictShape_open _).preimage (S.continuous_fill _)
  have hc : c ∈ U := by
    change StrictShape (S.fill _ _)
    rw [S.fill_restrict _ _ (center_fibres k β hβ)]
    exact center_strict k β
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hc)
  refine ⟨c,r/2,by positivity,?_⟩
  intro v hv
  have hvr : v ∈ Metric.ball c r := (Metric.closedBall_subset_ball (by linarith : r/2 < r)) hv
  exact (hsub hvr).shape

end
end Moments.Lattice
