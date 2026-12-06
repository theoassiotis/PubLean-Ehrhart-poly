import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Int.Interval

/-! # Unit cells anchored at integer points have volume equal to their count -/

noncomputable section
namespace BaileyKeating
open MeasureTheory Set
variable {ι : Type*} [Fintype ι]

def integerUnitTile (z : ι → ℤ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ico (z i : ℝ) ((z i : ℝ)+1))

omit [Fintype ι] in
theorem mem_integerUnitTile (z : ι → ℤ) (x : ι → ℝ) :
    x ∈ integerUnitTile z ↔ ∀ i, ⌊x i⌋ = z i := by
  simp only [integerUnitTile, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico,
    Int.floor_eq_iff]

theorem measurableSet_integerUnitTile (z : ι → ℤ) : MeasurableSet (integerUnitTile z) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

@[simp] theorem volume_integerUnitTile (z : ι → ℤ) : volume (integerUnitTile z) = 1 := by
  rw [integerUnitTile, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, ENNReal.ofReal_one, Finset.prod_const_one]

omit [Fintype ι] in
theorem integerUnitTile_disjoint {z w : ι → ℤ} (h : z≠w) :
    Disjoint (integerUnitTile z) (integerUnitTile w) := by
  apply Set.disjoint_left.mpr
  intro x hx hw
  apply h
  funext i
  exact ((mem_integerUnitTile z x).mp hx i).symm.trans ((mem_integerUnitTile w x).mp hw i)

def integerTiles (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  ⋃ z : {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ S}, integerUnitTile z.val

theorem volume_integerTiles (S : Set (ι → ℝ))
    [Finite {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ S}] :
    volume (integerTiles S) = Nat.card {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ S} := by
  classical
  letI := Fintype.ofFinite {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ S}
  rw [integerTiles, measure_iUnion]
  · simp only [volume_integerUnitTile, tsum_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  · intro z w hzw
    exact integerUnitTile_disjoint (fun h => hzw (Subtype.ext h))
  · exact fun z => measurableSet_integerUnitTile z.val

omit [Fintype ι] in
theorem mem_integerTiles (S : Set (ι → ℝ)) (x : ι → ℝ) :
    x ∈ integerTiles S ↔ (fun i => (⌊x i⌋ : ℝ)) ∈ S := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    have he : (fun i => (⌊x i⌋ : ℝ)) = fun i => (z.val i : ℝ) := by
      funext i
      exact congrArg (fun n : ℤ => (n : ℝ)) ((mem_integerUnitTile z.val x).mp hz i)
    rw [he]
    exact z.property
  · intro hx
    exact Set.mem_iUnion.mpr ⟨⟨fun i => ⌊x i⌋, hx⟩,
      (mem_integerUnitTile _ x).mpr (fun _ => rfl)⟩

omit [Fintype ι] in
theorem integerTile_offset (x : ι → ℝ) (i : ι) :
    -1 ≤ x i-(⌊x i⌋ : ℝ) ∧ x i-(⌊x i⌋ : ℝ) ≤ 1 := by
  have hl := Int.floor_le (x i)
  have hu := Int.lt_floor_add_one (x i)
  constructor <;> linarith

end BaileyKeating
