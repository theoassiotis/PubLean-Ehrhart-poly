import EhrhartPoly.EhrhartPort.HalfOpenConeParallelepiped

set_option autoImplicit false

/-! Complement of the partially open fundamental box. The coefficient map
`t ↦ 1-t` switches its endpoint convention and induces the integral involution
`z ↦ sumColumns(A)-z`. None of these maps requires independent rays.
Weak height bounds include the all-open box's possible top endpoint. -/

namespace EhrhartPoly.Geometry
open Finset BaileyKeating.Ehrhart

theorem halfOpenBoxCoefficient_complement_iff (o : Bool) (t : ℝ) :
    halfOpenBoxCoefficient (!o) (1 - t) ↔ halfOpenBoxCoefficient o t := by
  cases o <;>
    simp only [Bool.not_false, Bool.not_true, halfOpenBoxCoefficient, ite_true] <;>
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

variable {ι κ : Type*} [Fintype ι]

def rayColumnSum (A : Matrix κ ι ℤ) : κ → ℤ := fun j => ∑ i, A j i

def latticeBoxComplement (A : Matrix κ ι ℤ) (z : κ → ℤ) : κ → ℤ := rayColumnSum A - z

@[simp] theorem latticeBoxComplement_twice (A : Matrix κ ι ℤ) (z : κ → ℤ) :
    latticeBoxComplement A (latticeBoxComplement A z) = z := by
  funext j
  change rayColumnSum A j - (rayColumnSum A j - z j) = z j
  ring

theorem latticeBoxComplement_involutive (A : Matrix κ ι ℤ) :
    Function.Involutive (latticeBoxComplement A) := latticeBoxComplement_twice A

theorem realRayMap_one (A : Matrix κ ι ℤ) :
    realRayMap A (1 : ι → ℝ) = castLatticeVector (rayColumnSum A) := by
  funext j
  change (∑ i, (A j i : ℝ) * 1) = ((∑ i, A j i : ℤ) : ℝ)
  simp only [mul_one, Int.cast_sum]

theorem realRayMap_one_sub (A : Matrix κ ι ℤ) (t : ι → ℝ) :
    realRayMap A (fun i => 1 - t i) =
      castLatticeVector (rayColumnSum A) - realRayMap A t := by
  change realRayMap A (1 - t) = _
  rw [map_sub, realRayMap_one]

theorem halfOpenParallelepiped_complement_mem (A : Matrix κ ι ℤ) (o : ι → Bool)
    {z : κ → ℤ} (hz : z ∈ halfOpenParallelepiped A o) :
    latticeBoxComplement A z ∈ halfOpenParallelepiped A (fun i => !(o i)) := by
  obtain ⟨t, ht, he⟩ := hz
  refine ⟨fun i => 1 - t i, fun i => (halfOpenBoxCoefficient_complement_iff (o i) (t i)).2 (ht i), ?_⟩
  rw [realRayMap_one_sub, he]
  exact (castLatticeVector_sub (rayColumnSum A) z).symm

theorem mem_halfOpenParallelepiped_complement_iff (A : Matrix κ ι ℤ) (o : ι → Bool)
    (z : κ → ℤ) :
    latticeBoxComplement A z ∈ halfOpenParallelepiped A (fun i => !(o i)) ↔
      z ∈ halfOpenParallelepiped A o := by
  constructor
  · intro hz
    have h := halfOpenParallelepiped_complement_mem A (fun i => !(o i)) hz
    simpa only [Bool.not_not, latticeBoxComplement_twice] using h
  · exact halfOpenParallelepiped_complement_mem A o

def halfOpenParallelepipedComplementEquiv (A : Matrix κ ι ℤ) (o : ι → Bool) :
    halfOpenParallelepiped A o ≃ halfOpenParallelepiped A (fun i => !(o i)) where
  toFun z := ⟨latticeBoxComplement A z.val, halfOpenParallelepiped_complement_mem A o z.property⟩
  invFun z := ⟨latticeBoxComplement A z.val, by
    have h := halfOpenParallelepiped_complement_mem A (fun i => !(o i)) z.property
    simpa only [Bool.not_not] using h⟩
  left_inv z := Subtype.ext (latticeBoxComplement_twice A z.val)
  right_inv z := Subtype.ext (latticeBoxComplement_twice A z.val)

theorem latticeBoxComplement_height (A : Matrix κ ι ℤ) (height : κ) (h : ℤ)
    (hheight : ∀ i, A height i = h) (z : κ → ℤ) :
    latticeBoxComplement A z height = (Fintype.card ι : ℤ) * h - z height := by
  simp only [latticeBoxComplement, Pi.sub_apply, rayColumnSum, hheight,
    sum_const, card_univ, nsmul_eq_mul]

theorem halfOpenParallelepipedComplementEquiv_height (A : Matrix κ ι ℤ) (o : ι → Bool)
    (height : κ) (h : ℤ) (hheight : ∀ i, A height i = h) (z : halfOpenParallelepiped A o) :
    (halfOpenParallelepipedComplementEquiv A o z).val height =
      (Fintype.card ι : ℤ) * h - z.val height :=
  latticeBoxComplement_height A height h hheight z.val

def halfOpenBoxHeightComplementEquiv (A : Matrix κ ι ℤ) (o : ι → Bool)
    (height : κ) (h : ℤ) (hheight : ∀ i, A height i = h) (s : ℤ) :
    {z : halfOpenParallelepiped A o // z.val height = s} ≃
      {z : halfOpenParallelepiped A (fun i => !(o i)) //
        z.val height = (Fintype.card ι : ℤ) * h - s} :=
  (halfOpenParallelepipedComplementEquiv A o).subtypeEquiv (fun z => by
    rw [halfOpenParallelepipedComplementEquiv_height A o height h hheight]
    omega)

/-- Both height endpoints are allowed in this estimate; no closed facet is required. -/
theorem halfOpenParallelepiped_height_bounds_weak (A : Matrix κ ι ℤ) (o : ι → Bool)
    (height : κ) (h : ℕ) (hheight : ∀ i, A height i = (h : ℤ))
    {z : κ → ℤ} (hz : z ∈ halfOpenParallelepiped A o) :
    0 ≤ z height ∧ z height ≤ (Fintype.card ι : ℤ) * (h : ℤ) := by
  obtain ⟨t, ht, he⟩ := hz
  have hj := congrFun he height
  change (∑ i, (A height i : ℝ) * t i) = (z height : ℝ) at hj
  simp only [hheight, Int.cast_natCast] at hj
  have hlo : 0 ≤ (z height : ℝ) := by
    rw [← hj]
    exact sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg h) (halfOpenBoxCoefficient_nonneg (ht i)))
  have hhi : (z height : ℝ) ≤ (Fintype.card ι : ℝ) * (h : ℝ) := by
    rw [← hj]
    calc
      _ ≤ ∑ _i : ι, (h : ℝ) := by
        apply sum_le_sum
        intro i _
        exact mul_le_of_le_one_right (Nat.cast_nonneg h) (halfOpenBoxCoefficient_le_one (ht i))
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem halfOpenParallelepiped_height_pos_of_open (A : Matrix κ ι ℤ) (o : ι → Bool)
    (height : κ) (h : ℕ) (hh : 0 < h) (hheight : ∀ i, A height i = (h : ℤ))
    (hopen : ∃ i, o i = true) {z : κ → ℤ} (hz : z ∈ halfOpenParallelepiped A o) :
    0 < z height := by
  obtain ⟨t, ht, he⟩ := hz
  have hj := congrFun he height
  change (∑ i, (A height i : ℝ) * t i) = (z height : ℝ) at hj
  simp only [hheight, Int.cast_natCast] at hj
  have hpos : 0 < (z height : ℝ) := by
    rw [← hj]
    apply sum_pos'
    · intro i _
      exact mul_nonneg (Nat.cast_nonneg h) (halfOpenBoxCoefficient_nonneg (ht i))
    · obtain ⟨i, hi⟩ := hopen
      have hti := ht i
      rw [hi] at hti
      exact ⟨i, mem_univ i, mul_pos (by exact_mod_cast hh) hti.1⟩
  exact_mod_cast hpos

theorem zero_mem_closedParallelepiped (A : Matrix κ ι ℤ) :
    (0 : κ → ℤ) ∈ halfOpenParallelepiped A (fun _ => false) := by
  refine ⟨0, ?_, ?_⟩
  · intro i
    norm_num [halfOpenBoxCoefficient]
  · ext j
    simp [castLatticeVector]

/-- The top corner really belongs to the all-open complementary box. -/
theorem rayColumnSum_mem_openParallelepiped (A : Matrix κ ι ℤ) :
    rayColumnSum A ∈ halfOpenParallelepiped A (fun _ => true) := by
  refine ⟨1, ?_, realRayMap_one A⟩
  intro i
  norm_num [halfOpenBoxCoefficient]

end EhrhartPoly.Geometry
