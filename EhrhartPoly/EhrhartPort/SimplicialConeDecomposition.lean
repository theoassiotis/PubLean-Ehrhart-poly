import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Integer points in a simplicial cone and its half-open parallelepiped

Every point has a unique decomposition into a parallelepiped point and a
nonnegative integer combination of the rays. Finiteness of the
parallelepiped and the graded counting calculation are separate steps.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι κ : Type*} [Fintype ι]

def realRayMap (A : Matrix κ ι ℤ) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  (A.map (Int.castRingHom ℝ)).mulVecLin

def integerCombination (A : Matrix κ ι ℤ) (n : ι → ℕ) : κ → ℤ :=
  Matrix.mulVec A (fun i => (n i : ℤ))

def castLatticeVector (z : κ → ℤ) : κ → ℝ := fun j => (z j : ℝ)

theorem realRayMap_integerCombination (A : Matrix κ ι ℤ) (n : ι → ℕ) :
    realRayMap A (fun i => (n i : ℝ)) = castLatticeVector (integerCombination A n) := by
  ext j
  simp only [realRayMap,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Matrix.map_apply,Int.coe_castRingHom,integerCombination,castLatticeVector,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast]

theorem castLatticeVector_add (z w : κ → ℤ) :
    castLatticeVector (z+w) = castLatticeVector z+castLatticeVector w := by
  ext j
  exact Int.cast_add _ _

theorem castLatticeVector_sub (z w : κ → ℤ) :
    castLatticeVector (z-w) = castLatticeVector z-castLatticeVector w := by
  ext j
  exact Int.cast_sub _ _

def integerRayCone (A : Matrix κ ι ℤ) : Set (κ → ℤ) :=
  {z | ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ realRayMap A t = castLatticeVector z}

def fundamentalParallelepiped (A : Matrix κ ι ℤ) : Set (κ → ℤ) :=
  {z | ∃ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i < 1) ∧ realRayMap A t = castLatticeVector z}

theorem parallelepiped_add_combination_mem (A : Matrix κ ι ℤ)
    {z : κ → ℤ} (hz : z ∈ fundamentalParallelepiped A) (n : ι → ℕ) :
    z+integerCombination A n ∈ integerRayCone A := by
  obtain ⟨t,ht,he⟩ := hz
  refine ⟨t+(fun i => (n i : ℝ)),fun i => add_nonneg (ht i).1 (Nat.cast_nonneg _),?_⟩
  rw [map_add,he,realRayMap_integerCombination,castLatticeVector_add]

theorem parallelepiped_decomposition_injective (A : Matrix κ ι ℤ)
    (hA : Function.Injective (realRayMap A)) :
    Function.Injective (fun p : fundamentalParallelepiped A × (ι → ℕ) =>
      p.1.val+integerCombination A p.2) := by
  rintro ⟨b,n⟩ ⟨c,m⟩ he
  obtain ⟨t,ht,hb⟩ := b.property
  obtain ⟨u,hu,hc⟩ := c.property
  have htu : t+(fun i => (n i : ℝ)) = u+(fun i => (m i : ℝ)) := by
    apply hA
    rw [map_add,map_add,hb,hc,realRayMap_integerCombination,realRayMap_integerCombination,
      ← castLatticeVector_add,← castLatticeVector_add]
    exact congrArg castLatticeVector he
  have hnm : n=m := by
    funext i
    have hti : ⌊t i⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by simpa using ht i)
    have hui : ⌊u i⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by simpa using hu i)
    have hf := congrArg (fun x : ℝ => ⌊x⌋) (congrFun htu i)
    simp only [Pi.add_apply,Int.floor_add_natCast,hti,hui,zero_add] at hf
    exact Nat.cast_injective hf
  have hbc : b=c := by
    apply Subtype.ext
    change b.val+integerCombination A n = c.val+integerCombination A m at he
    rw [hnm] at he
    exact add_right_cancel he
  exact Prod.ext hbc hnm

theorem exists_parallelepiped_decomposition (A : Matrix κ ι ℤ)
    {z : κ → ℤ} (hz : z ∈ integerRayCone A) :
    ∃ (b : fundamentalParallelepiped A) (n : ι → ℕ),
      b.val+integerCombination A n = z := by
  obtain ⟨t,ht,he⟩ := hz
  let n : ι → ℕ := fun i => ⌊t i⌋₊
  let u : ι → ℝ := fun i => Int.fract (t i)
  let b : κ → ℤ := z-integerCombination A n
  have hu : u=t-(fun i => (n i : ℝ)) := by
    funext i
    have hi := Int.natCast_floor_eq_floor (ht i)
    have hcast : ((⌊t i⌋₊ : ℕ) : ℝ) = (⌊t i⌋ : ℤ) := by exact_mod_cast hi
    change Int.fract (t i) = t i-(⌊t i⌋₊ : ℕ)
    rw [Int.fract,hcast]
  have hb : b ∈ fundamentalParallelepiped A := by
    refine ⟨u,fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
    rw [hu,map_sub,he,realRayMap_integerCombination]
    exact (castLatticeVector_sub _ _).symm
  refine ⟨⟨b,hb⟩,n,?_⟩
  exact sub_add_cancel _ _

/-- The lattice-point decomposition for a cone with independent integer rays. -/
def integerRayConeEquiv (A : Matrix κ ι ℤ) (hA : Function.Injective (realRayMap A)) :
    fundamentalParallelepiped A × (ι → ℕ) ≃ integerRayCone A :=
  Equiv.ofBijective
    (fun p => ⟨p.1.val+integerCombination A p.2,
      parallelepiped_add_combination_mem A p.1.property p.2⟩)
    ⟨fun p q h => parallelepiped_decomposition_injective A hA (congrArg Subtype.val h),by
      intro z
      obtain ⟨b,n,he⟩ := exists_parallelepiped_decomposition A z.property
      exact ⟨(b,n),Subtype.ext he⟩⟩

end BaileyKeating.Ehrhart
