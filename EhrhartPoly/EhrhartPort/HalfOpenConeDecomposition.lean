import EhrhartPoly.EhrhartPort.HalfOpenCoefficient

/-! # Unique lattice decomposition for partially open simplicial cones -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι κ : Type*} [Fintype ι]

def halfOpenIntegerRayCone (A : Matrix κ ι ℤ) (o : ι → Bool) : Set (κ → ℤ) :=
  {z | ∃ t : ι → ℝ, (∀ i, halfOpenCoefficient (o i) (t i)) ∧
    realRayMap A t=castLatticeVector z}

def halfOpenParallelepiped (A : Matrix κ ι ℤ) (o : ι → Bool) : Set (κ → ℤ) :=
  {z | ∃ t : ι → ℝ, (∀ i, halfOpenBoxCoefficient (o i) (t i)) ∧
    realRayMap A t=castLatticeVector z}

theorem halfOpenParallelepiped_add_combination_mem (A : Matrix κ ι ℤ) (o : ι → Bool)
    {z : κ → ℤ} (hz : z ∈ halfOpenParallelepiped A o) (n : ι → ℕ) :
    z+integerCombination A n ∈ halfOpenIntegerRayCone A o := by
  obtain ⟨t,ht,he⟩ := hz
  refine ⟨t+(fun i => (n i : ℝ)),fun i => halfOpenBoxCoefficient_add_nat (ht i) (n i),?_⟩
  rw [map_add,he,realRayMap_integerCombination,castLatticeVector_add]

theorem halfOpenParallelepiped_decomposition_injective (A : Matrix κ ι ℤ) (o : ι → Bool)
    (hA : Function.Injective (realRayMap A)) :
    Function.Injective (fun p : halfOpenParallelepiped A o × (ι → ℕ) =>
      p.1.val+integerCombination A p.2) := by
  rintro ⟨b,n⟩ ⟨c,m⟩ he
  obtain ⟨t,ht,hb⟩ := b.property
  obtain ⟨u,hu,hc⟩ := c.property
  have htu : t+(fun i => (n i : ℝ))=u+(fun i => (m i : ℝ)) := by
    apply hA
    rw [map_add,map_add,hb,hc,realRayMap_integerCombination,realRayMap_integerCombination,
      ← castLatticeVector_add,← castLatticeVector_add]
    exact congrArg castLatticeVector he
  have hnm : n=m := funext (fun i => halfOpenBoxCoefficient_nat_unique (ht i) (hu i)
    (n i) (m i) (congrFun htu i))
  have hbc : b=c := by
    apply Subtype.ext
    change b.val+integerCombination A n=c.val+integerCombination A m at he
    rw [hnm] at he
    exact add_right_cancel he
  exact Prod.ext hbc hnm

theorem exists_halfOpenParallelepiped_decomposition (A : Matrix κ ι ℤ) (o : ι → Bool)
    {z : κ → ℤ} (hz : z ∈ halfOpenIntegerRayCone A o) :
    ∃ (b : halfOpenParallelepiped A o) (n : ι → ℕ), b.val+integerCombination A n=z := by
  obtain ⟨t,ht,he⟩ := hz
  choose n hn using fun i => exists_halfOpenBoxCoefficient (ht i)
  let b := z-integerCombination A n
  have hb : b ∈ halfOpenParallelepiped A o := by
    refine ⟨t-(fun i => (n i : ℝ)),hn,?_⟩
    rw [map_sub,he,realRayMap_integerCombination]
    exact (castLatticeVector_sub _ _).symm
  exact ⟨⟨b,hb⟩,n,sub_add_cancel _ _⟩

def halfOpenIntegerRayConeEquiv (A : Matrix κ ι ℤ) (o : ι → Bool)
    (hA : Function.Injective (realRayMap A)) :
    halfOpenParallelepiped A o × (ι → ℕ) ≃ halfOpenIntegerRayCone A o :=
  Equiv.ofBijective
    (fun p => ⟨p.1.val+integerCombination A p.2,
      halfOpenParallelepiped_add_combination_mem A o p.1.property p.2⟩)
    ⟨fun p q h => halfOpenParallelepiped_decomposition_injective A o hA (congrArg Subtype.val h),by
      intro z
      obtain ⟨b,n,he⟩ := exists_halfOpenParallelepiped_decomposition A o z.property
      exact ⟨(b,n),Subtype.ext he⟩⟩

end BaileyKeating.Ehrhart
