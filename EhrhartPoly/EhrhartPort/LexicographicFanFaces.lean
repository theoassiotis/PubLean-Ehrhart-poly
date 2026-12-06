import EhrhartPoly.EhrhartPort.LexicographicSimplicialFan
import Mathlib.Analysis.Convex.Extreme

/-! # Common intersections of the lexicographic fan are faces

The face assertion uses Mathlib's `IsExtreme`: a point of the smaller
cone cannot lie in an open segment in the larger cone with an endpoint
outside the smaller cone.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {κ : Type*} {n : ℕ}

theorem admissibleRaySupport_supported_minimum (v : Fin n → κ → ℝ)
    {S : Finset (Fin n)} (hS : admissibleRaySupport v S) (c : Fin n → ℝ)
    (hout : ∀ i ∉ S, c i=0) :
    ∀ b ∈ rayCoefficientFiber v (rayFamilyLinearMap v c), ¬ finLexLess b c := by
  obtain ⟨a,ha,hpos,hmin⟩ := hS
  apply lex_minimum_transfer v a c ha _ hmin
  intro i hi
  apply hout
  intro hmem
  exact (ne_of_gt ((hpos i).mpr hmem)) hi

theorem admissibleRaySupport_coefficients_unique (v : Fin n → κ → ℝ)
    {S : Finset (Fin n)} (hS : admissibleRaySupport v S) (c a : Fin n → ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hcS : ∀ i ∉ S, c i=0) (haS : ∀ i ∉ S, a i=0)
    (he : rayFamilyLinearMap v c=rayFamilyLinearMap v a) : c=a := by
  have hmc := admissibleRaySupport_supported_minimum v hS c hcS
  have hma := admissibleRaySupport_supported_minimum v hS a haS
  exact finLex_eq_of_not_lt c a (hma c ⟨hc,he⟩) (hmc a ⟨ha,he.symm⟩)

/-- Subsets of the independent ray set give actual convex faces. -/
theorem admissibleRaySupport_isExtreme (v : Fin n → κ → ℝ)
    {S T : Finset (Fin n)} (hS : admissibleRaySupport v S) (hTS : T ⊆ S) :
    IsExtreme ℝ (supportRayCone v S : Set (κ → ℝ)) (supportRayCone v T : Set (κ → ℝ)) := by
  refine ⟨supportRayCone_mono v hTS,?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a,ha,haS⟩ := (mem_supportRayCone_iff v S x).mp hx
  obtain ⟨b,hb,hbS⟩ := (mem_supportRayCone_iff v S y).mp hy
  obtain ⟨c,hc,hcT⟩ := (mem_supportRayCone_iff v T z).mp hz
  obtain ⟨s,t,hs,ht,_,he⟩ := hseg
  let q := s • a+t • b
  have hq : 0 ≤ q := fun i => add_nonneg (mul_nonneg hs.le (ha.1 i))
    (mul_nonneg ht.le (hb.1 i))
  have hqS : ∀ i ∉ S, q i=0 := by
    intro i hi
    change s*a i+t*b i=0
    rw [haS i hi,hbS i hi,mul_zero,mul_zero,add_zero]
  have hcS : ∀ i ∉ S, c i=0 := fun i hi => hcT i (fun h => hi (hTS h))
  have hmap : rayFamilyLinearMap v q=rayFamilyLinearMap v c := by
    change rayFamilyLinearMap v (s • a+t • b)=rayFamilyLinearMap v c
    rw [map_add,map_smul,map_smul,ha.2,hb.2,hc.2]
    exact he
  have hqc := admissibleRaySupport_coefficients_unique v hS q c hq hc.1 hqS hcS hmap
  apply (mem_supportRayCone_iff v T x).mpr
  refine ⟨a,ha,fun i hi => ?_⟩
  have hiq := congrFun hqc i
  change s*a i+t*b i=c i at hiq
  rw [hcT i hi] at hiq
  have hsa : s*a i=0 := le_antisymm (by
    have hb0 := mul_nonneg ht.le (hb.1 i)
    linarith only [hiq,hb0]) (mul_nonneg hs.le (ha.1 i))
  exact (mul_eq_zero.mp hsa).resolve_left (ne_of_gt hs)

theorem lexicographicFanSupports_common_face (v : Fin n → κ → ℝ)
    {S T : Finset (Fin n)} (hS : S ∈ lexicographicFanSupports v)
    (hT : T ∈ lexicographicFanSupports v) :
    IsExtreme ℝ (supportRayCone v S : Set (κ → ℝ))
        ((supportRayCone v S ⊓ supportRayCone v T : PointedCone ℝ (κ → ℝ)) : Set (κ → ℝ)) ∧
      IsExtreme ℝ (supportRayCone v T : Set (κ → ℝ))
        ((supportRayCone v S ⊓ supportRayCone v T : PointedCone ℝ (κ → ℝ)) : Set (κ → ℝ)) := by
  rw [lexicographicFanSupports_inter v hS hT]
  exact ⟨admissibleRaySupport_isExtreme v ((mem_lexicographicFanSupports v S).mp hS)
    Finset.inter_subset_left,
    admissibleRaySupport_isExtreme v ((mem_lexicographicFanSupports v T).mp hT)
      Finset.inter_subset_right⟩

end BaileyKeating.Ehrhart
