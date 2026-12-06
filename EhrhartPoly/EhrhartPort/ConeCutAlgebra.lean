import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Algebra of cutting a finitely generated cone by one halfspace -/

namespace PointedCone
abbrev span (R : Type*) {E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommMonoid E] [Module R E] (s : Set E) : PointedCone R E :=
  Submodule.span {c : R // 0 ≤ c} s

theorem legacy_span_eq_hull {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommMonoid E] [Module R E] (s : Set E) : span R s = hull R s := rfl
end PointedCone

noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

def finiteRayCone (v : ι → E) : PointedCone ℝ E := PointedCone.span ℝ (Set.range v)

theorem mem_finiteRayCone_iff (v : ι → E) (x : E) :
    x ∈ finiteRayCone v ↔ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = x := by
  rw [finiteRayCone,PointedCone.span,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨fun i => (c i : ℝ),fun i => (c i).property,hc⟩
  · rintro ⟨c,hc,he⟩
    exact ⟨fun i => ⟨c i,hc i⟩,he⟩

def linearHalfspaceCone (f : E →ₗ[ℝ] ℝ) : PointedCone ℝ E where
  carrier := {x | 0 ≤ f x}
  zero_mem' := by simp only [Set.mem_setOf_eq,map_zero,le_refl]
  add_mem' := fun hx hy => by
    change 0 ≤ f (_+_)
    rw [map_add]
    exact add_nonneg hx hy
  smul_mem' := fun a x hx => by
    change 0 ≤ f ((a : ℝ) • x)
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg a.property hx

def coneCutIndex (v : ι → E) (f : E →ₗ[ℝ] ℝ) :=
  {i : ι // 0 ≤ f (v i)} ⊕ ({i : ι // 0 < f (v i)} × {j : ι // f (v j) < 0})

instance coneCutIndex_fintype (v : ι → E) (f : E →ₗ[ℝ] ℝ) : Fintype (coneCutIndex v f) := by
  classical
  dsimp only [coneCutIndex]
  infer_instance

def coneCutRay (v : ι → E) (f : E →ₗ[ℝ] ℝ) : coneCutIndex v f → E
  | .inl i => v i.val
  | .inr (i,j) => (-f (v j.val)) • v i.val+f (v i.val) • v j.val

omit [Fintype ι] in
theorem coneCutRay_mem (v : ι → E) (f : E →ₗ[ℝ] ℝ) (i : coneCutIndex v f) :
    coneCutRay v f i ∈ finiteRayCone v ⊓ linearHalfspaceCone f := by
  rcases i with i | ⟨i,j⟩
  · exact ⟨Submodule.subset_span ⟨i.val,rfl⟩,i.property⟩
  · have hi : v i.val ∈ finiteRayCone v := Submodule.subset_span ⟨i.val,rfl⟩
    have hj : v j.val ∈ finiteRayCone v := Submodule.subset_span ⟨j.val,rfl⟩
    constructor
    · exact (finiteRayCone v).add_mem
        (PointedCone.smul_mem _ (neg_nonneg.mpr j.property.le) hi)
        (PointedCone.smul_mem _ i.property.le hj)
    · change 0 ≤ f ((-f (v j.val)) • v i.val+f (v i.val) • v j.val)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      nlinarith only []

omit [Fintype ι] in
theorem finiteRayCone_cut_le (v : ι → E) (f : E →ₗ[ℝ] ℝ) :
    finiteRayCone (coneCutRay v f) ≤ finiteRayCone v ⊓ linearHalfspaceCone f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact coneCutRay_mem v f i

theorem sign_sum_decomposition {M : Type*} [AddCommMonoid M] (a : ι → ℝ) (w : ι → M) :
    (∑ i ∈ Finset.univ.filter (fun i => 0 < a i), w i)+
      (∑ i ∈ Finset.univ.filter (fun i => a i=0), w i)+
      (∑ i ∈ Finset.univ.filter (fun i => a i<0), w i) = ∑ i, w i := by
  classical
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (a i) 0 with h | h | h
  · simp [h,not_lt_of_ge h.le,ne_of_lt h]
  · simp [h]
  · simp [h,not_lt_of_ge h.le,ne_of_gt h]

omit [Fintype ι] in
theorem cone_transport_identity (P M : Finset ι) (a c : ι → ℝ) (v : ι → E) :
    (∑ p ∈ P, ∑ n ∈ M, (c p*c n) • ((-a n) • v p+a p • v n)) =
      (∑ n ∈ M, c n*(-a n)) • (∑ p ∈ P, c p • v p)+
        (∑ p ∈ P, c p*a p) • (∑ n ∈ M, c n • v n) := by
  have he (p n : ι) : (c p*c n) • ((-a n) • v p+a p • v n) =
      (c n*(-a n)) • (c p • v p)+(c p*a p) • (c n • v n) := by module
  simp_rw [he,Finset.sum_add_distrib]
  simp_rw [← Finset.sum_smul,← Finset.smul_sum]
  rw [← Finset.sum_smul]

end BaileyKeating.Ehrhart
