import Moments.SliceMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace Moments.Slices
open Set Finset MeasureTheory
noncomputable section

/-- A nonconstant linear functional has null level sets in independent coordinates. -/
theorem linear_fiber_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : E →ₗ[ℝ] ℝ) (hL : L≠0) (c : ℝ) : volume {v : E | L v=c}=0 := by
  let A : AffineSubspace ℝ E := (affineSpan ℝ ({c} : Set ℝ)).comap L.toAffineMap
  have hm (v : E) : v∈A ↔ L v=c := by
    simp only [A,AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton,LinearMap.coe_toAffineMap]
  have hn : A≠⊤ := by
    intro h
    have h0 : (0:E)∈A := by rw [h]; trivial
    have hc : c=0 := by have he := (hm 0).mp h0; simpa using he.symm
    apply hL
    ext v
    have hv : v∈A := by rw [h]; trivial
    simpa only [hc,LinearMap.zero_apply] using (hm v).mp hv
  have he : {v : E | L v=c}=(A : Set E) := Set.ext (fun v => (hm v).symm)
  rw [he]
  exact Measure.addHaar_affineSubspace volume A hn

/-- The linear part of the coordinate parametrization of a sum slice. -/
def embedLinear (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] (Fin (r+1) → ℝ) where
  toFun := embed r 0
  map_add' u v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [embed_last,Finset.sum_add_distrib]; ring
    · simp only [embed_castSucc,Pi.add_apply]
  map_smul' c u := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [embed_last,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    · simp [embed_castSucc,Pi.smul_apply]

 theorem embed_affine (r : ℕ) (c : ℝ) (u : Fin r → ℝ) :
    embed r c u=embedLinear r u+embed r c 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [embedLinear,embed_last]; ring
  · simp [embedLinear,embed_castSucc]

/-- Coincident row coordinates are null for the slice measure itself, not
merely for ambient Lebesgue measure. This justifies the chamber-interior step. -/
theorem sumMeasure_tie_null {r : ℕ} (c : ℝ) (i j : Fin (r+1)) (hij : i≠j) :
    sumMeasure r c {x | x i=x j}=0 := by
  let L : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
    ((LinearMap.proj i : (Fin (r+1) → ℝ) →ₗ[ℝ] ℝ)-LinearMap.proj j).comp (embedLinear r)
  let w : Fin (r+1) → ℝ := Pi.single i 1-Pi.single j 1
  have hw : ∑ k,w k=0 := by simp [w,Finset.sum_sub_distrib]
  have hL : L≠0 := by
    intro h
    have he := congrArg (fun F : (Fin r → ℝ) →ₗ[ℝ] ℝ => F (fun k => w k.castSucc)) h
    change embed r 0 (fun k => w k.castSucc) i-embed r 0 (fun k => w k.castSucc) j=0 at he
    rw [embed_restrict w hw] at he
    norm_num [w,Pi.single_apply,hij,hij.symm] at he
  have hm (u : Fin r → ℝ) : embed r c u i=embed r c u j ↔
      L u= -(embed r c 0 i-embed r c 0 j) := by
    have hi := congrFun (embed_affine r c u) i
    have hj := congrFun (embed_affine r c u) j
    change embed r c u i=embed r c u j ↔
      embedLinear r u i-embedLinear r u j= -(embed r c 0 i-embed r c 0 j)
    simp only [Pi.add_apply] at hi hj
    constructor <;> intro h <;> linarith
  rw [sumMeasure,Measure.map_apply (embed_continuous r c).measurable
    (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet]
  have hs : (embed r c) ⁻¹' {x | x i=x j}={u | L u= -(embed r c 0 i-embed r c 0 j)} :=
    Set.ext hm
  rw [hs]
  exact linear_fiber_null L hL _

end
end Moments.Slices
