import Moments.ContinuousGT

/-!
The Dirac-delta notation of Proposition 4.1 is given its coordinate-slice
meaning, with unit coefficient at the removed coordinate. No ambient
hypersurface measure is substituted for the independent-coordinate volume.
-/
namespace Moments.Slices
open Set Finset MeasureTheory
noncomputable section

/-- Fill the last coordinate to enforce the specified row sum. -/
def embed (r : ℕ) (c : ℝ) (u : Fin r → ℝ) : Fin (r+1) → ℝ :=
  Fin.lastCases (c-∑ i, u i) u

@[simp] theorem embed_castSucc (r : ℕ) (c : ℝ) (u : Fin r → ℝ) (i : Fin r) :
    embed r c u i.castSucc=u i := Fin.lastCases_castSucc i

@[simp] theorem embed_last (r : ℕ) (c : ℝ) (u : Fin r → ℝ) :
    embed r c u (Fin.last r)=c-∑ i,u i := Fin.lastCases_last

 theorem sum_embed (r : ℕ) (c : ℝ) (u : Fin r → ℝ) : ∑ i,embed r c u i=c := by
  rw [Fin.sum_univ_castSucc]
  simp only [embed_castSucc,embed_last]
  ring

 theorem embed_continuous (r : ℕ) (c : ℝ) : Continuous (embed r c) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [embed_last]
    exact continuous_const.sub (continuous_finsetSum _ (fun i hi => continuous_apply i))
  · simpa only [embed_castSucc] using (continuous_apply j : Continuous (fun u : Fin r → ℝ => u j))

 theorem embed_injective (r : ℕ) (c : ℝ) : Function.Injective (embed r c) := by
  intro u v h
  funext i
  have hi := congrFun h i.castSucc
  simpa only [embed_castSucc] using hi

 theorem embed_restrict {r : ℕ} {c : ℝ} (x : Fin (r+1) → ℝ) (hx : ∑ i,x i=c) :
    embed r c (fun i => x i.castSucc)=x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [embed_last]
    rw [Fin.sum_univ_castSucc] at hx
    linarith
  · exact embed_castSucc _ _ _ _

/-- The affine sum hyperplane, parametrized by its actual free coordinates. -/
def sumEquiv (r : ℕ) (c : ℝ) :
    (Fin r → ℝ) ≃ {x : Fin (r+1) → ℝ // ∑ i,x i=c} where
  toFun u := ⟨embed r c u,sum_embed r c u⟩
  invFun x := fun i => x.val i.castSucc
  left_inv u := funext (embed_castSucc r c u)
  right_inv x := Subtype.ext (embed_restrict x.val x.property)

/-- Coordinate measure represented by δ(sum x-c) dx in Proposition 4.1. -/
def sumMeasure (r : ℕ) (c : ℝ) : Measure (Fin (r+1) → ℝ) :=
  Measure.map (embed r c) volume

 theorem sumMeasure_compl (r : ℕ) (c : ℝ) :
    sumMeasure r c {x | ∑ i,x i≠c}=0 := by
  rw [sumMeasure,Measure.map_apply (embed_continuous r c).measurable]
  · simp [Set.preimage,sum_embed]
  · exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.measurableSet

 theorem integral_sumMeasure (r : ℕ) (c : ℝ) (f : (Fin (r+1) → ℝ) → ℝ)
    : (∫ x, f x ∂sumMeasure r c)=∫ u : Fin r → ℝ, f (embed r c u) := by
  exact ((embed_continuous r c).measurableEmbedding (embed_injective r c)).integral_map f

end
end Moments.Slices

namespace Moments.Elimination.System
open Set MeasureTheory
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] (S : Moments.Elimination.System I J)

/-- Simultaneous coordinate-slice measure for all distinct disjoint equations. -/
def sliceMeasure (b : J → ℝ) : Measure (I → ℝ) := Measure.map (S.fill b) volume

 theorem fill_injective (b : J → ℝ) : Function.Injective (S.fill b) := by
  intro u v h
  funext i
  simpa only [S.fill_free] using congrFun h i.val

 theorem integral_sliceMeasure (b : J → ℝ) (f : (I → ℝ) → ℝ)
    : (∫ x, f x ∂S.sliceMeasure b)=∫ v : S.Free → ℝ, f (S.fill b v) :=
  ((S.continuous_fill b).measurableEmbedding (S.fill_injective b)).integral_map f

end
end Moments.Elimination.System

namespace Moments.Lattice
open scoped Classical
open Set MeasureTheory
noncomputable section

/-- The coefficient's independent-coordinate integral: the rigorous meaning of
all distinct delta constraints on the bounded monotone square. -/
theorem leadingCoefficient_eq_sliceIntegral (k β : ℕ) (hβ : 0<β) :
    leadingCoefficient k β hβ =
      ∫ v : Free k β hβ → ℝ,
        if Shape (1:ℝ) ((paperSystem k β hβ).fill (fun s => (weight k β s:ℝ)) v)
        then (1:ℝ) else 0 := by
  classical
  have h := integral_indicator_one (μ := volume) (region_closed k β hβ).measurableSet
  simpa only [leadingCoefficient,Measure.real,Set.indicator,region,Pi.one_def,mem_setOf_eq] using h.symm

end
end Moments.Lattice
