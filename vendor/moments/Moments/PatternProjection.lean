import Moments.LatticeEstimate
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
The coefficient-extraction part of Proposition 2.8: Fourier averaging of the GT
character sum imposes exactly the paper's row-sum constraints. No unitary/Schur
integration identity is assumed in this file.
-/
namespace Moments
namespace Projection
open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι]

 theorem integral_mFourier (n : ι → ℤ) :
    (∫ θ : UnitAddTorus ι, UnitAddTorus.mFourier n θ) = if n=0 then (1:ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := ι))) 0 n
  simpa only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, RCLike.inner_apply, map_one, one_mul, mul_one, eq_comm] using h

 theorem integral_sum_mFourier {A : Type*} [Fintype A] (f : A → ι → ℤ) :
    (∫ θ : UnitAddTorus ι, ∑ a : A, UnitAddTorus.mFourier (f a) θ) =
      (Fintype.card {a : A // f a=0}:ℂ) := by
  classical
  rw [integral_finsetSum]
  · simp only [integral_mFourier]
    have h : (∑ a : A, if f a=0 then (1:ℕ) else 0) = Fintype.card {a : A // f a=0} := by
      simp [Fintype.card_subtype]
    exact_mod_cast h
  · intro a ha
    exact (UnitAddTorus.mFourier (f a)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- All patterns with the specified rectangular top row, before imposing equation (4). -/
abbrev TopPatterns (N k β : ℕ) := Pattern ((k:ℤ)*β) N

noncomputable instance (N k β : ℕ) : Fintype (TopPatterns N k β) := by
  letI : Fintype (Box ((k:ℤ)*β) N) := Fintype.ofFinite _
  exact Fintype.ofEquiv (Box ((k:ℤ)*β) N)
    (baseEquiv ((k:ℤ)*β) N (by positivity)).symm

/-- The Fourier exponent is the number of tableau entries in a 2β-block,
minus Nβ. It is written using successive cumulative GT-row sums. -/
def blockFrequency {N k β : ℕ} (p : TopPatterns N k β) (j : Fin k) : ℤ :=
  rowSum p.val (2*((j.val:ℤ)+1)*β) - rowSum p.val (2*(j.val:ℤ)*β) - (N:ℤ)*β

 theorem frequency_zero_iff {N k β : ℕ} (p : TopPatterns N k β) :
    blockFrequency p=0 ↔ ∀ j : ℕ, 1 ≤ j → j ≤ k → rowSum p.val (2*j*β) = (N*j*β:ℕ) := by
  constructor
  · intro h
    have hr : ∀ j : ℕ, j ≤ k → rowSum p.val (2*j*β) = (N*j*β:ℕ) := by
      intro j
      induction j with
      | zero =>
        intro hj
        simp [rowSum]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        let q : Fin k := ⟨j,by omega⟩
        have hf := congrFun h q
        simp only [blockFrequency, q, Pi.zero_apply] at hf
        push_cast at hprev ⊢
        nlinarith
    intro j hj hjk
    exact hr j hjk
  · intro h
    funext j
    have hcur := h (j.val+1) (by omega) (by have := j.isLt; omega)
    have hprev : rowSum p.val (2*(j.val:ℤ)*β) = ((N*j.val*β:ℕ):ℤ) := by
      by_cases hj : j.val=0
      · simp [hj,rowSum]
      · exact h j.val (by omega) (by have := j.isLt; omega)
    change rowSum p.val (2*((j.val:ℤ)+1)*β)-rowSum p.val (2*(j.val:ℤ)*β)-(N:ℤ)*β = 0
    push_cast at hcur hprev
    nlinarith

/-- The finite GT character sum appearing after the Schur/tableau expansion. -/
def generatingFunction (N k β : ℕ) (θ : UnitAddTorus (Fin k)) : ℂ :=
  ∑ p : TopPatterns N k β, UnitAddTorus.mFourier (blockFrequency p) θ

/-- Fourier averaging enforces precisely equation (4), including the top-row constraint. -/
theorem coefficient_extraction (N k β : ℕ) :
    (∫ θ : UnitAddTorus (Fin k), generatingFunction N k β θ) = (Fintype.card (GT N k β):ℂ) := by
  classical
  rw [show generatingFunction N k β =
    (fun θ => ∑ p : TopPatterns N k β, UnitAddTorus.mFourier (blockFrequency p) θ) from rfl]
  rw [integral_sum_mFourier]
  have e : {p : TopPatterns N k β // blockFrequency p=0} ≃ GT N k β :=
    Equiv.subtypeEquivRight frequency_zero_iff
  rw [Fintype.card_congr e]

end
end Projection
end Moments
