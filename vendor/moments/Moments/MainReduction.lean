import Moments.LatticePoints
import Moments.UnitaryMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
The exact statement of Theorem 1.1 and its reduction to two mathematical inputs.
The lattice input is proved in `Moments.LatticeEstimate`; the remaining analytic
input is reduced to a pointwise character identity in `Moments.MomentProjection`.
`theorem1_1_of_inputs` remains a conditional assembly lemma, with no proof
placeholder declarations supplying its inputs.
-/
namespace Moments
namespace Lattice
open MeasureTheory
open scoped Pointwise
noncomputable section

 theorem coefficient_nonneg (k β : ℕ) (hβ : 0 < β) : 0 ≤ leadingCoefficient k β hβ :=
  ENNReal.toReal_nonneg

 theorem coefficient_le_one (k β : ℕ) (hβ : 0 < β) : leadingCoefficient k β hβ ≤ 1 := by
  have h : volume (region k β hβ) ≤ (1 : ENNReal) := by
    calc
      _ ≤ volume (Set.Icc (0 : Free k β hβ → ℝ) 1) :=
        measure_mono (region_subset_cube k β hβ)
      _ = 1 := by simp [Real.volume_Icc_pi]
  exact (ENNReal.toReal_le_toReal (ne_of_lt (lt_of_le_of_lt h (by simp))) (by simp)).mpr h

/-- Dimension as a natural number, exactly as in §3. -/
def dim (k β : ℕ) : ℕ := (k*β)^2-(k-1)

 theorem paper_exponents (k β : ℕ) (hk : 0 < k) (hβ : 0 < β) :
    dim k β = k^2*β^2-k+1 ∧ dim k β-1 = k^2*β^2-k := by
  have hm : k ≤ k*β := Nat.le_mul_of_pos_right k hβ
  have hp : k ≤ (k*β)^2 := by nlinarith
  have he : (k*β)^2 = k^2*β^2 := by ring
  unfold dim
  omega

 theorem volume_dilate (N k β : ℕ) (hβ : 0 < β) :
    (volume ((N:ℝ) • region k β hβ)).toReal =
      (N:ℝ)^(dim k β) * leadingCoefficient k β hβ := by
  rw [Measure.addHaar_smul_of_nonneg volume (by positivity)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [Module.finrank_pi, dimension k β hβ]
  rfl

end
end Lattice

namespace Analytic
open Filter Asymptotics
open scoped Pointwise
noncomputable section

/-- The quantitative lattice estimate needed from Theorem 3.1, specialised to V_(k,β).
Its proof is `Analytic.latticeEstimate` in `Moments.LatticeEstimate`. -/
def LatticeEstimate (k β : ℕ) (hβ : 0 < β) : Prop :=
  (fun N : ℕ => (Nat.card (Lattice.LatticePoints N k β hβ) : ℝ) -
    (MeasureTheory.volume ((N:ℝ) • Lattice.region k β hβ)).toReal)
  =O[atTop] (fun N : ℕ => (N:ℝ)^(k^2*β^2-k))

/-- Theorem 1.1, using the actual Haar-unitary moment and the reduced-coordinate volume.
This declaration specifies the target; it does not claim a proof of it. -/
def MainTheorem (k β : ℕ) (hβ : 0 < β) : Prop :=
  (fun N : ℕ => moment N k β - Lattice.leadingCoefficient k β hβ *
    (N:ℝ)^(k^2*β^2-k+1))
  =O[atTop] (fun N : ℕ => (N:ℝ)^(k^2*β^2-k))

/-- All remaining assembly is proved: Proposition 2.8 plus the quantitative lattice
estimate imply Theorem 1.1. The inputs are explicit hypotheses in this helper;
the lattice input is discharged in `theorem1_1_of_moment_identity`. -/
theorem theorem1_1_of_inputs (k β : ℕ) (hk : 0 < k) (hβ : 0 < β)
    (hmoment : MomentCountIdentity k β) (hlattice : LatticeEstimate k β hβ) :
    MainTheorem k β hβ := by
  apply hlattice.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hpos : 0 < N := by omega
  have hm : moment N k β = (Nat.card (GT N k β) : ℝ) := by
    simpa only [Nat.card_eq_fintype_card] using hmoment N
  rw [hm, Lattice.gt_lattice_count N k β hpos hβ, Lattice.volume_dilate,
    (Lattice.paper_exponents k β hk hβ).1, mul_comm]

end
end Analytic
end Moments
