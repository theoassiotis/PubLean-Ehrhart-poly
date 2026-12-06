import Moments.PatternProjection

/-!
The analytic averaging and coefficient-extraction steps in Proposition 2.8.
The only hypothesis in `momentCountIdentity_of_BG` is the pointwise
Bump–Gamburd/GT-character identity, explicitly stated below. It is not supplied
as an axiom, and this file does not claim to prove that identity.
-/
namespace Moments.Analytic
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The characteristic polynomial on the unit-period additive circle. -/
def torusCharacteristic {N : ℕ} (U : Unitary N) (t : UnitAddCircle) : ℂ :=
  Matrix.det (1-fourier (-1) t • U.val)

def torusPower {N : ℕ} (U : Unitary N) (β : ℕ) (t : UnitAddCircle) : ℝ :=
  ‖torusCharacteristic U t‖^(2*β)

 theorem torus_characteristic_coe {N : ℕ} (U : Unitary N) (t : ℝ) :
    torusCharacteristic U (t:UnitAddCircle) = characteristic U ((2*Real.pi)*t) := by
  have he : @fourier 1 (-1) (t:UnitAddCircle) =
      Complex.exp (-Complex.I * (((2*Real.pi)*t:ℝ):ℂ)) := by
    rw [fourier_coe_apply]
    push_cast
    congr 1
    ring
  unfold torusCharacteristic characteristic
  rw [he]

 theorem torus_inner_eq {N : ℕ} (U : Unitary N) (β : ℕ) :
    (∫ t : UnitAddCircle, torusPower U β t) =
      (1/(2*Real.pi)) * ∫ θ in (0:ℝ)..(2*Real.pi), ‖characteristic U θ‖^(2*β) := by
  have hi := UnitAddCircle.intervalIntegral_preimage 0 (torusPower U β)
  simp only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hi
  change (∫ t : UnitAddCircle, torusPower U β t ∂AddCircle.haarAddCircle) = _
  rw [← hi]
  have hc : ∀ t : ℝ, torusPower U β (t:UnitAddCircle) =
      ‖characteristic U ((2*Real.pi)*t)‖^(2*β) := by
    intro t
    simp only [torusPower,torus_characteristic_coe]
  simp_rw [hc]
  have hs := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun θ : ℝ => ‖characteristic U θ‖^(2*β)) (by positivity : 2*Real.pi ≠ 0)
  simpa only [mul_zero,mul_one,smul_eq_mul,one_div] using hs

 theorem torusPower_continuous (N β : ℕ) :
    Continuous (Function.uncurry (fun U : Unitary N => torusPower U β)) := by
  unfold torusPower torusCharacteristic
  fun_prop

/-- The joint integrand before taking its Haar-unitary expectation. -/
def jointIntegrand {N : ℕ} (k β : ℕ) (U : Unitary N) (θ : UnitAddTorus (Fin k)) : ℝ :=
  ∏ j : Fin k, torusPower U β (θ j)

 theorem jointIntegrand_continuous (N k β : ℕ) :
    Continuous (Function.uncurry (jointIntegrand (N := N) k β)) := by
  have hmap (j : Fin k) : Continuous
      (fun p : Unitary N × UnitAddTorus (Fin k) => (p.1,p.2 j)) :=
    continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)
  exact continuous_finsetProd Finset.univ (fun j _ =>
    (torusPower_continuous N β).comp (hmap j))

 theorem jointIntegrand_integrable (N k β : ℕ) :
    Integrable (Function.uncurry (jointIntegrand (N := N) k β))
      ((unitaryHaar N).prod (volume : Measure (UnitAddTorus (Fin k)))) :=
  (jointIntegrand_continuous N k β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The expectation occurring in the Bump–Gamburd identity. -/
def phaseAverage (N k β : ℕ) (θ : UnitAddTorus (Fin k)) : ℝ :=
  ∫ U : Unitary N, jointIntegrand k β U θ ∂unitaryHaar N

/-- Fubini and product integration convert equation (1) to an average of joint expectations. -/
theorem moment_eq_torus_average (N k β : ℕ) :
    moment N k β = ∫ θ : UnitAddTorus (Fin k), phaseAverage N k β θ := by
  have hprod (U : Unitary N) :
      (∫ θ : UnitAddTorus (Fin k), jointIntegrand k β U θ) =
        ((1/(2*Real.pi)) * ∫ t in (0:ℝ)..(2*Real.pi), ‖characteristic U t‖^(2*β))^k := by
    unfold jointIntegrand
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [torus_inner_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    moment N k β = ∫ U : Unitary N,
        (∫ θ : UnitAddTorus (Fin k), jointIntegrand k β U θ) ∂unitaryHaar N := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun U => (hprod U).symm)
    _ = _ := integral_integral_swap (jointIntegrand_integrable N k β)

/-- Exact remaining analytic input: the joint Haar-unitary expectation is the
GT character sum (the Bump–Gamburd identity followed by its GT expansion). -/
def BGIdentity (k β : ℕ) : Prop :=
  ∀ (N : ℕ) (θ : UnitAddTorus (Fin k)),
    (phaseAverage N k β θ:ℂ) = Projection.generatingFunction N k β θ

/-- All phase integration, normalization, Fubini and coefficient extraction is proved.
The pointwise character identity remains an explicit hypothesis. -/
theorem momentCountIdentity_of_BG {k β : ℕ} (hBG : BGIdentity k β) : MomentCountIdentity k β := by
  intro N
  apply Complex.ofReal_injective
  calc
    (moment N k β:ℂ) = ((∫ θ : UnitAddTorus (Fin k), phaseAverage N k β θ):ℝ) :=
      congrArg Complex.ofReal (moment_eq_torus_average N k β)
    _ = ∫ θ : UnitAddTorus (Fin k), (phaseAverage N k β θ:ℂ) := integral_complex_ofReal.symm
    _ = ∫ θ : UnitAddTorus (Fin k), Projection.generatingFunction N k β θ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (hBG N)
    _ = (Fintype.card (GT N k β):ℂ) := Projection.coefficient_extraction N k β
    _ = _ := by simp

/-- Conditional only on the remaining pointwise Bump–Gamburd/GT identity. -/
theorem theorem1_1_of_BG (k β : ℕ) (hk : 0 < k) (hβ : 0 < β) (hBG : BGIdentity k β) :
    MainTheorem k β hβ :=
  theorem1_1_of_moment_identity k β hk hβ (momentCountIdentity_of_BG hBG)

end
end Moments.Analytic
