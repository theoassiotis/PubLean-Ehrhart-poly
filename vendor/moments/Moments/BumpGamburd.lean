import Moments.NormSecular
import Moments.MomentProjection

namespace Moments.PolynomialCharacters
open Matrix Finset MeasureTheory
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- The paper's consecutive blocks contain exactly 2β variables each. -/
theorem prod_phaseBlock {M : Type*} [CommMonoid M] {k β : ℕ} (hβ : 0<β) (f : Fin k → M) :
    (∏ i : Fin (2*(k*β)), f (Tableaux.phaseBlock k β hβ i)) = ∏ j : Fin k, f j^(2*β) := by
  let he : k*(2*β)=2*(k*β) := by ring
  let e : Fin k × Fin (2*β) ≃ Fin (2*(k*β)) := finProdFinEquiv.trans (finCongr he)
  have hg (c : Fin k × Fin (2*β)) : Tableaux.phaseBlock k β hβ (e c)=c.1 := by
    apply (Tableaux.phaseBlock_eq hβ (e c) c.1).mpr
    change 2*c.1.val*β≤c.2.val+(2*β)*c.1.val ∧
      c.2.val+(2*β)*c.1.val<2*(c.1.val+1)*β
    have hc := c.2.isLt
    constructor <;> nlinarith
  calc
    _ = ∏ c : Fin k × Fin (2*β), f (Tableaux.phaseBlock k β hβ (e c)) :=
      (e.prod_comp _).symm
    _ = ∏ c : Fin k × Fin (2*β), f c.1 := by simp_rw [hg]
    _ = _ := by rw [Fintype.prod_prod_type]; simp

 theorem secularProduct_phases {N k β : ℕ} (hβ : 0<β) (θ : UnitAddTorus (Fin k))
    (A : Matrix (Fin N) (Fin N) ℂ) :
    secularProduct (List.ofFn (Tableaux.phaseVariables hβ θ)) A =
      ∏ j : Fin k, (1+fourier 1 (θ j) • A).det^(2*β) := by
  unfold secularProduct
  rw [List.map_ofFn,List.prod_ofFn]
  exact prod_phaseBlock hβ (fun j => (1+fourier 1 (θ j) • A).det)

 theorem jointIntegrand_translate {N k β : ℕ} (hβ : 0<β) (θ : UnitAddTorus (Fin k))
    (U : Analytic.Unitary N) :
    (Analytic.jointIntegrand k β (scalarUnitary N (-1) (by simp)*U) θ : ℂ) =
      UnitAddTorus.mFourier (fun _ : Fin k => -(N:ℤ)*β) θ *
      (U.val.det^(k*β)*secularProduct (List.ofFn (Tableaux.phaseVariables hβ θ)) (U⁻¹).val) := by
  have hx (j : Fin k) : ‖fourier (1:ℤ) (θ j)‖=1 := by simp only [fourier_apply,Circle.norm_coe]
  have hp (j : Fin k) : (star (fourier (1:ℤ) (θ j)))^(N*β) =
      fourier (-(N:ℤ)*β) (θ j) := by
    have he : -(N:ℤ)*β= -((N*β:ℕ):ℤ) := by push_cast; ring
    rw [he,fourier_neg,Tableaux.fourier_nat,map_pow]
    rfl
  have ht (j : Fin k) : Analytic.torusCharacteristic (scalarUnitary N (-1) (by simp)*U) (θ j) =
      (1+star (fourier (1:ℤ) (θ j)) • U.val).det := by
    unfold Analytic.torusCharacteristic
    rw [scalarUnitary_mul_val,fourier_neg]
    congr 1
    simp [smul_neg,sub_neg_eq_add]
  unfold Analytic.jointIntegrand Analytic.torusPower
  rw [Complex.ofReal_prod]
  simp_rw [ht,norm_secular_power U _ (hx _),hp]
  rw [prod_mul_distrib,prod_mul_distrib]
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,secularProduct_phases hβ θ]
  change _ = (∏ j : Fin k, fourier (-(N:ℤ)*β) (θ j))*_
  rw [show β*k=k*β by ring]
  ring

end
end Moments.PolynomialCharacters

namespace Moments.Analytic
open MeasureTheory PolynomialCharacters
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- The Bump–Gamburd identity, proved from actual Haar character orthogonality,
Pieri multiplication, and the weighted path/tableau equivalence. -/
theorem bumpGamburd {k β : ℕ} (hβ : 0<β) : BGIdentity k β := by
  intro N θ
  unfold phaseAverage
  rw [← integral_complex_ofReal]
  calc
    (∫ U : Unitary N, (jointIntegrand k β U θ : ℂ) ∂unitaryHaar N) =
        ∫ U : Unitary N, (jointIntegrand k β (scalarUnitary N (-1) (by simp)*U) θ : ℂ)
          ∂unitaryHaar N :=
      (integral_mul_left_eq_self _ (scalarUnitary N (-1) (by simp))).symm
    _ = UnitAddTorus.mFourier (fun _ : Fin k => -(N:ℤ)*β) θ *
        Tableaux.rectSchur (k*β) N (Tableaux.phaseVariables hβ θ) := by
      simp_rw [jointIntegrand_translate hβ θ]
      rw [integral_const_mul,integral_det_secular_eq_rectSchur]
    _ = _ := Tableaux.schur_prefactor_eq hβ θ

/-- Proposition 2.8 for arbitrary positive k and β and every matrix size N. -/
theorem momentCountIdentity {k β : ℕ} (hβ : 0<β) : MomentCountIdentity k β :=
  momentCountIdentity_of_BG (bumpGamburd hβ)

/-- Proposition 2.12, now using the proved random-matrix moment identity. -/
theorem proposition_2_12 {k β : ℕ} (hβ : 0<β) (N : ℕ) :
    moment N k β=(Fintype.card (Arrays N k β):ℝ) :=
  proposition_2_12_of_2_8 (momentCountIdentity hβ) N

/-- Theorem 1.1 of arXiv:1905.06072v2, with no analytic or counting input left as a hypothesis. -/
theorem theorem1_1 (k β : ℕ) (hk : 0<k) (hβ : 0<β) : MainTheorem k β hβ :=
  theorem1_1_of_BG k β hk hβ (bumpGamburd hβ)

/-- The leading coefficient in Theorem 1.1 is strictly positive. -/
theorem theorem1_1_positive (k β : ℕ) (hk : 0<k) (hβ : 0<β) :
    0<Lattice.leadingCoefficient k β hβ ∧ MainTheorem k β hβ :=
  ⟨Lattice.coefficient_pos k β hβ,theorem1_1 k β hk hβ⟩

end
end Moments.Analytic
