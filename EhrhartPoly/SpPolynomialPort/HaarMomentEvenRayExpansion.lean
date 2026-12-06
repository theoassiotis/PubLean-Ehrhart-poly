import EhrhartPoly.SpPolynomialPort.PhaseRectangleExpansion
import EhrhartPoly.SpAnalyticPort.SymplecticHaarCount

/-! # The actual Haar moment has an eventual polynomial

The finite expansion is identified with the original moment by the exact
GT/Fourier projection. It is an all-rank identity before applying the
generic eventual-polynomiality theorem.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial Finset BaileyKeating.TypeC BaileyKeating.Analytic

def repeatedUnitTuple {G : Type*} [CommGroup G] {k : ℕ} (β : ℕ) (u : Fin k → G) :
    Fin (2*(k*β)) → G :=
  fun j => let p := (phaseBlockEquiv k β).symm j
    if p.1.2 = 0 then (u p.1.1)⁻¹ else u p.1.1

@[simp] theorem repeatedUnitTuple_apply {G : Type*} [CommGroup G] {k : ℕ}
    (β : ℕ) (u : Fin k → G) (i : Fin k) (s : Fin 2) (t : Fin β) :
    repeatedUnitTuple β u (phaseBlockEquiv k β ((i,s),t)) =
      if s=0 then (u i)⁻¹ else u i := by
  simp only [repeatedUnitTuple,Equiv.symm_apply_apply]

theorem prod_repeatedUnitTuple {G : Type*} [CommGroup G] {k : ℕ} (β : ℕ) (u : Fin k → G) :
    ∏ j, repeatedUnitTuple β u j = 1 := by
  rw [prod_phaseBlock]
  simp only [repeatedUnitTuple_apply]
  apply Finset.prod_eq_one
  intro i _
  simp [Fin.prod_univ_two]

theorem prod_zpow_eq_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (u : G) (e : ι → ℤ) :
    (∏ i ∈ s, u^e i) = u^(∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]

theorem repeatedUnitTuple_weight {G : Type*} [CommGroup G] {N k β : ℕ}
    (p : RectSp N k β) (u : Fin k → G) :
    (∏ j, repeatedUnitTuple β u j ^ weight p.val (j.val+1)) =
      ∏ i, u i ^ frequency p i := by
  rw [prod_phaseBlock]
  apply Finset.prod_congr rfl
  intro i _
  simp only [repeatedUnitTuple_apply,Fin.prod_univ_two,Fin.isValue,ite_true,one_ne_zero,if_false,
    phaseBlockEquiv_val,Fin.val_zero,Fin.val_one,add_zero]
  rw [Fin.prod_univ_eq_prod_range (fun t => (u i)⁻¹ ^ weight p.val (2*i.val*β+t+1)) β,
    Fin.prod_univ_eq_prod_range (fun t => u i ^ weight p.val ((2*i.val+1)*β+t+1)) β]
  simp_rw [inv_zpow,← zpow_neg]
  rw [prod_zpow_eq_sum,prod_zpow_eq_sum,← zpow_add]
  congr 1
  simp only [frequency,block,Finset.sum_neg_distrib]
  ring

theorem orderedMonomial_zpow (k : ℕ) (v : Fin k → ℤ) (n : ℤ) :
    (orderedMonomial k v 1)^n = orderedMonomial k (fun i => n*v i) 1 := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_coe,zpow_natCast] using orderedMonomial_pow k v n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega,zpow_neg,zpow_natCast,
      orderedMonomial_pow,orderedMonomial_inv]
    congr 1
    funext i
    ring

theorem orderedMonomial_prod {ι : Type*} (s : Finset ι) (k : ℕ) (v : ι → Fin k → ℤ) :
    (∏ j ∈ s, orderedMonomial k (v j) 1) =
      orderedMonomial k (fun i => ∑ j ∈ s, v j i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using (orderedMonomial_zero k).symm
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,ih,orderedMonomial_mul,one_mul]

theorem map_phaseUnit_zpow (k : ℕ) (i : Fin k) (n : ℤ) :
    orderedPhaseEmbedding k (((phaseVariableUnit k i)^n : (PhaseCoefficientRing k)ˣ) : PhaseCoefficientRing k) =
      orderedMonomial k (fun j => if j=i then n else 0) 1 := by
  have h := ((orderedPhaseEmbedding k).toMonoidHom.comp (Units.coeHom (PhaseCoefficientRing k))).map_zpow
    (phaseVariableUnit k i) n
  change orderedPhaseEmbedding k (((phaseVariableUnit k i)^n : (PhaseCoefficientRing k)ˣ) : PhaseCoefficientRing k) =
    (orderedPhaseEmbedding k (phaseVariable k i))^n at h
  rw [h,orderedPhaseEmbedding_variable,orderedMonomial_zpow]
  congr 1
  funext j
  by_cases hj : j=i
  · subst j; simp
  · simp [hj]

theorem formal_pattern_monomial {N k β : ℕ} (p : RectSp N k β) :
    orderedPhaseEmbedding k
      (∏ j, ((repeatedUnitTuple β (phaseVariableUnit k) j ^ weight p.val (j.val+1) :
        (PhaseCoefficientRing k)ˣ) : PhaseCoefficientRing k)) =
      orderedMonomial k (frequency p) 1 := by
  change orderedPhaseEmbedding k (∏ j, Units.coeHom (PhaseCoefficientRing k)
    (repeatedUnitTuple β (phaseVariableUnit k) j ^ weight p.val (j.val+1))) = _
  rw [← map_prod (Units.coeHom (PhaseCoefficientRing k)),repeatedUnitTuple_weight,
    map_prod,map_prod]
  simp only [Units.coeHom_apply,map_phaseUnit_zpow]
  rw [orderedMonomial_prod]
  congr 1
  funext i
  simp

theorem formal_repeated_rectangle (N k β : ℕ) :
    orderedPhaseEmbedding k (rectangleUnitSum N (repeatedUnitTuple β (phaseVariableUnit k))) =
      ∑ p : RectSp N k β, orderedMonomial k (frequency p) 1 := by
  have hp : (∏ j, (repeatedUnitTuple (G := (PhaseCoefficientRing k)ˣ) β (phaseVariableUnit k) j : PhaseCoefficientRing k)) = 1 := by
    change (∏ j, Units.coeHom (PhaseCoefficientRing k)
      (repeatedUnitTuple β (phaseVariableUnit k) j)) = 1
    rw [← map_prod (Units.coeHom (PhaseCoefficientRing k)),prod_repeatedUnitTuple,map_one]
  simp only [rectangleUnitSum,hp,one_pow,one_mul,map_sum]
  apply Fintype.sum_equiv (rectangularPatternEquiv (2*(k*β)) N)
  intro p
  exact formal_pattern_monomial (rectangularPatternEquiv _ _ p)

theorem formal_repeated_rectangle_constantTerm (N k β : ℕ) :
    orderedConstantTerm k (orderedPhaseEmbedding k
      (rectangleUnitSum N (repeatedUnitTuple β (phaseVariableUnit k)))) = (Nat.card (GTSp N k β) : ℚ) := by
  classical
  rw [formal_repeated_rectangle]
  unfold orderedConstantTerm
  rw [orderedCoeff_sum]
  simp only [orderedCoeff_monomial]
  have he (p : RectSp N k β) : ((fun _ : Fin k => (0 : ℤ)) = frequency p) ↔ Balanced k β p.val := by
    rw [balanced_iff_frequency_zero]
    exact ⟨fun h i => (congrFun h i).symm,fun h => (funext h).symm⟩
  simp_rw [he]
  rw [Nat.card_eq_fintype_card]
  change (∑ p : RectSp N k β, if Balanced k β p.val then (1 : ℚ) else 0) =
    (Fintype.card {p : RectSp N k β // Balanced k β p.val} : ℚ)
  rw [Fintype.card_subtype]
  exact sum_boole _ _

theorem formal_repeated_rectangle_evenRaySpan (k β : ℕ) :
    (fun N => orderedPhaseEmbedding k
      (rectangleUnitSum N (repeatedUnitTuple β (phaseVariableUnit k)))) ∈ evenRaySpan k := by
  let block := fun j : Fin (2*(k*β)) => ((phaseBlockEquiv k β).symm j).1.1
  let sign := fun j : Fin (2*(k*β)) => decide (((phaseBlockEquiv k β).symm j).1.2 = 0)
  have h := phaseRectangleSequence_mem_evenRaySpan block sign
  change (fun N => orderedPhaseEmbedding k (rectangleUnitSum N
    (fun j => signedPhaseUnit k (block j) (sign j)))) ∈ evenRaySpan k at h
  have hnodes : (fun j => signedPhaseUnit k (block j) (sign j)) =
      repeatedUnitTuple β (phaseVariableUnit k) := by
    funext j
    simp [repeatedUnitTuple,signedPhaseUnit,block,sign]
  rw [hnodes] at h
  exact h

/-- Point 2 combined with point 1: the original symplectic Haar moment,
for arbitrary k and beta, agrees with a single polynomial at all large ranks. -/
theorem momentSp_eventually_polynomial (k β : ℕ) :
    ∃ p : ℚ[X], ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      momentSp N k β = ((p.eval (N : ℚ) : ℚ) : ℝ) := by
  obtain ⟨p,hp⟩ := evenRaySpan_constantTerm (formal_repeated_rectangle_evenRaySpan k β)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 hp
  refine ⟨p,B,fun N hN => ?_⟩
  have he := hB N hN
  rw [formal_repeated_rectangle_constantTerm] at he
  rw [← he,momentSp_eq_printed_count,← printed_count_eq]
  norm_cast

end BaileyKeating.Polynomiality
