import EhrhartPoly.Geometry.BoxComplement
import EhrhartPoly.EhrhartPort.HalfOpenConeEhrhart
import EhrhartPoly.Quasipolynomial

set_option autoImplicit false

/-! Positive-rank reciprocity for complementary simplicial cones. The slice
decomposition and coefficient formula below also cover entirely open cones;
they do not require the closed-facet hypothesis of the original all-rank
quasipolynomial theorem. The explicit integer-domain quasipolynomial represents
literal counts only at positive ranks. Complementing every endpoint gives its
negative evaluations with the sign `(-1)^d`. No global fan or interior
reciprocity is asserted. -/

noncomputable section
namespace EhrhartPoly.Geometry
open Finset Polynomial BaileyKeating.Ehrhart

variable {κ : Type*} [Fintype κ] {d : ℕ}

theorem halfOpenParallelepipedHeight_cast_any (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (height : κ) (h : ℕ)
    (hheight : ∀ i, A height i = (h : ℤ)) (b : halfOpenParallelepiped A o) :
    (halfOpenParallelepipedHeight A o height b : ℤ) = b.val height :=
  Int.toNat_of_nonneg (halfOpenParallelepiped_height_bounds_weak A o height h hheight b.property).1

theorem halfOpenParallelepipedHeight_le (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (height : κ) (h : ℕ)
    (hheight : ∀ i, A height i = (h : ℤ)) (b : halfOpenParallelepiped A o) :
    halfOpenParallelepipedHeight A o height b ≤ h * (d+1) := by
  have hb := (halfOpenParallelepiped_height_bounds_weak A o height h hheight b.property).2
  rw [← halfOpenParallelepipedHeight_cast_any A o height h hheight b] at hb
  simp only [Fintype.card_fin] at hb
  rw [mul_comm] at hb
  exact_mod_cast hb

/-- The unique box-plus-integer-ray decomposition has no closed-facet restriction. -/
def halfOpenConeHeightFiberEquiv_any (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (hA : Function.Injective (realRayMap A))
    (height : κ) (h : ℕ) (hheight : ∀ i, A height i = (h : ℤ)) (N : ℕ) :
    HalfOpenConeHeightFiber A o height N ≃
      Σ b : halfOpenParallelepiped A o,
        {n : Fin (d+1) → ℕ // halfOpenParallelepipedHeight A o height b + h * (∑ i, n i) = N} := by
  let e := halfOpenIntegerRayConeEquiv A o hA
  let p := fun b : halfOpenParallelepiped A o × (Fin (d+1) → ℕ) =>
    halfOpenParallelepipedHeight A o height b.1 + h * (∑ i, b.2 i) = N
  have hp (b : halfOpenParallelepiped A o × (Fin (d+1) → ℕ)) :
      p b ↔ (e b).val height = (N : ℤ) := by
    change _ ↔ b.1.val height + integerCombination A b.2 height = (N : ℤ)
    rw [integerCombination_height A height h hheight,
      ← halfOpenParallelepipedHeight_cast_any A o height h hheight b.1]
    exact_mod_cast (Iff.rfl : p b ↔ p b)
  exact (e.subtypeEquiv hp).symm.trans
    (Equiv.subtypeProdEquivSigmaSubtype (fun (b : halfOpenParallelepiped A o) (n : Fin (d+1) → ℕ) =>
      halfOpenParallelepipedHeight A o height b + h * (∑ i, n i) = N))

theorem halfOpenConeHeightFiber_finite_any (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (hA : Function.Injective (realRayMap A))
    (height : κ) (h : ℕ) (hh : 0 < h) (hheight : ∀ i, A height i = (h : ℤ)) (N : ℕ) :
    Finite (HalfOpenConeHeightFiber A o height N) := by
  let (b : halfOpenParallelepiped A o) :
      Finite {n : Fin (d+1) → ℕ // halfOpenParallelepipedHeight A o height b + h * (∑ i, n i) = N} :=
    weightedComposition_finite d h _ N hh
  exact Finite.of_equiv _ (halfOpenConeHeightFiberEquiv_any A o hA height h hheight N).symm

/-- The generating coefficient formula is valid at all natural ranks even for the all-open cone. -/
theorem halfOpenConeHeightFiber_card_eq_coeff_sum_any (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (hA : Function.Injective (realRayMap A))
    (height : κ) (h : ℕ) (hh : 0 < h) (hheight : ∀ i, A height i = (h : ℤ)) (N : ℕ) :
    (Nat.card (HalfOpenConeHeightFiber A o height N) : ℚ) =
      ∑ b : halfOpenParallelepiped A o,
        PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℚ)^(halfOpenParallelepipedHeight A o height b) *
          periodicPole h d) := by
  classical
  let (b : halfOpenParallelepiped A o) :
      Finite {n : Fin (d+1) → ℕ // halfOpenParallelepipedHeight A o height b + h * (∑ i, n i) = N} :=
    weightedComposition_finite d h _ N hh
  rw [Nat.card_congr (halfOpenConeHeightFiberEquiv_any A o hA height h hheight N),
    Nat.card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro b _
  rw [natCard_weighted_compositions d h _ N hh, PowerSeries.coeff_X_pow_mul']
  by_cases hb : halfOpenParallelepipedHeight A o height b ≤ N
  · rw [ite_eq_left hb, periodicPole_coeff h d _ hh]
    by_cases hd : h ∣ N - halfOpenParallelepipedHeight A o height b <;>
      simp only [hb, hd, and_self, and_false, ite_true, ite_false, Nat.cast_zero]
  · simp only [hb, false_and, ite_false, Nat.cast_zero]

section Scalar
variable {K : Type*} [Field K] [CharZero K]

theorem preHilbertPoly_zero_eval_neg (d : ℕ) (x : K) :
    (preHilbertPoly K d 0).eval (-x) = (-1 : K)^d * (preHilbertPoly K d (d+1)).eval x := by
  simp only [preHilbertPoly, eval_smul, eval_comp, eval_add, eval_sub, eval_X, eval_C,
    eval_one, smul_eq_mul, Nat.cast_zero, sub_zero]
  have hneg : -x + 1 = -(x-1) := by ring
  have hshift : (x-1) - (d : K) + 1 = x - ((d+1 : ℕ) : K) + 1 := by
    push_cast
    ring
  rw [hneg, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer, hshift]
  ring

theorem shifted_top_periodic_pole_progression (h d n : ℕ) (hh : 0 < h) (hn : 0 < n) :
    PowerSeries.coeff (h*n) ((PowerSeries.X : PowerSeries K)^(h*(d+1)) * periodicPole h d) =
      (preHilbertPoly K d (d+1)).eval (n : K) := by
  have hp : (preHilbertPoly K d (d+1)).eval (n : K) = ((n-1).choose d : K) := by
    rw [preHilbertPoly_eq_choose_add_sub K d (by omega)]
    congr 2
    omega
  rw [hp, PowerSeries.coeff_X_pow_mul']
  by_cases hle : h*(d+1) ≤ h*n
  · have hlarge : d+1 ≤ n := by
      by_contra hnot
      have hlt := Nat.mul_lt_mul_of_pos_left (by omega : n < d+1) hh
      omega
    have hdiff : h*n - h*(d+1) = h*(n-(d+1)) := (Nat.mul_sub_left_distrib h n (d+1)).symm
    rw [ite_eq_left hle, hdiff, periodicPole_coeff h d _ hh,
      ite_eq_left (show h ∣ h*(n-(d+1)) from ⟨n-(d+1), rfl⟩), Nat.mul_div_right _ hh]
    congr 2
    omega
  · have hsmall : n < d+1 := by
      by_contra hnot
      exact hle (Nat.mul_le_mul_left h (by omega))
    rw [ite_eq_right hle, Nat.choose_eq_zero_of_lt (by omega : n-1 < d), Nat.cast_zero]

theorem top_periodic_pole_coeff_pos (h d M : ℕ) (hh : 0 < h) (hM : 0 < M) :
    PowerSeries.coeff M ((PowerSeries.X : PowerSeries K)^(h*(d+1)) * periodicPole h d) =
      if h ∣ M then (preHilbertPoly K d (d+1)).eval ((M/h : ℕ) : K) else 0 := by
  by_cases hd : h ∣ M
  · rw [ite_eq_left hd]
    have heM : h*(M/h) = M := Nat.mul_div_cancel' hd
    have hquot : 0 < M/h := by
      by_contra hnot
      have hz : M/h = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hz, mul_zero] at heM
      omega
    simpa only [heM] using shifted_top_periodic_pole_progression (K := K) h d (M/h) hh hquot
  · rw [ite_eq_right hd, PowerSeries.coeff_X_pow_mul']
    by_cases hle : h*(d+1) ≤ M
    · rw [ite_eq_left hle, periodicPole_coeff h d _ hh]
      apply ite_eq_right
      intro hdiff
      have hsum : h ∣ (M-h*(d+1)) + h*(d+1) := dvd_add hdiff ⟨d+1, rfl⟩
      rw [Nat.sub_add_cancel hle] at hsum
      exact hd hsum
    · rw [ite_eq_right hle]

theorem residue_match_of_complement (h N j a : ℕ) (ha : a < h) (hNa : h ∣ N+a) :
    a = j%h ↔ h ∣ N+j := by
  constructor
  · intro he
    have haj : a ≡ j [MOD h] := by
      change a%h = j%h
      rwa [Nat.mod_eq_of_lt ha]
    exact Nat.modEq_zero_iff_dvd.mp ((haj.add_left N).symm.trans hNa.modEq_zero_nat)
  · intro hd
    have haj := Nat.ModEq.add_left_cancel' N (hNa.modEq_zero_nat.trans hd.zero_modEq_nat)
    change a%h = j%h at haj
    rwa [Nat.mod_eq_of_lt ha] at haj

omit [CharZero K] in
theorem coeff_complement_shift (h d j N : ℕ) (hj : j ≤ h*(d+1)) :
    PowerSeries.coeff N ((PowerSeries.X : PowerSeries K)^(h*(d+1)-j) * periodicPole h d) =
      PowerSeries.coeff (N+j) ((PowerSeries.X : PowerSeries K)^(h*(d+1)) * periodicPole h d) := by
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  have hc : h*(d+1)-j ≤ N ↔ h*(d+1) ≤ N+j := by omega
  simp only [hc]
  by_cases hn : h*(d+1) ≤ N+j
  · rw [ite_eq_left hn, ite_eq_left hn]
    exact congrArg (fun k => PowerSeries.coeff k (periodicPole h d : PowerSeries K))
      (by omega : N-(h*(d+1)-j)=N+j-h*(d+1))
  · rw [ite_eq_right hn, ite_eq_right hn]

theorem periodicPoleConstituent_eval_neg (h d j a N : ℕ) (hh : 0<h)
    (hj : j ≤ h*(d+1)) (ha : a<h) (hN : 0<N) (hNa : h ∣ N+a) :
    (periodicPoleConstituent h d j a : K[X]).eval (-(N:K)) =
      (-1:K)^d * PowerSeries.coeff N
        ((PowerSeries.X : PowerSeries K)^(h*(d+1)-j) * periodicPole h d) := by
  rw [coeff_complement_shift h d j N hj,
    top_periodic_pole_coeff_pos h d (N+j) hh (by omega)]
  by_cases he : a=j%h
  · have hd := (residue_match_of_complement h N j a ha hNa).mp he
    rw [ite_eq_left hd]
    simp only [periodicPoleConstituent, he, ite_true, eval_comp, eval_mul, eval_C,
      eval_sub, eval_X]
    have hjcast : (j:K) = (a:K)+(h:K)*(j/h:ℕ) := by
      have hjnat : j=a+h*(j/h) := by rw [he]; exact (Nat.mod_add_div j h).symm
      exact_mod_cast hjnat
    have hNcast : (N:K)+(j:K)=(h:K)*((N+j)/h:ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    have hhK : (h:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (h:K)⁻¹ * (-(N:K)-(a:K)) =
        -((N+j)/h:ℕ) + (j/h:ℕ) := by
      apply (mul_left_cancel₀ hhK)
      rw [mul_inv_cancel_left₀ hhK]
      linear_combination hjcast - hNcast
    rw [← he, harg]
    have hpoly : (preHilbertPoly K d (j/h)).eval
        (-(((N+j)/h:ℕ):K)+((j/h:ℕ):K)) =
        (preHilbertPoly K d 0).eval (-(((N+j)/h:ℕ):K)) := by
      simp only [preHilbertPoly, eval_smul, eval_comp, eval_add, eval_sub,
        eval_X, eval_C, eval_one, smul_eq_mul, Nat.cast_zero, sub_zero]
      congr 2
      ring
    rw [hpoly, preHilbertPoly_zero_eval_neg]
  · have hd : ¬h ∣ N+j := fun hd => he ((residue_match_of_complement h N j a ha hNa).mpr hd)
    simp only [periodicPoleConstituent, he, ite_false, eval_zero, hd, mul_zero]

theorem shifted_periodic_pole_quasipolynomial_pos (h d j : ℕ) (hh : 0<h)
    (hj : j ≤ h*(d+1)) (N : ℕ) (hN : 0<N) :
    PowerSeries.coeff N ((PowerSeries.X : PowerSeries K)^j * periodicPole h d) =
      (periodicPoleConstituent h d j (N%h)).eval (N:K) := by
  rcases lt_or_eq_of_le hj with hjlt | rfl
  · exact shifted_periodic_pole_quasipolynomial h d j hh hjlt N
  · rw [top_periodic_pole_coeff_pos h d N hh hN]
    have he := periodicPoleConstituent_eval (K := K) h d (h*(d+1)) (N%h) (N/h) hh
    rw [Nat.mod_add_div] at he
    rw [he]
    simp only [Nat.mul_mod_right, Nat.mul_div_right _ hh, Nat.dvd_iff_mod_eq_zero]

end Scalar

/-- Explicit residue polynomials from the lattice points in the half-open box. -/
def halfOpenConeConstituent (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (height : κ) (h : ℕ) (a : Fin h) : ℚ[X] :=
  ∑ b : halfOpenParallelepiped A o,
    periodicPoleConstituent h d (halfOpenParallelepipedHeight A o height b) a.val

theorem halfOpenConeHeightFiber_card_eq_constituent_pos
    (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0<h)
    (hheight : ∀ i, A height i=(h:ℤ)) (N : ℕ) (hN : 0<N) :
    (Nat.card (HalfOpenConeHeightFiber A o height N) : ℚ) =
      (halfOpenConeConstituent A o height h ⟨N%h, Nat.mod_lt N hh⟩).eval (N:ℚ) := by
  rw [halfOpenConeHeightFiber_card_eq_coeff_sum_any A o hA height h hh hheight N]
  simp only [halfOpenConeConstituent, eval_finsetSum]
  apply sum_congr rfl
  intro b _
  exact shifted_periodic_pole_quasipolynomial_pos h d _ hh
    (halfOpenParallelepipedHeight_le A o height h hheight b) N hN

theorem halfOpenParallelepipedHeight_complement
    (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (height : κ) (h : ℕ) (hheight : ∀ i, A height i=(h:ℤ))
    (b : halfOpenParallelepiped A o) :
    halfOpenParallelepipedHeight A (fun i=> !(o i)) height
      (halfOpenParallelepipedComplementEquiv A o b) =
      h*(d+1)-halfOpenParallelepipedHeight A o height b := by
  apply Nat.cast_injective (R := ℤ)
  rw [halfOpenParallelepipedHeight_cast_any A _ height h hheight,
    Nat.cast_sub (halfOpenParallelepipedHeight_le A o height h hheight b),
    halfOpenParallelepipedComplementEquiv_height A o height (h:ℤ) hheight]
  rw [halfOpenParallelepipedHeight_cast_any A o height h hheight]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem halfOpenConeConstituent_eval_neg
    (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0<h)
    (hheight : ∀ i, A height i=(h:ℤ)) (a : Fin h) (N : ℕ) (hN : 0<N)
    (hNa : h ∣ N+a.val) :
    (halfOpenConeConstituent A o height h a).eval (-(N:ℚ)) =
      (-1:ℚ)^d * (Nat.card (HalfOpenConeHeightFiber A (fun i=> !(o i)) height N):ℚ) := by
  classical
  rw [halfOpenConeHeightFiber_card_eq_coeff_sum_any A _ hA height h hh hheight N,
    halfOpenConeConstituent, eval_finsetSum, mul_sum]
  apply Fintype.sum_equiv (halfOpenParallelepipedComplementEquiv A o)
  intro b
  rw [halfOpenParallelepipedHeight_complement A o height h hheight]
  exact periodicPoleConstituent_eval_neg h d _ a.val N hh
    (halfOpenParallelepipedHeight_le A o height h hheight b) a.isLt hN hNa

def negativeHeightResidue (h : ℕ) (hh : 0<h) (N : ℕ) : Fin h :=
  ⟨(-(N:ℤ)).natMod h, Int.natMod_lt (Nat.ne_of_gt hh)⟩

theorem negativeHeightResidue_dvd (h : ℕ) (hh : 0<h) (N : ℕ) :
    h ∣ N+(negativeHeightResidue h hh N).val := by
  have hr : ((negativeHeightResidue h hh N).val:ℤ) = (-(N:ℤ))%(h:ℤ) := by
    apply Int.toNat_of_nonneg
    exact Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt hh)
  have hd : (h:ℤ) ∣ (N:ℤ)+((negativeHeightResidue h hh N).val:ℤ) := by
    rw [hr, Int.emod_def]
    refine ⟨-((-(N:ℤ))/(h:ℤ)), ?_⟩
    ring
  exact_mod_cast hd

theorem halfOpenConeConstituent_reciprocity
    (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0<h)
    (hheight : ∀ i, A height i=(h:ℤ)) (N : ℕ) (hN : 0<N) :
    (halfOpenConeConstituent A o height h (negativeHeightResidue h hh N)).eval (-(N:ℚ)) =
      (-1:ℚ)^d * (Nat.card (HalfOpenConeHeightFiber A (fun i=> !(o i)) height N):ℚ) :=
  halfOpenConeConstituent_eval_neg A o hA height h hh hheight _ N hN
    (negativeHeightResidue_dvd h hh N)

def halfOpenConeQuasipolynomial (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (height : κ) (h : ℕ) (hh : 0<h) :
    EhrhartPoly.Quasipolynomial where
  period := h
  period_pos := hh
  constituent a := (halfOpenConeConstituent A o height h a).map (algebraMap ℚ ℂ)

theorem halfOpenConeQuasipolynomial_eval_pos
    (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0<h)
    (hheight : ∀ i, A height i=(h:ℤ)) (N : ℕ) (hN : 0<N) :
    (halfOpenConeQuasipolynomial A o height h hh).eval (N:ℤ) =
      (Nat.card (HalfOpenConeHeightFiber A o height N):ℂ) := by
  let Q : EhrhartPoly.Quasipolynomial :=
    ⟨h,hh,fun a => (halfOpenConeConstituent A o height h a).map (algebraMap ℚ ℂ)⟩
  have hres : Q.residue (N:ℤ) = ⟨N%h, Nat.mod_lt N hh⟩ := by
    apply Fin.ext
    exact Q.residue_nat_val N
  change ((halfOpenConeConstituent A o height h (Q.residue (N:ℤ))).map
    (algebraMap ℚ ℂ)).eval ((N:ℤ):ℂ) = _
  rw [hres, Int.cast_natCast]
  have he := Polynomial.eval_map_apply
    (p := halfOpenConeConstituent A o height h ⟨N%h, Nat.mod_lt N hh⟩)
    (algebraMap ℚ ℂ) (N:ℚ)
  simp only [map_natCast] at he
  rw [he, ← halfOpenConeHeightFiber_card_eq_constituent_pos A o hA height h hh hheight N hN]
  simp

theorem halfOpenConeQuasipolynomial_reciprocity
    (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0<h)
    (hheight : ∀ i, A height i=(h:ℤ)) (N : ℕ) (hN : 0<N) :
    (halfOpenConeQuasipolynomial A o height h hh).eval (-(N:ℤ)) =
      (-1:ℂ)^d * (Nat.card (HalfOpenConeHeightFiber A (fun i=> !(o i)) height N):ℂ) := by
  let a := negativeHeightResidue h hh N
  unfold halfOpenConeQuasipolynomial EhrhartPoly.Quasipolynomial.eval
    EhrhartPoly.Quasipolynomial.residue
  dsimp only
  rw [Int.cast_neg, Int.cast_natCast]
  change ((halfOpenConeConstituent A o height h a).map (algebraMap ℚ ℂ)).eval
    (-(N:ℂ)) = _
  have he := Polynomial.eval_map_apply (p := halfOpenConeConstituent A o height h a)
    (algebraMap ℚ ℂ) (-(N:ℚ))
  simp only [map_neg, map_natCast] at he
  rw [he, halfOpenConeConstituent_reciprocity A o hA height h hh hheight N hN]
  simp

end EhrhartPoly.Geometry
