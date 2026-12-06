import EhrhartPoly.SpPolynomialPort.EvenRayCoefficientReduction

/-! # Eventual polynomiality along every even exponent ray

The induction applies to arbitrary elements of the concrete phase ring.
It retains fixed affine offsets and proves all cutoffs, including positive,
zero and negative slopes. No eventual-polynomiality premise is assumed.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial Filter

theorem phaseRayCoefficient_eventually_polynomial (k : ℕ) (x : PhaseCoefficientRing k)
    (a b : Fin k → ℤ) (ha : ∀ i, Even (a i)) :
    ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop, phaseRayCoefficient k x a b N = p.eval (N : ℚ) := by
  induction k with
  | zero => exact polynomial_tail_const (orderedPhaseEmbedding 0 x)
  | succ k ih =>
    have hpoly (q : Polynomial (PhaseCoefficientRing k)) (A c : ℤ)
        (a b : Fin k → ℤ) (ha : ∀ i, Even (a i)) :
        ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop,
          outerRayCoefficient k (orderedOuterPolynomialEmbedding k q) A c a b N = p.eval (N : ℚ) := by
      by_cases hA : A = 0
      · by_cases hc : c < 0
        · apply polynomial_tail_congr (Filter.Eventually.of_forall (fun N => ?_)) (polynomial_tail_const 0)
          rw [outerRayPolynomial,hA,zero_mul,zero_add,if_pos hc]
        · apply polynomial_tail_congr (Filter.Eventually.of_forall (fun N => ?_))
            (ih (q.coeff c.toNat) a b ha)
          rw [outerRayPolynomial,hA,zero_mul,zero_add,if_neg hc]
      · rcases lt_or_gt_of_ne hA with hneg | hpos
        · apply polynomial_tail_congr ?_ (polynomial_tail_const 0)
          exact (affine_eventually_negative A c hneg).mono (fun N hN => by
            rw [outerRayPolynomial,if_pos hN])
        · apply polynomial_tail_congr ?_ (polynomial_tail_const 0)
          apply (affine_eventually_large A c hpos (q.natDegree+1)).mono
          intro N hN
          have ht : 0 ≤ A*(N : ℤ)+c := by omega
          have hdeg : q.natDegree < (A*(N : ℤ)+c).toNat := by omega
          rw [outerRayPolynomial,if_neg (by omega)]
          unfold phaseRayCoefficient
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg,map_zero,orderedCoeff_zero]
    have hpole (B : PhaseCoefficientRing k) (i : PhasePoleIndex k) (r : ℕ) (A c : ℤ)
        (hAeven : Even A) (a b : Fin k → ℤ) (ha : ∀ j, Even (a j)) :
        ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop,
          outerRayCoefficient k
            (HahnSeries.C (orderedPhaseEmbedding k B)*laurentPole (orderedPhaseEmbedding k (phasePole k i)) (r+1))
            A c a b N = p.eval (N : ℚ) := by
      by_cases hA : A = 0
      · by_cases hc : c < 0
        · apply polynomial_tail_congr (Filter.Eventually.of_forall (fun N => ?_)) (polynomial_tail_const 0)
          exact outerRayPole_negative k _ _ r A c a b N (by rw [hA,zero_mul,zero_add]; exact hc)
        · have hcast : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
          apply polynomial_tail_congr (Filter.Eventually.of_forall (fun N => ?_))
            (ih (B*(phasePole k i)^c.toNat*
              (((r+c.toNat).choose r : ℕ) : PhaseCoefficientRing k)) a b ha)
          rw [hA,← hcast,outerRayPole_fixed]
          simp only [Int.toNat_natCast]
      · rcases lt_or_gt_of_ne hA with hneg | hpos
        · apply polynomial_tail_congr ?_ (polynomial_tail_const 0)
          exact (affine_eventually_negative A c hneg).mono (fun N hN =>
            outerRayPole_negative k _ _ r A c a b N hN)
        · obtain ⟨s,v,hs,hencode⟩ := phasePole_ordered_encoding k i
          have hlower := ih B (fun j => a j-A*v j) (fun j => b j-c*v j)
            (fun j => (ha j).sub (hAeven.mul_right (v j)))
          have hfactor := polynomial_tail_mul (polynomial_tail_const (s^c))
            (binomial_affine_polynomial_tail A c hpos r)
          apply polynomial_tail_congr ?_ (polynomial_tail_mul hfactor hlower)
          apply (affine_eventually_large A c hpos 0).mono
          intro N hN
          rw [hencode,outerRayPole_encoded k B s v r A c a b N hN]
          have hsign : s^(A*(N : ℤ)+c).toNat = s^c := by
            rcases hs with hs | hs
            · rw [hs,one_pow,one_zpow]
            · rw [hs,← zpow_natCast,Int.toNat_of_nonneg hN]
              exact neg_one_zpow_even_affine A c hAeven N
          rw [hsign]
    obtain ⟨n,q,B,hdec⟩ := phase_element_pole_decomposition k x
    let A := a 0
    let c := b 0+(n : ℤ)
    let tailA : Fin k → ℤ := fun i => a i.succ
    let tailB : Fin k → ℤ := fun i => b i.succ
    let term : PhasePoleIndex k → Fin n → LaurentSeries (OrderedLaurent k) := fun i j =>
      HahnSeries.C (orderedPhaseEmbedding k (B i j)) *
        laurentPole (orderedPhaseEmbedding k (phasePole k (reciprocalPhasePole i))) (n-j.val)
    have ht (i : PhasePoleIndex k) (j : Fin n) :
        ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop,
          outerRayCoefficient k (term i j) A c tailA tailB N = p.eval (N : ℚ) := by
      have hm : n-j.val = (n-j.val-1)+1 := by omega
      dsimp only [term]
      rw [hm]
      exact hpole (B i j) (reciprocalPhasePole i) _ A c (ha 0) tailA tailB (fun l => ha l.succ)
    have hsum := polynomial_tail_sum Finset.univ
      (fun i N => ∑ j : Fin n, outerRayCoefficient k (term i j) A c tailA tailB N)
      (fun i _ => polynomial_tail_sum Finset.univ
        (fun j N => outerRayCoefficient k (term i j) A c tailA tailB N) (fun j _ => ht i j))
    have htotal := polynomial_tail_add (hpoly q A c tailA tailB (fun i => ha i.succ)) hsum
    apply polynomial_tail_congr (Filter.Eventually.of_forall (fun N => ?_)) htotal
    rw [phaseRay_shift k x _ n hdec a b N,outerRayCoefficient_add,
      outerRayCoefficient_sum]
    apply congrArg₂ (·+·) rfl
    apply Finset.sum_congr rfl
    intro i _
    exact outerRayCoefficient_sum Finset.univ k (term i) A c tailA tailB N

/-- Point 1: the zero Fourier coefficient along an arbitrary even exponent
ray is a single polynomial at every sufficiently large natural rank. -/
theorem constantTerm_even_ray_eventually_polynomial (k : ℕ) (x : PhaseCoefficientRing k)
    (v : Fin k → ℤ) (hv : ∀ i, Even (v i)) :
    ∃ p : ℚ[X], ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      orderedConstantTerm k
        (orderedMonomial k (fun i => (N : ℤ)*v i) 1 * orderedPhaseEmbedding k x) = p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := phaseRayCoefficient_eventually_polynomial k x (fun i => -v i) (fun _ => 0)
    (fun i => (hv i).neg)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 hp
  refine ⟨p,B,fun N hN => ?_⟩
  rw [orderedConstantTerm_monomial_mul]
  have hi : (fun i => -((N : ℤ)*v i)) = (fun i => (-v i)*(N : ℤ)+0) := by
    funext i
    ring
  rw [hi]
  exact hB N hN

theorem constantTerm_affine_even_ray_eventually_polynomial (k : ℕ) (x : PhaseCoefficientRing k)
    (v w : Fin k → ℤ) (hv : ∀ i, Even (v i)) :
    ∃ p : ℚ[X], ∀ᶠ N : ℕ in atTop,
      orderedConstantTerm k
        (orderedMonomial k (fun i => (N : ℤ)*v i+w i) 1*orderedPhaseEmbedding k x) =
          p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := phaseRayCoefficient_eventually_polynomial k x
    (fun i => -v i) (fun i => -w i) (fun i => (hv i).neg)
  refine ⟨p,hp.mono (fun N hN => ?_)⟩
  rw [orderedConstantTerm_monomial_mul]
  have hi : (fun i => -((N : ℤ)*v i+w i)) =
      (fun i => (-v i)*(N : ℤ)+(-w i)) := by
    funext i
    ring
  rw [hi]
  exact hN

/-- Finite CFKRS-style combinations of fixed rational terms, moving even
Laurent exponents and polynomial rank factors also have one polynomial tail. -/
theorem finite_even_ray_sum_eventually_polynomial {ι : Type*} (s : Finset ι) (k : ℕ)
    (x : ι → PhaseCoefficientRing k) (v w : ι → Fin k → ℤ) (weight : ι → ℚ[X])
    (hv : ∀ i ∈ s, ∀ j, Even (v i j)) :
    ∃ p : ℚ[X], ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      (∑ i ∈ s, (weight i).eval (N : ℚ) *
        orderedConstantTerm k
          (orderedMonomial k (fun j => (N : ℤ)*v i j+w i j) 1 * orderedPhaseEmbedding k (x i))) =
            p.eval (N : ℚ) := by
  have h := polynomial_tail_sum s
    (fun i N => (weight i).eval (N : ℚ) *
      orderedConstantTerm k
        (orderedMonomial k (fun j => (N : ℤ)*v i j+w i j) 1*orderedPhaseEmbedding k (x i)))
    (fun i hi => polynomial_tail_mul
      ⟨weight i,Filter.Eventually.of_forall (fun _ => rfl)⟩
      (constantTerm_affine_even_ray_eventually_polynomial k (x i) (v i) (w i) (hv i hi)))
  obtain ⟨p,hp⟩ := h
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 hp
  exact ⟨p,B,hB⟩

end BaileyKeating.Polynomiality
