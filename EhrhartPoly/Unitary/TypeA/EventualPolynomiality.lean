import EhrhartPoly.Unitary.TypeA.PoleDecomposition

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
noncomputable section
namespace EhrhartPoly.Unitary.TypeA
open Polynomial Filter BaileyKeating.Polynomiality

/-- The actual ordered coefficient of a fixed restricted rational function. -/
def rayCoefficient (k : ℕ) (x : CoefficientRing k) (a b : Fin k → ℤ) (N : ℕ) : ℚ :=
  phaseRayCoefficient k (inclusion k x) a b N

theorem outerRayPolynomial_restricted (k : ℕ) (q : Polynomial (CoefficientRing k))
    (A c : ℤ) (a b : Fin k → ℤ) (N : ℕ) :
    outerRayCoefficient k (outerPolynomialEmbedding k q) A c a b N =
      if A*(N:ℤ)+c < 0 then 0 else rayCoefficient k (q.coeff (A*(N:ℤ)+c).toNat) a b N := by
  change outerRayCoefficient k (orderedOuterPolynomialEmbedding k (q.map (inclusion k))) A c a b N = _
  rw [outerRayPolynomial]
  simp only [Polynomial.coeff_map,rayCoefficient]

theorem outerRayPole_fixed_restricted (k : ℕ) (B lambda : CoefficientRing k) (r t : ℕ)
    (a b : Fin k → ℤ) (N : ℕ) :
    outerRayCoefficient k
      ((HahnSeries.C (orderedEmbedding k B) : LaurentSeries (OrderedLaurent k))*
        laurentPole (orderedEmbedding k lambda) (r+1)) 0 (t:ℤ) a b N =
      rayCoefficient k (B*lambda^t*(((r+t).choose r:ℕ):CoefficientRing k)) a b N := by
  simpa only [orderedEmbedding,RingHom.comp_apply,rayCoefficient,map_mul,map_pow,map_natCast] using
    outerRayPole_fixed k (inclusion k B) (inclusion k lambda) r t a b N

/-- Every fixed type-A restricted coefficient is polynomial along every
signed affine exponent ray. There is no parity hypothesis on the slopes. -/
theorem rayCoefficient_eventually_polynomial (k : ℕ) (x : CoefficientRing k)
    (a b : Fin k → ℤ) :
    ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop, rayCoefficient k x a b N = p.eval (N:ℚ) := by
  induction k with
  | zero => exact polynomial_tail_const (orderedEmbedding 0 x)
  | succ k ih =>
    have hpoly (q : Polynomial (CoefficientRing k)) (A c : ℤ) (a b : Fin k → ℤ) :
        ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop,
          outerRayCoefficient k (outerPolynomialEmbedding k q) A c a b N = p.eval (N:ℚ) := by
      by_cases hA : A=0
      · by_cases hc : c<0
        · apply polynomial_tail_congr (Eventually.of_forall (fun N=> ?_)) (polynomial_tail_const 0)
          rw [outerRayPolynomial_restricted,hA,zero_mul,zero_add,ite_eq_left hc]
        · apply polynomial_tail_congr (Eventually.of_forall (fun N=> ?_)) (ih (q.coeff c.toNat) a b)
          rw [outerRayPolynomial_restricted,hA,zero_mul,zero_add,ite_eq_right hc]
      · rcases lt_or_gt_of_ne hA with hneg | hpos
        · apply polynomial_tail_congr ?_ (polynomial_tail_const 0)
          exact (affine_eventually_negative A c hneg).mono (fun N hN=>by
            rw [outerRayPolynomial_restricted,ite_eq_left hN])
        · apply polynomial_tail_congr ?_ (polynomial_tail_const 0)
          apply (affine_eventually_large A c hpos (q.natDegree+1)).mono
          intro N hN
          have hdeg : q.natDegree < (A*(N:ℤ)+c).toNat := by omega
          rw [outerRayPolynomial_restricted,ite_eq_right (by omega),Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
          simp only [rayCoefficient,map_zero,phaseRayCoefficient,orderedCoeff_zero]
    have hpole (B : CoefficientRing k) (i : Fin k) (r : ℕ) (A c : ℤ) (a b : Fin k → ℤ) :
        ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop,
          outerRayCoefficient k
            ((HahnSeries.C (orderedEmbedding k B) : LaurentSeries (OrderedLaurent k))*
              laurentPole (orderedEmbedding k (inverseVariable k i)) (r+1)) A c a b N = p.eval (N:ℚ) := by
      by_cases hA : A=0
      · by_cases hc : c<0
        · apply polynomial_tail_congr (Eventually.of_forall (fun N=> ?_)) (polynomial_tail_const 0)
          exact outerRayPole_negative k _ _ r A c a b N (by rw [hA,zero_mul,zero_add]; exact hc)
        · have hcast : (c.toNat:ℤ)=c := Int.toNat_of_nonneg (by omega)
          apply polynomial_tail_congr (Eventually.of_forall (fun N=> ?_))
            (ih (B*(inverseVariable k i)^c.toNat*(((r+c.toNat).choose r:ℕ):CoefficientRing k)) a b)
          rw [hA,←hcast,outerRayPole_fixed_restricted]
          simp only [Int.toNat_natCast]
      · rcases lt_or_gt_of_ne hA with hneg | hpos
        · apply polynomial_tail_congr ?_ (polynomial_tail_const 0)
          exact (affine_eventually_negative A c hneg).mono (fun N hN=>
            outerRayPole_negative k _ _ r A c a b N hN)
        · let v : Fin k → ℤ := fun j=> -((Finsupp.single i (1:ℕ)) j:ℤ)
          have hlower := ih B (fun j=>a j-A*v j) (fun j=>b j-c*v j)
          rw [orderedEmbedding_inverseVariable]
          exact EhrhartPoly.Unitary.positiveMonomialPole_eventually_polynomial k (inclusion k B)
            v r A c hpos a b hlower
    obtain ⟨n,q,B,hdec⟩ := pole_decomposition k x
    let A := a 0
    let c := b 0+(n:ℤ)
    let tailA : Fin k → ℤ := fun i=>a i.succ
    let tailB : Fin k → ℤ := fun i=>b i.succ
    let term : Fin k → Fin n → LaurentSeries (OrderedLaurent k) := fun i j=>
      HahnSeries.C (orderedEmbedding k (B i j))*laurentPole (orderedEmbedding k (inverseVariable k i)) (n-j.val)
    have ht (i : Fin k) (j : Fin n) :
        ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop,
          outerRayCoefficient k (term i j) A c tailA tailB N = p.eval (N:ℚ) := by
      have hm : n-j.val=(n-j.val-1)+1 := by omega
      dsimp only [term]
      rw [hm]
      exact hpole (B i j) i _ A c tailA tailB
    have hsum := polynomial_tail_sum Finset.univ
      (fun i N=> ∑ j : Fin n, outerRayCoefficient k (term i j) A c tailA tailB N)
      (fun i _=>polynomial_tail_sum Finset.univ
        (fun j N=>outerRayCoefficient k (term i j) A c tailA tailB N) (fun j _=>ht i j))
    have htotal := polynomial_tail_add (hpoly q A c tailA tailB) hsum
    apply polynomial_tail_congr (Eventually.of_forall (fun N=> ?_)) htotal
    unfold rayCoefficient
    rw [phaseRay_shift k (inclusion (k+1) x) _ n hdec a b N,outerRayCoefficient_add,outerRayCoefficient_sum]
    apply congrArg₂ (·+·) rfl
    apply Finset.sum_congr rfl
    intro i _
    exact outerRayCoefficient_sum Finset.univ k (term i) A c tailA tailB N

/-- Constant terms with arbitrary signed affine Laurent shifts of a fixed
restricted coefficient have a rational polynomial tail. -/
theorem constantTerm_affine_ray_eventually_polynomial (k : ℕ) (x : CoefficientRing k)
    (v w : Fin k → ℤ) :
    ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop,
      orderedConstantTerm k (orderedMonomial k (fun i=>(N:ℤ)*v i+w i) 1*orderedEmbedding k x) = p.eval (N:ℚ) := by
  obtain ⟨p,hp⟩ := rayCoefficient_eventually_polynomial k x (fun i=> -v i) (fun i=> -w i)
  refine ⟨p,hp.mono ?_⟩
  intro N hN
  rw [orderedConstantTerm_monomial_mul]
  have hi : (fun i=> -((N:ℤ)*v i+w i)) = (fun i=>(-v i)*(N:ℤ)+(-w i)) := by funext i; ring
  rw [hi]
  exact hN

/-- Every signed Laurent ray against a fixed restricted coefficient has a
polynomial constant-term tail. -/
theorem constantTerm_ray_eventually_polynomial (k : ℕ) (x : CoefficientRing k)
    (v : Fin k → ℤ) :
    ∃ p : Polynomial ℚ, ∀ᶠ N : ℕ in atTop,
      orderedConstantTerm k (orderedMonomial k (fun i=>(N:ℤ)*v i) 1*orderedEmbedding k x) = p.eval (N:ℚ) := by
  simpa only [add_zero] using constantTerm_affine_ray_eventually_polynomial k x v (fun _=>0)

end EhrhartPoly.Unitary.TypeA
