import EhrhartPoly.EhrhartPort.HalfOpenConeParallelepiped
import EhrhartPoly.EhrhartPort.EhrhartWeakCompositions
import EhrhartPoly.EhrhartPort.EhrhartRationalSeries

/-! # All-rank counting of partially open simplicial cone slices -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {κ : Type*} [Fintype κ] {d : ℕ}

def HalfOpenConeHeightFiber (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (height : κ) (N : ℕ) :=
  {z : halfOpenIntegerRayCone A o // z.val height=(N : ℤ)}

def halfOpenParallelepipedHeight (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (height : κ) (b : halfOpenParallelepiped A o) : ℕ := (b.val height).toNat

omit [Fintype κ] in
theorem halfOpenParallelepipedHeight_cast (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (height : κ) (h : ℕ) (hh : 0 < h) (hheight : ∀ i, A height i=(h : ℤ))
    (hclosed : ∃ i, o i=false) (b : halfOpenParallelepiped A o) :
    (halfOpenParallelepipedHeight A o height b : ℤ)=b.val height :=
  Int.toNat_of_nonneg (halfOpenParallelepiped_height_bounds A o height h hh hheight hclosed b.property).1

omit [Fintype κ] in
theorem halfOpenParallelepipedHeight_lt (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (height : κ) (h : ℕ) (hh : 0 < h) (hheight : ∀ i, A height i=(h : ℤ))
    (hclosed : ∃ i, o i=false) (b : halfOpenParallelepiped A o) :
    halfOpenParallelepipedHeight A o height b < h*(d+1) := by
  have he := (halfOpenParallelepiped_height_bounds A o height h hh hheight hclosed b.property).2
  rw [← halfOpenParallelepipedHeight_cast A o height h hh hheight hclosed b] at he
  simp only [Fintype.card_fin] at he
  exact_mod_cast he

def halfOpenConeHeightFiberEquiv (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i=(h : ℤ)) (hclosed : ∃ i, o i=false) (N : ℕ) :
    HalfOpenConeHeightFiber A o height N ≃
      Σ b : halfOpenParallelepiped A o,
        {n : Fin (d+1) → ℕ // halfOpenParallelepipedHeight A o height b+h*(∑ i, n i)=N} := by
  let e := halfOpenIntegerRayConeEquiv A o hA
  let p := fun b : halfOpenParallelepiped A o × (Fin (d+1) → ℕ) =>
    halfOpenParallelepipedHeight A o height b.1+h*(∑ i, b.2 i)=N
  have hp (b : halfOpenParallelepiped A o × (Fin (d+1) → ℕ)) :
      p b ↔ (e b).val height=(N : ℤ) := by
    change _ ↔ b.1.val height+integerCombination A b.2 height=(N : ℤ)
    rw [integerCombination_height A height h hheight,
      ← halfOpenParallelepipedHeight_cast A o height h hh hheight hclosed b.1]
    exact_mod_cast (Iff.rfl : p b ↔ p b)
  exact (e.subtypeEquiv hp).symm.trans
    (Equiv.subtypeProdEquivSigmaSubtype (fun (b : halfOpenParallelepiped A o) (n : Fin (d+1) → ℕ) =>
      halfOpenParallelepipedHeight A o height b+h*(∑ i, n i)=N))

theorem halfOpenConeHeightFiber_finite (A : Matrix κ (Fin (d+1)) ℤ) (o : Fin (d+1) → Bool)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i=(h : ℤ)) (hclosed : ∃ i, o i=false) (N : ℕ) :
    Finite (HalfOpenConeHeightFiber A o height N) := by
  haveI (b : halfOpenParallelepiped A o) :
      Finite {n : Fin (d+1) → ℕ // halfOpenParallelepipedHeight A o height b+h*(∑ i, n i)=N} :=
    weightedComposition_finite d h _ N hh
  exact Finite.of_equiv _ (halfOpenConeHeightFiberEquiv A o hA height h hh hheight hclosed N).symm

theorem halfOpenConeHeightFiber_card_eq_coeff_sum (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ)
    (hh : 0 < h) (hheight : ∀ i, A height i=(h : ℤ)) (hclosed : ∃ i, o i=false) (N : ℕ) :
    (Nat.card (HalfOpenConeHeightFiber A o height N) : ℚ) =
      ∑ b : halfOpenParallelepiped A o,
        PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℚ)^(halfOpenParallelepipedHeight A o height b)*
          periodicPole h d) := by
  classical
  letI : Fintype (halfOpenParallelepiped A o) := Fintype.ofFinite _
  haveI (b : halfOpenParallelepiped A o) :
      Finite {n : Fin (d+1) → ℕ // halfOpenParallelepipedHeight A o height b+h*(∑ i, n i)=N} :=
    weightedComposition_finite d h _ N hh
  rw [Nat.card_congr (halfOpenConeHeightFiberEquiv A o hA height h hh hheight hclosed N),
    Nat.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [natCard_weighted_compositions d h _ N hh,PowerSeries.coeff_X_pow_mul']
  by_cases hb : halfOpenParallelepipedHeight A o height b ≤ N
  · rw [if_pos hb,periodicPole_coeff h d _ hh]
    by_cases hd : h ∣ N-halfOpenParallelepipedHeight A o height b <;> simp only [hb,hd,and_self,
      and_false,if_true,if_false,Nat.cast_zero]
  · simp only [hb,false_and,if_false,Nat.cast_zero]

/-- Actual partially open lattice counts have constructed residue
polynomials at every rank, including zero, if a closed facet remains. -/
theorem halfOpenConeHeightFiber_quasipolynomial (A : Matrix κ (Fin (d+1)) ℤ)
    (o : Fin (d+1) → Bool) (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ)
    (hh : 0 < h) (hheight : ∀ i, A height i=(h : ℤ)) (hclosed : ∃ i, o i=false) :
    ∃ E : Fin h → ℚ[X], ∀ N : ℕ,
      (Nat.card (HalfOpenConeHeightFiber A o height N) : ℚ) =
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  classical
  letI : Fintype (halfOpenParallelepiped A o) := Fintype.ofFinite _
  refine ⟨fun a => ∑ b : halfOpenParallelepiped A o,
    periodicPoleConstituent h d (halfOpenParallelepipedHeight A o height b) a,fun N => ?_⟩
  rw [halfOpenConeHeightFiber_card_eq_coeff_sum A o hA height h hh hheight hclosed N]
  simp only [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b _
  exact shifted_periodic_pole_quasipolynomial h d _ hh
    (halfOpenParallelepipedHeight_lt A o height h hh hheight hclosed b) N

end BaileyKeating.Ehrhart
