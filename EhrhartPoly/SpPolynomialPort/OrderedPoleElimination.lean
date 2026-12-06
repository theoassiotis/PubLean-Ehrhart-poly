import EhrhartPoly.SpPolynomialPort.LaurentPoleExtraction

/-! # One-variable elimination inside ordered Laurent series

The identities are exact, before any eventual-rank simplification. They
extract a repeated-pole summand, preserve every remaining exponent, and
cover finite sums. This is a coefficient step, not an assertion that the
original moment has already been embedded in this series field.
-/

noncomputable section
namespace BaileyKeating.Polynomiality

def orderedPoleTerm (k : ℕ) (e : Fin (k+1) → ℤ)
    (B lambda : OrderedLaurent k) (r : ℕ) : OrderedLaurent (k+1) :=
  HahnSeries.single (e 0) (orderedMonomial k (fun i => e i.succ) 1 * B) *
    laurentPole lambda (r+1)

theorem orderedConstantTerm_pole_step (k : ℕ) (e : Fin (k+1) → ℤ)
    (B lambda : OrderedLaurent k) (r : ℕ) :
    orderedConstantTerm (k+1) (orderedPoleTerm k e B lambda r) =
      if 0 < e 0 then 0 else
        orderedCoeff k (B * lambda^(-(e 0)).toNat *
          (((r+(-(e 0)).toNat).choose r : ℕ) : OrderedLaurent k))
          (fun i => -e i.succ) := by
  change orderedCoeff k
    ((HahnSeries.single (e 0) (orderedMonomial k (fun i => e i.succ) 1 * B) *
      laurentPole lambda (r+1)).coeff 0) (fun _ => 0) = _
  rw [constantTerm_monomial_pole]
  split_ifs with he
  · exact orderedCoeff_zero k _
  · rw [mul_assoc (orderedMonomial k _ 1) B,
      mul_assoc (orderedMonomial k _ 1) (B * _), orderedCoeff_monomial_mul]
    simp only [zero_sub]

theorem orderedConstantTerm_pole_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (e : ι → Fin (k+1) → ℤ) (B lambda : ι → OrderedLaurent k) (r : ι → ℕ) :
    orderedConstantTerm (k+1) (∑ i ∈ s, orderedPoleTerm k (e i) (B i) (lambda i) (r i)) =
      ∑ i ∈ s, if 0 < e i 0 then 0 else
        orderedCoeff k (B i * (lambda i)^(-(e i 0)).toNat *
          ((((r i)+(-(e i 0)).toNat).choose (r i) : ℕ) : OrderedLaurent k))
          (fun j => -e i j.succ) := by
  change orderedCoeff (k+1) _ (fun _ => 0) = _
  rw [orderedCoeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact orderedConstantTerm_pole_step k (e i) (B i) (lambda i) (r i)

/-- At a phase-variable pole (or its reciprocal), the geometric factor
becomes another monomial and shifts the remaining exponent vector exactly. -/
theorem orderedConstantTerm_monomialPole_step (k : ℕ) (e : Fin (k+1) → ℤ)
    (v : Fin k → ℤ) (B : OrderedLaurent k) (r : ℕ) :
    orderedConstantTerm (k+1)
      (orderedPoleTerm k e B (orderedMonomial k v 1) r) =
      if 0 < e 0 then 0 else
        orderedCoeff k
          (B * (((r+(-(e 0)).toNat).choose r : ℕ) : OrderedLaurent k))
          (fun i => -e i.succ - (((-(e 0)).toNat : ℕ) : ℤ)*v i) := by
  rw [orderedConstantTerm_pole_step]
  split_ifs
  · rfl
  · rw [orderedMonomial_pow]
    have hmul :
        B * orderedMonomial k (fun i => (((-(e 0)).toNat : ℕ) : ℤ)*v i) 1 *
            (((r+(-(e 0)).toNat).choose r : ℕ) : OrderedLaurent k) =
          orderedMonomial k (fun i => (((-(e 0)).toNat : ℕ) : ℤ)*v i) 1 *
            (B * (((r+(-(e 0)).toNat).choose r : ℕ) : OrderedLaurent k)) := by ring
    rw [hmul, orderedCoeff_monomial_mul]

/-- Moving the phase exponent into a remaining variable preserves even
rank slopes. The phase-variable exponent v itself need not be even. -/
theorem elimination_slope_even (a c v : ℤ) (ha : Even a) (hc : Even c) :
    Even (a*v-c) := (ha.mul_right v).sub hc

theorem elimination_affine_index (a b c d v : ℤ) (N : ℕ)
    (he : a*(N : ℤ)+b ≤ 0) :
    -(c*(N : ℤ)+d) - (((-(a*(N : ℤ)+b)).toNat : ℕ) : ℤ)*v =
      (a*v-c)*(N : ℤ)+(b*v-d) := by
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-- Exact rank-dependent elimination at a monomial pole. The new slopes
and fixed shifts are explicit, with the small-rank cutoff still present. -/
theorem orderedConstantTerm_rank_monomialPole_step (k : ℕ)
    (a b : Fin (k+1) → ℤ) (v : Fin k → ℤ) (B : OrderedLaurent k) (r N : ℕ) :
    orderedConstantTerm (k+1)
      (orderedPoleTerm k (fun i => a i*(N : ℤ)+b i) B (orderedMonomial k v 1) r) =
      if 0 < a 0*(N : ℤ)+b 0 then 0 else
        orderedCoeff k
          (B * (((r+(-(a 0*(N : ℤ)+b 0)).toNat).choose r : ℕ) : OrderedLaurent k))
          (fun i => (a 0*v i-a i.succ)*(N : ℤ)+(b 0*v i-b i.succ)) := by
  rw [orderedConstantTerm_monomialPole_step]
  split_ifs with he
  · rfl
  · have hidx :
        (fun i : Fin k => -(a i.succ*(N : ℤ)+b i.succ) -
          (((-(a 0*(N : ℤ)+b 0)).toNat : ℕ) : ℤ)*v i) =
        (fun i => (a 0*v i-a i.succ)*(N : ℤ)+(b 0*v i-b i.succ)) := by
      funext i
      exact elimination_affine_index _ _ _ _ _ N (by omega)
    rw [hidx]

end BaileyKeating.Polynomiality
