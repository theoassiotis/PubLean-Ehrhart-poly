import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

/-! # Ordered multivariable Laurent coefficients

The first variable is the outermost Laurent-series variable. Taking its
coefficient leaves a series in the remaining variables. Coefficients and
monomial shifts are defined in this fixed order; no interchange of infinite
series or of coefficient operations is assumed.
-/

noncomputable section
namespace BaileyKeating.Polynomiality

structure LaurentFieldData where
  carrier : Type
  field : Field carrier

def orderedLaurentField : ℕ → LaurentFieldData
  | 0 => ⟨ℚ,inferInstance⟩
  | k+1 =>
    let L := orderedLaurentField k
    letI := L.field
    ⟨LaurentSeries L.carrier,inferInstance⟩

abbrev OrderedLaurent (k : ℕ) := (orderedLaurentField k).carrier

instance orderedLaurentFieldInstance (k : ℕ) : Field (OrderedLaurent k) :=
  (orderedLaurentField k).field

instance orderedLaurentCharZero : (k : ℕ) → CharZero (OrderedLaurent k)
  | 0 => inferInstanceAs (CharZero ℚ)
  | k+1 => by
    letI := orderedLaurentCharZero k
    refine ⟨fun m n h => ?_⟩
    change (m : LaurentSeries (OrderedLaurent k)) = (n : LaurentSeries (OrderedLaurent k)) at h
    have hC : HahnSeries.C (m : OrderedLaurent k) =
        (HahnSeries.C (n : OrderedLaurent k) : LaurentSeries (OrderedLaurent k)) := by
      simpa only [map_natCast] using h
    exact Nat.cast_injective (HahnSeries.C_injective hC)

def orderedCoeff : (k : ℕ) → OrderedLaurent k → (Fin k → ℤ) → ℚ
  | 0, f, _ => f
  | k+1, f, n => orderedCoeff k (HahnSeries.coeff f (n 0)) (fun i => n i.succ)

def orderedConstantTerm (k : ℕ) (f : OrderedLaurent k) : ℚ :=
  orderedCoeff k f (fun _ => 0)

def orderedMonomial : (k : ℕ) → (Fin k → ℤ) → ℚ → OrderedLaurent k
  | 0, _, c => c
  | k+1, e, c => HahnSeries.single (e 0) (orderedMonomial k (fun i => e i.succ) c)

theorem orderedCoeff_ext (k : ℕ) (f g : OrderedLaurent k)
    (h : ∀ n, orderedCoeff k f n = orderedCoeff k g n) : f = g := by
  induction k with
  | zero => exact h Fin.elim0
  | succ k ih =>
    change LaurentSeries (OrderedLaurent k) at f g
    apply HahnSeries.ext
    funext n
    apply ih
    intro m
    simpa only [orderedCoeff, Fin.cons_zero, Fin.cons_succ] using h (Fin.cons n m)

theorem orderedMonomial_mul (k : ℕ) (e f : Fin k → ℤ) (c d : ℚ) :
    orderedMonomial k e c * orderedMonomial k f d =
      orderedMonomial k (fun i => e i+f i) (c*d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change HahnSeries.single (e 0) (orderedMonomial k (fun i => e i.succ) c) *
      HahnSeries.single (f 0) (orderedMonomial k (fun i => f i.succ) d) = _
    rw [HahnSeries.single_mul_single, ih]
    rfl

theorem orderedMonomial_zero (k : ℕ) :
    orderedMonomial k (fun _ => 0) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change HahnSeries.single 0 (orderedMonomial k (fun _ => 0) 1) = 1
    rw [ih]
    rfl

theorem orderedMonomial_pow (k : ℕ) (e : Fin k → ℤ) (n : ℕ) :
    (orderedMonomial k e 1)^n = orderedMonomial k (fun i => (n : ℤ)*e i) 1 := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using (orderedMonomial_zero k).symm
  | succ n ih =>
    rw [pow_succ, ih, orderedMonomial_mul, one_mul]
    congr 1
    funext i
    push_cast
    ring

theorem orderedCoeff_zero (k : ℕ) (n : Fin k → ℤ) :
    orderedCoeff k 0 n = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change orderedCoeff k (HahnSeries.coeff 0 (n 0)) _ = 0
    rw [HahnSeries.coeff_zero]
    exact ih _

theorem orderedCoeff_add (k : ℕ) (f g : OrderedLaurent k) (n : Fin k → ℤ) :
    orderedCoeff k (f+g) n = orderedCoeff k f n + orderedCoeff k g n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change orderedCoeff k (HahnSeries.coeff (f+g) (n 0)) _ = _
    erw [HahnSeries.coeff_add]
    exact ih _ _ _

theorem orderedCoeff_monomial (k : ℕ) (e n : Fin k → ℤ) (c : ℚ) :
    orderedCoeff k (orderedMonomial k e c) n = if n = e then c else 0 := by
  induction k with
  | zero => simp only [Subsingleton.elim n e, orderedCoeff, orderedMonomial, if_true]
  | succ k ih =>
    change orderedCoeff k
      ((HahnSeries.single (e 0) (orderedMonomial k (fun i => e i.succ) c)).coeff (n 0))
        (fun i => n i.succ) = _
    by_cases hzero : n 0 = e 0
    · rw [HahnSeries.coeff_single, if_pos hzero, ih]
      have heq : ((fun i : Fin k => n i.succ) = (fun i => e i.succ)) ↔ n = e := by
        constructor
        · intro htail
          funext i
          refine Fin.cases hzero (fun j => congrFun htail j) i
        · intro h
          rw [h]
      simp only [heq]
    · have hne : n ≠ e := fun h => hzero (congrFun h 0)
      rw [HahnSeries.coeff_single_of_ne hzero, orderedCoeff_zero, if_neg hne]

theorem orderedCoeff_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → OrderedLaurent k) (n : Fin k → ℤ) :
    orderedCoeff k (∑ i ∈ s, f i) n = ∑ i ∈ s, orderedCoeff k (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, orderedCoeff_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, orderedCoeff_add, ih]

/-- Multiplication by any Laurent monomial shifts the entire coefficient
vector, retaining the prescribed order of extraction. -/
theorem orderedCoeff_monomial_mul (k : ℕ) (e n : Fin k → ℤ)
    (f : OrderedLaurent k) :
    orderedCoeff k (orderedMonomial k e 1 * f) n =
      orderedCoeff k f (fun i => n i-e i) := by
  induction k with
  | zero => exact one_mul f
  | succ k ih =>
    change LaurentSeries (OrderedLaurent k) at f
    change orderedCoeff k
      ((HahnSeries.single (e 0) (orderedMonomial k (fun i => e i.succ) 1) * f).coeff
        (n 0)) _ = _
    have hshift :
        (HahnSeries.single (e 0) (orderedMonomial k (fun i => e i.succ) 1) * f).coeff
          (n 0) = orderedMonomial k (fun i => e i.succ) 1 * f.coeff (n 0-e 0) := by
      conv_lhs => arg 2; rw [← sub_add_cancel (n 0) (e 0)]
      rw [HahnSeries.coeff_single_mul_add]
    rw [hshift]
    exact ih _ _ _

theorem orderedConstantTerm_monomial_mul (k : ℕ) (e : Fin k → ℤ)
    (f : OrderedLaurent k) :
    orderedConstantTerm k (orderedMonomial k e 1*f) =
      orderedCoeff k f (fun i => -e i) := by
  simp only [orderedConstantTerm, orderedCoeff_monomial_mul, zero_sub]

end BaileyKeating.Polynomiality
