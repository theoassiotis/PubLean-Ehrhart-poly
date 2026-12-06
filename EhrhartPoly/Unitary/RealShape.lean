import EhrhartPoly.Unitary.Diamond
import Moments.RealRegions

/-! The continuous diamond inequalities in Definition2.15.
The raw data functions are evaluated only on the finite diamond. Reduced
coordinates will be reconstructed and extended by zero before applying Shape.
Closedness/convexity below do not claim rational vertices or Ehrhart reciprocity. -/
namespace EhrhartPoly.Unitary
open Set

abbrev RealData := ℤ → ℤ → ℝ

def RealInterlaces (m : ℤ) (p : RealData) (R : ℝ → ℝ → Prop) : Prop :=
  (∀ t i : ℤ, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
    R (p (t+1) (i+1)) (p t i) ∧ R (p t i) (p (t+1) i)) ∧
  (∀ t i : ℤ, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
    R (p (2*m-t-1) (i+1)) (p (2*m-t) i) ∧
      R (p (2*m-t) i) (p (2*m-t-1) i))

def RealShape (m : ℤ) (N : ℝ) (p : RealData) : Prop :=
  (∀ j i : ℤ, Cell m j i → 0 ≤ p j i ∧ p j i ≤ N) ∧
    RealInterlaces m p (fun a b => a ≤ b)

def RealStrictShape (m : ℤ) (N : ℝ) (p : RealData) : Prop :=
  (∀ j i : ℤ, Cell m j i → 0 < p j i ∧ p j i < N) ∧
    RealInterlaces m p (fun a b => a < b)

theorem continuous_realData_eval (j i : ℤ) :
    Continuous (fun p : RealData => p j i) :=
  (continuous_apply i).comp (continuous_apply j)

theorem realShape_convex (m : ℤ) (N : ℝ) : Convex ℝ {p : RealData | RealShape m N p} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro j i hc
    change 0 ≤ a*x j i+b*y j i ∧ a*x j i+b*y j i ≤ N
    constructor
    · exact add_nonneg (mul_nonneg ha (hx.1 j i hc).1) (mul_nonneg hb (hy.1 j i hc).1)
    · calc
        _ ≤ a*N+b*N := add_le_add (mul_le_mul_of_nonneg_left (hx.1 j i hc).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1 j i hc).2 hb)
        _ = N := by rw [← add_mul, hab, one_mul]
  · intro t i ht htm hi hit
    have h := hx.2.1 t i ht htm hi hit
    have h' := hy.2.1 t i ht htm hi hit
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left h.1 ha) (mul_le_mul_of_nonneg_left h'.1 hb)
    · exact add_le_add (mul_le_mul_of_nonneg_left h.2 ha) (mul_le_mul_of_nonneg_left h'.2 hb)
  · intro t i ht htm hi hit
    have h := hx.2.2 t i ht htm hi hit
    have h' := hy.2.2 t i ht htm hi hit
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left h.1 ha) (mul_le_mul_of_nonneg_left h'.1 hb)
    · exact add_le_add (mul_le_mul_of_nonneg_left h.2 ha) (mul_le_mul_of_nonneg_left h'.2 hb)

theorem realShape_closed (m : ℤ) (N : ℝ) : IsClosed {p : RealData | RealShape m N p} := by
  change IsClosed ({p : RealData | ∀ j i, Cell m j i → 0 ≤ p j i ∧ p j i ≤ N} ∩
    ({p : RealData | ∀ t i, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
      p (t+1) (i+1) ≤ p t i ∧ p t i ≤ p (t+1) i} ∩
     {p : RealData | ∀ t i, 1 ≤ t → t < m → 1 ≤ i → i ≤ t →
      p (2*m-t-1) (i+1) ≤ p (2*m-t) i ∧ p (2*m-t) i ≤ p (2*m-t-1) i}))
  apply IsClosed.inter
  · simp only [ofPred_forall]
    exact isClosed_iInter (fun j => isClosed_iInter (fun i => isClosed_iInter (fun _ =>
      (isClosed_le continuous_const (continuous_realData_eval j i)).inter
        (isClosed_le (continuous_realData_eval j i) continuous_const))))
  · apply IsClosed.inter <;> simp only [ofPred_forall]
    · exact isClosed_iInter (fun t => isClosed_iInter (fun i => isClosed_iInter (fun _ =>
        isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
          (isClosed_le (continuous_realData_eval (t+1) (i+1)) (continuous_realData_eval t i)).inter
            (isClosed_le (continuous_realData_eval t i) (continuous_realData_eval (t+1) i))))))))
    · exact isClosed_iInter (fun t => isClosed_iInter (fun i => isClosed_iInter (fun _ =>
        isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
          (isClosed_le (continuous_realData_eval (2*m-t-1) (i+1)) (continuous_realData_eval (2*m-t) i)).inter
            (isClosed_le (continuous_realData_eval (2*m-t) i) (continuous_realData_eval (2*m-t-1) i))))))))

/-- A positive scalar dilates every bound and preserves all interlacing inequalities. -/
theorem realShape_smul_iff (m : ℤ) (a N : ℝ) (ha : 0 < a) (p : RealData) :
    RealShape m (a*N) (a • p) ↔ RealShape m N p := by
  constructor
  · rintro ⟨hb,hL,hR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j i hc
      have h := hb j i hc
      change 0 ≤ a*p j i ∧ a*p j i ≤ a*N at h
      exact ⟨nonneg_of_mul_nonneg_right h.1 ha, (mul_le_mul_iff_right₀ ha).mp h.2⟩
    · intro t i ht htm hi hit
      have h := hL t i ht htm hi hit
      exact ⟨(mul_le_mul_iff_right₀ ha).mp h.1, (mul_le_mul_iff_right₀ ha).mp h.2⟩
    · intro t i ht htm hi hit
      have h := hR t i ht htm hi hit
      exact ⟨(mul_le_mul_iff_right₀ ha).mp h.1, (mul_le_mul_iff_right₀ ha).mp h.2⟩
  · rintro ⟨hb,hL,hR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j i hc
      have h := hb j i hc
      exact ⟨mul_nonneg ha.le h.1, mul_le_mul_of_nonneg_left h.2 ha.le⟩
    · intro t i ht htm hi hit
      have h := hL t i ht htm hi hit
      exact ⟨mul_le_mul_of_nonneg_left h.1 ha.le, mul_le_mul_of_nonneg_left h.2 ha.le⟩
    · intro t i ht htm hi hit
      have h := hR t i ht htm hi hit
      exact ⟨mul_le_mul_of_nonneg_left h.1 ha.le, mul_le_mul_of_nonneg_left h.2 ha.le⟩

/-- Integer weak inequalities agree exactly with their real casts. -/
theorem int_shape_cast_iff (m N : ℤ) (p : Data) :
    ((∀ j i, Cell m j i → 0 ≤ p j i ∧ p j i ≤ N) ∧
      Interlaces m p (fun a b => a ≤ b)) ↔
    RealShape m (N:ℝ) (fun j i => (p j i:ℝ)) := by
  simp only [RealShape, RealInterlaces, Interlaces, Int.cast_nonneg_iff, Int.cast_le]

end EhrhartPoly.Unitary
