import Moments.RealRegions

namespace Moments
namespace Lattice
open MeasureTheory
open scoped Pointwise
noncomputable section

 theorem shape_smul_iff {m : ℤ} (a N : ℝ) (x : Cell m → ℝ) (ha : 0 < a) :
    Shape (a*N) (a • x) ↔ Shape N x := by
  constructor
  · rintro ⟨hb,hr,hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q
      have h := hb q
      change 0 ≤ a*x q ∧ a*x q ≤ a*N at h
      exact ⟨nonneg_of_mul_nonneg_right h.1 ha, (mul_le_mul_iff_right₀ ha).mp h.2⟩
    · intro q r hj hi
      exact (mul_le_mul_iff_right₀ ha).mp (hr q r hj hi)
    · intro q r hi hj
      exact (mul_le_mul_iff_right₀ ha).mp (hc q r hi hj)
  · rintro ⟨hb,hr,hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q
      exact ⟨mul_nonneg ha.le (hb q).1, mul_le_mul_of_nonneg_left (hb q).2 ha.le⟩
    · intro q r hj hi
      exact mul_le_mul_of_nonneg_left (hr q r hj hi) ha.le
    · intro q r hi hj
      exact mul_le_mul_of_nonneg_left (hc q r hi hj) ha.le

 theorem shape_cast_iff {m : ℤ} (N : ℤ) (x : Cell m → ℤ) :
    Shape N x ↔ Shape (N:ℝ) (fun i => (x i:ℝ)) := by
  simp only [Shape, Int.cast_nonneg_iff, Int.cast_le]

 theorem scaled_shape_iff (k β : ℕ) (hβ : 0 < β) (a : ℝ) (ha : 0 < a)
    (v : Free k β hβ → ℝ) :
    Shape a ((paperSystem k β hβ).fill (a • fun s => (weight k β s:ℝ)) v) ↔
      v ∈ a • region k β hβ := by
  let S := paperSystem k β hβ
  let b : Diagonal k → ℝ := fun s => (weight k β s:ℝ)
  constructor
  · intro h
    let u := a⁻¹ • v
    have he : S.fill (a • b) v = a • S.fill b u := by
      simpa only [u, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using S.fill_smul a b u
    have hu : u ∈ region k β hβ := by
      apply (shape_smul_iff a 1 (S.fill b u) ha).mp
      simpa only [mul_one, ← he] using h
    exact ⟨u,hu, by simp [u, smul_smul, ha.ne']⟩
  · rintro ⟨u,hu,rfl⟩
    rw [S.fill_smul]
    simpa only [mul_one] using (shape_smul_iff a 1 (S.fill b u) ha).mpr hu

 theorem cast_fill (N k β : ℕ) (hβ : 0 < β) (z : Free k β hβ → ℤ) :
    (paperSystem k β hβ).fill ((N:ℝ) • fun s => (weight k β s:ℝ)) (fun i => (z i:ℝ)) =
    fun q => ((((paperSystem k β hβ).fill (A := ℤ) (fun s => weight k β s*(N:ℤ)) z q):ℤ):ℝ) := by
  have h := (paperSystem k β hβ).fill_map (Int.castAddHom ℝ) (fun s => weight k β s*N) z
  simpa only [Int.castAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul,
    Int.cast_natCast, Pi.smul_def, smul_eq_mul, mul_comm] using h

/-- Actual lattice points in the scalar dilate N V_(k,β), equation (6). -/
def LatticePoints (N k β : ℕ) (hβ : 0 < β) :=
  {z : Free k β hβ → ℤ // (fun i => (z i:ℝ)) ∈ (N:ℝ) • region k β hβ}

 theorem integer_mem_iff (N k β : ℕ) (hN : 0 < N) (hβ : 0 < β)
    (z : Free k β hβ → ℤ) :
    Shape (N:ℤ) ((paperSystem k β hβ).fill (fun s => weight k β s*N) z) ↔
    (fun i => (z i:ℝ)) ∈ (N:ℝ) • region k β hβ := by
  rw [shape_cast_iff, ← cast_fill]
  exact scaled_shape_iff k β hβ N (by exact_mod_cast hN) _

/-- Equation (6) as an equivalence, including the integrality of every restored pivot. -/
def integerLatticeEquiv (N k β : ℕ) (hN : 0 < N) (hβ : 0 < β) :
    IntegerRegion N k β hβ ≃ LatticePoints N k β hβ :=
  Equiv.subtypeEquivRight (integer_mem_iff N k β hN hβ)

def arrayLatticeEquiv (N k β : ℕ) (hN : 0 < N) (hβ : 0 < β) :
    Arrays N k β ≃ LatticePoints N k β hβ :=
  (arrayReducedEquiv N k β hβ).trans (integerLatticeEquiv N k β hN hβ)

instance (N k β : ℕ) (hβ : 0 < β) : Finite (LatticePoints N k β hβ) := by
  by_cases hN : 0 < N
  · exact Finite.of_injective (arrayLatticeEquiv N k β hN hβ).symm
      (arrayLatticeEquiv N k β hN hβ).symm.injective
  · have hN' : N = 0 := by omega
    subst N
    apply Finite.of_injective (fun (z : LatticePoints 0 k β hβ) => (0 : Unit))
    intro x y he
    apply Subtype.ext
    funext i
    have hx := x.property
    have hy := y.property
    obtain ⟨u,hu,hux⟩ := hx
    obtain ⟨v,hv,hvy⟩ := hy
    have hxi := congrFun hux i
    have hyi := congrFun hvy i
    simp only [Nat.cast_zero, zero_smul, Pi.zero_apply] at hxi hyi
    exact_mod_cast hxi.symm.trans hyi

/-- The exact count in equation (6); no asymptotic estimate is assumed. -/
theorem equation_6 (N k β : ℕ) (hN : 0 < N) (hβ : 0 < β) :
    Nat.card (Arrays N k β) = Nat.card (LatticePoints N k β hβ) :=
  Nat.card_congr (arrayLatticeEquiv N k β hN hβ)

 theorem gt_lattice_count (N k β : ℕ) (hN : 0 < N) (hβ : 0 < β) :
    Nat.card (GT N k β) = Nat.card (LatticePoints N k β hβ) := by
  rw [natCard_eq, equation_6 N k β hN hβ]

end
end Lattice
end Moments
