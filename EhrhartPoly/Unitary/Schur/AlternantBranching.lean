import EhrhartPoly.Unitary.Schur.Branching
import EhrhartPoly.SpAnalyticPort.AlternantBranching

set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Schur
open Finset Matrix
open BaileyKeating.TypeC (bordered bordered_castSucc bordered_last bordered_ones_det)

variable {K : Type*} [Field K] {n N : ℕ}

/-- Nonnegative decreasing exponents, with the ordinary rho shift. -/
def degree {n N : ℕ} (lam : Signature n N) (i : Fin n) : ℕ :=
  (lam.val i).val + (n - 1 - i.val)

def alternant {n N : ℕ} (lam : Signature n N) (x : Fin n → Kˣ) : K :=
  (Matrix.of (fun i j => (x j : K) ^ degree lam i)).det

def denominator {n : ℕ} (x : Fin n → Kˣ) : K :=
  (Matrix.of (fun i j : Fin n => (x j : K) ^ (n - 1 - i.val))).det

def powerKernel (a : ℕ) (x z : Kˣ) : K :=
  ∑ b ∈ range a, (x : K) ^ b * (z : K) ^ (-((b : ℤ) + 1))

theorem powerKernel_difference (a : ℕ) (x z : Kˣ) :
    ((x : K) - (z : K)) * powerKernel a x z =
      (x : K) ^ a * (z : K) ^ (-(a : ℤ)) - 1 := by
  induction a with
  | zero => simp only [powerKernel, range_zero, sum_empty, mul_zero, pow_zero,
      Nat.cast_zero, neg_zero, zpow_zero, mul_one, sub_self]
  | succ a ih =>
    rw [powerKernel, sum_range_succ, mul_add]
    change ((x : K) - (z : K)) * powerKernel a x z + _ = _
    rw [ih]
    have hz : (z : K) * (z : K) ^ (-((a : ℤ) + 1)) = (z : K) ^ (-(a : ℤ)) := by
      calc
        _ = (z : K) ^ ((1 : ℤ) + (-((a : ℤ) + 1))) := by
          simpa only [zpow_one] using (zpow_add₀ (Units.ne_zero z) 1 (-((a : ℤ) + 1))).symm
        _ = _ := by congr 1; omega
    rw [sub_mul]
    have hz' : (z : K) * ((x : K) ^ a * (z : K) ^ (-((a : ℤ) + 1))) =
        (x : K) ^ a * (z : K) ^ (-(a : ℤ)) := by
      calc
        _ = (x : K) ^ a * ((z : K) * (z : K) ^ (-((a : ℤ) + 1))) := by ring
        _ = _ := by rw [hz]
    rw [hz']
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    ring

abbrev DegreeChoice (a : Fin (n + 1) → ℕ) :=
  (i : Fin n) → ↥(Ico (a i.succ) (a i.castSucc))

theorem powerKernel_interval {l u : ℕ} (h : l ≤ u) (x z : Kˣ) :
    (∑ b : ↥(Ico l u), (x : K) ^ b.val * (z : K) ^ (-((b.val : ℤ) + 1))) =
      powerKernel u x z - powerKernel l x z := by
  rw [sum_coe_sort _ (fun b : ℕ => (x : K) ^ b * (z : K) ^ (-((b : ℤ) + 1))),
    sum_Ico_eq_sub _ h]
  rfl

theorem kernel_interval_det (a : Fin (n + 1) → ℕ)
    (ha : ∀ i : Fin n, a i.succ ≤ a i.castSucc) (x : Fin n → Kˣ) (z : Kˣ) :
    (bordered (fun i j => powerKernel (a i) (x j) z) (fun _ => 1)).det =
      ∑ b : DegreeChoice a,
        (∏ i, (z : K) ^ (-(((b i).val : ℤ) + 1))) *
          (Matrix.of (fun i j => (x j : K) ^ (b i).val)).det := by
  rw [bordered_ones_det]
  let g (i : Fin n) (b : ↥(Ico (a i.succ) (a i.castSucc))) : Fin n → K :=
    fun j => (z : K) ^ (-((b.val : ℤ) + 1)) * (x j : K) ^ b.val
  have hrows : (fun i => ∑ b, g i b) =
      Matrix.of (fun i j : Fin n => powerKernel (a i.castSucc) (x j) z -
        powerKernel (a i.succ) (x j) z) := by
    ext i j
    rw [Finset.sum_apply]
    simpa only [g, Matrix.of_apply, mul_comm] using powerKernel_interval (ha i) (x j) z
  have hsum := Matrix.detRowAlternating.toMultilinearMap.map_sum g
  rw [hrows] at hsum
  calc
    _ = ∑ b : DegreeChoice a, (Matrix.of (fun i => g i (b i))).det := hsum
    _ = _ := by
      apply sum_congr rfl
      intro b _
      exact Matrix.det_mul_column _ _

theorem power_alternant_branching (a : Fin (n + 1) → ℕ)
    (ha : ∀ i : Fin n, a i.succ ≤ a i.castSucc) (x : Fin n → Kˣ) (z : Kˣ) :
    (bordered (fun i j => (x j : K) ^ a i) (fun i => (z : K) ^ a i)).det =
      (∏ j, ((x j : K) - (z : K))) *
        ∑ b : DegreeChoice a,
          (z : K) ^ ((∑ i, (a i : ℤ)) - (∑ i, ((b i).val : ℤ)) - n) *
            (Matrix.of (fun i j => (x j : K) ^ (b i).val)).det := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    bordered (fun i j => (x j : K) ^ a i * (z : K) ^ (-(a i : ℤ))) (fun _ => 1)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    bordered (fun i j => powerKernel (a i) (x j) z) (fun _ => 1)
  let c : Fin (n + 1) → K := Fin.snoc (fun _ => 1) 0
  let v : Fin (n + 1) → K := Fin.snoc (fun j => (x j : K) - (z : K)) 1
  have hA : A.det = (∏ j, ((x j : K) - (z : K))) * B.det := by
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j => v j * B i j
    have hAC : A.det = C.det := by
      apply BaileyKeating.TypeC.det_eq_of_column_add_const c (Fin.last n)
      · exact Fin.snoc_last _ _
      · intro i j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [A, C, B, c, v, bordered_last, Fin.snoc_last, one_mul, zero_mul, add_zero]
        · simp only [A, C, B, c, v, bordered_castSucc, bordered_last,
            Fin.snoc_castSucc, Fin.snoc_last, powerKernel_difference, one_mul]
          ring
    rw [hAC, show C.det = (∏ j, v j) * B.det from Matrix.det_mul_row _ _]
    simp only [v, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  have hscale : (bordered (fun i j => (x j : K) ^ a i)
      (fun i => (z : K) ^ a i)).det = (∏ i, (z : K) ^ a i) * A.det := by
    have he : bordered (fun i j => (x j : K) ^ a i) (fun i => (z : K) ^ a i) =
        Matrix.of (fun i j => (z : K) ^ a i * A i j) := by
      ext i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [A, bordered_last, Matrix.of_apply, mul_one]
      · simp only [A, bordered_castSucc, Matrix.of_apply]
        have hc : (z : K) ^ a i * (z : K) ^ (-(a i : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (Units.ne_zero z), add_neg_cancel, zpow_zero]
        calc
          _ = (x j : K) ^ a i * ((z : K) ^ a i * (z : K) ^ (-(a i : ℤ))) := by rw [hc, mul_one]
          _ = _ := by ring
    rw [he, Matrix.det_mul_column]
  rw [hscale, hA, kernel_interval_det a ha x z]
  rw [mul_left_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [← mul_assoc]
  congr 1
  simp only [← zpow_natCast]
  rw [BaileyKeating.TypeC.prod_zpow_eq_sum, BaileyKeating.TypeC.prod_zpow_eq_sum,
    ← zpow_add₀ (Units.ne_zero z)]
  congr 1
  rw [sum_neg_distrib, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

theorem degree_next_le (lam : Signature (n + 1) N) (i : Fin n) :
    degree lam i.succ ≤ degree lam i.castSucc := by
  have h := lam.property (Fin.castSucc_le_succ i)
  have hi := i.isLt
  unfold degree
  simp only [Fin.val_succ, Fin.val_castSucc] at *
  omega

namespace DegreeChoice
variable (lam : Signature (n + 1) N) (b : DegreeChoice (degree lam))

theorem lower_shift (i : Fin n) : n - 1 - i.val ≤ (b i).val := by
  have hb := (mem_Ico.mp (b i).property).1
  unfold degree at hb
  simp only [Fin.val_succ] at hb
  have hi := i.isLt
  omega

def signature : Signature n N := by
  refine ⟨fun i => ⟨(b i).val - (n - 1 - i.val), ?_⟩, ?_⟩
  · have hb := (mem_Ico.mp (b i).property).2
    have hn := (lam.val i.castSucc).isLt
    have hi := i.isLt
    unfold degree at hb
    simp only [Fin.val_castSucc] at hb
    omega
  · cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      have hl := (mem_Ico.mp (b i.castSucc).property).1
      have hu := (mem_Ico.mp (b i.succ).property).2
      simp only [Fin.succ_castSucc] at hl
      unfold degree at hl hu
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      change (b i.succ).val - (n + 1 - 1 - i.succ.val) ≤
        (b i.castSucc).val - (n + 1 - 1 - i.castSucc.val)
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hi := i.isLt
      omega

def branch : Branch lam := by
  refine ⟨signature lam b, ?_⟩
  intro i
  have hl := (mem_Ico.mp (b i).property).1
  have hu := (mem_Ico.mp (b i).property).2
  have hi := i.isLt
  unfold degree at hl hu
  change (b i).val - (n - 1 - i.val) ≤ (lam.val i.castSucc).val ∧
    (lam.val i.succ).val ≤ (b i).val - (n - 1 - i.val)
  simp only [Fin.val_castSucc, Fin.val_succ] at hl hu
  omega
end DegreeChoice

namespace Branch
variable {lam : Signature (n + 1) N} (b : Branch lam)

def degreeChoice : DegreeChoice (degree lam) := fun i =>
  ⟨degree b.val i, by
    apply mem_Ico.mpr
    have hb := b.property i
    have hi := i.isLt
    unfold degree
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega⟩

@[simp] theorem degreeChoice_val (i : Fin n) :
    (b.degreeChoice i).val = degree b.val i := rfl
end Branch

def degreeChoiceEquiv (lam : Signature (n + 1) N) : Branch lam ≃ DegreeChoice (degree lam) where
  toFun := Branch.degreeChoice
  invFun := DegreeChoice.branch lam
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    change degree b.val i - (n - 1 - i.val) = (b.val.val i).val
    unfold degree
    exact Nat.add_sub_cancel _ _
  right_inv b := by
    funext i
    apply Subtype.ext
    change degree (DegreeChoice.signature lam b) i = (b i).val
    unfold degree DegreeChoice.signature
    dsimp only
    exact Nat.sub_add_cancel (DegreeChoice.lower_shift lam b i)

theorem rho_sum_succ (n : ℕ) :
    (∑ i : Fin (n + 1), ((n + 1 - 1 - i.val : ℕ) : ℤ)) =
      (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℤ)) + n := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
  have he (i : Fin n) : n - (i.val + 1) = n - 1 - i.val := by omega
  simp only [he]
  ring

theorem degree_sum {n N : ℕ} (lam : Signature n N) :
    (∑ i, (degree lam i : ℤ)) = (size lam : ℤ) + ∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℤ) := by
  simp only [degree, Nat.cast_add, sum_add_distrib, size, Nat.cast_sum]

theorem degree_branch_exponent (lam : Signature (n + 1) N) (b : Branch lam) :
    (∑ i, (degree lam i : ℤ)) - (∑ i, ((b.degreeChoice i).val : ℤ)) - n =
      (size lam : ℤ) - (size b.val : ℤ) := by
  simp only [Branch.degreeChoice_val, degree_sum, rho_sum_succ]
  ring

theorem alternant_branching (lam : Signature (n + 1) N) (x : Fin n → Kˣ) (z : Kˣ) :
    alternant lam (Fin.snoc x z) =
      (∏ j, ((x j : K) - (z : K))) *
        ∑ b : Branch lam, (z : K) ^ ((size lam : ℤ) - (size b.val : ℤ)) *
          alternant b.val x := by
  have he : Matrix.of (fun (i j : Fin (n + 1)) => ((Fin.snoc (α := fun _ => Kˣ) x z j) : K) ^ degree lam i) =
      bordered (fun i j => (x j : K) ^ degree lam i) (fun i => (z : K) ^ degree lam i) := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Matrix.of_apply, Fin.snoc_last, bordered_last]
    · simp only [Matrix.of_apply, Fin.snoc_castSucc, bordered_castSucc]
  unfold alternant
  rw [he, power_alternant_branching _ (degree_next_le lam) x z]
  congr 1
  symm
  apply Fintype.sum_equiv (degreeChoiceEquiv lam)
  intro b
  change _ = (z : K) ^ ((∑ i, (degree lam i : ℤ)) - (∑ i, ((b.degreeChoice i).val : ℤ)) - n) *
    (Matrix.of (fun i j => (x j : K) ^ degree b.val i)).det
  rw [degree_branch_exponent]

end EhrhartPoly.Unitary.Schur
