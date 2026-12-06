import EhrhartPoly.Unitary.Schur.Patterns

/-! # Ordinary branching of the literal pattern sum -/
set_option autoImplicit false
noncomputable section
namespace EhrhartPoly.Unitary.Schur
open Finset

variable {n N : ℕ}

def trimGrid (n : ℕ) (x : Grid) : Grid := fun r j => if r < n then x r j else 0

def signatureRow {l N : ℕ} (a : Signature l N) (j : ℕ) : ℕ :=
  if hj : j < l then (a.val ⟨j, hj⟩).val else 0

theorem signatureRow_eq {l N : ℕ} (a : Signature l N) {j : ℕ} (hj : j < l) :
    signatureRow a j = (a.val ⟨j, hj⟩).val := dite_eq_left hj

namespace Pattern
variable {lam : Signature (n + 1) N} (p : Pattern lam)

def previousRow : Signature n N :=
  ⟨fun j => ⟨p.val (n - 1) j.val, Nat.lt_succ_of_le (p.property.bound _ _)⟩,
    by
      cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n => exact p.property.row_antitone (by omega) (by omega)⟩

def lastBranch : Branch lam := by
  refine ⟨p.previousRow, ?_⟩
  intro j
  have hn : n - 1 + 1 = n := by have := j.isLt; omega
  have hu := p.property.up (n - 1) j.val (by omega) (by have := j.isLt; omega)
  have hd := p.property.down (n - 1) j.val (by omega) (by have := j.isLt; omega)
  rw [hn] at hu hd
  change p.val (n - 1) j.val ≤ (lam.val j.castSucc).val ∧
    (lam.val j.succ).val ≤ p.val (n - 1) j.val
  have ht₁ := p.property.top j.castSucc
  have ht₂ := p.property.top j.succ
  simpa only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_succ] using
    And.intro (hu.trans_eq ht₁) (ht₂.symm.trans_le hd)

def trim : Pattern p.lastBranch.val := by
  refine ⟨trimGrid n p.val, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro r j hc
    by_cases hr : r < n
    · rw [trimGrid, ite_eq_left hr]
      exact p.property.padding _ _ (by omega)
    · exact ite_eq_right hr
  · intro r j hr hj
    simp only [trimGrid, ite_eq_left (show r < n by omega), ite_eq_left hr]
    exact p.property.up r j (by omega) hj
  · intro r j hr hj
    simp only [trimGrid, ite_eq_left (show r < n by omega), ite_eq_left hr]
    exact p.property.down r j (by omega) hj
  · intro j
    rw [trimGrid, ite_eq_left (by have := j.isLt; omega)]
    rfl
end Pattern

def joinGrid {lam : Signature (n + 1) N} (b : Branch lam) (p : Pattern b.val) : Grid :=
  fun r j => if r < n then p.val r j else if r = n then signatureRow lam j else 0

namespace Branch
variable {lam : Signature (n + 1) N} (b : Branch lam) (p : Pattern b.val)

theorem joinGrid_low {r j : ℕ} (hr : r < n) : joinGrid b p r j = p.val r j := ite_eq_left hr

@[simp] theorem joinGrid_top (j : ℕ) : joinGrid b p n j = signatureRow lam j := by
  simp only [joinGrid, lt_self_iff_false, ite_false, ite_true]

theorem joinGrid_out {r j : ℕ} (hr : n + 1 ≤ r) : joinGrid b p r j = 0 := by
  simp only [joinGrid, ite_eq_right (show ¬r < n by omega), ite_eq_right (show r ≠ n by omega)]

def join : Pattern lam := by
  refine ⟨joinGrid b p, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro r j hc
    by_cases hr : r < n
    · rw [b.joinGrid_low p hr]
      exact p.property.padding _ _ (by omega)
    · by_cases he : r = n
      · subst r
        rw [b.joinGrid_top p, signatureRow, dite_eq_right (by omega)]
      · exact b.joinGrid_out p (by omega)
  · intro r j hr hj
    by_cases hl : r + 1 < n
    · rw [b.joinGrid_low p (show r < n by omega), b.joinGrid_low p hl]
      exact p.property.up r j hl hj
    · have he : r + 1 = n := by omega
      have er : r = n - 1 := by omega
      rw [b.joinGrid_low p (show r < n by omega), he, b.joinGrid_top p,
        signatureRow_eq _ (show j < n + 1 by omega)]
      have ht := p.property.top ⟨j, by omega⟩
      change p.val (n - 1) j = _ at ht
      simp only [er, ht]
      exact (b.property ⟨j, by omega⟩).1
  · intro r j hr hj
    by_cases hl : r + 1 < n
    · rw [b.joinGrid_low p hl, b.joinGrid_low p (show r < n by omega)]
      exact p.property.down r j hl hj
    · have he : r + 1 = n := by omega
      have er : r = n - 1 := by omega
      rw [he, b.joinGrid_top p, b.joinGrid_low p (show r < n by omega),
        signatureRow_eq _ (show j + 1 < n + 1 by omega)]
      have ht := p.property.top ⟨j, by omega⟩
      change p.val (n - 1) j = _ at ht
      simp only [er, ht]
      exact (b.property ⟨j, by omega⟩).2
  · intro j
    rw [Nat.add_sub_cancel, b.joinGrid_top p, signatureRow_eq _ j.isLt]

@[simp] theorem lastBranch_join : (b.join p).lastBranch = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  apply Fin.ext
  change joinGrid b p (n - 1) j.val = (b.val.val j).val
  rw [b.joinGrid_low p (by have := j.isLt; omega), p.property.top j]

theorem trim_join_val : (b.join p).trim.val = p.val := by
  funext r j
  change trimGrid n (joinGrid b p) r j = p.val r j
  by_cases hr : r < n
  · rw [trimGrid, ite_eq_left hr, b.joinGrid_low p hr]
  · rw [trimGrid, ite_eq_right hr, p.property.padding r j (by omega)]
end Branch

namespace Pattern
variable {lam : Signature (n + 1) N} (p : Pattern lam)

theorem signatureRow_top (j : ℕ) : signatureRow lam j = p.val n j := by
  by_cases hj : j < n + 1
  · rw [signatureRow_eq _ hj]
    exact (p.property.top ⟨j, hj⟩).symm
  · rw [signatureRow, dite_eq_right hj, p.property.padding _ _ (by omega)]

theorem join_lastBranch_trim : p.lastBranch.join p.trim = p := by
  apply Subtype.ext
  funext r j
  by_cases hr : r < n
  · change joinGrid p.lastBranch p.trim r j = p.val r j
    rw [Branch.joinGrid_low _ _ hr]
    exact ite_eq_left hr
  · by_cases he : r = n
    · subst r
      change joinGrid p.lastBranch p.trim n j = _
      rw [Branch.joinGrid_top]
      exact p.signatureRow_top j
    · change joinGrid p.lastBranch p.trim r j = _
      rw [Branch.joinGrid_out _ _ (by omega), p.property.padding _ _ (by omega)]
end Pattern

def branchingEquiv (lam : Signature (n + 1) N) :
    Pattern lam ≃ Σ b : Branch lam, Pattern b.val where
  toFun p := ⟨p.lastBranch, p.trim⟩
  invFun q := q.1.join q.2
  left_inv p := p.join_lastBranch_trim
  right_inv q := by
    obtain ⟨b, p⟩ := q
    apply Sigma.ext (b.lastBranch_join p)
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change TopPattern (b.join p).lastBranch.val x ↔ TopPattern b.val x
      rw [b.lastBranch_join p])).mpr
    exact b.trim_join_val p

theorem rowSum_trimGrid (n : ℕ) (x : Grid) {r : ℕ} (hr : r ≤ n) :
    rowSum (trimGrid n x) r = rowSum x r := by
  by_cases hz : r = 0
  · subst r; simp only [rowSum, range_zero, sum_empty]
  · unfold rowSum
    apply sum_congr rfl
    intro j _
    rw [trimGrid, ite_eq_left (show r - 1 < n by omega)]

namespace Pattern
variable {lam : Signature (n + 1) N} (p : Pattern lam)

theorem rowSum_top {n N : ℕ} {lam : Signature n N} (p : Pattern lam) :
    rowSum p.val n = size lam := by
  unfold rowSum size
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  exact p.property.top j

theorem rowSum_previous : rowSum p.val n = size p.lastBranch.val := by
  rw [← rowSum_trimGrid n p.val (le_refl _)]
  exact p.trim.rowSum_top

theorem weight_trim {j : ℕ} (hj : j < n) : weight p.trim.val j = weight p.val j := by
  change (rowSum (trimGrid n p.val) (j + 1) : ℤ) - (rowSum (trimGrid n p.val) j : ℤ) = _
  rw [rowSum_trimGrid _ _ (by omega), rowSum_trimGrid _ _ (by omega)]
  rfl

theorem weight_last : weight p.val n = (size lam : ℤ) - (size p.lastBranch.val : ℤ) := by
  unfold weight
  rw [p.rowSum_top, p.rowSum_previous]

variable {K : Type*} [Field K]

theorem patternMonomial_split (x : Fin (n + 1) → Kˣ) :
    patternMonomial p x =
      patternMonomial p.trim (fun j => x j.castSucc) *
        (x (Fin.last n) : K) ^ ((size lam : ℤ) - (size p.lastBranch.val : ℤ)) := by
  unfold patternMonomial
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, p.weight_last]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [p.weight_trim j.isLt]
end Pattern

variable {K : Type*} [Field K]

theorem gtSchur_branching (lam : Signature (n + 1) N) (x : Fin (n + 1) → Kˣ) :
    gtSchur lam x =
      ∑ b : Branch lam, gtSchur b.val (fun j => x j.castSucc) *
        (x (Fin.last n) : K) ^ ((size lam : ℤ) - (size b.val : ℤ)) := by
  calc
    gtSchur lam x = ∑ q : (Σ b : Branch lam, Pattern b.val),
        patternMonomial q.2 (fun j => x j.castSucc) *
          (x (Fin.last n) : K) ^ ((size lam : ℤ) - (size q.1.val : ℤ)) := by
      apply Fintype.sum_equiv (branchingEquiv lam)
      intro p
      exact p.patternMonomial_split x
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro b _
      unfold gtSchur
      rw [sum_mul]

def emptyPattern {N : ℕ} (lam : Signature 0 N) : Pattern lam :=
  ⟨fun _ _ => 0, ⟨fun _ _ _ => rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
    fun j => Fin.elim0 j⟩⟩

instance pattern_zero_unique {N : ℕ} (lam : Signature 0 N) : Unique (Pattern lam) where
  default := emptyPattern lam
  uniq p := by
    apply Subtype.ext
    funext r j
    exact p.property.padding _ _ (by omega)

theorem gtSchur_zero {N : ℕ} (lam : Signature 0 N) (x : Fin 0 → Kˣ) : gtSchur lam x = 1 := by
  simp only [gtSchur, patternMonomial, Fin.prod_univ_zero, sum_const, card_univ,
    Fintype.card_unique, Nat.cast_one, one_smul]

end EhrhartPoly.Unitary.Schur
