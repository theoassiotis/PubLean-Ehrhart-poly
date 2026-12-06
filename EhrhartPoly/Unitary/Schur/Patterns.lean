import EhrhartPoly.SpAnalyticPort.RectanglePartitions

/-! # Ordinary Gelfand--Tsetlin patterns

Internal Type-A pattern coordinates are zero based: grid row `r` has `r+1`
entries. The top row of rank `n` is row `n-1`. Signatures are bounded by `N`.
-/

set_option autoImplicit false
noncomputable section

namespace EhrhartPoly.Unitary.Schur
open Finset

abbrev Signature (n N : ℕ) := BaileyKeating.TypeC.RectanglePartition n N
abbrev Grid := ℕ → ℕ → ℕ

structure TopPattern {n N : ℕ} (lam : Signature n N) (x : Grid) : Prop where
  padding : ∀ r j, ¬(r < n ∧ j ≤ r) → x r j = 0
  up : ∀ r j, r + 1 < n → j ≤ r → x r j ≤ x (r + 1) j
  down : ∀ r j, r + 1 < n → j ≤ r → x (r + 1) (j + 1) ≤ x r j
  top : ∀ j : Fin n, x (n - 1) j.val = (lam.val j).val

abbrev Pattern {n N : ℕ} (lam : Signature n N) := {x : Grid // TopPattern lam x}

namespace TopPattern
variable {n N : ℕ} {lam : Signature n N} {x : Grid} (h : TopPattern lam x)

include h

theorem le_bound {r j : ℕ} (hr : r < n) (hj : j ≤ r) : x r j ≤ N := by
  have aux : ∀ d r j, r + d + 1 = n → j ≤ r → x r j ≤ N := by
    intro d
    induction d with
    | zero =>
      intro r j he hj
      have er : r = n - 1 := by omega
      rw [er, h.top ⟨j, by omega⟩]
      exact Nat.le_of_lt_succ (lam.val ⟨j, by omega⟩).isLt
    | succ d ih =>
      intro r j he hj
      exact (h.up r j (by omega) hj).trans (ih (r + 1) j (by omega) (by omega))
  exact aux (n - r - 1) r j (by omega) hj

theorem bound (r j : ℕ) : x r j ≤ N := by
  by_cases hc : r < n ∧ j ≤ r
  · exact h.le_bound hc.1 hc.2
  · rw [h.padding r j hc]
    exact Nat.zero_le _

theorem row_decreasing {r j : ℕ} (hr : r < n) (hj : j + 1 ≤ r) :
    x r (j + 1) ≤ x r j := by
  by_cases ht : r + 1 < n
  · exact (h.up r (j + 1) ht hj).trans (h.down r j ht (by omega))
  · have er : r = n - 1 := by omega
    rw [er, h.top ⟨j + 1, by omega⟩, h.top ⟨j, by omega⟩]
    exact lam.property (by change j ≤ j + 1; omega)

theorem row_antitone {r l : ℕ} (hr : r < n) (hl : l ≤ r + 1) :
    Antitone (fun j : Fin l => x r j.val) := by
  cases l with
  | zero => exact fun i => Fin.elim0 i
  | succ l =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    exact h.row_decreasing hr (by have := i.isLt; omega)
end TopPattern

instance pattern_finite {n N : ℕ} (lam : Signature n N) : Finite (Pattern lam) := by
  let encode : Pattern lam → Fin n → Fin n → Fin (N + 1) :=
    fun p r j => ⟨p.val r.val j.val, Nat.lt_succ_of_le (p.property.bound _ _)⟩
  apply Finite.of_injective encode
  intro a b hab
  apply Subtype.ext
  funext r j
  by_cases hc : r < n ∧ j ≤ r
  · exact congrArg Fin.val (congrFun (congrFun hab ⟨r, hc.1⟩) ⟨j, by omega⟩)
  · rw [a.property.padding _ _ hc, b.property.padding _ _ hc]

noncomputable instance pattern_fintype {n N : ℕ} (lam : Signature n N) :
    Fintype (Pattern lam) := Fintype.ofFinite _

/-- Ordinary horizontal-strip branching; both inequalities include equality. -/
def Interlaces {n N : ℕ} (mu : Signature n N) (lam : Signature (n + 1) N) : Prop :=
  ∀ j : Fin n, (mu.val j).val ≤ (lam.val j.castSucc).val ∧
    (lam.val j.succ).val ≤ (mu.val j).val

abbrev Branch {n N : ℕ} (lam : Signature (n + 1) N) :=
  {mu : Signature n N // Interlaces mu lam}

noncomputable instance branch_fintype {n N : ℕ} (lam : Signature (n + 1) N) :
    Fintype (Branch lam) := Fintype.ofFinite _

/-- Number of boxes in the source row. -/
def size {n N : ℕ} (lam : Signature n N) : ℕ := ∑ j, (lam.val j).val

def rowSum (x : Grid) (r : ℕ) : ℕ := ∑ j ∈ range r, x (r - 1) j

/-- The multiplicity of zero-based label `j`. -/
def weight (x : Grid) (j : ℕ) : ℤ := (rowSum x (j + 1) : ℤ) - (rowSum x j : ℤ)

def patternMonomial {K : Type*} [Field K] {n N : ℕ} {lam : Signature n N}
    (p : Pattern lam) (x : Fin n → Kˣ) : K := ∏ j, (x j : K) ^ weight p.val j.val

def gtSchur {K : Type*} [Field K] {n N : ℕ} (lam : Signature n N)
    (x : Fin n → Kˣ) : K := ∑ p : Pattern lam, patternMonomial p x

end EhrhartPoly.Unitary.Schur
