import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting nonnegative integer combinations of equally graded rays -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset

instance weakComposition_finite (d n : ℕ) :
    Finite {a : Fin (d+1) → ℕ // ∑ i, a i = n} := by
  classical
  exact Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin (d+1)) n)

theorem natCard_weak_compositions (d n : ℕ) :
    Nat.card {a : Fin (d+1) → ℕ // ∑ i, a i = n} = (d+n).choose d := by
  classical
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (d+1)) n),
    Nat.card_eq_fintype_card,Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  have he : d+1+n-1=d+n := by omega
  rw [he,Nat.choose_symm_add]

theorem weighted_composition_conditions {d h b N : ℕ}
    (a : Fin (d+1) → ℕ) (ha : b+h*(∑ i, a i)=N) :
    b ≤ N ∧ h ∣ N-b := by
  have he : N-b=h*(∑ i, a i) := by omega
  exact ⟨by omega,⟨∑ i, a i,he⟩⟩

theorem weighted_composition_eq_iff (d h b N : ℕ) (hh : 0 < h)
    (hp : b ≤ N ∧ h ∣ N-b) (a : Fin (d+1) → ℕ) :
    b+h*(∑ i, a i)=N ↔ (∑ i, a i)=(N-b)/h := by
  constructor
  · intro he
    have hdiv := congrArg (fun t => (t-b)/h) he
    simpa only [Nat.add_sub_cancel_left,Nat.mul_div_right _ hh] using hdiv
  · intro he
    rw [he,Nat.mul_div_cancel' hp.2,Nat.add_sub_of_le hp.1]

def weightedCompositionEquiv (d h b N : ℕ) (hh : 0 < h) (hp : b ≤ N ∧ h ∣ N-b) :
    {a : Fin (d+1) → ℕ // b+h*(∑ i, a i)=N} ≃
      {a : Fin (d+1) → ℕ // (∑ i, a i)=(N-b)/h} :=
  (Equiv.refl _).subtypeEquiv (weighted_composition_eq_iff d h b N hh hp)

theorem weightedComposition_finite (d h b N : ℕ) (hh : 0 < h) :
    Finite {a : Fin (d+1) → ℕ // b+h*(∑ i, a i)=N} := by
  by_cases hp : b ≤ N ∧ h ∣ N-b
  · exact Finite.of_equiv _ (weightedCompositionEquiv d h b N hh hp).symm
  · haveI : IsEmpty {a : Fin (d+1) → ℕ // b+h*(∑ i, a i)=N} :=
      ⟨fun a => hp (weighted_composition_conditions a.val a.property)⟩
    infer_instance

theorem natCard_weighted_compositions (d h b N : ℕ) (hh : 0 < h) :
    Nat.card {a : Fin (d+1) → ℕ // b+h*(∑ i, a i)=N} =
      if b ≤ N ∧ h ∣ N-b then (d+(N-b)/h).choose d else 0 := by
  by_cases hp : b ≤ N ∧ h ∣ N-b
  · rw [if_pos hp,Nat.card_congr (weightedCompositionEquiv d h b N hh hp),natCard_weak_compositions]
  · haveI : IsEmpty {a : Fin (d+1) → ℕ // b+h*(∑ i, a i)=N} :=
      ⟨fun a => hp (weighted_composition_conditions a.val a.property)⟩
    rw [if_neg hp,Nat.card_of_isEmpty]

end BaileyKeating.Ehrhart
