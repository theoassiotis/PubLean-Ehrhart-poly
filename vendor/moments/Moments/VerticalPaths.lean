import Moments.HaarPieri

namespace Moments.PolynomialCharacters
open Finset
noncomputable section
variable {q L : ℕ}

/-- The shape after the first r vertical strips; indices start at zero. -/
def prefixShape (s : Fin L → Finset (Fin q)) (r : ℕ) : Fin q → ℕ :=
  fun a => ∑ j : Fin L, if j.val<r then Partition.indic (s j) a else 0

@[simp] theorem prefixShape_zero (s : Fin L → Finset (Fin q)) : prefixShape s 0=0 := by
  funext a; simp [prefixShape]

@[simp] theorem prefixShape_nil (r : ℕ) :
    prefixShape (Fin.elim0 : Fin 0 → Finset (Fin q)) r=0 := by
  funext a; simp [prefixShape]

 theorem prefixShape_cons (S : Finset (Fin q)) (s : Fin L → Finset (Fin q)) (r : ℕ) :
    prefixShape (Fin.cons S s) (r+1)=Partition.indic S+prefixShape s r := by
  funext a
  simp [prefixShape,Fin.sum_univ_succ,Nat.succ_lt_succ_iff]

/-- A path is defined by its strips, with every prefix a partition and the specified endpoint. -/
def VerticalPath (p t : Fin q → ℕ) (L : ℕ) :=
  {s : Fin L → Finset (Fin q) //
    (∀ r, r≤L → Antitone (p+prefixShape s r)) ∧ p+prefixShape s L=t}

instance (p t : Fin q → ℕ) (L : ℕ) : Fintype (VerticalPath p t L) :=
  by unfold VerticalPath; exact Fintype.ofFinite _

 theorem VerticalPath.antitone {p t : Fin q → ℕ} (s : VerticalPath p t L) : Antitone p := by
  simpa using s.property.1 0 (Nat.zero_le L)

 theorem VerticalPath.no_path {p t : Fin q → ℕ} (hp : ¬Antitone p) :
    IsEmpty (VerticalPath p t L) := ⟨fun s => hp s.antitone⟩

/-- Removing the first strip retains all the partition and endpoint conditions. -/
def VerticalPath.tail {p t : Fin q → ℕ} (s : VerticalPath p t (L+1)) :
    VerticalPath (p+Partition.indic (s.val 0)) t L := by
  refine ⟨fun j => s.val j.succ, ?_, ?_⟩
  · intro r hr
    have h := s.property.1 (r+1) (by omega)
    have he : s.val=Fin.cons (s.val 0) (fun j => s.val j.succ) := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    rw [he,prefixShape_cons,← add_assoc] at h
    exact h
  · have h := s.property.2
    have he : s.val=Fin.cons (s.val 0) (fun j => s.val j.succ) := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    rw [he,prefixShape_cons,← add_assoc] at h
    exact h

/-- Prepending a strip; partition validity at time zero is the only extra condition. -/
def VerticalPath.cons {p t : Fin q → ℕ} (hp : Antitone p) (S : Finset (Fin q))
    (s : VerticalPath (p+Partition.indic S) t L) : VerticalPath p t (L+1) := by
  refine ⟨Fin.cons S s.val, ?_, ?_⟩
  · intro r hr
    cases r with
    | zero => simpa using hp
    | succ r => simpa only [prefixShape_cons,← add_assoc] using s.property.1 r (by omega)
  · simpa only [prefixShape_cons,← add_assoc] using s.property.2

/-- Exact head/tail decomposition, including prefixes which are not partitions. -/
def VerticalPath.consEquiv (p t : Fin q → ℕ) (hp : Antitone p) (L : ℕ) :
    VerticalPath p t (L+1) ≃ Σ S : Finset (Fin q), VerticalPath (p+Partition.indic S) t L where
  toFun s := ⟨s.val 0,s.tail⟩
  invFun s := VerticalPath.cons hp s.1 s.2
  left_inv s := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  right_inv s := by
    rcases s with ⟨S,s⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    rfl

/-- The empty path exists precisely when its initial and terminal shapes coincide. -/
def VerticalPath.nilEquiv (p t : Fin q → ℕ) (hp : Antitone p) :
    VerticalPath p t 0 ≃ PLift (p=t) where
  toFun s := ⟨by simpa [prefixShape] using s.property.2⟩
  invFun h := ⟨Fin.elim0, by intro r hr; simpa using hp,
    by simpa using h.down⟩
  left_inv s := Subtype.ext (funext (fun j => Fin.elim0 j))
  right_inv _ := rfl

/-- Each strip contributes its parameter to the power of the strip's size. -/
def pathWeight {p t : Fin q → ℕ} (xs : List ℂ) (s : VerticalPath p t xs.length) : ℂ :=
  ∏ j : Fin xs.length, xs.get j ^ (s.val j).card

 theorem pathWeight_cons {p t : Fin q → ℕ} (hp : Antitone p) (x : ℂ) (xs : List ℂ)
    (S : Finset (Fin q)) (s : VerticalPath (p+Partition.indic S) t xs.length) :
    pathWeight (x::xs) (VerticalPath.cons hp S s)=x^S.card*pathWeight xs s := by
  simp [pathWeight,VerticalPath.cons,Fin.prod_univ_succ]

/-- The recursive coefficient is a genuine finite sum over paths with the stated conditions. -/
theorem verticalCoefficient_eq_paths (p t : Fin q → ℕ) (xs : List ℂ) :
    verticalCoefficient p t xs=∑ s : VerticalPath p t xs.length, pathWeight xs s := by
  classical
  induction xs generalizing p with
  | nil =>
    by_cases hp : Antitone p
    · rw [verticalCoefficient,dif_pos hp]
      let e := VerticalPath.nilEquiv p t hp
      calc
        (if p=t then (1:ℂ) else 0) = ∑ h : PLift (p=t), pathWeight [] (e.symm h) := by
          by_cases he : p=t
          · subst t; simp [pathWeight]
          · letI : IsEmpty (PLift (p=t)) := ⟨fun h => he h.down⟩
            simp [he]
        _ = _ := e.symm.sum_comp _
    · letI := VerticalPath.no_path (t := t) (L := 0) hp
      simp [verticalCoefficient,hp]
  | cons x xs ih =>
    by_cases hp : Antitone p
    · rw [verticalCoefficient,dif_pos hp]
      let e := VerticalPath.consEquiv p t hp xs.length
      calc
        _ = ∑ z : (Σ S : Finset (Fin q), VerticalPath (p+Partition.indic S) t xs.length),
            pathWeight (x::xs) (e.symm z) := by
          rw [Fintype.sum_sigma]
          apply sum_congr rfl
          intro S hS
          change x^S.card*verticalCoefficient (p+Partition.indic S) t xs =
            ∑ s, pathWeight (x::xs) (VerticalPath.cons hp S s)
          simp only [pathWeight_cons]
          rw [ih,mul_sum]
        _ = _ := e.symm.sum_comp _
    · letI := VerticalPath.no_path (t := t) (L := xs.length+1) hp
      simp [verticalCoefficient,hp]

end
end Moments.PolynomialCharacters
