import EhrhartPoly.EhrhartPort.LexicographicRayIndependence

/-! # Optimal supports and their generated simplicial cones

Minimality transfers from a positive-support witness to every nonnegative
combination of the same rays. This is the common-face mechanism of the
lexicographic triangulation.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset
variable {κ : Type*} {n : ℕ}

theorem lex_minimum_transfer (v : Fin n → κ → ℝ) (c a : Fin n → ℝ)
    (hc : 0 ≤ c) (hsupport : ∀ i, c i=0 → a i=0)
    (hmin : ∀ b ∈ rayCoefficientFiber v (rayFamilyLinearMap v c), ¬ finLexLess b c) :
    ∀ b ∈ rayCoefficientFiber v (rayFamilyLinearMap v a), ¬ finLexLess b a := by
  obtain ⟨ε,hε,_,hca⟩ := nonnegative_two_sided_perturbation c a hc hsupport
  intro b hb hba
  let z := c-ε • a+ε • b
  have hz : z ∈ rayCoefficientFiber v (rayFamilyLinearMap v c) := by
    refine ⟨fun i => add_nonneg (hca i) (mul_nonneg hε.le (hb.1 i)),?_⟩
    change rayFamilyLinearMap v (c-ε • a+ε • b)=rayFamilyLinearMap v c
    rw [map_add,map_sub,map_smul,map_smul,hb.2]
    module
  apply hmin z hz
  obtain ⟨j,hj,hlt⟩ := hba
  refine ⟨j,fun i hi => ?_,?_⟩
  · change c i-ε*a i+ε*b i=c i
    rw [hj i hi]
    ring
  · change c j-ε*a j+ε*b j<c j
    have he := mul_lt_mul_of_pos_left hlt hε
    linarith only [he]

def rayZeroExtension (S : Finset (Fin n)) (c : S → ℝ) : Fin n → ℝ :=
  fun i => if hi : i ∈ S then c ⟨i,hi⟩ else 0

theorem rayZeroExtension_nonneg (S : Finset (Fin n)) (c : S → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ rayZeroExtension S c := by
  intro i
  by_cases hi : i ∈ S
  · simpa only [rayZeroExtension,dif_pos hi,Pi.zero_apply] using hc ⟨i,hi⟩
  · simp only [rayZeroExtension,dif_neg hi,Pi.zero_apply,le_refl]

theorem rayFamilyLinearMap_zeroExtension (v : Fin n → κ → ℝ) (S : Finset (Fin n)) (c : S → ℝ) :
    rayFamilyLinearMap v (rayZeroExtension S c) = ∑ i : S, c i • v i.val := by
  rw [rayFamilyLinearMap_apply]
  have he (j : Fin n) : rayZeroExtension S c j • v j =
      if hj : j ∈ S then c ⟨j,hj⟩ • v j else 0 := by
    by_cases hj : j ∈ S
    · simp only [rayZeroExtension,dif_pos hj]
    · simp only [rayZeroExtension,dif_neg hj,zero_smul]
  simp_rw [he]
  refine (sum_subtype_extend_zero (fun j : Fin n => j ∈ S)
    (fun j => c j • v j.val)).trans ?_
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_univ]
  · intro i _
    rfl

def supportRayCone (v : Fin n → κ → ℝ) (S : Finset (Fin n)) : PointedCone ℝ (κ → ℝ) :=
  finiteRayCone (fun i : S => v i.val)

theorem mem_supportRayCone_iff (v : Fin n → κ → ℝ) (S : Finset (Fin n)) (x : κ → ℝ) :
    x ∈ supportRayCone v S ↔ ∃ c : Fin n → ℝ,
      c ∈ rayCoefficientFiber v x ∧ (∀ i ∉ S, c i=0) := by
  classical
  rw [supportRayCone,mem_finiteRayCone_iff]
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨rayZeroExtension S c,⟨rayZeroExtension_nonneg S c hc,?_⟩,?_⟩
    · rw [rayFamilyLinearMap_zeroExtension,he]
    · intro i hi
      exact dif_neg hi
  · rintro ⟨c,hc,hout⟩
    refine ⟨(fun i : S => c i.val),(fun i => hc.1 i.val),?_⟩
    have he : rayZeroExtension S (fun i : S => c i.val)=c := by
      funext i
      by_cases hi : i ∈ S
      · exact dif_pos hi
      · exact (dif_neg hi).trans (hout i hi).symm
    have hsum := rayFamilyLinearMap_zeroExtension v S (fun i : S => c i.val)
    rw [he,hc.2] at hsum
    exact hsum.symm

theorem supportRayCone_mono (v : Fin n → κ → ℝ) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    supportRayCone v S ≤ supportRayCone v T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨⟨i.val,hST i.property⟩,rfl⟩

def admissibleRaySupport (v : Fin n → κ → ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → ℝ, 0 ≤ c ∧ (∀ i, 0 < c i ↔ i ∈ S) ∧
    ∀ b ∈ rayCoefficientFiber v (rayFamilyLinearMap v c), ¬ finLexLess b c

theorem admissibleRaySupport_independent (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : admissibleRaySupport v S) : LinearIndependent ℝ (fun i : S => v i.val) := by
  obtain ⟨c,hc,hpos,hmin⟩ := hS
  have hli := lex_minimum_positive_support_independent v c hc hmin
  let e : S → {i : Fin n // 0 < c i} := fun i => ⟨i.val,(hpos i.val).mpr i.property⟩
  have he : Function.Injective e := fun a b hab =>
    Subtype.ext (congrArg (fun j : {i : Fin n // 0 < c i} => j.val) hab)
  exact hli.comp e he

theorem admissibleRaySupport_minimum (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : admissibleRaySupport v S) (x : κ → ℝ) (hx : x ∈ supportRayCone v S) :
    ∃ c : Fin n → ℝ, c ∈ rayCoefficientFiber v x ∧ (∀ i ∉ S, c i=0) ∧
      ∀ b ∈ rayCoefficientFiber v x, ¬ finLexLess b c := by
  obtain ⟨a,ha,hpos,hmin⟩ := hS
  obtain ⟨c,hc,hout⟩ := (mem_supportRayCone_iff v S x).mp hx
  have hs : ∀ i, a i=0 → c i=0 := by
    intro i hi
    apply hout
    intro hmem
    exact (ne_of_gt ((hpos i).mpr hmem)) hi
  have hm := lex_minimum_transfer v a c ha hs hmin
  rw [hc.2] at hm
  exact ⟨c,hc,hout,hm⟩

theorem admissibleRaySupport_subset (v : Fin n → κ → ℝ) {S T : Finset (Fin n)}
    (hS : admissibleRaySupport v S) (hTS : T ⊆ S) : admissibleRaySupport v T := by
  classical
  obtain ⟨c,hc,hpos,hmin⟩ := hS
  let a : Fin n → ℝ := fun i => if i ∈ T then 1 else 0
  have ha : 0 ≤ a := by intro i; dsimp only [a]; split_ifs <;> norm_num
  have hpa : ∀ i, 0 < a i ↔ i ∈ T := by intro i; simp only [a]; split_ifs <;> simp_all
  have hs : ∀ i, c i=0 → a i=0 := by
    intro i hi
    have hnot : i ∉ T := fun hmem => (ne_of_gt ((hpos i).mpr (hTS hmem))) hi
    exact if_neg hnot
  exact ⟨a,ha,hpa,lex_minimum_transfer v c a hc hs hmin⟩

theorem admissibleRaySupport_cone_inter (v : Fin n → κ → ℝ) (S T : Finset (Fin n))
    (hS : admissibleRaySupport v S) (hT : admissibleRaySupport v T) :
    supportRayCone v S ⊓ supportRayCone v T = supportRayCone v (S ∩ T) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c,hc,hcS,hminc⟩ := admissibleRaySupport_minimum v S hS x hx.1
    obtain ⟨a,ha,haT,hmina⟩ := admissibleRaySupport_minimum v T hT x hx.2
    have hca : c=a := finLex_eq_of_not_lt c a (hmina c hc) (hminc a ha)
    apply (mem_supportRayCone_iff v (S ∩ T) x).mpr
    refine ⟨c,hc,fun i hi => ?_⟩
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := fun h => hi (Finset.mem_inter.mpr ⟨hiS,h⟩)
      rw [hca]
      exact haT i hiT
    · exact hcS i hiS
  · exact le_inf (supportRayCone_mono v Finset.inter_subset_left)
      (supportRayCone_mono v Finset.inter_subset_right)

end BaileyKeating.Ehrhart
