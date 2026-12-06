import EhrhartPoly.Geometry.FanInterior
import EhrhartPoly.Geometry.GenericFanDirection
import EhrhartPoly.Geometry.SimplicialReciprocity

set_option autoImplicit false

noncomputable section
namespace EhrhartPoly.Geometry
open BaileyKeating.Ehrhart Finset Set Polynomial
open scoped Topology
variable {κ : Type} [Fintype κ] {n : ℕ}

/-- The full-dimensional members of the finite lexicographic fan. -/
def IntegralFullFanSupport (v : Fin n → κ → ℤ) :=
  {S : Finset (Fin n) // S ∈ lexicographicFanSupports (fun i => castLatticeVector (v i)) ∧
    supportRaySpan (fun i => castLatticeVector (v i)) S = ⊤}

instance fullFanSupportFintype (v : Fin n → κ → ℤ) : Fintype (IntegralFullFanSupport v) := by
  classical
  unfold IntegralFullFanSupport
  infer_instance

theorem fullFanSupport_card (v : Fin n → κ → ℤ) (S : IntegralFullFanSupport v) :
    Fintype.card S.val = Fintype.card κ := by
  have hc := (supportRayEquiv (fun i => castLatticeVector (v i)) S.val
    S.property.1 S.property.2).finrank_eq
  simpa only [Module.finrank_fintype_fun_eq_card] using hc

/-- Index every full-dimensional fan cone by the common ambient rank. -/
def fullFanSupportIndexEquiv (v : Fin n → κ → ℤ) (height : κ) (S : IntegralFullFanSupport v) :
    Fin (Fintype.card κ - 1 + 1) ≃ S.val :=
  (finCongr ((Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨height⟩)).trans
    (fullFanSupport_card v S).symm)).trans (Fintype.equivFin S.val).symm

omit [Fintype κ] in
theorem supportOpenFacet_neg (v : Fin n → κ → ℝ) (S : Finset (Fin n))
    (hS : S ∈ lexicographicFanSupports v) (hspan : supportRaySpan v S=⊤)
    (y : κ → ℝ) (hcoords : ∀ i : S, (supportRayEquiv v S hS hspan).symm y i ≠ 0) :
    supportOpenFacet v S hS hspan (-y) = fun i => !(supportOpenFacet v S hS hspan y i) := by
  funext i
  simp only [supportOpenFacet,map_neg,Pi.neg_apply]
  by_cases hi : (supportRayEquiv v S hS hspan).symm y i < 0
  · simp only [hi,decide_true,Bool.not_true]
    exact decide_eq_false (by linarith)
  · have hp : 0 < (supportRayEquiv v S hS hspan).symm y i := by
      exact lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (hcoords i))
    simp only [hi,decide_false,Bool.not_false]
    exact decide_eq_true (by linarith)

omit [Fintype κ] in
theorem fan_generic_neg (v : Fin n → κ → ℝ) (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports v, supportRaySpan v S ≠ ⊤ → y ∉ supportRaySpan v S) :
    ∀ S ∈ lexicographicFanSupports v, supportRaySpan v S ≠ ⊤ → -y ∉ supportRaySpan v S := by
  intro S hS hspan hy
  exact hgeneric S hS hspan ((Submodule.neg_mem_iff _).mp hy)

omit [Fintype κ] in
/-- The entire cone is selected by a direction that belongs to it. -/
theorem directionalConePiece_of_mem (C : PointedCone ℝ (κ → ℝ)) (y : κ → ℝ) (hy : y ∈ C) :
    directionalConePiece C y = (C : Set (κ → ℝ)) := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx,1,zero_lt_one,by simpa only [one_smul] using C.add_mem hx hy⟩

/-- Ambient integer points selected by a perturbation direction. -/
def DirectionalConeLatticeSlice (v : Fin n → κ → ℤ) (y : κ → ℝ) (height : κ) (N : ℕ) :=
  {z : κ → ℤ // z height=(N:ℤ) ∧ castLatticeVector z ∈
    directionalConePiece (finiteRayCone (fun i=>castLatticeVector (v i))) y}

/-- Reindexed ray data for a full-dimensional fan member. -/
def fanSupportRayMatrix (v : Fin n → κ → ℤ) (height : κ) (S : IntegralFullFanSupport v) :
    Matrix κ (Fin (Fintype.card κ-1+1)) ℤ :=
  reindexedRayMatrix (integralSupportRayMatrix v S.val) (fullFanSupportIndexEquiv v height S)

def fanSupportOpenFacet (v : Fin n → κ → ℤ) (height : κ) (S : IntegralFullFanSupport v)
    (y : κ → ℝ) : Fin (Fintype.card κ-1+1) → Bool :=
  fun i => supportOpenFacet (fun i=>castLatticeVector (v i)) S.val S.property.1 S.property.2 y
    (fullFanSupportIndexEquiv v height S i)

def fanSupportSliceEquiv (v : Fin n → κ → ℤ) (height : κ) (S : IntegralFullFanSupport v)
    (y : κ → ℝ) (N : ℕ) :
    HalfOpenConeHeightFiber (fanSupportRayMatrix v height S) (fanSupportOpenFacet v height S y) height N ≃
      DirectionalLatticeSlice v S.val y height N :=
  (halfOpenRaySliceReindexEquiv (integralSupportRayMatrix v S.val)
    (supportOpenFacet (fun i=>castLatticeVector (v i)) S.val S.property.1 S.property.2 y)
    (fullFanSupportIndexEquiv v height S) height N).trans
      (directionalLatticeSliceEquiv v S.val S.property.1 S.property.2 y height N)

theorem fanSupportRayMatrix_injective (v : Fin n → κ → ℤ) (height : κ) (S : IntegralFullFanSupport v) :
    Function.Injective (realRayMap (fanSupportRayMatrix v height S)) :=
  realRayMap_reindex_injective _ _ (lexicographicFanSupports_realRayMap_injective v S.property.1)

theorem fanSupportRayMatrix_height (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hv : ∀ i, v i height=(h:ℤ)) (S : IntegralFullFanSupport v) :
    ∀ i, fanSupportRayMatrix v height S height i=(h:ℤ) :=
  fun i => hv (fullFanSupportIndexEquiv v height S i).val

def fanSupportQuasipolynomial (v : Fin n → κ → ℤ) (height : κ) (h : ℕ) (hh : 0<h)
    (S : IntegralFullFanSupport v) (y : κ → ℝ) : Quasipolynomial :=
  halfOpenConeQuasipolynomial (fanSupportRayMatrix v height S) (fanSupportOpenFacet v height S y)
    height h hh

theorem fanSupportQuasipolynomial_eval_pos (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (S : IntegralFullFanSupport v) (y : κ → ℝ)
    (N : ℕ) (hN : 0<N) :
    (fanSupportQuasipolynomial v height h hh S y).eval (N:ℤ) =
      (Nat.card (DirectionalLatticeSlice v S.val y height N):ℂ) := by
  rw [← Nat.card_congr (fanSupportSliceEquiv v height S y N)]
  exact halfOpenConeQuasipolynomial_eval_pos _ _ (fanSupportRayMatrix_injective v height S)
    height h hh (fanSupportRayMatrix_height v height h hv S) N hN

theorem fanSupportQuasipolynomial_reciprocity (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (S : IntegralFullFanSupport v) (y : κ → ℝ)
    (hcoords : ∀ i : S.val,
      (supportRayEquiv (fun i=>castLatticeVector (v i)) S.val S.property.1 S.property.2).symm y i ≠ 0)
    (N : ℕ) (hN : 0<N) :
    (fanSupportQuasipolynomial v height h hh S y).eval (-(N:ℤ)) =
      (-1:ℂ)^(Fintype.card κ-1) * (Nat.card (DirectionalLatticeSlice v S.val (-y) height N):ℂ) := by
  have hmask : (fun i=> !(fanSupportOpenFacet v height S y i)) = fanSupportOpenFacet v height S (-y) := by
    unfold fanSupportOpenFacet
    rw [supportOpenFacet_neg _ _ S.property.1 S.property.2 y hcoords]
  rw [← Nat.card_congr (fanSupportSliceEquiv v height S (-y) N), ← hmask]
  exact halfOpenConeQuasipolynomial_reciprocity _ _ (fanSupportRayMatrix_injective v height S)
    height h hh (fanSupportRayMatrix_height v height h hv S) N hN

theorem fullFanDirectionalLatticeSlice_finite (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (S : IntegralFullFanSupport v) (y : κ → ℝ) (N : ℕ) :
    Finite (DirectionalLatticeSlice v S.val y height N) := by
  have := halfOpenConeHeightFiber_finite_any (fanSupportRayMatrix v height S)
    (fanSupportOpenFacet v height S y) (fanSupportRayMatrix_injective v height S)
    height h hh (fanSupportRayMatrix_height v height h hv S) N
  exact Finite.of_equiv _ (fanSupportSliceEquiv v height S y N)

def directionalFanLatticeEquiv (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S) (N : ℕ) :
    (Σ S : IntegralFullFanSupport v, DirectionalLatticeSlice v S.val y height N) ≃
      DirectionalConeLatticeSlice v y height N := by
  let f : (Σ S : IntegralFullFanSupport v, DirectionalLatticeSlice v S.val y height N) →
      DirectionalConeLatticeSlice v y height N := fun z =>
    ⟨z.2.val,z.2.property.1,by
      obtain ⟨hx,t,ht,hxt⟩ := z.2.property.2
      exact ⟨supportRayCone_le _ z.1.val hx,t,ht,supportRayCone_le _ z.1.val hxt⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨S,z⟩ ⟨T,w⟩ he
    have hzw : z.val=w.val := congrArg Subtype.val he
    have hST : S=T := by
      apply Subtype.ext
      apply lexicographicFan_directional_piece_unique _ y hgeneric S.property.1 T.property.1 z.property.2
      simpa only [hzw] using w.property.2
    cases hST
    have hz : z=w := Subtype.ext hzw
    cases hz
    rfl
  · intro z
    obtain ⟨S,hS,hzS⟩ := fan_directional_piece_cover (fun i=>castLatticeVector (v i)) height
      (h:ℝ) (by exact_mod_cast hh)
      (fun i=> by change (v i height:ℝ)=(h:ℝ); exact_mod_cast hv i) z.property.2
    have hspan : supportRaySpan (fun i=>castLatticeVector (v i)) S=⊤ := by
      by_contra hne
      apply hgeneric S hS hne
      exact directionalConePiece_direction_mem _ _
        (fun _ hx=> supportRayCone_mem_span _ S hx) hzS
    exact ⟨⟨⟨S,hS,hspan⟩,⟨z.val,z.property.1,hzS⟩⟩,rfl⟩

theorem directionalConeLatticeSlice_finite (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S) (N : ℕ) :
    Finite (DirectionalConeLatticeSlice v y height N) := by
  let (S : IntegralFullFanSupport v) : Finite (DirectionalLatticeSlice v S.val y height N) :=
    fullFanDirectionalLatticeSlice_finite v height h hh hv S y N
  exact Finite.of_equiv _ (directionalFanLatticeEquiv v height h hh hv y hgeneric N)

theorem directionalConeLatticeSlice_card_eq_sum (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S) (N : ℕ) :
    Nat.card (DirectionalConeLatticeSlice v y height N) =
      ∑ S : IntegralFullFanSupport v, Nat.card (DirectionalLatticeSlice v S.val y height N) := by
  let (S : IntegralFullFanSupport v) : Finite (DirectionalLatticeSlice v S.val y height N) :=
    fullFanDirectionalLatticeSlice_finite v height h hh hv S y N
  rw [← Nat.card_congr (directionalFanLatticeEquiv v height h hh hv y hgeneric N), Nat.card_sigma]

def coneQuasipolynomial (v : Fin n → κ → ℤ) (height : κ) (h : ℕ) (hh : 0<h)
    (y : κ → ℝ) : Quasipolynomial where
  period := h
  period_pos := hh
  constituent a := ∑ S : IntegralFullFanSupport v,
    (halfOpenConeConstituent (fanSupportRayMatrix v height S)
      (fanSupportOpenFacet v height S y) height h a).map (algebraMap ℚ ℂ)

theorem coneQuasipolynomial_eval_sum (v : Fin n → κ → ℤ) (height : κ)
    (h : ℕ) (hh : 0<h) (y : κ → ℝ) (z : ℤ) :
    (coneQuasipolynomial v height h hh y).eval z =
      ∑ S : IntegralFullFanSupport v, (fanSupportQuasipolynomial v height h hh S y).eval z := by
  simp only [Quasipolynomial.eval,Quasipolynomial.residue,coneQuasipolynomial,
    fanSupportQuasipolynomial,halfOpenConeQuasipolynomial,eval_finsetSum]

theorem coneQuasipolynomial_eval_pos (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S) (N : ℕ) (hN : 0<N) :
    (coneQuasipolynomial v height h hh y).eval (N:ℤ) =
      (Nat.card (DirectionalConeLatticeSlice v y height N):ℂ) := by
  rw [coneQuasipolynomial_eval_sum,
    directionalConeLatticeSlice_card_eq_sum v height h hh hv y hgeneric N,Nat.cast_sum]
  apply sum_congr rfl
  intro S _
  exact fanSupportQuasipolynomial_eval_pos v height h hh hv S y N hN

theorem coneQuasipolynomial_directional_reciprocity (v : Fin n → κ → ℤ)
    (height : κ) (h : ℕ) (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S)
    (hcoords : ∀ S : IntegralFullFanSupport v, ∀ i : S.val,
      (supportRayEquiv (fun i=>castLatticeVector (v i)) S.val S.property.1 S.property.2).symm y i ≠ 0)
    (N : ℕ) (hN : 0<N) :
    (coneQuasipolynomial v height h hh y).eval (-(N:ℤ)) =
      (-1:ℂ)^(Fintype.card κ-1) * (Nat.card (DirectionalConeLatticeSlice v (-y) height N):ℂ) := by
  rw [coneQuasipolynomial_eval_sum,
    directionalConeLatticeSlice_card_eq_sum v height h hh hv (-y)
      (fan_generic_neg _ y hgeneric) N,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro S _
  exact fanSupportQuasipolynomial_reciprocity v height h hh hv S y (hcoords S) N hN

/-- Literal closed-cone integer slice. -/
def ConeLatticeSlice (v : Fin n → κ → ℤ) (height : κ) (N : ℕ) :=
  {z : κ → ℤ // z height=(N:ℤ) ∧ castLatticeVector z ∈
    finiteRayCone (fun i=>castLatticeVector (v i))}

/-- Literal ordinary-interior integer slice. -/
def ConeInteriorLatticeSlice (v : Fin n → κ → ℤ) (height : κ) (N : ℕ) :=
  {z : κ → ℤ // z height=(N:ℤ) ∧ castLatticeVector z ∈
    interior (finiteRayCone (fun i=>castLatticeVector (v i)) : Set (κ → ℝ))}

def directionalClosedLatticeEquiv (v : Fin n → κ → ℤ) (height : κ) (y : κ → ℝ)
    (hy : y ∈ finiteRayCone (fun i=>castLatticeVector (v i))) (N : ℕ) :
    DirectionalConeLatticeSlice v y height N ≃ ConeLatticeSlice v height N :=
  Equiv.subtypeEquivRight (fun z => by
    rw [directionalConePiece_of_mem _ y hy]
    rfl)

def directionalInteriorLatticeEquiv (v : Fin n → κ → ℤ) (height : κ) (y : κ → ℝ)
    (hy : y ∈ interior (finiteRayCone (fun i=>castLatticeVector (v i)) : Set (κ → ℝ)))
    (N : ℕ) :
    DirectionalConeLatticeSlice v (-y) height N ≃ ConeInteriorLatticeSlice v height N :=
  Equiv.subtypeEquivRight (fun z => by
    rw [directionalConePiece_neg_interior _ y hy])

theorem coneQuasipolynomial_eval_closed (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hy : y ∈ finiteRayCone (fun i=>castLatticeVector (v i)))
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S) (N : ℕ) (hN : 0<N) :
    (coneQuasipolynomial v height h hh y).eval (N:ℤ) =
      (Nat.card (ConeLatticeSlice v height N):ℂ) := by
  rw [coneQuasipolynomial_eval_pos v height h hh hv y hgeneric N hN,
    Nat.card_congr (directionalClosedLatticeEquiv v height y hy N)]

theorem coneQuasipolynomial_interior_reciprocity (v : Fin n → κ → ℤ)
    (height : κ) (h : ℕ) (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hy : y ∈ interior (finiteRayCone (fun i=>castLatticeVector (v i)) : Set (κ → ℝ)))
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S)
    (hcoords : ∀ S : IntegralFullFanSupport v, ∀ i : S.val,
      (supportRayEquiv (fun i=>castLatticeVector (v i)) S.val S.property.1 S.property.2).symm y i ≠ 0)
    (N : ℕ) (hN : 0<N) :
    (coneQuasipolynomial v height h hh y).eval (-(N:ℤ)) =
      (-1:ℂ)^(Fintype.card κ-1) * (Nat.card (ConeInteriorLatticeSlice v height N):ℂ) := by
  rw [coneQuasipolynomial_directional_reciprocity v height h hh hv y hgeneric hcoords N hN,
    Nat.card_congr (directionalInteriorLatticeEquiv v height y hy N)]

/-- A common positive ray height and an actual generic interior direction yield
reciprocity for the literal cone and ordinary-interior lattice slices. -/
theorem finiteRayCone_reciprocal_quasipolynomial (v : Fin n → κ → ℤ)
    (height : κ) (h : ℕ) (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hy : y ∈ interior (finiteRayCone (fun i=>castLatticeVector (v i)) : Set (κ → ℝ)))
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S)
    (hcoords : ∀ S, ∀ hS : S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      ∀ hspan : supportRaySpan (fun i=>castLatticeVector (v i)) S=⊤, ∀ i : S,
      (supportRayEquiv (fun i=>castLatticeVector (v i)) S hS hspan).symm y i ≠ 0) :
    ∃ Q : Quasipolynomial,
      (∀ N : ℕ, 0<N → Q.eval (N:ℤ) = (Nat.card (ConeLatticeSlice v height N):ℂ)) ∧
      (∀ N : ℕ, 0<N → Q.eval (-(N:ℤ)) =
        (-1:ℂ)^(Fintype.card κ-1) * (Nat.card (ConeInteriorLatticeSlice v height N):ℂ)) := by
  refine ⟨coneQuasipolynomial v height h hh y, ?_, ?_⟩
  · exact coneQuasipolynomial_eval_closed v height h hh hv y (interior_subset hy) hgeneric
  · exact coneQuasipolynomial_interior_reciprocity v height h hh hv y hy hgeneric
      (fun S => hcoords S.val S.property.1 S.property.2)

theorem coneLatticeSlice_finite (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hy : y ∈ finiteRayCone (fun i=>castLatticeVector (v i)))
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S) (N : ℕ) :
    Finite (ConeLatticeSlice v height N) := by
  have := directionalConeLatticeSlice_finite v height h hh hv y hgeneric N
  exact Finite.of_equiv _ (directionalClosedLatticeEquiv v height y hy N)

theorem coneInteriorLatticeSlice_finite (v : Fin n → κ → ℤ) (height : κ) (h : ℕ)
    (hh : 0<h) (hv : ∀ i, v i height=(h:ℤ)) (y : κ → ℝ)
    (hy : y ∈ interior (finiteRayCone (fun i=>castLatticeVector (v i)) : Set (κ → ℝ)))
    (hgeneric : ∀ S ∈ lexicographicFanSupports (fun i=>castLatticeVector (v i)),
      supportRaySpan (fun i=>castLatticeVector (v i)) S ≠ ⊤ →
        y ∉ supportRaySpan (fun i=>castLatticeVector (v i)) S) (N : ℕ) :
    Finite (ConeInteriorLatticeSlice v height N) := by
  have := directionalConeLatticeSlice_finite v height h hh hv (-y) (fan_generic_neg _ y hgeneric) N
  exact Finite.of_equiv _ (directionalInteriorLatticeEquiv v height y hy N)

/-- Generic directions exist inside the actual nonempty interior. Thus no
genericity or coordinate condition remains as an input to the cone theorem. -/
theorem finiteRayCone_reciprocal_quasipolynomial_of_interior_nonempty
    (v : Fin n → κ → ℤ) (height : κ) (h : ℕ) (hh : 0<h)
    (hv : ∀ i, v i height=(h:ℤ))
    (hne : (interior (finiteRayCone (fun i=>castLatticeVector (v i)) : Set (κ → ℝ))).Nonempty) :
    ∃ Q : Quasipolynomial,
      (∀ N : ℕ, 0<N → Q.eval (N:ℤ) = (Nat.card (ConeLatticeSlice v height N):ℂ)) ∧
      (∀ N : ℕ, 0<N → Q.eval (-(N:ℤ)) =
        (-1:ℂ)^(Fintype.card κ-1) * (Nat.card (ConeInteriorLatticeSlice v height N):ℂ)) := by
  obtain ⟨y,hy,hgeneric,hcoords⟩ := exists_generic_fan_direction
    (fun i=>castLatticeVector (v i)) _ isOpen_interior hne
  exact finiteRayCone_reciprocal_quasipolynomial v height h hh hv y hy hgeneric hcoords

end EhrhartPoly.Geometry
