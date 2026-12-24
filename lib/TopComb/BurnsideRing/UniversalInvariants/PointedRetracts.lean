module

public import TopComb.EquivariantRetracts.Quotients
public import TopComb.EulerCharacteristicBundles.RetractRing
public import TopComb.AdditiveInvariant.RetractsOver.PointClass
public import TopComb.TransformationGroups.SmashProduct
public import Mathlib.Algebra.Ring.Ext

/-!
# The ring `U(G)` for a compact Lie group: smash products of pointed compact `G`-ENRs

T. tom Dieck, *Transformation Groups*, IV(1.10) and IV(1.13). Let `G` be a compact Lie group. The
smash product of two finite pointed `G`-complexes is a pointed compact `G`-ENR, and every pointed
compact `G`-ENR `X` has a class `u(X)` in the universal additive group `U(G)` of finite pointed
`G`-complexes, determined by the Euler characteristics `χ(X^K/NK)`.

* `IsGENR.fixedOrbitEulerChar_collapse`: `χ((X/A)^K/NK) + χ(A^K/NK) = χ(X^K/NK) + 1` for compact
  `G`-ENRs `A ⊆ X`.
* `PointedCompactGENR`, `PointedCompactGENR.smash`: pointed compact `G`-ENRs and their smash
  products.
* `UniversalAdditiveGroup.retractClass X`: the class `u(X) ∈ U(G)` of a pointed compact `G`-ENR. It
  extends the class of finite pointed `G`-complexes (`retractClass_ofComplex`), is invariant under
  `G`-homotopy equivalences (`retractClass_congr`) and additive (`retractClass_eq_add`).
* `UniversalAdditiveGroup.lieCommRing`: the ring structure on `U(G)` with
  `u(X) u(Y) = u(X ∧ Y)` (`retractClass_smash`), such that `ι : U'(G) → U(G)` is an isomorphism of
  rings (`UniversalAdditiveGroup.retractRingEquiv`). For finite groups it is the ring structure
  defined by finite `G`-complexes (`lieCommRing_eq`).
-/

@[expose] public section

noncomputable section

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

open Cech

/-! ### The Euler characteristic of a quotient -/

section Collapse

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **The Euler characteristic of a quotient**: for a compact `G`-ENR `X` and a closed invariant
subspace `A` which is a `G`-ENR, `χ((X/A)^K/NK) + χ(A^K/NK) = χ(X^K/NK) + 1`. -/
theorem IsGENR.fixedOrbitEulerChar_collapse (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [MulAction G X] (hX : IsGENR G X)
    (A : SubMulAction G X) (hA : IsClosed (A : Set X)) (hAG : IsGENR G A) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K (Collapse A) + fixedOrbitEulerChar K A =
      fixedOrbitEulerChar K X + 1 := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  have hC := hX.collapse hG A hA hAG
  have := hC.continuousSMul
  have := hC.isENR.metrizableSpace
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace (Collapse A) := by
    have h : Function.Surjective
        (Sum.elim (Collapse.mk A) (fun _ : Unit => Collapse.pt A)) := fun z => by
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      exacts [⟨.inl x, rfl⟩, ⟨.inr (), rfl⟩]
    exact h.compactSpace (Collapse.continuous_mk.sumElim continuous_const)
  have hN := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hN.isCompact
  obtain ⟨h₁, _⟩ := hX.isENR_fixedOrbitSpace hG hK
  obtain ⟨h₂, _⟩ := hC.isENR_fixedOrbitSpace hG hK
  obtain ⟨h₃, _⟩ := hAG.isENR_fixedOrbitSpace hG hK
  have := h₁.metrizableSpace
  have := h₂.metrizableSpace
  let P : Set (FixedOrbitSpace K X) :=
    Quotient.mk _ '' (fixedPointsIn K A : Set (fixedSubMulAction K X))
  have hP : IsClosed P := isClosed_image_mk (hA.preimage continuous_subtype_val) (by
    rintro n _ ⟨v, hv, rfl⟩
    exact (fixedPointsIn K A).smul_mem n hv)
  have hptK : Collapse.pt A ∈ fixedSubMulAction K (Collapse A) := fun _ _ => rfl
  let p₀ : FixedOrbitSpace K (Collapse A) := .mk K ⟨_, hptK⟩
  obtain ⟨σ, hσ⟩ := exists_fixedOrbitSpace_map (G := G) K
    (⟨Collapse.mk A, Collapse.continuous_mk⟩ : C(X, Collapse A)) fun _ _ => rfl
  -- a point of `X^K/NK` is mapped to the base point if and only if it comes from `A`
  have hpt : ∀ x : fixedSubMulAction K X, σ (.mk K x) = p₀ ↔ (x : X) ∈ A := fun x => by
    obtain ⟨hx, h⟩ := hσ x
    rw [h]
    constructor
    · intro h
      obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (K : Set G),
          n • (⟨_, hptK⟩ : fixedSubMulAction K (Collapse A)) = ⟨_, hx⟩ := Quotient.exact h
      exact Collapse.mk_eq_pt_iff.1 (congrArg Subtype.val hn).symm
    · intro h
      exact congrArg _ (Subtype.ext (Collapse.mk_of_mem h))
  have hpre : σ ⁻¹' {p₀} = P := by
    ext q
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    refine (hpt x).trans ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (K : Set G), n • x = y := Quotient.exact hyx
    have h : n • x ∈ fixedPointsIn K A := hn ▸ hy
    have h' := (fixedPointsIn K A).smul_mem n⁻¹ h
    rw [inv_smul_smul] at h'
    exact h'
  have hcov : range σ ∪ {p₀} = univ := eq_univ_of_forall fun q => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Quotient.mk_surjective q
    by_cases h0 : z = Collapse.pt A
    · subst h0
      exact .inr rfl
    obtain ⟨x, rfl⟩ := (Collapse.mk_or_pt z).resolve_right h0
    have hxA : x ∉ A := fun h => h0 (Collapse.mk_of_mem h)
    have hx : x ∈ fixedSubMulAction K X := fun k hk =>
      ((Collapse.mk_eq_mk_iff hxA).1 (Eq.symm (hz k hk))).symm
    exact .inl ⟨.mk K ⟨x, hx⟩, (hσ ⟨x, hx⟩).2⟩
  have hinj : InjOn σ (σ ⁻¹' {p₀})ᶜ := by
    intro a ha b _ hab
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
    have hxA : (x : X) ∉ A := fun h => ha ((hpt x).2 h)
    obtain ⟨_, h₁⟩ := hσ x
    obtain ⟨_, h₂⟩ := hσ y
    obtain ⟨n, hn⟩ : ∃ n : Subgroup.normalizer (K : Set G),
        n • (⟨Collapse.mk A y, _⟩ : fixedSubMulAction K (Collapse A)) = ⟨Collapse.mk A x, _⟩ :=
      Quotient.exact (h₁.symm.trans (hab.trans h₂))
    have h : (x : X) = (n : G) • (y : X) :=
      (Collapse.mk_eq_mk_iff hxA).1 (congrArg Subtype.val hn).symm
    exact Quotient.sound (s := orbitRel _ _) ⟨n, Subtype.ext h.symm⟩
  have hPc : CompactSpace ↥P := isCompact_iff_compactSpace.1 hP.isCompact
  have hPfg : CohomologyFG ↥P ∅ intCoeff.{u} :=
    (h₃.of_homeomorph (fixedOrbitSpaceSubHomeomorph K A)).cohomologyFG
  have hp₀ : IsClosed ({p₀} : Set (FixedOrbitSpace K (Collapse A))) := isClosed_singleton
  have hc₀ := cohomologyFG_of_contractibleSpace ({p₀} : Set (FixedOrbitSpace K (Collapse A)))
  have e₀ := eulerChar_of_contractibleSpace ({p₀} : Set (FixedOrbitSpace K (Collapse A)))
  have e₁ := eulerChar_eq_add_of_isClosed hP h₁.cohomologyFG hPfg
  have e₂ := eulerChar_eq_add_of_isClosed hp₀ h₂.cohomologyFG hc₀
  have e₃ := eulerChar_eq_of_relHomeomorph σ.continuous hp₀ hcov hinj
  have e₄ : fixedOrbitEulerChar K A = eulerChar ↥P ∅ :=
    eulerChar_eq_of_homeomorph (fixedOrbitSpaceSubHomeomorph K A) rfl
  rw [hpre] at e₃
  rw [e₄, fixedOrbitEulerChar, fixedOrbitEulerChar, e₁, e₂, e₃, e₀]
  ring

end Collapse

/-! ### Pointed compact `G`-ENRs -/

/-- A **pointed compact `G`-ENR**: a compact `G`-ENR with a base point fixed by `G`. -/
structure PointedCompactGENR (G : Type u) [Group G] [TopologicalSpace G] extends
    CompactGENR G where
  /-- The base point. -/
  pt : carrier
  smul_pt : ∀ g : G, g • pt = pt

namespace PointedCompactGENR

variable {G : Type u} [Group G] [TopologicalSpace G]

instance : CoeSort (PointedCompactGENR G) (Type u) := ⟨fun X => X.carrier⟩

instance (X : PointedCompactGENR G) : T2Space X :=
  have := X.isGENR.isENR.metrizableSpace
  inferInstance

instance (X : PointedCompactGENR G) : ContinuousSMul G X := X.isGENR.continuousSMul

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

/-- A finite pointed `G`-complex as a pointed compact `G`-ENR. -/
def ofComplex (X : PointedFiniteGComplex G) : PointedCompactGENR G where
  toCompactGENR := .ofFiniteGComplex hG X.forget
  pt := X.pt
  smul_pt := X.smul_pt

/-- The quotient `X/A` of a compact `G`-ENR by a closed `G`-ENR `A ⊆ X`, as a pointed compact
`G`-ENR. -/
def collapse (X : CompactGENR G) (A : SubMulAction G X) (hA : IsClosed (A : Set X))
    (hAG : IsGENR G A) : PointedCompactGENR G :=
  have : CompactSpace (Collapse A) := by
    have h : Function.Surjective
        (Sum.elim (Collapse.mk A) (fun _ : Unit => Collapse.pt A)) := fun z => by
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      exacts [⟨.inl x, rfl⟩, ⟨.inr (), rfl⟩]
    exact h.compactSpace (Collapse.continuous_mk.sumElim continuous_const)
  { carrier := Collapse A
    isGENR := X.isGENR.collapse hG A hA hAG
    pt := Collapse.pt A
    smul_pt := Collapse.smul_pt }

/-- A pointed closed subspace which is a `G`-ENR, as a pointed compact `G`-ENR. -/
def ofSub (X : PointedCompactGENR G) (A : SubMulAction G X) (hA : IsClosed (A : Set X))
    (hAG : IsGENR G A) (hpt : X.pt ∈ A) : PointedCompactGENR G :=
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  { carrier := A
    isGENR := hAG
    pt := ⟨X.pt, hpt⟩
    smul_pt := fun g => Subtype.ext (X.smul_pt g) }

section Smash

variable (X Y : PointedCompactGENR G)

omit [CompactSpace G] in
/-- The subspace `X ∨ Y = X × {y₀} ∪ {x₀} × Y` of `X × Y`. -/
def wedge : SubMulAction G (X × Y) where
  carrier := {p | p.2 = Y.pt ∨ p.1 = X.pt}
  smul_mem' g _ hp := hp.imp
    (fun h => (congrArg (g • ·) h).trans (Y.smul_pt g))
    fun h => (congrArg (g • ·) h).trans (X.smul_pt g)

omit [CompactSpace G] in
/-- `X ∨ Y` is closed in `X × Y`. -/
theorem isClosed_wedge : IsClosed (X.wedge Y : Set (X × Y)) :=
  (isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_fst continuous_const)

omit [CompactSpace G] in
/-- The two base points of `X ⊔ Y`. -/
def basePoints : SubMulAction G (X ⊕ Y) where
  carrier := {.inl X.pt, .inr Y.pt}
  smul_mem' g p hp := by
    rcases hp with rfl | rfl
    exacts [.inl (congrArg Sum.inl (X.smul_pt g)), .inr (congrArg Sum.inr (Y.smul_pt g))]

omit [CompactSpace G] in
/-- The two base points form a closed subspace of `X ⊔ Y`. -/
theorem isClosed_basePoints : IsClosed (X.basePoints Y : Set (X ⊕ Y)) :=
  (toFinite {Sum.inl X.pt, Sum.inr Y.pt}).isClosed

omit [CompactSpace G] in
/-- The subspace of the two base points has two points. -/
theorem card_basePoints : Finite (X.basePoints Y) ∧ Nat.card (X.basePoints Y) = 2 := by
  refine ⟨(toFinite ({Sum.inl X.pt, Sum.inr Y.pt} : Set (X ⊕ Y))).to_subtype, ?_⟩
  exact Set.ncard_pair Sum.inl_ne_inr

omit [CompactSpace G] in
/-- The action on the base points is trivial. -/
theorem smul_basePoints (g : G) (p : X.basePoints Y) : g • p = p := by
  rcases p with ⟨_, rfl | rfl⟩
  exacts [Subtype.ext (congrArg Sum.inl (X.smul_pt g)),
    Subtype.ext (congrArg Sum.inr (Y.smul_pt g))]

include hG in
/-- The two base points form a `G`-ENR. -/
theorem isGENR_basePoints : IsGENR G (X.basePoints Y) := by
  have := (X.card_basePoints Y).1
  have : ContinuousSMul G (X ⊕ Y) := (X.isGENR.sum hG Y.isGENR).continuousSMul
  exact isGENR_of_finite_t2Space hG _

omit [CompactSpace G] in
/-- `X ∨ Y` is the quotient of `X ⊔ Y` which identifies the two base points. -/
theorem exists_homeomorph_wedge : ∃ e : Collapse (X.basePoints Y) ≃ₜ X.wedge Y,
    ∀ (g : G) z, e (g • z) = g • e z := by
  have : ContinuousSMul G (X × Y) := inferInstance
  have hcomp : CompactSpace (Collapse (X.basePoints Y)) := by
    have h : Function.Surjective
        (Sum.elim (Collapse.mk (X.basePoints Y)) (fun _ : Unit => Collapse.pt _)) := fun z => by
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      exacts [⟨.inl x, rfl⟩, ⟨.inr (), rfl⟩]
    exact h.compactSpace (Collapse.continuous_mk.sumElim continuous_const)
  let act : EquivariantMap G (X ⊕ Y) (X.wedge Y) :=
    { toFun := Sum.elim (fun x => ⟨(x, Y.pt), .inl rfl⟩) fun y => ⟨(X.pt, y), .inr rfl⟩
      continuous_toFun := ((continuous_id.prodMk continuous_const).subtype_mk _).sumElim
        ((continuous_const.prodMk continuous_id).subtype_mk _)
      map_smul' := by
        rintro g (x | y)
        exacts [Subtype.ext (Prod.ext rfl (Y.smul_pt g).symm),
          Subtype.ext (Prod.ext (X.smul_pt g).symm rfl)] }
  let f := Collapse.descendEquivariant (E := X.basePoints Y) act
    (y₀ := (⟨(X.pt, Y.pt), .inl rfl⟩ : X.wedge Y))
    (fun g => Subtype.ext (Prod.ext (X.smul_pt g) (Y.smul_pt g))) (by
      rintro _ (rfl | rfl) <;> rfl)
  have hf : Function.Bijective f := by
    constructor
    · have key : ∀ (z : X ⊕ Y) (w : Collapse (X.basePoints Y)), f (Collapse.mk _ z) = f w →
          z ∉ X.basePoints Y → Collapse.mk _ z = w := by
        intro z w h hz
        rcases Collapse.mk_or_pt w with ⟨w, rfl⟩ | rfl
        · have h' : (act z : X × Y) = act w := congrArg Subtype.val h
          rcases z with x | y <;> rcases w with x' | y'
          · exact congrArg _ (congrArg Sum.inl (congrArg Prod.fst h'))
          · exact absurd (.inl (congrArg Sum.inl (congrArg Prod.fst h'))) hz
          · exact absurd (.inr (congrArg Sum.inr (congrArg Prod.snd h'))) hz
          · exact congrArg _ (congrArg Sum.inr (congrArg Prod.snd h'))
        · have h' : (act z : X × Y) = (X.pt, Y.pt) := congrArg Subtype.val h
          rcases z with x | y
          · exact absurd (.inl (congrArg Sum.inl (congrArg Prod.fst h'))) hz
          · exact absurd (.inr (congrArg Sum.inr (congrArg Prod.snd h'))) hz
      intro z w h
      by_cases hz : z = Collapse.pt _
      · by_cases hw : w = Collapse.pt _
        · rw [hz, hw]
        · obtain ⟨w, rfl⟩ := (Collapse.mk_or_pt w).resolve_right hw
          exact (key w z h.symm fun h => hw (Collapse.mk_of_mem h)).symm
      · obtain ⟨z, rfl⟩ := (Collapse.mk_or_pt z).resolve_right hz
        exact key z w h fun h => hz (Collapse.mk_of_mem h)
    · rintro ⟨⟨x, y⟩, h | h⟩
      · refine ⟨Collapse.mk _ (.inl x), Subtype.ext (Prod.ext rfl ?_)⟩
        exact Eq.symm h
      · refine ⟨Collapse.mk _ (.inr y), Subtype.ext (Prod.ext ?_ rfl)⟩
        exact Eq.symm h
  have : T2Space (X.wedge Y) := inferInstance
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨f.toContinuousMap.continuous, hf⟩).homeomorph,
    fun g z => f.map_smul g z⟩

include hG in
/-- The wedge of two pointed compact `G`-ENRs is a `G`-ENR. -/
theorem isGENR_wedge : IsGENR G (X.wedge Y) := by
  obtain ⟨e, he⟩ := X.exists_homeomorph_wedge Y
  exact ((X.isGENR.sum hG Y.isGENR).collapse hG _ (X.isClosed_basePoints Y)
    (X.isGENR_basePoints hG Y)).of_homeomorph e he

/-- The **smash product** `X ∧ Y = (X × Y)/(X ∨ Y)` of pointed compact `G`-ENRs, with the diagonal
action, is a pointed compact `G`-ENR. -/
def smash : PointedCompactGENR G :=
  collapse hG (X.toCompactGENR.prod hG Y.toCompactGENR) (X.wedge Y) (X.isClosed_wedge Y)
    (X.isGENR_wedge hG Y)

end Smash

end PointedCompactGENR

/-! ### Classes in `U'(G)` -/

namespace EulerClassGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- `χ(pt^K/NK) = 1`. -/
theorem eulerHom_one {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    eulerHom hK (1 : EulerClassGroup G) = 1 := by
  have h : Unique (FixedOrbitSpace K (point (G := G))) :=
    { default := .mk K ⟨PUnit.unit, fun _ _ => rfl⟩
      uniq := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
        rfl }
  rw [one_eq_of_point, eulerHom_of]
  exact eulerChar_of_contractibleSpace (FixedOrbitSpace K (point (G := G)))

/-- The class of the one-point complex `G/G` is `1`. -/
theorem ofComplex_top [IsTopologicalGroup G] :
    ofComplex (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ) = 1 :=
  of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K
    (Y := (point (G := G)))
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ((1 : G) : G ⧸ (⊤ : Subgroup G))
      left_inv := fun _ => QuotientGroup.subsingleton_quotient_top.elim _ _
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const } fun _ _ => rfl

/-- `G`-homotopy equivalent compact `G`-ENRs have the same class in `U'(G)`. -/
theorem of_congr {X Y : GSpaceCat.{u} G} [CompactSpace X] [CompactSpace Y] (hX : IsGENR G X)
    (hY : IsGENR G Y) {f : X ⟶ Y} (hf : GSpaceCat.IsGHomotopyEquiv f) :
    of (⟨X, hX⟩ : CompactGENR G) = of ⟨Y, hY⟩ :=
  of_eq_of_iff.2 fun K hK => by
    obtain ⟨h₁, _⟩ := hX.isENR_fixedOrbitSpace hG.out hK
    obtain ⟨h₂, _⟩ := hY.isENR_fixedOrbitSpace hG.out hK
    have := h₁.metrizableSpace
    have := h₂.metrizableSpace
    exact eulerChar_eq_of_homotopyEquiv (nonempty_fixedOrbitSpace_homotopyEquiv K hf).some

/-- `u'(X/A) + u'(A) = u'(X) + 1`. -/
theorem of_collapse (X : CompactGENR G) (A : SubMulAction G X) (hA : IsClosed (A : Set X))
    (hAG : IsGENR G A) (hAc : CompactSpace A) :
    of (PointedCompactGENR.collapse hG.out X A hA hAG).toCompactGENR + of ⟨A, hAG⟩ =
      of X + 1 := by
  refine ext_eulerHom fun K hK => ?_
  rw [map_add, map_add]
  exact (X.isGENR.fixedOrbitEulerChar_collapse hG.out A hA hAG hK).trans
    (congrArg _ (eulerHom_one hK).symm)

/-- The class of the subspace of the two base points of `X ⊔ Y`. -/
theorem of_basePoints (X Y : PointedCompactGENR G) [CompactSpace (X.basePoints Y)] :
    of ⟨X.basePoints Y, X.isGENR_basePoints hG.out Y⟩ = (1 : EulerClassGroup G) + 1 := by
  have := (X.card_basePoints Y).1
  let e : PUnit.{u + 1} ⊕ PUnit.{u + 1} → X.basePoints Y :=
    Sum.elim (fun _ => ⟨.inl X.pt, .inl rfl⟩) fun _ => ⟨.inr Y.pt, .inr rfl⟩
  have he : IsHomeomorph e := isHomeomorph_iff_continuous_bijective.2
    ⟨continuous_const.sumElim continuous_const, by
      rintro (_ | _) (_ | _) h
      exacts [rfl, absurd (congrArg Subtype.val h) Sum.inl_ne_inr,
        absurd (congrArg Subtype.val h) Sum.inr_ne_inl, rfl], by
      rintro ⟨_, rfl | rfl⟩
      exacts [⟨.inl PUnit.unit, rfl⟩, ⟨.inr PUnit.unit, rfl⟩]⟩
  exact (of_eq_of_iff (X := (point (G := G)).sum hG.out point)
    (Y := ⟨X.basePoints Y, X.isGENR_basePoints hG.out Y⟩)).2 (fun K _ =>
      fixedOrbitEulerChar_congr K he.homeomorph fun g z => by
        rw [X.smul_basePoints Y]
        rcases z with _ | _ <;> rfl) |>.symm

/-- `u'(X ∨ Y) + 1 = u'(X) + u'(Y)`. -/
theorem of_wedge (X Y : PointedCompactGENR G) [CompactSpace (X.wedge Y)] :
    of ⟨X.wedge Y, X.isGENR_wedge hG.out Y⟩ + 1 = of X.toCompactGENR + of Y.toCompactGENR := by
  have : CompactSpace (X.basePoints Y) :=
    isCompact_iff_compactSpace.1 (X.isClosed_basePoints Y).isCompact
  have h := of_collapse (X.toCompactGENR.sum hG.out Y.toCompactGENR) _ (X.isClosed_basePoints Y)
    (X.isGENR_basePoints hG.out Y) this
  obtain ⟨e, he⟩ := X.exists_homeomorph_wedge Y
  have h' : of (PointedCompactGENR.collapse hG.out (X.toCompactGENR.sum hG.out Y.toCompactGENR) _
      (X.isClosed_basePoints Y) (X.isGENR_basePoints hG.out Y)).toCompactGENR =
        of ⟨X.wedge Y, X.isGENR_wedge hG.out Y⟩ :=
    of_eq_of_iff.2 fun K _ => fixedOrbitEulerChar_congr K e he
  have h₂ : of ⟨X.wedge Y, X.isGENR_wedge hG.out Y⟩ + (1 + 1) =
      (of X.toCompactGENR + of Y.toCompactGENR) + 1 :=
    (congrArg₂ (· + ·) h'.symm (of_basePoints X Y).symm).trans h
  rw [← add_assoc] at h₂
  exact add_right_cancel h₂

/-- `u'(X ∧ Y) - 1 = (u'(X) - 1) (u'(Y) - 1)`. -/
theorem of_smash (X Y : PointedCompactGENR G) : of (X.smash hG.out Y).toCompactGENR - 1 =
    (of X.toCompactGENR - 1) * (of Y.toCompactGENR - 1) := by
  have : CompactSpace (X.wedge Y) := isCompact_iff_compactSpace.1 (X.isClosed_wedge Y).isCompact
  have h : of (X.smash hG.out Y).toCompactGENR + of ⟨X.wedge Y, X.isGENR_wedge hG.out Y⟩ =
      of X.toCompactGENR * of Y.toCompactGENR + 1 :=
    of_collapse (X.toCompactGENR.prod hG.out Y.toCompactGENR) _ (X.isClosed_wedge Y)
      (X.isGENR_wedge hG.out Y) this
  have h' := of_wedge X Y
  linear_combination h - h'

end EulerClassGroup

/-! ### Classes in `U(G)` and the ring structure -/

namespace UniversalAdditiveGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [FiniteFixedOrbits G]

open EulerClassGroup

/-- **The class `u(X) ∈ U(G)` of a pointed compact `G`-ENR**: the image of `u'(X) - 1` under the
isomorphism `ι : U'(G) ≅ U(G)`. -/
def retractClass (X : PointedCompactGENR G) : UniversalAdditiveGroup G :=
  universalEquiv G (EulerClassGroup.of X.toCompactGENR - 1)

/-- **The class of a finite pointed `G`-complex** is its class `u(X)` in `U(G)`. -/
theorem retractClass_ofComplex (X : PointedFiniteGComplex G) :
    retractClass (.ofComplex hG.out X) = of G X := by
  refine (universalEquiv G).symm_apply_eq.1 ?_ |>.symm
  rw [← prodHom_point, prodHom, lift_of]
  change prodInvariant point X.forget - prodInvariant point _ = _
  rw [prodInvariant_point, prodInvariant_point, ofComplex_top]
  rfl

/-- `ι(u'(X)) = u(X⁺)` for compact `G`-ENRs `X`: here `u(X⁺)` is the class of the disjoint union of
`X` and a base point. -/
theorem universalEquiv_eq_add (X : PointedCompactGENR G) :
    universalEquiv G (EulerClassGroup.of X.toCompactGENR) =
      retractClass X + universalEquiv G 1 := by
  rw [retractClass, ← map_add, sub_add_cancel]

/-- **Homotopy invariance**: `G`-homotopy equivalent pointed compact `G`-ENRs have the same class in
`U(G)`. -/
theorem retractClass_congr {X Y : PointedCompactGENR G} (f : C(X, Y))
    (hfG : ∀ (g : G) x, f (g • x) = g • f x)
    (hf : GSpaceCat.IsGHomotopyEquiv (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨f, hfG⟩) :
    retractClass X = retractClass Y :=
  congrArg (fun x => universalEquiv G (x - 1)) (of_congr (X := ⟨X⟩) (Y := ⟨Y⟩) X.isGENR Y.isGENR hf)

/-- **Additivity**: `u(X) = u(A) + u(X/A)` for a pointed closed subspace `A` of `X` which is a
`G`-ENR. -/
theorem retractClass_eq_add (X : PointedCompactGENR G) (A : SubMulAction G X)
    (hA : IsClosed (A : Set X)) (hAG : IsGENR G A) (hpt : X.pt ∈ A) :
    retractClass X = retractClass (X.ofSub A hA hAG hpt) +
      retractClass (.collapse hG.out X.toCompactGENR A hA hAG) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have h := of_collapse X.toCompactGENR A hA hAG this
  rw [retractClass, retractClass, retractClass, ← map_add]
  refine congrArg _ ?_
  change _ = (EulerClassGroup.of ⟨A, hAG⟩ - 1) + _
  rw [eq_sub_of_add_eq h]
  abel

variable (G) in
/-- **The ring `U(G)` of a compact Lie group** (tom Dieck IV(1.10)): the ring structure on the
universal additive group with `u(X) u(Y) = u(X ∧ Y)`. It is not declared as an instance, since for
finite groups `U(G)` has the ring structure defined by finite `G`-complexes; see
`UniversalAdditiveGroup.lieCommRing_eq`. -/
@[implicit_reducible]
def lieCommRing : CommRing (UniversalAdditiveGroup G) :=
  have hd : ∀ x y z : EulerClassGroup G, x * (y + z) = x * y + x * z :=
    (inferInstance : CommRing (EulerClassGroup G)).left_distrib
  have hd' : ∀ x y z : EulerClassGroup G, (x + y) * z = x * z + y * z :=
    (inferInstance : CommRing (EulerClassGroup G)).right_distrib
  { (inferInstance : AddCommGroup (UniversalAdditiveGroup G)) with
    mul := fun x y => universalEquiv G ((universalEquiv G).symm x * (universalEquiv G).symm y)
    one := universalEquiv G 1
    mul_assoc := fun x y z => by
      change universalEquiv G ((universalEquiv G).symm (universalEquiv G _) * _) =
        universalEquiv G (_ * (universalEquiv G).symm (universalEquiv G _))
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, mul_assoc]
    one_mul := fun x => by
      change universalEquiv G ((universalEquiv G).symm (universalEquiv G 1) * _) = x
      rw [AddEquiv.symm_apply_apply, one_mul, AddEquiv.apply_symm_apply]
    mul_one := fun x => by
      change universalEquiv G (_ * (universalEquiv G).symm (universalEquiv G 1)) = x
      rw [AddEquiv.symm_apply_apply, mul_one, AddEquiv.apply_symm_apply]
    left_distrib := fun x y z => (congrArg (universalEquiv G)
      ((congrArg (_ * ·) (map_add (universalEquiv G).symm y z)).trans (hd _ _ _))).trans
        (map_add (universalEquiv G) _ _)
    right_distrib := fun x y z => (congrArg (universalEquiv G)
      ((congrArg (· * _) (map_add (universalEquiv G).symm x y)).trans (hd' _ _ _))).trans
        (map_add (universalEquiv G) _ _)
    zero_mul := fun x => by
      change universalEquiv G ((universalEquiv G).symm 0 * _) = 0
      rw [map_zero, zero_mul, map_zero]
    mul_zero := fun x => by
      change universalEquiv G (_ * (universalEquiv G).symm 0) = 0
      rw [map_zero, mul_zero, map_zero]
    mul_comm := fun x y => congrArg (universalEquiv G) (mul_comm _ _) }

section Ring

attribute [local instance] lieCommRing

variable (G) in
/-- **`ι : U'(G) ≅ U(G)` is an isomorphism of rings** (tom Dieck IV(1.13)), with
`ι(u'(X)) = u(X⁺)`. -/
def retractRingEquiv : EulerClassGroup G ≃+* UniversalAdditiveGroup G :=
  { universalEquiv G with
    map_mul' := fun x y => by
      change universalEquiv G (x * y) = universalEquiv G
        ((universalEquiv G).symm (universalEquiv G x) *
          (universalEquiv G).symm (universalEquiv G y))
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] }

/-- The isomorphism of rings `ι` is the isomorphism `universalEquiv` of groups. -/
theorem retractRingEquiv_apply (x : EulerClassGroup G) :
    retractRingEquiv G x = universalEquiv G x := rfl

/-- `ι(u'(Y)) = u(Y⁺)` for finite `G`-complexes `Y`. -/
theorem retractRingEquiv_ofComplex (Y : FiniteGComplex G) :
    retractRingEquiv G (EulerClassGroup.ofComplex Y) = of G Y.plus := universalEquiv_ofComplex Y

/-- **`u(X ∧ Y) = u(X) u(Y)`** for pointed compact `G`-ENRs. -/
theorem retractClass_smash (X Y : PointedCompactGENR G) :
    retractClass (X.smash hG.out Y) = retractClass X * retractClass Y :=
  (congrArg (retractRingEquiv G) (of_smash X Y)).trans (map_mul (retractRingEquiv G) _ _)

/-- **`u(X) u(Y) = u(X ∧ Y)`** for finite pointed `G`-complexes `X`, `Y`; the smash product is a
pointed compact `G`-ENR. -/
theorem of_mul_of_smash (X Y : PointedFiniteGComplex G) :
    of G X * of G Y = retractClass ((PointedCompactGENR.ofComplex hG.out X).smash hG.out
      (.ofComplex hG.out Y)) := by
  rw [retractClass_smash, retractClass_ofComplex, retractClass_ofComplex]

/-- **`u(X) u(Y) = u(W)`** for finite pointed `G`-complexes, if `W` is `G`-homotopy equivalent to
`X ∧ Y`, for example if `W` is `X ∧ Y` with the structure of a finite `G`-complex. -/
theorem of_mul_of_eq (X Y W : PointedFiniteGComplex G)
    (f : C(PointedCompactGENR.ofComplex hG.out W,
      (PointedCompactGENR.ofComplex hG.out X).smash hG.out (.ofComplex hG.out Y)))
    (hfG : ∀ (g : G) x, f (g • x) = g • f x)
    (hf : GSpaceCat.IsGHomotopyEquiv (X := ⟨PointedCompactGENR.ofComplex hG.out W⟩)
      (Y := ⟨(PointedCompactGENR.ofComplex hG.out X).smash hG.out (.ofComplex hG.out Y)⟩)
        ⟨f, hfG⟩) :
    of G X * of G Y = of G W := by
  rw [of_mul_of_smash, ← retractClass_congr f hfG hf, retractClass_ofComplex]

/-- The multiplication of `U(G)` is the only biadditive map with `(u(X), u(Y)) ↦ u(X ∧ Y)` for
finite pointed `G`-complexes `X`, `Y`. -/
theorem eq_mul_of_smash (μ : UniversalAdditiveGroup G →+ UniversalAdditiveGroup G →+
      UniversalAdditiveGroup G)
    (h : ∀ X Y : PointedFiniteGComplex G, μ (of G X) (of G Y) =
      retractClass ((PointedCompactGENR.ofComplex hG.out X).smash hG.out (.ofComplex hG.out Y)))
    (x y : UniversalAdditiveGroup G) : μ x y = x * y := by
  have : μ = AddMonoidHom.mul :=
    hom_ext fun X => hom_ext fun Y => (h X Y).trans (of_mul_of_smash X Y).symm
  rw [this]
  rfl

/-- The unit of the ring `U(G)` is the class of `S⁰ = (G/G)⁺`. -/
theorem lie_one_eq : (1 : UniversalAdditiveGroup G) =
    of G (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ).plus := by
  rw [← universalEquiv_ofComplex, ofComplex_top]
  rfl

end Ring

/-- **Finite groups**: for a finite group the ring structure of `U(G)` defined by pointed compact
`G`-ENRs is the one defined by the smash products of finite pointed `G`-complexes. -/
theorem lieCommRing_eq {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    lieCommRing G = (inferInstance : CommRing (UniversalAdditiveGroup G)) := by
  refine CommRing.ext rfl (funext₂ fun x y => ?_)
  change universalEquiv G ((universalEquiv G).symm x * (universalEquiv G).symm y) = x * y
  rw [← mulHom_eq_mul, universalEquiv_mulHom, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

end UniversalAdditiveGroup

end TopComb
