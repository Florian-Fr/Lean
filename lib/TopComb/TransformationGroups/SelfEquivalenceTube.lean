module

public import TopComb.TransformationGroups.SelfEquivalenceRel
public import TopComb.TransformationGroups.TubeTheoremAssembly

/-!
# Deforming self-equivalences of the tube `M_π ×_S X`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), proof of
Theorem V.7.1 (p. 262). Let `S ⊆ T = Homeo_I^G(M_π)` be the image of `[N(H) ∩ N(K)]/H` and `X` a
principal `S`-bundle over `B`. An equivariant bijection of `M_π ×_S X` over `I × B` is a
`T`-equivalence, and Theorem V.3.3(b), with the Straightening Lemma V.4.1, deforms it to an
`S`-equivalence `[m, x] ↦ [m, x']`; a homotopy of `T`-equivalences between `S`-equivalences
is deformed, keeping its ends, to a homotopy of `S`-equivalences.

* `TopComb.familyParam`: Theorem II.2.7 with a parameter space `P`. A map `τ : Δ × P → T` with
  `τ((s, s') δ, p) = s' τ(δ, p) s⁻¹` gives `([a, x], p) ↦ [τ((x, x'), p) a, x']`.
* `TopComb.isGroupEquivalence_top_of_bijective`: equivariant bijections of `M_π ×_S X` over
  `I × B` are `T`-equivalences.
* `TopComb.exists_fibrewiseHomotopy`: Theorem V.3.3(b) with the maps `Ψ_u` fibrewise in `T`.
* `TopComb.exists_fibrewiseHomotopy_rel`: the deformation of a homotopy of `T`-equivalences
  between `S`-equivalences, keeping its ends `S`-equivalences.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder
open scoped unitInterval TopComb.CompactOpenHomeomorph

namespace TopComb

open MappingCylinder
open scoped TubeTheorem

/-! ### Theorem II.2.7 with a parameter space -/

section Param

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  {A : Type*} [TopologicalSpace A] [MulAction T A] [ContinuousSMul T A]
  {X X' B P : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace B]
  [TopologicalSpace P] [MulAction S X] [MulAction S X'] {pX : X → B} {pX' : X' → B}
  (hX : HasEquivariantCharts S pX) (hX' : HasEquivariantCharts S pX')

/-- The value `[τ((x, x'), p) a, x']` at `([a, x], p)`, through chosen representatives. -/
def familyParamFun (τ : C(FiberProd hX hX' × P, T)) (w : BalancedProduct S A X × P) :
    BalancedProduct S A X' :=
  BalancedProduct.mk S (τ (FiberProd.ofFst hX hX' w.1.out.2, w.2) • w.1.out.1)
    (FiberProd.ofFst hX hX' w.1.out.2).snd

omit [IsTopologicalGroup T] [ContinuousSMul T A] [TopologicalSpace A] in
theorem mk_familyParam_eq_of_smul (τ : C(FiberProd hX hX' × P, T))
    (hτ : ∀ (st : S × S) δ p, τ (st • δ, p) = (st.2 : T) * τ (δ, p) * (st.1 : T)⁻¹)
    {δ δ' : FiberProd hX hX'} {a a' : A} (p : P)
    (h : BalancedProduct.mk S a δ.fst = BalancedProduct.mk S a' δ'.fst) :
    BalancedProduct.mk S (τ (δ, p) • a) δ.snd = BalancedProduct.mk S (τ (δ', p) • a') δ'.snd := by
  obtain ⟨s, hs₁, hs₂⟩ := BalancedProduct.mk_eq_mk_iff.1 h
  obtain ⟨s', hs'⟩ := hX'.exists_smul_eq (x := δ'.snd) (y := δ.snd) (by
    rw [← δ'.proj_eq, ← δ.proj_eq, ← hs₂, hX.proj_smul])
  have hδ : δ = (s, s') • δ' := FiberProd.ext hs₂.symm hs'.symm
  subst hδ hs₁
  rw [hτ, FiberProd.smul_snd]
  show BalancedProduct.mk S (((s' : T) * τ (δ', p) * (s : T)⁻¹) • ((s : T) • a')) (s' • δ'.snd) = _
  rw [show ((s' : T) * τ (δ', p) * (s : T)⁻¹) • ((s : T) • a') = s' • (τ (δ', p) • a') by
    rw [Subgroup.smul_def, smul_smul, smul_smul, inv_mul_cancel_right],
    BalancedProduct.mk_smul_left, inv_smul_smul]

omit [IsTopologicalGroup T] [ContinuousSMul T A] [TopologicalSpace A] in
theorem familyParamFun_mk (τ : C(FiberProd hX hX' × P, T))
    (hτ : ∀ (st : S × S) δ p, τ (st • δ, p) = (st.2 : T) * τ (δ, p) * (st.1 : T)⁻¹)
    (δ : FiberProd hX hX') (a : A) (p : P) :
    familyParamFun hX hX' τ (BalancedProduct.mk S a δ.fst, p) =
      BalancedProduct.mk S (τ (δ, p) • a) δ.snd :=
  mk_familyParam_eq_of_smul hX hX' τ hτ p (Quotient.out_eq _)

theorem continuous_familyParamFun (τ : C(FiberProd hX hX' × P, T))
    (hτ : ∀ (st : S × S) δ p, τ (st • δ, p) = (st.2 : T) * τ (δ, p) * (st.1 : T)⁻¹) :
    Continuous (familyParamFun (A := A) hX hX' τ) := by
  have := hX.continuousSMul
  have hq : IsQuotientMap (Prod.map (Quotient.mk (orbitRel S (A × X))) (id : P → P)) :=
    ((MulAction.isOpenQuotientMap_quotientMk (Γ := S) (T := A × X)).prodMap
      IsOpenQuotientMap.id).isQuotientMap
  refine hq.continuous_iff.2 (continuous_of_forall_isOpen fun q₀ => ?_)
  obtain ⟨ψ, -, hψ⟩ := hX'.exists_chart (pX q₀.1.2)
  let W : Set ((A × X) × P) := {q | pX q.1.2 ∈ ψ.base}
  refine ⟨W, ψ.isOpen_base.preimage (hX.continuous_proj.comp continuous_fst.snd), hψ, ?_⟩
  let δ : W → FiberProd hX hX' := fun q =>
    ⟨q.1.1.2, ψ (1, ⟨pX q.1.1.2, q.2⟩), (ψ.proj_apply (1, ⟨pX q.1.1.2, q.2⟩)).symm⟩
  have hδ : Continuous δ := FiberProd.continuous_to (continuous_subtype_val.fst.snd)
    (ψ.continuous_apply.comp (continuous_const.prodMk
      ((hX.continuous_proj.comp continuous_subtype_val.fst.snd).subtype_mk _)))
  have hform : ∀ q : W,
      W.domRestrict (familyParamFun hX hX' τ ∘
        Prod.map (Quotient.mk (orbitRel S (A × X))) (id : P → P)) q =
      BalancedProduct.mk S (τ (δ q, q.1.2) • q.1.1.1) (δ q).snd := fun q =>
    familyParamFun_mk hX hX' τ hτ (δ q) q.1.1.1 q.1.2
  refine Continuous.congr ?_ fun q => (hform q).symm
  exact continuous_quotient_mk'.comp
    (((τ.continuous.comp (hδ.prodMk continuous_subtype_val.snd)).smul
      continuous_subtype_val.fst.fst).prodMk (FiberProd.continuous_snd.comp hδ))

/-- **Maps of associated bundles from a family with parameters** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem II.2.7 (p. 77), with a parameter space `P`). A map
`τ : Δ × P → T` with `τ((s, s') δ, p) = s' τ(δ, p) s⁻¹` defines the map
`(A ×_S X) × P → A ×_S X'`, `([a, x], p) ↦ [τ((x, x'), p) a, x']`. -/
def familyParam (τ : C(FiberProd hX hX' × P, T))
    (hτ : ∀ (st : S × S) δ p, τ (st • δ, p) = (st.2 : T) * τ (δ, p) * (st.1 : T)⁻¹) :
    C(BalancedProduct S A X × P, BalancedProduct S A X') :=
  ⟨familyParamFun hX hX' τ, continuous_familyParamFun hX hX' τ hτ⟩

theorem familyParam_mk (τ : C(FiberProd hX hX' × P, T))
    (hτ : ∀ (st : S × S) δ p, τ (st • δ, p) = (st.2 : T) * τ (δ, p) * (st.1 : T)⁻¹)
    (δ : FiberProd hX hX') (a : A) (p : P) :
    familyParam hX hX' τ hτ (BalancedProduct.mk S a δ.fst, p) =
      BalancedProduct.mk S (τ (δ, p) • a) δ.snd :=
  familyParamFun_mk hX hX' τ hτ δ a p

end Param

/-! ### Deformations of `T`-equivalences -/

section Deform

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] {S : Subgroup T}
  {A : Type*} [TopologicalSpace A] [MulAction T A] [ContinuousSMul T A]
  {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [MulAction S X] {pX : X → B}
  (hX : HasEquivariantCharts S pX) (hT : IsEmbedding (actionMap (T := T) A))

include hT in
/-- **A `T`-equivalence is homotopic to an `S`-equivalence through fibrewise `T`-maps**
(Bredon, *Introduction to Compact Transformation Groups*, Theorem V.3.3(b), p. 237). The maps
`Ψ_u` are `[a, x] ↦ [t a, x']` with `t ∈ T` on each fibre, and `Ψ_1` is `[a, x] ↦ [a, x']`. -/
theorem exists_fibrewiseHomotopy [T2Space B] [ParacompactSpace B]
    (e : ContinuousMap.HomotopyEquiv S T) (he : ∀ s, e s = (s : T))
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct S A X) //
      ∀ z, balancedProj S A pX (φ z) = balancedProj S A pX z})
    (hφ : IsGroupEquivalence hX hX ⊤ φ) :
    ∃ Ψ : C(BalancedProduct S A X × I, BalancedProduct S A X), (∀ z, Ψ (z, 0) = φ.1 z) ∧
      (∀ u x, ∃ t : T, ∃ x', pX x' = pX x ∧
        ∀ a, Ψ (BalancedProduct.mk S a x, u) = BalancedProduct.mk S (t • a) x') ∧
      ∀ x, ∃ x', ∀ a, Ψ (BalancedProduct.mk S a x, 1) = BalancedProduct.mk S a x' := by
  obtain ⟨τ, -, hτa, hτs⟩ := hφ.exists_continuous hX hX hT
  obtain ⟨τ', hτ's, hτ'0, hτ'1⟩ := exists_equivariantHomotopy_mem_subgroup hX hX e he τ hτs
  refine ⟨familyHomotopy hX hX τ' hτ's, fun z => ?_, fun u x => ?_, fun x => ?_⟩
  · obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
    let δ := FiberProd.ofFst hX hX x
    show familyHomotopy hX hX τ' hτ's (BalancedProduct.mk S a δ.fst, 0) =
      φ.1 (BalancedProduct.mk S a δ.fst)
    rw [familyHomotopy_mk, hτ'0, ← hτa, mk_familyOfMap]
  · let δ := FiberProd.ofFst hX hX x
    exact ⟨τ' (δ, u), δ.snd, δ.proj_eq.symm, fun a => familyHomotopy_mk hX hX τ' hτ's δ a u⟩
  · let δ := FiberProd.ofFst hX hX x
    let s : S := ⟨τ' (δ, 1), hτ'1 δ⟩
    refine ⟨s⁻¹ • δ.snd, fun a => (familyHomotopy_mk hX hX τ' hτ's δ a 1).trans ?_⟩
    rw [← BalancedProduct.mk_smul_left]
    rfl

include hT in
/-- **A homotopy of `T`-equivalences between `S`-equivalences is homotopic, keeping its ends
`S`-equivalences, to a homotopy of `S`-equivalences** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.3.3(b) (p. 237) for `(B × I, B × ∂I)`), for a deformation
retraction `Φ` of `T` onto `S` fixing `S`. All maps are `[a, x] ↦ [t a, x']` with `t ∈ T` on the
fibres. -/
theorem exists_fibrewiseHomotopy_rel [T2Space B] [ParacompactSpace B]
    (Φ : C(I × T, T)) (hΦ0 : ∀ φ, Φ (0, φ) = φ) (hΦ1 : ∀ φ, Φ (1, φ) ∈ S)
    (hΦS : ∀ u, ∀ φ ∈ S, Φ (u, φ) = φ)
    (Θ : C(BalancedProduct S A X × I, BalancedProduct S A X))
    (hΘp : ∀ z t, balancedProj S A pX (Θ (z, t)) = balancedProj S A pX z)
    (hΘ : ∀ t, IsGroupEquivalence hX hX ⊤
      ⟨Θ.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ t)), fun z => hΘp z t⟩)
    (hΘ0 : ∀ x, ∃ x', ∀ a, Θ (BalancedProduct.mk S a x, 0) = BalancedProduct.mk S a x')
    (hΘ1 : ∀ x, ∃ x', ∀ a, Θ (BalancedProduct.mk S a x, 1) = BalancedProduct.mk S a x') :
    ∃ Ψ : C(BalancedProduct S A X × (I × I), BalancedProduct S A X),
      (∀ z t, Ψ (z, (t, 0)) = Θ (z, t)) ∧
      (∀ p x, ∃ t : T, ∃ x', pX x' = pX x ∧
        ∀ a, Ψ (BalancedProduct.mk S a x, p) = BalancedProduct.mk S (t • a) x') ∧
      (∀ t x, ∃ x', ∀ a, Ψ (BalancedProduct.mk S a x, (t, 1)) = BalancedProduct.mk S a x') ∧
      (∀ r x, ∃ x', ∀ a, Ψ (BalancedProduct.mk S a x, (0, r)) = BalancedProduct.mk S a x') ∧
      ∀ r x, ∃ x', ∀ a, Ψ (BalancedProduct.mk S a x, (1, r)) = BalancedProduct.mk S a x' := by
  let Θt : I → {φ : C(BalancedProduct S A X, BalancedProduct S A X) //
      ∀ z, balancedProj S A pX (φ z) = balancedProj S A pX z} := fun t =>
    ⟨Θ.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ t)), fun z => hΘp z t⟩
  -- the family `(δ, t) ↦ Θ_t` on the fibres, jointly continuous
  let w : (FiberProd hX hX × I) × A →
      {w : X × BalancedProduct S A X // pX w.1 = balancedProj S A pX w.2} := fun q =>
    ⟨(q.1.1.snd, Θ (BalancedProduct.mk S q.2 q.1.1.fst, q.1.2)), by
      rw [hΘp, hX.proj_balancedProj_mk]; exact q.1.1.proj_eq.symm⟩
  have hw : Continuous w := ((FiberProd.continuous_snd.comp continuous_fst.fst).prodMk
    (Θ.continuous.comp ((continuous_quotient_mk'.comp (continuous_snd.prodMk
      (FiberProd.continuous_fst.comp continuous_fst.fst))).prodMk
        continuous_fst.snd))).subtype_mk _
  let fam : C((FiberProd hX hX × I) × A, A) :=
    ⟨fun q => (hX.pullbackHomeomorph.symm (w q)).1,
      continuous_fst.comp (hX.pullbackHomeomorph.symm.continuous.comp hw)⟩
  have hfam : ∀ δ t, ContinuousMap.curry fam (δ, t) = (familyOfMap hX hX (Θt t) δ).toMap :=
    fun δ t => ContinuousMap.ext fun a => rfl
  have hr : ∀ p, ContinuousMap.curry fam p ∈ range (actionMap (T := T) A) := fun p => by
    obtain ⟨t', -, ht'⟩ := hΘ p.2 p.1
    exact ⟨t', ContinuousMap.ext fun a => by rw [hfam p.1 p.2, ht' a]; rfl⟩
  obtain ⟨τ, hτ⟩ := exists_continuous_lift_of_isEmbedding hT (ContinuousMap.curry fam).continuous hr
  have hτa : ∀ δ t a, (familyOfMap hX hX (Θt t) δ).toMap a = τ (δ, t) • a := fun δ t a => by
    rw [← hfam, ← hτ]
    rfl
  have hτs : ∀ (st : S × S) δ t, τ (st • δ, t) = (st.2 : T) * τ (δ, t) * (st.1 : T)⁻¹ :=
    fun st δ t => by
      obtain ⟨τt, -, hτta, hτts⟩ := (hΘ t).exists_continuous hX hX hT
      have he : ∀ δ, τ (δ, t) = τt δ := fun δ => hT.injective (ContinuousMap.ext fun a => by
        rw [actionMap_apply, actionMap_apply, ← hτa, hτta])
      rw [he, he, hτts]
  have hmemS : ∀ t, (∀ x, ∃ x', ∀ a, Θ (BalancedProduct.mk S a x, t) =
      BalancedProduct.mk S a x') → ∀ δ, τ (δ, t) ∈ S := fun t ht δ => by
    obtain ⟨x', hx'⟩ := ht δ.fst
    have hmk : ∀ a, BalancedProduct.mk S (τ (δ, t) • a) δ.snd = BalancedProduct.mk S a x' :=
      fun a => by
        rw [← hτa, mk_familyOfMap]
        exact hx' a
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
    · rw [show τ (δ, t) = 1 from hT.injective (ContinuousMap.ext fun a => isEmptyElim a)]
      exact S.one_mem
    have hp : pX δ.snd = pX x' := by
      have h1 := congrArg (balancedProj S A pX) (hmk a₀)
      rwa [hX.proj_balancedProj_mk, hX.proj_balancedProj_mk] at h1
    obtain ⟨s, hs⟩ := hX.exists_smul_eq hp
    have hτs' : τ (δ, t) = ((s⁻¹ : S) : T) := hT.injective (ContinuousMap.ext fun a => by
      refine hX.eq_of_mk_eq (x := δ.snd) ?_
      rw [actionMap_apply, actionMap_apply, hmk, ← hs, balancedProduct_mk_smul_right]
      rfl)
    rw [hτs']
    exact (s⁻¹).2
  obtain ⟨τ', hτ's, hτ'0, hτ'1, hτ'l, hτ'r⟩ := exists_equivariantHomotopy_mem_subgroup_rel hX hX
    Φ hΦ0 hΦ1 hΦS τ hτs (hmemS 0 hΘ0) (hmemS 1 hΘ1)
  have hSf : ∀ p, (∀ δ, τ' (δ, p) ∈ S) → ∀ x, ∃ x', ∀ a,
      familyParam (A := A) hX hX τ' hτ's (BalancedProduct.mk S a x, p) =
        BalancedProduct.mk S a x' := fun p hp x => by
    let δ := FiberProd.ofFst hX hX x
    let s : S := ⟨τ' (δ, p), hp δ⟩
    refine ⟨s⁻¹ • δ.snd, fun a => (familyParam_mk hX hX τ' hτ's δ a p).trans ?_⟩
    rw [← BalancedProduct.mk_smul_left]
    rfl
  refine ⟨familyParam hX hX τ' hτ's, fun z t => ?_, fun p x => ?_,
    fun t => hSf _ fun δ => hτ'1 δ t, fun r => hSf _ fun δ => hτ'l δ r,
    fun r => hSf _ fun δ => hτ'r δ r⟩
  · obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
    let δ := FiberProd.ofFst hX hX x
    show familyParam hX hX τ' hτ's (BalancedProduct.mk S a δ.fst, (t, 0)) =
      Θ (BalancedProduct.mk S a δ.fst, t)
    rw [familyParam_mk, hτ'0, ← hτa, mk_familyOfMap]
    rfl
  · let δ := FiberProd.ofFst hX hX x
    exact ⟨τ' (δ, p), δ.snd, δ.proj_eq.symm, fun a => familyParam_mk hX hX τ' hτ's δ a p⟩

end Deform

/-! ### Self-equivalences of the tube -/

section Tube

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  {B : Type*} [TopologicalSpace B]
  {X : Type*} [TopologicalSpace X] [MulAction (straighteningHom hHK).range X] {pX : X → B}
  (hX : HasEquivariantCharts (straighteningHom hHK).range pX)
  [IsTopologicalGroup (straighteningGroup hHK)]
  [ContinuousSMul (straighteningGroup hHK)
    (TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap)]

attribute [local instance] smulCommClass_range_straighteningHom balancedProductSMulLeft

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "S'" => (straighteningHom hHK).range

include hH hK in
/-- **Equivariant bijections of the tube are `T`-equivalences** (Bredon, *Introduction to Compact
Transformation Groups*, proof of Theorem V.7.1, p. 262). An equivariant bijection of `M_π ×_S X`
over `B` preserving the height `M_π → I` is a `T`-equivalence, `T = Homeo_I^G(M_π)`: on the
fibres it is `[a, x] ↦ [t a, x']` with `t ∈ T`. -/
theorem isGroupEquivalence_top_of_bijective
    (Θ : C(BalancedProduct S' Mπ X, BalancedProduct S' Mπ X))
    (hΘp : ∀ z, balancedProj _ Mπ pX (Θ z) = balancedProj _ Mπ pX z) (hΘb : Bijective Θ)
    (hΘG : ∀ (g : G) z, Θ (g • z) = g • Θ z)
    (hΘh : ∀ m x m' x', Θ (BalancedProduct.mk _ m x) = BalancedProduct.mk _ m' x' →
      height π₀ m' = height π₀ m) :
    IsGroupEquivalence (T := straighteningGroup hHK) (A := Mπ) hX hX ⊤ ⟨Θ, hΘp⟩ := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace π₀
  intro δ
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : C(Mπ, Mπ), (familyOfMap hX hX ⟨Θ, hΘp⟩ δ).toMap = Φ := ⟨_, rfl⟩
  have hΦ : ∀ a, BalancedProduct.mk _ (Φ a) δ.snd = Θ (BalancedProduct.mk _ a δ.fst) :=
    fun a => by
      rw [← hΦdef]
      exact mk_familyOfMap hX hX _ δ a
  have hGΦ : ∀ (g : G) a, Φ (g • a) = g • Φ a := fun g a => by
    refine hX.eq_of_mk_eq (x := δ.snd) ?_
    rw [hΦ (g • a), ← smul_balancedProduct_mk, hΘG, ← hΦ a, smul_balancedProduct_mk]
  have hhΦ : ∀ a, height π₀ (Φ a) = height π₀ a := fun a => hΘh _ _ _ _ (hΦ a).symm
  have hbij : Bijective Φ := by
    refine ⟨fun a a' h => hX.eq_of_mk_eq (x := δ.fst) (hΘb.1 ?_), fun b => ?_⟩
    · rw [← hΦ, ← hΦ, h]
    · obtain ⟨z, hz⟩ := hΘb.2 (BalancedProduct.mk _ b δ.snd)
      induction z using Quotient.inductionOn with
      | h z =>
      obtain ⟨a', x'⟩ := z
      have hp : pX δ.fst = pX x' := by
        have h1 := hΘp (BalancedProduct.mk _ a' x')
        change balancedProj _ Mπ pX (Θ (BalancedProduct.mk _ a' x')) = _ at h1
        rw [hz, hX.proj_balancedProj_mk, hX.proj_balancedProj_mk] at h1
        rw [δ.proj_eq, h1]
      obtain ⟨s, hs⟩ := hX.exists_smul_eq hp
      refine ⟨s⁻¹ • a', hX.eq_of_mk_eq (x := δ.snd) ?_⟩
      rw [hΦ, BalancedProduct.mk_smul_left, inv_inv, hs]
      exact hz
  let t₀ : Mπ ≃ₜ Mπ := (equivariantHomeomorphOfBijective Φ hbij hGΦ).toHomeomorph
  exact ⟨⟨t₀, mem_equivariantHomeomorphOver.2 ⟨hGΦ, hhΦ⟩⟩, Subgroup.mem_top _,
    fun a => DFunLike.congr_fun hΦdef a⟩

end Tube

end TopComb
