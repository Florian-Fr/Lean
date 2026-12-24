module

public import TopComb.Covering.ClassifyingCW
public import TopComb.Covering.ContractibleFreeExample
public import TopComb.Covering.FiberBundleHomotopy
public import TopComb.Covering.FiberBundleMaps
public import TopComb.Covering.FreeCellularAction
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane

/-!
# Chapter 8, Sections 8.1 and 8.2: Principal bundles and classifying spaces

D. N. Kozlov, *Combinatorial Algebraic Topology*, pp. 114–119: 8.7–8.18.

A fibre bundle with fibre `F` is a continuous map `p : E → B` such that each point of `B` is in the
base set of a local trivialization `Bundle.Trivialization F p`. The pullback `f^*E` is the space
`InducedBundle p f` of the pairs `(b, e)` with `f(b) = p(e)`.

A principal `Γ`-bundle is a map `p : E → B` with `HasEquivariantCharts Γ p`, and `BundlesIso Γ p p'`
means that the bundles `p` and `p'` over the same base are isomorphic as principal `Γ`-bundles. The
Items 8.12–8.18 are about a group `Γ` without a topology, i.e. a discrete group.

The space `𝐄Γ` is `universalGSpace Γ`, the infinite join of copies of `Γ` with the colimit topology,
and `𝐁Γ` is its orbit space `classifyingSpace Γ`. The join of the first `n + 1` copies of `Γ` is the
subspace `joinStage Γ n`.
-/

@[expose] public section

noncomputable section

open Set Topology Topology.RelCWComplex MulAction Function Bundle TauCeti
open TopComb TopComb.MilnorJoin

namespace CombinatorialAlgebraicTopology

/-! ### Fibre bundles -/

section FiberBundles

variable {E E₁ E₂ B B₁ B₂ F F₁ F₂ : Type*} [TopologicalSpace E] [TopologicalSpace E₁]
  [TopologicalSpace E₂] [TopologicalSpace B] [TopologicalSpace B₁] [TopologicalSpace B₂]
  [TopologicalSpace F] [TopologicalSpace F₁] [TopologicalSpace F₂]

/-- **Proposition 8.7** (p. 114). Let `(f_E, f_B)` be a bundle map between fibre bundles
`p₁ : E₁ → B₁` and `p₂ : E₂ → B₂`: the diagram commutes, and `f_E` maps each fibre homeomorphically
to a fibre. Then `e ↦ (p₁(e), f_E(e))` is an isomorphism from `p₁` to the pullback of `p₂` along
`f_B`. Here the fibre of `p₁` is a locally compact, locally connected Hausdorff space, for instance
a locally finite CW complex. -/
theorem proposition_8_7 [T2Space F₁] [LocallyCompactSpace F₁] [LocallyConnectedSpace F₁]
    {p₁ : E₁ → B₁} {p₂ : E₂ → B₂} (hp₁ : Continuous p₁)
    (h₁ : ∀ b, ∃ τ : Trivialization F₁ p₁, b ∈ τ.baseSet)
    (h₂ : ∀ b, ∃ τ : Trivialization F₂ p₂, b ∈ τ.baseSet) {fE : E₁ → E₂} {fB : B₁ → B₂}
    (hfE : Continuous fE) (hfB : Continuous fB) (h : ∀ e, p₂ (fE e) = fB (p₁ e))
    (hfib : ∀ b, IsHomeomorph (MapsTo.restrict fE (p₁ ⁻¹' {b}) (p₂ ⁻¹' {fB b})
      fun e he ↦ (h e).trans (congrArg fB he))) :
    ∃ Φ : E₁ ≃ₜ InducedBundle p₂ fB, ∀ e, (Φ e).proj = p₁ e ∧ (Φ e).toTotal = fE e :=
  exists_homeomorph_inducedBundle_of_fiberwise hp₁ h₁ h₂ hfE hfB h hfib

/-- **Theorem 8.8** (p. 114). Let `p : E → B` be a fibre bundle, and let `f, g : B₁ → B` be
homotopic maps. Then the pullbacks `f^*E` and `g^*E` are isomorphic. The space `B₁` is a paracompact
Hausdorff space, for instance a CW complex; no condition on the fibre is needed. -/
theorem theorem_8_8 [T2Space B₁] [ParacompactSpace B₁] {p : E → B}
    (h : ∀ b, ∃ τ : Trivialization F p, b ∈ τ.baseSet) {f g : C(B₁, B)} (H : f.Homotopic g) :
    ∃ Φ : InducedBundle p f ≃ₜ InducedBundle p g, ∀ z, (Φ z).proj = z.proj :=
  exists_homeomorph_inducedBundle_of_homotopic h H

/-- **Theorem 8.9** (p. 114). Every fibre bundle over a contractible paracompact Hausdorff space is
trivial. -/
theorem theorem_8_9 [T2Space B] [ParacompactSpace B] [ContractibleSpace B] {p : E → B}
    (hp : Continuous p) (h : ∀ b, ∃ τ : Trivialization F p, b ∈ τ.baseSet) :
    ∃ Φ : E ≃ₜ B × F, ∀ e, (Φ e).1 = p e :=
  exists_homeomorph_prod_of_contractibleSpace hp h

/-- CW complexes are paracompact, so Theorems 8.8 and 8.9 hold for all CW complexes. -/
theorem theorem_8_8_paracompact {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : ParacompactSpace X :=
  paracompactSpace_of_cwComplex

end FiberBundles

/-! ### Principal bundles -/

section PrincipalBundles

variable {Γ E E₁ E₂ B B₁ B₂ : Type*} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace E]
  [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B] [TopologicalSpace B₁]
  [TopologicalSpace B₂] [MulAction Γ E] [MulAction Γ E₁] [MulAction Γ E₂]

/-- **Definition 8.10** (p. 114). A continuous map `p : E → B` from a space with an action of the
topological group `Γ` is a **principal `Γ`-bundle** if (1) `p(g e) = p(e)` for all `e` and `g`, and
(2) each point of `B` has an open neighbourhood `U` with a `Γ`-homeomorphism
`h : p⁻¹(U) → U × Γ` over `U`, where `Γ` acts on `U × Γ` by multiplication of the second term. -/
theorem definition_8_10 {p : E → B} :
    HasEquivariantCharts Γ p ↔ Continuous p ∧ (∀ (g : Γ) e, p (g • e) = p e) ∧
      ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ h : p ⁻¹' U ≃ₜ U × Γ,
        (∀ e, ((h e).1 : B) = p e) ∧
          ∀ (g : Γ) (e e' : p ⁻¹' U), (e' : E) = g • (e : E) → (h e').2 = g * (h e).2 := by
  constructor
  · intro h
    refine ⟨h.continuous_proj, h.proj_smul, fun b ↦ ?_⟩
    obtain ⟨φ, hφ, hb⟩ := h.exists_chart b
    refine ⟨φ.base, φ.isOpen_base, hb, φ.toHomeomorph.symm.trans (.prodComm _ _),
      fun e ↦ φ.coe_inv_snd e.1 e.2, fun g e e' he ↦ ?_⟩
    refine congrArg Prod.fst ((φ.inv_eq_iff e'.2 (z := (g * (φ.inv e.1 e.2).1,
      (φ.inv e.1 e.2).2))).2 ?_)
    exact (hφ g _ _).trans ((congrArg (g • ·) (φ.apply_inv _ e.2)).trans he.symm)
  · rintro ⟨hp, h1, h2⟩
    refine ⟨hp, fun b ↦ ?_⟩
    obtain ⟨U, hU, hb, h, hfst, hsnd⟩ := h2 b
    refine ⟨⟨U, hU, (Homeomorph.prodComm _ _).trans h.symm, fun z ↦ ?_⟩, fun g k u ↦ ?_, hb⟩
    · refine (hfst _).symm.trans ?_
      exact congrArg (fun z : U × Γ ↦ (z.1 : B)) (h.apply_symm_apply z.swap)
    · let e : p ⁻¹' U := h.symm (u, k)
      have he : h e = (u, k) := h.apply_symm_apply _
      let e' : p ⁻¹' U := ⟨g • e.1, by
        rw [mem_preimage, h1]
        exact e.2⟩
      have he' : h e' = (u, g * k) := by
        refine Prod.ext (Subtype.ext ?_) ((hsnd g e e' rfl).trans (by rw [he]))
        rw [hfst, h1, ← hfst, he]
      exact congrArg Subtype.val ((h.symm_apply_eq).2 he'.symm)

/-- Definition 8.10 for a discrete group (p. 114): a principal `Γ`-bundle is the same as a covering
map whose fibres are the orbits of an action of `Γ` such that each point has a neighbourhood which
is disjoint from its translates. -/
theorem definition_8_10_covering [DiscreteTopology Γ] {p : E → B} :
    HasEquivariantCharts Γ p ↔ IsQuotientCoveringMap p Γ :=
  hasEquivariantCharts_iff_isQuotientCoveringMap

/-- **Definition 8.11** (p. 114). A principal `Γ`-bundle map between principal `Γ`-bundles
`p₁ : E₁ → B₁` and `p₂ : E₂ → B₂` is an equivariant map `f_E : E₁ → E₂` over a map `f_B : B₁ → B₂`.
Such a map restricts to homeomorphisms between the fibres, so it is a bundle map. -/
theorem definition_8_11 [IsTopologicalGroup Γ] {p₁ : E₁ → B₁} {p₂ : E₂ → B₂}
    (h₁ : HasEquivariantCharts Γ p₁) (h₂ : HasEquivariantCharts Γ p₂) (fE : EquivariantMap Γ E₁ E₂)
    (fB : C(B₁, B₂)) (h : ∀ e, p₂ (fE e) = fB (p₁ e)) (b : B₁) :
    IsHomeomorph (MapsTo.restrict fE (p₁ ⁻¹' {b}) (p₂ ⁻¹' {fB b})
      fun e he ↦ (h e).trans (congrArg fB he)) := by
  obtain ⟨Φ, hΦ⟩ := h₂.exists_inducedBundle_homeomorph h₁ fB fE h
  have hinv (e : p₂ ⁻¹' {fB b}) : p₁ (Φ.symm ⟨(b, e.1), e.2.symm⟩) = b ∧
      fE (Φ.symm ⟨(b, e.1), e.2.symm⟩) = e.1 := by
    have h1 := hΦ (Φ.symm ⟨(b, e.1), e.2.symm⟩)
    rw [Φ.apply_symm_apply] at h1
    exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
  let Ψ : p₁ ⁻¹' {b} ≃ₜ p₂ ⁻¹' {fB b} :=
    { toFun := MapsTo.restrict fE _ _ fun e he ↦ (h e).trans (congrArg fB he)
      invFun e := ⟨Φ.symm ⟨(b, e.1), e.2.symm⟩, (hinv e).1⟩
      left_inv e := by
        refine Subtype.ext ((Φ.symm_apply_eq).2 (Subtype.ext ?_))
        exact (Prod.ext e.2.symm rfl : (b, fE e.1) = (p₁ e.1, fE e.1)).trans (hΦ e.1).symm
      right_inv e := Subtype.ext (hinv e).2
      continuous_toFun := (fE.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp ((continuous_const.prodMk
        continuous_subtype_val).subtype_mk fun e ↦ e.2.symm)).subtype_mk fun e ↦ (hinv e).1 }
  exact Ψ.isHomeomorph

/-- **Proposition 8.7 for principal bundles** (p. 114). Let `(f_E, f_B)` be a principal `Γ`-bundle
map. Then `e ↦ (p₁(e), f_E(e))` is an isomorphism from `p₁` to the pullback of `p₂` along `f_B`. The
topological group `Γ` and the base spaces are arbitrary. -/
theorem proposition_8_7_principal [IsTopologicalGroup Γ] {p₁ : E₁ → B₁} {p₂ : E₂ → B₂}
    (h₁ : HasEquivariantCharts Γ p₁) (h₂ : HasEquivariantCharts Γ p₂) (fE : EquivariantMap Γ E₁ E₂)
    (fB : C(B₁, B₂)) (h : ∀ e, p₂ (fE e) = fB (p₁ e)) :
    letI := InducedBundle.mulAction (f := fB) h₂.proj_smul
    BundlesIso Γ p₁ (InducedBundle.proj : InducedBundle p₂ fB → B₁) :=
  h₂.bundlesIso_inducedBundle h₁ fB fE h

/-- **Theorem 8.8 for principal bundles** (p. 114). The pullbacks of a principal `Γ`-bundle along
homotopic maps `f, g : B₁ → B` are isomorphic as principal `Γ`-bundles, if `B₁` is a paracompact
Hausdorff space. -/
theorem theorem_8_8_principal [IsTopologicalGroup Γ] [T2Space B₁] [ParacompactSpace B₁] {p : E → B}
    (h : HasEquivariantCharts Γ p) {f g : C(B₁, B)} (H : f.Homotopic g) :
    letI := InducedBundle.mulAction (f := f) h.proj_smul
    letI := InducedBundle.mulAction (f := g) h.proj_smul
    BundlesIso Γ (InducedBundle.proj : InducedBundle p f → B₁)
      (InducedBundle.proj : InducedBundle p g → B₁) :=
  h.bundlesIso_of_homotopic H

/-- **Theorem 8.8 for principal bundles of discrete groups** (p. 114): the pullbacks along homotopic
maps are isomorphic, without a condition on the spaces. -/
theorem theorem_8_8_discrete [IsTopologicalGroup Γ] [DiscreteTopology Γ] {p : E → B}
    (h : HasEquivariantCharts Γ p) {f g : C(B₁, B)} (H : f.Homotopic g) :
    letI := InducedBundle.mulAction (f := f) h.proj_smul
    letI := InducedBundle.mulAction (f := g) h.proj_smul
    BundlesIso Γ (InducedBundle.proj : InducedBundle p f → B₁)
      (InducedBundle.proj : InducedBundle p g → B₁) :=
  h.bundlesIso_of_homotopic_of_discrete H

/-- **Theorem 8.9 for principal bundles of discrete groups** (p. 114): a principal `Γ`-bundle over a
contractible space `B` is isomorphic to `B × Γ`, without a further condition on `B`. -/
theorem theorem_8_9_discrete [DiscreteTopology Γ] [ContractibleSpace B] {p : E → B}
    (h : HasEquivariantCharts Γ p) :
    ∃ Φ : E ≃ₜ B × Γ, (∀ e, (Φ e).1 = p e) ∧ ∀ (g : Γ) e, Φ (g • e) = (p e, g * (Φ e).2) :=
  h.exists_homeomorph_prod_of_contractibleSpace_of_discrete

end PrincipalBundles

/-! ### Spaces with a free action -/

section FreeActions

variable {Γ X Y : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y] [MulAction Γ X]
  [MulAction Γ Y]

omit [TopologicalSpace X] in
/-- **Definition 8.12** (p. 115). A `Γ`-space is a space with a **free** action of `Γ`: if `γ ≠ 1`,
then `γ x ≠ x` for all `x`. -/
theorem definition_8_12 : IsFreeAction Γ X ↔ ∀ (x : X) (γ : Γ), γ ≠ 1 → γ • x ≠ x :=
  ⟨fun h _ _ hγ hx ↦ hγ (h hx), fun h γ x hx ↦ by_contra fun hγ ↦ h x γ hγ hx⟩

/-- **Definition 8.12, `Γ`-maps** (p. 115): a `Γ`-map is a continuous map which commutes with the
actions. -/
theorem definition_8_12_map (f : C(X, Y)) :
    (∃ F : EquivariantMap Γ X Y, ⇑F = f) ↔ ∀ (γ : Γ) x, f (γ • x) = γ • f x :=
  ⟨fun ⟨F, hF⟩ γ x ↦ hF ▸ F.map_smul γ x, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

/-- **Free actions of finite groups** (pp. 114–115): the orbit map of a free action of a finite
group on a Hausdorff space is a principal bundle. -/
theorem definition_8_12_finite [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ] [T2Space X]
    [ContinuousConstSMul Γ X] (h : IsFreeAction Γ X) :
    HasEquivariantCharts Γ (Quotient.mk (orbitRel Γ X)) :=
  h.isQuotientCoveringMap_of_finite.hasEquivariantCharts

/-- **Free cellular actions** (pp. 114–115): the orbit map of a free cellular action of a discrete
group on a CW complex is a principal bundle. The hypothesis on the action is that each group element
maps each skeleton to itself. -/
theorem definition_8_12_cellular {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {X : Type*} [TopologicalSpace X] [MulAction Γ X] [T2Space X] [ContinuousSMul Γ X]
    [CWComplex (univ : Set X)] (h : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) :
    HasEquivariantCharts Γ (Quotient.mk (orbitRel Γ X)) :=
  hasEquivariantCharts_of_numerable (h.isNumerablePrincipal_of_cwComplex hsk)

end FreeActions

/-! ### The classifying space -/

section ClassifyingSpace

variable (Γ : Type*) [Group Γ]

/-- **Definition 8.13** (p. 116). The **classifying space** `𝐁Γ` is the quotient space `𝐄Γ / Γ`. -/
theorem definition_8_13 :
    ∃ e : orbitRel.Quotient Γ (universalGSpace Γ) ≃ₜ classifyingSpace Γ,
      ∀ x, e (Quotient.mk _ x) = classifyingSpaceProj Γ x :=
  ⟨orbitHomeomorphOfIsQuotientMap (isQuotientMap_classifyingSpaceProj Γ)
    (fun g x ↦ classifyingSpaceProj_smul g x) fun _ _ h ↦ classifyingSpaceProj_eq_iff.1 h.symm,
    fun _ ↦ rfl⟩

/-- **The universal bundle** (p. 116): the group `Γ` acts freely on `𝐄Γ`, and `𝐄Γ → 𝐁Γ` is a
principal `Γ`-bundle. -/
theorem section_8_2_2_universal_bundle (Γ : Type) [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] :
    IsFreeAction Γ (universalGSpace Γ) ∧ HasEquivariantCharts Γ (classifyingSpaceProj Γ) :=
  ⟨fun _ _ h ↦ (hasEquivariantCharts_classifyingSpaceProj Γ).eq_one_of_smul_eq h,
    hasEquivariantCharts_classifyingSpaceProj Γ⟩

/-- **The classifying space is a `K(Γ, 1)`-space** (p. 116). -/
theorem section_8_2_2_eilenberg_maclane (Γ : Type) [Group Γ] :
    IsEilenbergMacLaneSpaceOne Γ (classifyingSpace Γ) (classifyingSpaceBasepoint Γ) :=
  isEilenbergMacLaneSpaceOne_classifyingSpace Γ

/-- **Milnor's construction and display (8.1)** (p. 116). The space `𝐄Γ` is the colimit of the
finite joins `Γ ↪ Γ * Γ ↪ Γ * Γ * Γ ↪ ⋯`: the join of `n + 1` copies of `Γ` is homeomorphic to a
closed subspace `joinStage Γ n` which is invariant under the group, these subspaces are increasing
with union `𝐄Γ`, and a subset of `𝐄Γ` is closed if its intersections with them are closed. -/
theorem display_8_1 :
    (∀ n, Nonempty ((TauCeti.indexedJoin fun _ : Fin (n + 1) ↦
        Γ).Realization ≃ₜ joinStage Γ n) ∧ IsClosed (joinStage Γ n : Set (universalGSpace Γ))) ∧
      (Monotone fun n ↦ (joinStage Γ n : Set (universalGSpace Γ))) ∧
      ⋃ n, (joinStage Γ n : Set (universalGSpace Γ)) = univ ∧
      ∀ S : Set (universalGSpace Γ), IsClosed S ↔ ∀ n, IsClosed (S ∩ joinStage Γ n) :=
  ⟨fun n ↦ ⟨⟨joinStageHomeomorph Γ n⟩, isClosed_joinStage Γ n⟩, joinStage_mono Γ,
    iUnion_joinStage Γ, fun _ ↦ isClosed_iff_joinStage⟩

/-- Display (8.1), maps (p. 116): a map on `𝐄Γ` is continuous if its restrictions to the finite
joins are continuous. -/
theorem display_8_1_maps {Z : Type*} [TopologicalSpace Z] {f : universalGSpace Γ → Z} :
    Continuous f ↔ ∀ n, ContinuousOn f (joinStage Γ n) :=
  continuous_iff_joinStage

/-- **Proposition 8.14** (p. 116). The space `𝐄Γ` obtained by the Milnor construction is
contractible. -/
theorem proposition_8_14 : ContractibleSpace (universalGSpace Γ) := inferInstance

/-- Proposition 8.14, connectivity of the finite joins (p. 116): the join of `n + 1` copies of `Γ`
is nonempty and its homotopy groups in the dimensions less than `n` are trivial, i.e. it is `(n -
1)`-connected. -/
theorem proposition_8_14_connectivity (n : ℕ) : TopologicalSpace.IsConnBelow n (joinStage Γ n) :=
  isConnBelow_joinStage Γ n

end ClassifyingSpace

/-! ### Universality -/

section Universality

variable {Γ : Type} [Group Γ]

/-- **Theorem 8.15** (p. 117). Let `E₁` and `E₂` be contractible CW complexes with free cellular
actions of `Γ`. Then there is a `Γ`-homotopy equivalence between `E₁` and `E₂`. -/
theorem theorem_8_15 [TopologicalSpace Γ] [DiscreteTopology Γ] {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [T2Space E₁] [T2Space E₂] [MulAction Γ E₁]
    [MulAction Γ E₂] [ContinuousSMul Γ E₁] [ContinuousSMul Γ E₂] [CWComplex (univ : Set E₁)]
    [CWComplex (univ : Set E₂)] [ContractibleSpace E₁] [ContractibleSpace E₂]
    (h₁ : IsFreeAction Γ E₁) (h₂ : IsFreeAction Γ E₂)
    (hsk₁ : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set E₁) n : Set E₁),
      g • x ∈ (skeletonLT (univ : Set E₁) n : Set E₁))
    (hsk₂ : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set E₂) n : Set E₂),
      g • x ∈ (skeletonLT (univ : Set E₂) n : Set E₂)) :
    Nonempty (EquivariantHomotopyEquiv Γ E₁ E₂) :=
  h₁.nonempty_equivariantHomotopyEquiv_of_cwComplex h₂ hsk₁ hsk₂

/-- **Theorem 8.15 for principal bundles** (p. 117). Let `E₁` and `E₂` be contractible spaces with
actions of `Γ` whose orbit maps are numerable principal `Γ`-bundles. Then there is a `Γ`-homotopy
equivalence between `E₁` and `E₂`. -/
theorem theorem_8_15_numerable [TopologicalSpace Γ] [DiscreteTopology Γ] {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [MulAction Γ E₁] [MulAction Γ E₂]
    [ContinuousSMul Γ E₁] [ContinuousSMul Γ E₂] [ContractibleSpace E₁] [ContractibleSpace E₂]
    (h₁ : IsNumerablePrincipal Γ E₁) (h₂ : IsNumerablePrincipal Γ E₂) :
    Nonempty (EquivariantHomotopyEquiv Γ E₁ E₂) :=
  nonempty_equivariantHomotopyEquiv_of_contractible h₁ h₂

/-- **Theorem 8.15, orbit spaces** (p. 117): the orbit spaces of `Γ`-homotopy equivalent spaces are
homotopy equivalent. -/
theorem theorem_8_15_orbit_spaces {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [MulAction Γ E₁] [MulAction Γ E₂] (e : EquivariantHomotopyEquiv Γ E₁ E₂) :
    Nonempty (ContinuousMap.HomotopyEquiv (orbitRel.Quotient Γ E₁) (orbitRel.Quotient Γ E₂)) :=
  ⟨e.orbitHomotopyEquiv⟩

/-- **Theorem 8.15, the condition on the spaces** (p. 117). The additive group of the rational
numbers acts on the real line by translations. The action is free, each group element acts by a
homeomorphism, and the real line is contractible, but there is no equivariant map from the real line
to `𝐄Γ`. So in Theorem 8.15 a condition on the actions is needed, such as the existence of invariant
CW structures. -/
theorem theorem_8_15_condition :
    letI := ratTranslation
    IsFreeAction (Multiplicative ℚ) ℝ ∧ ContinuousConstSMul (Multiplicative ℚ) ℝ ∧
      ContractibleSpace ℝ ∧
        IsEmpty (EquivariantMap (Multiplicative ℚ) ℝ (universalGSpace (Multiplicative ℚ))) :=
  isEmpty_equivariantMap_real_universalGSpace

/-- **Proposition 8.16** (p. 117). Let `X` be a CW complex with a free cellular action of `Γ`. Then
there is a `Γ`-map `w : X → 𝐄Γ` which maps the `n`-skeleton of `X` to the join of the first `n + 1`
factors, for all `n`. -/
theorem proposition_8_16 {Γ X : Type*} [Group Γ] [TopologicalSpace X] [T2Space X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] [CWComplex (univ : Set X)] (hfree : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) :
    ∃ w : EquivariantMap Γ X (universalGSpace Γ), ∀ n : ℕ,
      ∀ x ∈ (skeleton (univ : Set X) n : Set X), w x ∈ joinStage Γ n :=
  hfree.exists_map_universalGSpace_of_cwComplex hsk

/-- **Proposition 8.16, finite dimension** (p. 117): if `d` is the dimension of `X`, then the image
of the map is contained in the first `d + 1` factors. -/
theorem proposition_8_16_dimension {Γ X : Type*} [Group Γ] [TopologicalSpace X] [T2Space X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [CWComplex (univ : Set X)]
    (hfree : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) {d : ℕ}
    (hd : (skeleton (univ : Set X) d : Set X) = univ) :
    ∃ w : EquivariantMap Γ X (universalGSpace Γ), ∀ x, w x ∈ joinStage Γ d :=
  hfree.exists_map_joinStage_of_cwComplex hsk hd

/-- **Proposition 8.16, the cells** (p. 118): a free action whose elements map each skeleton to
itself permutes the open cells of each dimension, and only the unit element maps a cell to itself.
-/
theorem proposition_8_16_cells {Γ X : Type*} [Group Γ] [TopologicalSpace X] [T2Space X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [CWComplex (univ : Set X)]
    (hfree : IsFreeAction Γ X)
    (hsk : ∀ (g : Γ) (n : ℕ), ∀ x ∈ (skeletonLT (univ : Set X) n : Set X),
      g • x ∈ (skeletonLT (univ : Set X) n : Set X)) (g : Γ) (n : ℕ)
    (i : cell (univ : Set X) n) :
    (∃ j : cell (univ : Set X) n, (g • ·) '' openCell n i = openCell n j) ∧
      ((g • ·) '' openCell n i = openCell n i → g = 1) :=
  ⟨exists_smul_openCell_eq_of_smul_mem_skeletonLT hsk g n i, fun h ↦
    hfree.eq_one_of_smul_openCell
      (fun g n i ↦ exists_smul_openCell_eq_of_smul_mem_skeletonLT hsk g n i) h⟩

/-- **Theorem 8.17** (p. 118). For every space `X` with an action of `Γ`, any two `Γ`-maps
`f, g : X → 𝐄Γ` are `Γ`-homotopic. -/
theorem theorem_8_17 {X : Type*} [TopologicalSpace X] [MulAction Γ X]
    (f g : EquivariantMap Γ X (universalGSpace Γ)) : EquivariantHomotopic f g :=
  equivariantHomotopic_universalGSpace f g

/-- **Theorem 8.17, orbit spaces** (p. 118): the induced maps `f/Γ, g/Γ : X/Γ → 𝐁Γ` are
homotopic. -/
theorem theorem_8_17_orbit_spaces {X : Type*} [TopologicalSpace X] [MulAction Γ X]
    (f g : EquivariantMap Γ X (universalGSpace Γ)) : f.orbitMap.Homotopic g.orbitMap :=
  homotopic_orbitMap_universalGSpace f g

/-! ### The classification theorem -/

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- **Theorem 8.18, the classification of principal bundles** (p. 119). For a CW complex `X` and a
discrete group `Γ`, the function `P` from the set `[X, 𝐁Γ]` of homotopy classes to the set of
isomorphism classes of principal `Γ`-bundles over `X`, which maps the class of `f` to the class of
the pullback of the universal bundle along `f`, is a bijection. -/
theorem theorem_8_18 (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] (X : Type)
    [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :
    Bijective (pullbackClass Γ X) :=
  bijective_pullbackClass Γ X

/-- **Theorem 8.18, the classes of principal bundles** (p. 119). For a paracompact Hausdorff space
`X`, for instance a CW complex, each principal `Γ`-bundle over `X` in the sense of Definition 8.10
has a class, and two principal `Γ`-bundles have the same class if and only if they are isomorphic.
-/
theorem theorem_8_18_classes {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {E E' : Type} [TopologicalSpace E] [TopologicalSpace E'] [MulAction Γ E] [MulAction Γ E']
    {p : E → X} {p' : E' → X} (h : HasEquivariantCharts Γ p) (h' : HasEquivariantCharts Γ p') :
    PrincipalBundleClasses.mk (NumerablePrincipalBundle.ofCharts h) =
      PrincipalBundleClasses.mk (NumerablePrincipalBundle.ofCharts h') ↔ BundlesIso Γ p p' :=
  PrincipalBundleClasses.mk_eq_mk_iff

/-- **Theorem 8.18 in terms of maps** (p. 119). Each principal `Γ`-bundle over a CW complex `X` is
isomorphic to the pullback of the universal bundle along a map `f : X → 𝐁Γ`, and `f` is unique up to
homotopy. -/
theorem theorem_8_18_maps {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    {E : Type*} [TopologicalSpace E] [MulAction Γ E] {p : E → X} (h : HasEquivariantCharts Γ p) :
    ∃ f : C(X, classifyingSpace Γ), BundlesIso Γ p (universalPullbackProj f) ∧
      ∀ g : C(X, classifyingSpace Γ), BundlesIso Γ p (universalPullbackProj g) → f.Homotopic g :=
  h.exists_universalPullback_of_cwComplex

/-- **Theorem 8.18, naturality** (p. 119): the bijection is compatible with the maps given by a
continuous map `φ : Y → X`. -/
theorem theorem_8_18_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(Y, X)) (a : ContinuousMap.Homotopic.Quotient X (classifyingSpace Γ)) :
    pullbackClass Γ Y (a.compLeft φ) = (pullbackClass Γ X a).pullback φ :=
  pullbackClass_compLeft φ a

end Universality

end CombinatorialAlgebraicTopology
