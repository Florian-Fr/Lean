module

public import TopComb.TransformationGroups.Homogeneous

/-!
# The topological group of homeomorphisms of a compact Hausdorff space

The group `X ≃ₜ X` of self-homeomorphisms of a space `X` carries the compact-open topology
induced by the inclusion into `C(X, X)` (`TopComb.homeomorphCompactOpen`). For compact Hausdorff
`X` it is a topological group (`TopComb.isTopologicalGroup_homeomorph`): composition is continuous
since `X` is locally compact, and `e ↦ e⁻¹` is continuous since `e⁻¹(K) ⊆ U` exactly when
`e(X ∖ U) ⊆ X ∖ K`.

For a `G`-space `X` and a map `p : X → Y`, `TopComb.equivariantHomeomorphOver G p` is the group
`Homeo_Y^G(X)` of equivariant self-homeomorphisms of `X` over `Y` (those with `p ∘ e = p`), a
subgroup of `X ≃ₜ X`; this is the group `Homeo_I^G(M_π)` of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), Section V.4 (p. 238), for `Y = I`.
Conjugation by a homeomorphism `X ≃ₜ X'` is a homeomorphism `(X ≃ₜ X) ≃ₜ (X' ≃ₜ X')`
(`TopComb.homeomorphConj`).
-/

@[expose] public section

open Set Topology

namespace TopComb

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- **The compact-open topology on the homeomorphism group**: the topology on `X ≃ₜ X` induced
by the inclusion `e ↦ e` into `C(X, X)` with the compact-open topology. A scoped instance of
`TopComb.CompactOpenHomeomorph`. -/
@[instance_reducible] def homeomorphCompactOpen : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced (fun e : X ≃ₜ X => (e : C(X, X))) ContinuousMap.compactOpen

namespace CompactOpenHomeomorph

attribute [scoped instance] homeomorphCompactOpen

end CompactOpenHomeomorph

open scoped CompactOpenHomeomorph

theorem isInducing_homeomorph_toContinuousMap :
    IsInducing fun e : X ≃ₜ X => (e : C(X, X)) :=
  ⟨rfl⟩

theorem continuous_homeomorph_toContinuousMap : Continuous fun e : X ≃ₜ X => (e : C(X, X)) :=
  isInducing_homeomorph_toContinuousMap.continuous

theorem isEmbedding_homeomorph_toContinuousMap :
    IsEmbedding fun e : X ≃ₜ X => (e : C(X, X)) :=
  ⟨isInducing_homeomorph_toContinuousMap, fun _ _ h =>
    Homeomorph.ext fun x => congrArg (fun f : C(X, X) => f x) h⟩

/-- For Hausdorff `X`, the homeomorphism group is Hausdorff. -/
instance t2Space_homeomorph [T2Space X] : T2Space (X ≃ₜ X) :=
  isEmbedding_homeomorph_toContinuousMap.t2Space

/-- A family of homeomorphisms is continuous in the compact-open topology exactly when it is
continuous as a family of maps. -/
theorem continuous_homeomorph_iff {Z : Type*} [TopologicalSpace Z] {f : Z → X ≃ₜ X} :
    Continuous f ↔ Continuous fun z => (f z : C(X, X)) :=
  isInducing_homeomorph_toContinuousMap.continuous_iff

/-- For locally compact `X`, composition of homeomorphisms is continuous. -/
theorem continuous_homeomorph_mul [LocallyCompactSpace X] :
    Continuous fun p : (X ≃ₜ X) × (X ≃ₜ X) => p.1 * p.2 := by
  rw [continuous_homeomorph_iff]
  have h := (ContinuousMap.continuous_comp' (X := X) (Y := X) (Z := X)).comp
    ((continuous_homeomorph_toContinuousMap.comp continuous_snd).prodMk
      (continuous_homeomorph_toContinuousMap.comp continuous_fst))
  exact h.congr fun p => rfl

/-- For compact Hausdorff `X`, inversion of homeomorphisms is continuous: `e⁻¹` maps `K` into `U`
exactly when `e` maps `X ∖ U` into `X ∖ K`. -/
theorem continuous_homeomorph_inv [CompactSpace X] [T2Space X] :
    Continuous fun e : X ≃ₜ X => e⁻¹ := by
  rw [continuous_homeomorph_iff, ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  have : {e : X ≃ₜ X | MapsTo ((e⁻¹ : X ≃ₜ X) : C(X, X)) K U} =
      (fun e : X ≃ₜ X => (e : C(X, X))) ⁻¹' {f | MapsTo f Uᶜ Kᶜ} := by
    ext e
    simp only [mem_ofPred_eq, mem_preimage, ContinuousMap.coe_ofClass]
    constructor
    · intro h x hx hex
      exact hx (by simpa using h hex)
    · intro h y hy
      by_contra hyU
      exact h hyU (by simpa using hy)
  rw [this]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hU.isClosed_compl.isCompact
    hK.isClosed.isOpen_compl).preimage continuous_homeomorph_toContinuousMap

/-- **The homeomorphism group of a compact Hausdorff space is a topological group** in the
compact-open topology. -/
instance isTopologicalGroup_homeomorph [CompactSpace X] [T2Space X] :
    IsTopologicalGroup (X ≃ₜ X) where
  continuous_mul := continuous_homeomorph_mul
  continuous_inv := continuous_homeomorph_inv

/-- **Conjugation by a homeomorphism.** A homeomorphism `θ : X ≃ₜ X'` induces the isomorphism
`e ↦ θ e θ⁻¹` of homeomorphism groups. -/
def homeomorphConjEquiv {X' : Type*} [TopologicalSpace X'] (θ : X ≃ₜ X') :
    (X ≃ₜ X) ≃* (X' ≃ₜ X') where
  toFun e := (θ.symm.trans e).trans θ
  invFun e := (θ.trans e).trans θ.symm
  left_inv e := by ext x; simp
  right_inv e := by ext x; simp
  map_mul' e f := by ext x; simp

@[simp]
theorem homeomorphConjEquiv_apply {X' : Type*} [TopologicalSpace X'] (θ : X ≃ₜ X')
    (e : X ≃ₜ X) (x : X') : homeomorphConjEquiv θ e x = θ (e (θ.symm x)) :=
  rfl

/-- Conjugation by a homeomorphism `θ : X ≃ₜ X'` is a homeomorphism of homeomorphism groups. -/
def homeomorphConj {X' : Type*} [TopologicalSpace X'] (θ : X ≃ₜ X') : (X ≃ₜ X) ≃ₜ (X' ≃ₜ X') where
  toEquiv := (homeomorphConjEquiv θ).toEquiv
  continuous_toFun := by
    rw [continuous_homeomorph_iff]
    have h := (ContinuousMap.continuous_postcomp (θ : C(X, X'))).comp
      ((ContinuousMap.continuous_precomp (θ.symm : C(X', X))).comp
        continuous_homeomorph_toContinuousMap)
    exact h.congr fun e => rfl
  continuous_invFun := by
    rw [continuous_homeomorph_iff]
    have h := (ContinuousMap.continuous_postcomp (θ.symm : C(X', X))).comp
      ((ContinuousMap.continuous_precomp (θ : C(X, X'))).comp
        continuous_homeomorph_toContinuousMap)
    exact h.congr fun e => rfl

@[simp]
theorem homeomorphConj_apply {X' : Type*} [TopologicalSpace X'] (θ : X ≃ₜ X') (e : X ≃ₜ X)
    (x : X') : homeomorphConj θ e x = θ (e (θ.symm x)) :=
  rfl

end Topology

open scoped CompactOpenHomeomorph

section Over

variable {X Y : Type*} [TopologicalSpace X]

/-- The homeomorphisms of `X` over a map `p : X → Y`: those with `p ∘ e = p`. -/
def homeomorphOverSubgroup (p : X → Y) : Subgroup (X ≃ₜ X) where
  carrier := {e | ∀ x, p (e x) = p x}
  one_mem' _ := rfl
  mul_mem' {e f} he hf x := by
    simp only [mem_ofPred_eq, Homeomorph.mul_apply] at he hf ⊢
    rw [he, hf]
  inv_mem' {e} he x := by
    simp only [mem_ofPred_eq, Homeomorph.inv_apply] at he ⊢
    rw [← he (e.symm x), Homeomorph.apply_symm_apply]

theorem mem_homeomorphOverSubgroup {p : X → Y} {e : X ≃ₜ X} :
    e ∈ homeomorphOverSubgroup p ↔ ∀ x, p (e x) = p x :=
  Iff.rfl

variable (G : Type*) [Group G] [MulAction G X]

/-- **The group `Homeo_Y^G(X)`** of equivariant self-homeomorphisms of a `G`-space `X` over a map
`p : X → Y` (Bredon, *Introduction to Compact Transformation Groups*, Section V.4, p. 238, for
`p : M_π → I`), a subgroup of `X ≃ₜ X` with the compact-open topology. -/
def equivariantHomeomorphOver (p : X → Y) : Subgroup (X ≃ₜ X) :=
  equivariantHomeomorphSubgroup G X ⊓ homeomorphOverSubgroup p

variable {G}

theorem mem_equivariantHomeomorphOver {p : X → Y} {e : X ≃ₜ X} :
    e ∈ equivariantHomeomorphOver G p ↔
      (∀ (g : G) (x : X), e (g • x) = g • e x) ∧ ∀ x, p (e x) = p x :=
  Iff.rfl

end Over

end TopComb
