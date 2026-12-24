module

public import TopComb.BurnsideRingLie.KTheoryLocalization.RepresentationBundles
public import TopComb.BurnsideRing.CartanContinuousHomotopy

/-!
# Equivariant `K⁰` for topological groups

Let `G` be a topological group and `X` a `G`-space. A `RepresentationBundle G X` is an equivariant
complex vector bundle on `X` which is a retract of a product bundle `X × V`, where `V` is a
finite-dimensional *continuous* representation of `G`. These bundles form a full subcategory of the
category `ContinuousBundle G X` of the retracts of all product bundles, where the representations of
the abstract group `G` are used. It is closed under direct sums, tensor products and retracts.

`EquivariantK G X` is the split Grothendieck ring of this category. For a compact group `G` and a
compact Hausdorff space `X` it is the ring `K_G(X)` of G. Segal, *Equivariant K-theory* (Publ. Math.
IHES 34, 1968): every equivariant vector bundle is such a retract.

* `representationBundleK : R(G) →+* K_G(X)`, `V ↦ [X × V]`; so `K_G(X)` is an algebra over `R(G)`;
* `pullEquivariantK`: the homomorphism of a continuous equivariant map;
* `pullEquivariantK_homotopy`: homotopic maps of a compact space induce the same homomorphism;
* `equivariantK_exists_bundle_sub_product`: every element is of the form `[E] - [X × V]`;
* `equivariantKEquivContinuousK`: for a discrete group `G` this is the ring `ContinuousK G X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb

open BurnsideRing BurnsideRing.ContinuousBundle

universe u v w

/-! ### The ring `K_G(X)` -/

section Ring

variable (G : Type u) [Group G] [TopologicalSpace G] (X : Type v) [TopologicalSpace X]
  [MulAction G X]

/-- **The equivariant K-theory** `K_G(X)` of a space `X` with an action of a topological group `G`,
in degree zero: the split Grothendieck ring of the equivariant bundles which are retracts of a
product `X × V` with a finite-dimensional continuous representation `V`. -/
abbrev EquivariantK : Type (max 1 u v) :=
  SplitK0.{max 1 u v} (RepresentationBundle G X)

/-- The class of the product bundle, as an additive invariant of continuous representations. -/
def representationBundleInvariant :
    SplitK0.AdditiveInvariant (ContFDRep ℂ G) (EquivariantK G X) where
  obj V := SplitK0.of ((representationBundle G X).obj V)
  map_iso _ _ i := SplitK0.of_congr ((representationBundle G X).mapIso i)
  map_biprod V W := by
    rw [← SplitK0.map_of (representationBundle G X), SplitK0.of_biprod, map_add,
      SplitK0.map_of, SplitK0.map_of]

theorem representationBundleInvariant_tensor (V W : ContFDRep ℂ G) :
    (representationBundleInvariant G X).obj (V ⊗ W) =
      (representationBundleInvariant G X).obj V * (representationBundleInvariant G X).obj W := by
  change SplitK0.of _ = SplitK0.of _ * SplitK0.of _
  rw [SplitK0.of_mul_of]
  exact SplitK0.of_congr (representationBundleTensor G X V W)

theorem representationBundleInvariant_one :
    (representationBundleInvariant G X).obj (𝟙_ (ContFDRep ℂ G)) = 1 := by
  rw [SplitK0.one_def]
  rfl

/-- **The homomorphism** `R(G) → K_G(X)`, `[V] ↦ [X × V]`. -/
def representationBundleK : contRepRing ℂ G →+* EquivariantK G X :=
  SplitK0.liftRingHom (representationBundleInvariant G X)
    (representationBundleInvariant_one G X) (representationBundleInvariant_tensor G X)

theorem representationBundleK_of (V : ContFDRep ℂ G) :
    representationBundleK G X (SplitK0.of V) = SplitK0.of ((representationBundle G X).obj V) :=
  SplitK0.liftRingHom_of (representationBundleInvariant G X)
    (representationBundleInvariant_one G X) (representationBundleInvariant_tensor G X) V

/-- `K_G(X)` is an algebra over the representation ring `R(G)`. -/
instance : Algebra (contRepRing ℂ G) (EquivariantK G X) := (representationBundleK G X).toAlgebra

theorem algebraMap_equivariantK :
    algebraMap (contRepRing ℂ G) (EquivariantK G X) = representationBundleK G X := rfl

/-- The homomorphism to the K-ring of all retracts of products with representations of the abstract
group `G`. -/
def forgetEquivariantK : EquivariantK G X →+* ContinuousK G X :=
  SplitK0.mapRingHom (isRepresentationBundle G X).ι

theorem forgetEquivariantK_of (E : RepresentationBundle G X) :
    forgetEquivariantK G X (SplitK0.of E) = SplitK0.of E.obj :=
  SplitK0.mapRingHom_of _ E

theorem forgetEquivariantK_representationBundleK (r : contRepRing ℂ G) :
    forgetEquivariantK G X (representationBundleK G X r) =
      productBundleK G X (contRepRingToRepRing ℂ G r) := by
  suffices h : (forgetEquivariantK G X).comp (representationBundleK G X) =
      (productBundleK G X).comp (contRepRingToRepRing ℂ G) from DFunLike.congr_fun h r
  apply SplitK0.ringHom_ext
  intro V
  rw [RingHom.comp_apply, RingHom.comp_apply, representationBundleK_of, forgetEquivariantK_of,
    contRepRingToRepRing_of, productBundleK_of]
  rfl

/-- A bundle has a complement in a product `X × V` with a continuous representation `V`. -/
theorem RepresentationBundle.exists_complement (E : RepresentationBundle G X) :
    ∃ (F : RepresentationBundle G X) (V : ContFDRep ℂ G),
      Nonempty (E ⊞ F ≅ (representationBundle G X).obj V) := by
  obtain ⟨E, V, i, r, hV, h⟩ := E
  obtain ⟨F, ⟨e⟩⟩ := exists_complement_of_retract i r h
  have hF : isRepresentationBundle G X F :=
    isRepresentationBundle_of_retract (biprod.inr ≫ e.hom) (e.inv ≫ biprod.snd)
      (by rw [Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_snd])
      (isRepresentationBundle_trivial hV)
  have := preservesBinaryBiproducts_of_preservesBiproducts (isRepresentationBundle G X).ι
  refine ⟨⟨F, hF⟩, ⟨V, hV⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  exact ((isRepresentationBundle G X).ι.mapBiprod ⟨E, V, i, r, hV, h⟩ ⟨F, hF⟩).trans e

/-- **Normal form**: every element of `K_G(X)` is of the form `[E] - [X × V]`. -/
theorem equivariantK_exists_bundle_sub_product (x : EquivariantK G X) :
    ∃ (E : RepresentationBundle G X) (V : ContFDRep ℂ G),
      x = SplitK0.of E - representationBundleK G X (SplitK0.of V) := by
  obtain ⟨B, D, rfl⟩ := SplitK0.exists_eq_sub x
  obtain ⟨F, V, ⟨e⟩⟩ := RepresentationBundle.exists_complement G X D
  refine ⟨B ⊞ F, V, ?_⟩
  rw [representationBundleK_of, ← SplitK0.of_congr e, SplitK0.of_biprod, SplitK0.of_biprod,
    add_sub_add_right_eq_sub]

end Ring

/-! ### Discrete groups -/

section Discrete

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] (X : Type v)
  [TopologicalSpace X] [MulAction G X]

/-- All representations of a discrete group are continuous. -/
theorem isRepresentationBundle_of_discreteTopology (E : ContinuousBundle G X) :
    isRepresentationBundle G X E :=
  ⟨E.ambient, inclusion E, projection E, FDRep.isContinuous_of_discreteTopology _,
    inclusion_projection E⟩

instance : (isRepresentationBundle G X).ι.IsEquivalence :=
  ObjectProperty.isEquivalence_ι
    (top_unique fun E _ => isRepresentationBundle_of_discreteTopology G X E)

/-- For a discrete group the ring `K_G(X)` is the K-ring of the retracts of products with
representations of the abstract group. -/
def equivariantKEquivContinuousK : EquivariantK G X ≃+* ContinuousK G X := by
  refine RingEquiv.ofBijective (forgetEquivariantK G X) ?_
  let e := SplitK0.mapEquiv.{max 1 u v, max 1 u v} (isRepresentationBundle G X).ι.asEquivalence
  have h : (forgetEquivariantK G X).toAddMonoidHom = e.toAddMonoidHom :=
    SplitK0.hom_ext fun E => (forgetEquivariantK_of G X E).trans
      (SplitK0.mapEquiv_of (isRepresentationBundle G X).ι.asEquivalence E).symm
  change Function.Bijective (forgetEquivariantK G X).toAddMonoidHom
  rw [h]
  exact e.bijective

theorem equivariantKEquivContinuousK_apply (x : EquivariantK G X) :
    equivariantKEquivContinuousK G X x = forgetEquivariantK G X x := rfl

end Discrete

/-! ### Pullbacks -/

section Pullback

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  [MulAction G X] {Y : Type w} [TopologicalSpace Y] [MulAction G Y] (f : X →[G] Y)
  (hf : Continuous f)

/-- The pullback of a retract of `Y × V` is a retract of `X × V`. -/
theorem isRepresentationBundle_pull {E : ContinuousBundle G Y}
    (hE : isRepresentationBundle G Y E) : isRepresentationBundle G X ((pull f hf).obj E) := by
  obtain ⟨V, i, r, hV, h⟩ := hE
  refine isRepresentationBundle_of_retract ((pull f hf).map i) ((pull f hf).map r) ?_
    (isRepresentationBundle_trivial hV)
  rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]

/-- The pullback of equivariant bundles along a continuous equivariant map. -/
def pullRepresentationBundle : RepresentationBundle G Y ⥤ RepresentationBundle G X :=
  (isRepresentationBundle G X).lift ((isRepresentationBundle G Y).ι ⋙ pull f hf)
    fun E => isRepresentationBundle_pull f hf E.property

instance : (pullRepresentationBundle f hf).Additive where
  map_add {_ _ a b} := ObjectProperty.hom_ext _ ((pull f hf).map_add (f := a.hom) (g := b.hom))

/-- The class of the pullback, as an additive invariant. -/
def pullRepresentationBundleInvariant :
    SplitK0.AdditiveInvariant (RepresentationBundle G Y) (EquivariantK G X) where
  obj E := SplitK0.of ((pullRepresentationBundle f hf).obj E)
  map_iso _ _ e := SplitK0.of_congr ((pullRepresentationBundle f hf).mapIso e)
  map_biprod E F := by
    rw [← SplitK0.map_of.{max 1 u w, max 1 u v} (pullRepresentationBundle f hf), SplitK0.of_biprod,
      map_add, SplitK0.map_of, SplitK0.map_of]

/-- **The homomorphism** `f* : K_G(Y) → K_G(X)` of a continuous equivariant map `f : X → Y`. -/
def pullEquivariantK : EquivariantK G Y →+* EquivariantK G X :=
  SplitK0.liftRingHom (pullRepresentationBundleInvariant f hf)
    (by rw [SplitK0.one_def]; rfl)
    fun E F => by
      change SplitK0.of _ = SplitK0.of _ * SplitK0.of _
      rw [SplitK0.of_mul_of]
      rfl

theorem pullEquivariantK_of (E : RepresentationBundle G Y) :
    pullEquivariantK f hf (SplitK0.of E) = SplitK0.of ((pullRepresentationBundle f hf).obj E) :=
  SplitK0.liftRingHom_of (pullRepresentationBundleInvariant f hf) _ _ E

/-- `f*` maps `[Y × V]` to `[X × V]`; so it is a homomorphism of algebras over `R(G)`. -/
theorem pullEquivariantK_representationBundleK (r : contRepRing ℂ G) :
    pullEquivariantK f hf (representationBundleK G Y r) = representationBundleK G X r := by
  suffices h : (pullEquivariantK f hf).comp (representationBundleK G Y) =
      representationBundleK G X from DFunLike.congr_fun h r
  apply SplitK0.ringHom_ext
  intro V
  rw [RingHom.comp_apply, representationBundleK_of, pullEquivariantK_of, representationBundleK_of]
  rfl

/-- The pullback commutes with the homomorphism to the K-ring for the abstract group. -/
theorem forgetEquivariantK_pull (x : EquivariantK G Y) :
    forgetEquivariantK G X (pullEquivariantK f hf x) =
      pullContinuousK f hf (forgetEquivariantK G Y x) := by
  suffices h : (forgetEquivariantK G X).comp (pullEquivariantK f hf) =
      (pullContinuousK f hf).comp (forgetEquivariantK G Y) from DFunLike.congr_fun h x
  apply SplitK0.ringHom_ext
  intro E
  rw [RingHom.comp_apply, RingHom.comp_apply, pullEquivariantK_of, forgetEquivariantK_of,
    forgetEquivariantK_of, pullContinuousK_of]
  rfl

/-- The pullback is linear over the representation ring. -/
theorem pullEquivariantK_smul (r : contRepRing ℂ G) (x : EquivariantK G Y) :
    pullEquivariantK f hf (r • x) = r • pullEquivariantK f hf x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (pullEquivariantK_representationBundleK f hf r)

end Pullback

/-! ### Homotopy invariance -/

section Homotopy

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  [MulAction G X] {Y : Type w} [TopologicalSpace Y] [MulAction G Y] {T : Type*}
  [TopologicalSpace T]

/-- **Homotopy invariance** of `K_G(X)` for compact spaces `X`: the homomorphism `f_t*` does not
depend on the parameter `t` of a continuous family of equivariant maps, if the space of parameters
is preconnected. -/
theorem pullEquivariantK_homotopy [CompactSpace X] [PreconnectedSpace T] (f : T → X →[G] Y)
    (hf : Continuous fun p : T × X => f p.1 p.2) (s t : T) :
    pullEquivariantK (f s) (continuous_slice f hf s) =
      pullEquivariantK (f t) (continuous_slice f hf t) := by
  apply SplitK0.ringHom_ext
  intro E
  let k : T → EquivariantK G X := fun u =>
    pullEquivariantK (f u) (continuous_slice f hf u) (SplitK0.of E)
  have h : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    filter_upwards [pull_locally_iso f hf E.obj u] with v hv
    unfold k
    rw [pullEquivariantK_of, pullEquivariantK_of]
    exact SplitK0.of_congr (ObjectProperty.isoMk _ hv.some.symm)
  exact h.apply_eq_of_preconnectedSpace s t

end Homotopy

end TopComb
