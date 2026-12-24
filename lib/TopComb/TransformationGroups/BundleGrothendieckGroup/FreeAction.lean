module

public import TopComb.TransformationGroups.BundleGrothendieckGroup.Basic

/-!
# The group `K_G(X)` of a free `G`-space

Let `p : X → B` be a locally trivial principal `G`-bundle, `HasEquivariantCharts G p`; for example
the orbit map of a locally trivial free `G`-space `X`. Pull-back along `p` is an equivalence between
the vector bundles over `B` and the `G`-vector bundles over `X`. It is compatible with Whitney sums
and induces an isomorphism `K(B) ≅ K_G(X)`, which is natural for maps of principal bundles.

* `mapGroup`: the homomorphism of Grothendieck groups of a homomorphism of commutative monoids;
* `isoClassesEquivOfFree`, `kGroupEquivOfFree`: the isomorphisms `[E] ↦ [E/G]`;
* `kGroupEquivOfFree_natural`: naturality.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function Algebra

namespace TopComb

universe u u' u₁ u₁' v w t

section MapGroup

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- The homomorphism of Grothendieck groups `[a] - [b] ↦ [φ a] - [φ b]` which is induced by a
homomorphism `φ` of commutative monoids. -/
def mapGroup (φ : M →+ N) : GrothendieckAddGroup M →+ GrothendieckAddGroup N :=
  GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp φ)

/-- The induced homomorphism on the class of an element of the monoid. -/
theorem mapGroup_of (φ : M →+ N) (a : M) :
    mapGroup φ (GrothendieckAddGroup.of a) = GrothendieckAddGroup.of (φ a) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply
    (GrothendieckAddGroup.of.comp φ)) a

/-- Two homomorphisms on a Grothendieck group are equal if they agree on the monoid. -/
theorem groupHom_ext {A : Type*} [AddCommGroup A] {f g : GrothendieckAddGroup M →+ A}
    (h : ∀ a : M, f (GrothendieckAddGroup.of a) = g (GrothendieckAddGroup.of a)) : f = g :=
  GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext h)

/-- An isomorphism of commutative monoids induces an isomorphism of the Grothendieck groups. -/
def mapGroupEquiv (φ : M ≃+ N) : GrothendieckAddGroup M ≃+ GrothendieckAddGroup N :=
  AddMonoidHom.toAddEquiv (mapGroup φ.toAddMonoidHom) (mapGroup φ.symm.toAddMonoidHom)
    (groupHom_ext fun a => (congrArg _ (mapGroup_of _ a)).trans
      ((mapGroup_of _ _).trans (congrArg _ (φ.symm_apply_apply a))))
    (groupHom_ext fun a => (congrArg _ (mapGroup_of _ a)).trans
      ((mapGroup_of _ _).trans (congrArg _ (φ.apply_symm_apply a))))

/-- The induced isomorphism on the class of an element of the monoid. -/
theorem mapGroupEquiv_of (φ : M ≃+ N) (a : M) :
    mapGroupEquiv φ (GrothendieckAddGroup.of a) = GrothendieckAddGroup.of (φ a) :=
  mapGroup_of _ a

end MapGroup

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {B : Type u'} [TopologicalSpace B] {p : X → B}

variable (𝕜) in
/-- **Vector bundles over the base of a principal bundle.** For a principal `G`-bundle `p : X → B`
the map `[E] ↦ [E/G]` is an isomorphism from the monoid of isomorphism classes of `G`-vector bundles
over `X` to the monoid of isomorphism classes of vector bundles over `B`. Its inverse is
`[D] ↦ [p*D]`. -/
def isoClassesEquivOfFree (h : HasEquivariantCharts G p) :
    IsoClasses.{u, v, w, t} 𝕜 G X ≃+ TopVectorBundle.IsoClasses.{u', v, w} 𝕜 B :=
  AddEquiv.symm
    { toFun := invariantPullbackClasses (G := G) ⟨p, h.continuous_proj⟩ h.proj_smul
      invFun := Quotient.map (fun E => E.orbitBundle h) fun _ _ ⟨i⟩ =>
        ⟨(orbitFunctor 𝕜 h).mapIso i⟩
      left_inv := by
        rintro ⟨D⟩
        exact TopVectorBundle.cls_eq_cls_iff.2 ⟨orbitInvariantPullbackIso h D⟩
      right_inv := by
        rintro ⟨E⟩
        exact cls_eq_cls_iff.2 ⟨(E.isoPullbackOrbitBundle h).symm⟩
      map_add' := map_add _ }

/-- The isomorphism `isoClassesEquivOfFree` sends the class of `E` to the class of `E/G`. -/
@[simp]
theorem isoClassesEquivOfFree_cls (h : HasEquivariantCharts G p)
    (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    isoClassesEquivOfFree 𝕜 h E.cls = (E.orbitBundle h).cls :=
  rfl

/-- The inverse of `isoClassesEquivOfFree` sends the class of `D` to the class of `p*D`. -/
@[simp]
theorem isoClassesEquivOfFree_symm_cls (h : HasEquivariantCharts G p)
    (D : TopVectorBundle.{u', v, w} 𝕜 B) :
    (isoClassesEquivOfFree 𝕜 h).symm D.cls =
      (D.invariantPullback (G := G) ⟨p, h.continuous_proj⟩ h.proj_smul).cls :=
  rfl

variable (𝕜) in
/-- **The group `K_G(X)` of a principal bundle.** For a principal `G`-bundle `p : X → B`, the
isomorphism `K_G(X) ≅ K(B)`, `[E] ↦ [E/G]`. -/
def kGroupEquivOfFree (h : HasEquivariantCharts G p) :
    KGroup.{u, v, w, t} 𝕜 G X ≃+ TopVectorBundle.KGroup.{u', v, w} 𝕜 B :=
  mapGroupEquiv (isoClassesEquivOfFree 𝕜 h)

variable {Y : Type u₁} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {C : Type u₁'}
  [TopologicalSpace C] {q : Y → C}

omit [IsTopologicalGroup G] in
/-- For a map `f : Y → X` of principal bundles `q : Y → C`, `p : X → B` over `f' : C → B` and a
vector bundle `D` over `B` the bundles `f*(p*D)` and `q*(f'*D)` are isomorphic. -/
theorem cls_pullback_invariantPullback (h : HasEquivariantCharts G p)
    (h' : HasEquivariantCharts G q) (f : C(Y, X))
    (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y) (f' : C(C, B))
    (hff' : ∀ y, f' (q y) = p (f y)) (D : TopVectorBundle.{u', v, w} 𝕜 B) :
    ((D.invariantPullback (G := G) ⟨p, h.continuous_proj⟩ h.proj_smul).pullback (.id G)
        continuous_id f hf).cls =
      ((D.pullback f').invariantPullback (G := G) ⟨q, h'.continuous_proj⟩ h'.proj_smul).cls := by
  let E := (D.invariantPullback (G := G) ⟨p, h.continuous_proj⟩ h.proj_smul).pullback (.id G)
    continuous_id f hf
  let S : E.Total → D.Total := fun e => D.invariantPullbackMap ⟨p, h.continuous_proj⟩ h.proj_smul
    (pullbackTo (.id G) continuous_id f hf _ e)
  have hS : Continuous S := (D.continuous_invariantPullbackMap _ _).comp
    (continuous_pullbackTo (.id G) continuous_id f hf _)
  have hSp : ∀ e : E.Total, (S e).proj = f' (q e.proj) := fun e => (hff' e.proj).symm
  let T : E.Total → (D.pullback f').Total := fun e => D.toPullback f' (q e.proj) (S e) (hSp e)
  have hTS : ∀ e, D.pullbackMap f' (T e) = S e := fun e => D.pullbackMap_toPullback f' _ _ _
  refine cls_eq_cls_iff.2 ⟨TopVectorBundle.isoInvariantPullback (p := ⟨q, h'.continuous_proj⟩)
    h'.proj_smul (D.pullback f') T ?_ (fun y => ?_) fun g e => ?_⟩
  · refine TopVectorBundle.continuous_pullback_iff.2
      ⟨h'.continuous_proj.comp E.continuous_proj, hS.congr fun e => (hTS e).symm⟩
  · refine TopVectorBundle.linearEquivAt_pullback (fun _ => rfl) ?_
    have h1 : LinearBundle.LinearEquivAt 𝕜 S y (p (f y)) :=
      (D.linearEquivAt_invariantPullbackMap ⟨p, h.continuous_proj⟩ h.proj_smul (f y)).comp
        (linearEquivAt_pullbackTo (.id G) continuous_id f hf _ y)
    rw [← hff' y] at h1
    exact h1.congr fun v => hTS _
  · refine TopVectorBundle.pullback_total_ext (h'.proj_smul g e.proj) ?_
    rw [hTS, hTS]
    exact (congrArg (D.invariantPullbackMap _ h.proj_smul)
      (pullbackTo_smul (.id G) continuous_id f hf _ g e)).trans
      (D.invariantPullbackMap_smul _ h.proj_smul g _)

/-- **Naturality.** Let the equivariant map `f : Y → X` of principal `G`-bundles cover the map
`f' : C → B` of the bases. The isomorphisms `K_G(X) ≅ K(B)` and `K_G(Y) ≅ K(C)` are compatible with
the homomorphisms induced by `f` and `f'`. -/
theorem kGroupEquivOfFree_natural (h : HasEquivariantCharts G p) (h' : HasEquivariantCharts G q)
    (f : C(Y, X)) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y) (f' : C(C, B))
    (hff' : ∀ y, f' (q y) = p (f y)) (a : KGroup.{u, v, w, t} 𝕜 G X) :
    kGroupEquivOfFree 𝕜 h' (mapGroup (pullbackClasses f hf) a) =
      mapGroup (TopVectorBundle.pullbackClasses f') (kGroupEquivOfFree 𝕜 h a) := by
  have key : ∀ c : IsoClasses.{u, v, w, t} 𝕜 G X, isoClassesEquivOfFree 𝕜 h'
      (pullbackClasses f hf c) = TopVectorBundle.pullbackClasses f'
        (isoClassesEquivOfFree 𝕜 h c) := by
    intro c
    obtain ⟨d, rfl⟩ := (isoClassesEquivOfFree 𝕜 h).symm.surjective c
    obtain ⟨D, rfl⟩ := TopVectorBundle.cls_surjective d
    rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply]
    exact cls_pullback_invariantPullback h h' f hf f' hff' D
  refine DFunLike.congr_fun (f := ((kGroupEquivOfFree 𝕜 h').toAddMonoidHom.comp
    (mapGroup (pullbackClasses f hf)))) (g := ((mapGroup (TopVectorBundle.pullbackClasses f')).comp
      (kGroupEquivOfFree 𝕜 h).toAddMonoidHom)) (groupHom_ext fun c => ?_) a
  have h1 : kGroupEquivOfFree 𝕜 h' (mapGroup (pullbackClasses f hf) (GrothendieckAddGroup.of c)) =
      GrothendieckAddGroup.of (isoClassesEquivOfFree 𝕜 h' (pullbackClasses f hf c)) :=
    (congrArg _ (mapGroup_of _ c)).trans (mapGroupEquiv_of _ _)
  have h2 : mapGroup (TopVectorBundle.pullbackClasses f')
      (kGroupEquivOfFree 𝕜 h (GrothendieckAddGroup.of c)) =
      GrothendieckAddGroup.of (TopVectorBundle.pullbackClasses f' (isoClassesEquivOfFree 𝕜 h c)) :=
    (congrArg _ (mapGroupEquiv_of _ c)).trans (mapGroup_of _ _)
  exact h1.trans ((congrArg _ (key c)).trans h2.symm)

end EquivariantVectorBundle

end TopComb
