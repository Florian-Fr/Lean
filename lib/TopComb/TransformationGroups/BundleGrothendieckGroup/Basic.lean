module

public import TopComb.TransformationGroups.VectorBundle.OrbitDescent
public import TopComb.TransformationGroups.VectorBundleSum.WhitneySum
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Grothendieck groups of vector bundles

The isomorphism classes of the vector bundles over a space `X`, and of the `G`-vector bundles over a
`G`-space `X`, form commutative monoids under the Whitney sum. Their Grothendieck groups are `K(X)`
and `K_G(X)`.

* `TopVectorBundle.IsoClasses 𝕜 X`, `EquivariantVectorBundle.IsoClasses 𝕜 G X`: the monoids;
* `TopVectorBundle.KGroup 𝕜 X`, `EquivariantVectorBundle.KGroup 𝕜 G X`: the Grothendieck groups;
* `TopVectorBundle.pullbackClasses`, `EquivariantVectorBundle.pullbackClasses`,
  `EquivariantVectorBundle.invariantPullbackClasses`: the additive maps which are induced by
  continuous maps, by equivariant maps, and by invariant maps.

No compactness is assumed, and the rank of a bundle may vary with the point of the base.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function

namespace TopComb

universe u u' u'' v w t

open LinearBundle

/-! ### Vector bundles -/

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X]

section Laws

variable (E F D : TopVectorBundle.{u, v, w} 𝕜 X)

/-- `E ⊕ F ≅ F ⊕ E`. -/
def sumCommIso : E.whitneySum F ≅ F.whitneySum E :=
  isoMk (fun e => ⟨e.proj, (e.2.2, e.2.1)⟩)
    (continuous_whitneySum_mk (E.whitneySum F).continuous_proj (E.continuous_whitneySnd F)
      (E.continuous_whitneyFst F))
    fun x => ⟨LinearEquiv.prodComm 𝕜 (E.Fiber x) (F.Fiber x), fun _ => rfl⟩

/-- `(E ⊕ F) ⊕ D ≅ E ⊕ (F ⊕ D)`. -/
def sumAssocIso : (E.whitneySum F).whitneySum D ≅ E.whitneySum (F.whitneySum D) :=
  isoMk (fun e => ⟨e.proj, (e.2.1.1, (e.2.1.2, e.2.2))⟩)
    (continuous_whitneySum_iff.2 ⟨((E.whitneySum F).whitneySum D).continuous_proj,
      (E.continuous_whitneyFst F).comp ((E.whitneySum F).continuous_whitneyFst D),
      continuous_whitneySum_iff.2 ⟨((E.whitneySum F).whitneySum D).continuous_proj,
        (E.continuous_whitneySnd F).comp ((E.whitneySum F).continuous_whitneyFst D),
        (E.whitneySum F).continuous_whitneySnd D⟩⟩)
    fun x => ⟨LinearEquiv.prodAssoc 𝕜 (E.Fiber x) (F.Fiber x) (D.Fiber x), fun _ => rfl⟩

variable {E F} {E' F' : TopVectorBundle.{u, v, w} 𝕜 X}

omit [CompleteSpace 𝕜] in
/-- An isomorphism of vector bundles is a linear isomorphism on each fibre. -/
theorem linearEquivAt_iso (i : E ≅ E') (x : X) : LinearEquivAt 𝕜 (Hom.total i.hom) x x :=
  ⟨.ofBijective (Hom.app i.hom x) (bijective_app_of_isIso i.hom x), fun _ => rfl⟩

/-- Whitney sums of isomorphic vector bundles are isomorphic. -/
def sumCongrIso (i : E ≅ E') (j : F ≅ F') : E.whitneySum F ≅ E'.whitneySum F' :=
  isoMk (fun e => ⟨e.proj, (Hom.app i.hom e.proj e.2.1, Hom.app j.hom e.proj e.2.2)⟩)
    (continuous_whitneySum_mk (E.whitneySum F).continuous_proj
      ((Hom.continuous i.hom).comp (E.continuous_whitneyFst F))
      ((Hom.continuous j.hom).comp (E.continuous_whitneySnd F)))
    fun x => ⟨(LinearEquiv.ofBijective (Hom.app i.hom x) (bijective_app_of_isIso i.hom x)).prodCongr
      (.ofBijective (Hom.app j.hom x) (bijective_app_of_isIso j.hom x)), fun _ => rfl⟩

variable (E) in
/-- The Whitney sum with a bundle whose fibres are zero. -/
def sumZeroIso (Z : TopVectorBundle.{u, v, w} 𝕜 X) (hZ : ∀ x, Subsingleton (Z.Fiber x)) :
    Z.whitneySum E ≅ E :=
  isoMk (Z.whitneySnd E) (Z.continuous_whitneySnd E) fun x =>
    ⟨.ofBijective (LinearMap.snd 𝕜 (Z.Fiber x) (E.Fiber x))
      ⟨fun _ _ h => Prod.ext ((hZ x).elim _ _) h, LinearMap.snd_surjective⟩, fun _ => rfl⟩

end Laws

variable (𝕜 X) in
/-- The set of isomorphism classes of vector bundles over `X`. -/
def IsoClasses : Type _ :=
  Quotient (isIsomorphicSetoid (TopVectorBundle.{u, v, w} 𝕜 X))

/-- The isomorphism class of a vector bundle. -/
def cls (E : TopVectorBundle.{u, v, w} 𝕜 X) : IsoClasses.{u, v, w} 𝕜 X :=
  Quotient.mk (isIsomorphicSetoid _) E

omit [CompleteSpace 𝕜] in
/-- Two bundles have the same class if and only if they are isomorphic. -/
theorem cls_eq_cls_iff {E F : TopVectorBundle.{u, v, w} 𝕜 X} : E.cls = F.cls ↔ Nonempty (E ≅ F) :=
  Quotient.eq (r := isIsomorphicSetoid _)

omit [CompleteSpace 𝕜] in
/-- Every class is the class of a bundle. -/
theorem cls_surjective : Surjective (cls : TopVectorBundle.{u, v, w} 𝕜 X → IsoClasses 𝕜 X) :=
  Quotient.mk_surjective

/-- The sum of isomorphism classes is the class of the Whitney sum. -/
instance : Add (IsoClasses.{u, v, w} 𝕜 X) where
  add := Quotient.map₂ (fun E F : TopVectorBundle.{u, v, w} 𝕜 X => E.whitneySum F)
    fun _ _ ⟨i⟩ _ _ ⟨j⟩ => ⟨sumCongrIso i j⟩

/-- The class of the bundle `X × 0`. -/
instance : Zero (IsoClasses.{u, v, w} 𝕜 X) where
  zero := cls (product 𝕜 X PUnit)

/-- The isomorphism classes of vector bundles over `X` form a commutative monoid under the
Whitney sum. -/
instance : AddCommMonoid (IsoClasses.{u, v, w} 𝕜 X) where
  add_assoc := by
    rintro ⟨E⟩ ⟨F⟩ ⟨D⟩
    exact cls_eq_cls_iff.2 ⟨sumAssocIso E F D⟩
  add_comm := by
    rintro ⟨E⟩ ⟨F⟩
    exact cls_eq_cls_iff.2 ⟨sumCommIso E F⟩
  zero_add := by
    rintro ⟨E⟩
    exact cls_eq_cls_iff.2 ⟨sumZeroIso E (product 𝕜 X PUnit) fun _ =>
      inferInstanceAs (Subsingleton PUnit)⟩
  add_zero := by
    rintro ⟨E⟩
    exact cls_eq_cls_iff.2 ⟨sumCommIso _ _ ≪≫ sumZeroIso E (product 𝕜 X PUnit) fun _ =>
      inferInstanceAs (Subsingleton PUnit)⟩
  nsmul := nsmulRec

/-- The class of a Whitney sum is the sum of the classes. -/
theorem cls_whitneySum (E F : TopVectorBundle.{u, v, w} 𝕜 X) :
    (E.whitneySum F).cls = E.cls + F.cls :=
  rfl

/-- The class of a bundle with the fibres `0` is zero. -/
theorem cls_eq_zero (Z : TopVectorBundle.{u, v, w} 𝕜 X) (hZ : ∀ x, Subsingleton (Z.Fiber x)) :
    Z.cls = 0 := by
  rw [← add_zero Z.cls]
  exact cls_eq_cls_iff.2 ⟨sumZeroIso _ Z hZ⟩

variable (𝕜 X) in
/-- **The group `K(X)`**: the Grothendieck group of the vector bundles over `X`, with the Whitney
sum as addition. -/
abbrev KGroup : Type _ :=
  Algebra.GrothendieckAddGroup (IsoClasses.{u, v, w} 𝕜 X)

section Pullback

variable {Y : Type u'} [TopologicalSpace Y] (f : C(Y, X))

/-- `f*(E ⊕ F) ≅ f*E ⊕ f*F`. -/
def pullbackSumIso (E F : TopVectorBundle.{u, v, w} 𝕜 X) :
    (E.whitneySum F).pullback f ≅ (E.pullback f).whitneySum (F.pullback f) :=
  isoMk (fun e => ⟨e.proj, e.2⟩)
    (continuous_whitneySum_iff.2 ⟨((E.whitneySum F).pullback f).continuous_proj,
      continuous_pullback_iff.2 ⟨((E.whitneySum F).pullback f).continuous_proj,
        (E.continuous_whitneyFst F).comp ((E.whitneySum F).continuous_pullbackMap f)⟩,
      continuous_pullback_iff.2 ⟨((E.whitneySum F).pullback f).continuous_proj,
        (E.continuous_whitneySnd F).comp ((E.whitneySum F).continuous_pullbackMap f)⟩⟩)
    fun y => ⟨.refl 𝕜 (E.Fiber (f y) × F.Fiber (f y)), fun _ => rfl⟩

/-- The additive map `[E] ↦ [f*E]` on isomorphism classes induced by a continuous map
`f : Y → X`. -/
def pullbackClasses : IsoClasses.{u, v, w} 𝕜 X →+ IsoClasses.{u', v, w} 𝕜 Y where
  toFun := Quotient.map (fun E => E.pullback f) fun _ _ ⟨i⟩ => ⟨(pullbackFunctor 𝕜 f).mapIso i⟩
  map_zero' := cls_eq_zero ((product 𝕜 X PUnit).pullback f) fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  map_add' := by
    rintro ⟨E⟩ ⟨F⟩
    exact cls_eq_cls_iff.2 ⟨pullbackSumIso f E F⟩

/-- The value of `pullbackClasses` on the class of `E` is the class of `f*E`. -/
@[simp]
theorem pullbackClasses_cls (E : TopVectorBundle.{u, v, w} 𝕜 X) :
    pullbackClasses f E.cls = (E.pullback f).cls :=
  rfl

end Pullback

end TopVectorBundle

/-! ### Equivariant vector bundles -/

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]

section Laws

variable [ContinuousSMul G X] (E F D : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- `(E ⊕ F) ⊕ D ≅ E ⊕ (F ⊕ D)` for `G`-vector bundles. -/
def sumAssocIso : (E.whitneySum F).whitneySum D ≅ E.whitneySum (F.whitneySum D) :=
  isoMk (fun e => ⟨e.proj, (e.2.1.1, (e.2.1.2, e.2.2))⟩)
    (continuous_sum_iff.2 ⟨((E.whitneySum F).whitneySum D).continuous_proj,
      (E.continuous_sumFst F).comp ((E.whitneySum F).continuous_sumFst D),
      continuous_sum_iff.2 ⟨((E.whitneySum F).whitneySum D).continuous_proj,
        (E.continuous_sumSnd F).comp ((E.whitneySum F).continuous_sumFst D),
        (E.whitneySum F).continuous_sumSnd D⟩⟩)
    (fun x => ⟨LinearEquiv.prodAssoc 𝕜 (E.Fiber x) (F.Fiber x) (D.Fiber x), fun _ => rfl⟩)
    fun g e => by
      have h1 := (E.whitneySum F).sumFst_smul D g e
      have h2 := (E.whitneySum F).sumSnd_smul D g e
      have h3 := (E.sumFst_smul F g ((E.whitneySum F).sumFst D e)).symm.trans
        (congrArg (E.sumFst F) h1.symm)
      have h4 := (E.sumSnd_smul F g ((E.whitneySum F).sumFst D e)).symm.trans
        (congrArg (E.sumSnd F) h1.symm)
      refine sum_ext rfl (h3.symm.trans (sumFst_smul _ _ g _).symm) ?_
      refine Eq.trans ?_ (sumSnd_smul E (F.whitneySum D) g _).symm
      let d : (F.whitneySum D).Total := ⟨e.proj, (e.2.1.2, e.2.2)⟩
      exact sum_ext rfl (h4.symm.trans (sumFst_smul F D g d).symm)
        (h2.trans (sumSnd_smul F D g d).symm)

/-- The Whitney sum with a `G`-vector bundle whose fibres are zero. -/
def sumZeroIso (Z : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
    (hZ : ∀ x, Subsingleton (Z.Fiber x)) : Z.whitneySum E ≅ E :=
  isoMk (Z.sumSnd E) (Z.continuous_sumSnd E) (fun x =>
    ⟨.ofBijective (LinearMap.snd 𝕜 (Z.Fiber x) (E.Fiber x))
      ⟨fun _ _ h => Prod.ext ((hZ x).elim _ _) h, LinearMap.snd_surjective⟩, fun _ => rfl⟩)
    (Z.sumSnd_smul E)

end Laws

variable (𝕜 G X) in
/-- The set of isomorphism classes of `G`-vector bundles over `X`. -/
def IsoClasses : Type _ :=
  Quotient (isIsomorphicSetoid (EquivariantVectorBundle.{u, v, w, t} 𝕜 G X))

/-- The isomorphism class of a `G`-vector bundle. -/
def cls (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) : IsoClasses.{u, v, w, t} 𝕜 G X :=
  Quotient.mk (isIsomorphicSetoid _) E

omit [CompleteSpace 𝕜] in
/-- Two `G`-vector bundles have the same class if and only if they are isomorphic. -/
theorem cls_eq_cls_iff {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} :
    E.cls = F.cls ↔ Nonempty (E ≅ F) :=
  Quotient.eq (r := isIsomorphicSetoid _)

omit [CompleteSpace 𝕜] in
/-- Every class is the class of a `G`-vector bundle. -/
theorem cls_surjective :
    Surjective (cls : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X → IsoClasses 𝕜 G X) :=
  Quotient.mk_surjective

variable [ContinuousSMul G X]

variable (𝕜 G X) in
/-- The `G`-vector bundle over `X` with the fibres `0`. -/
def zeroBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  (TopVectorBundle.product 𝕜 PUnit.{1} PUnit).invariantPullback (.const X PUnit.unit) fun _ _ => rfl

/-- The sum of isomorphism classes is the class of the Whitney sum. -/
instance : Add (IsoClasses.{u, v, w, t} 𝕜 G X) where
  add := Quotient.map₂ (fun E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X => E.whitneySum F)
    fun _ _ ⟨i⟩ _ _ ⟨j⟩ => ⟨whitneySumCongr i j⟩

/-- The class of the bundle with the fibres `0`. -/
instance : Zero (IsoClasses.{u, v, w, t} 𝕜 G X) where
  zero := cls (zeroBundle 𝕜 G X)

/-- The isomorphism classes of `G`-vector bundles over `X` form a commutative monoid under the
Whitney sum. -/
instance : AddCommMonoid (IsoClasses.{u, v, w, t} 𝕜 G X) where
  add_assoc := by
    rintro ⟨E⟩ ⟨F⟩ ⟨D⟩
    exact cls_eq_cls_iff.2 ⟨sumAssocIso E F D⟩
  add_comm := by
    rintro ⟨E⟩ ⟨F⟩
    exact cls_eq_cls_iff.2 ⟨whitneySumComm E F⟩
  zero_add := by
    rintro ⟨E⟩
    exact cls_eq_cls_iff.2 ⟨sumZeroIso E (zeroBundle 𝕜 G X) fun _ =>
      inferInstanceAs (Subsingleton PUnit)⟩
  add_zero := by
    rintro ⟨E⟩
    exact cls_eq_cls_iff.2 ⟨whitneySumComm _ _ ≪≫ sumZeroIso E (zeroBundle 𝕜 G X) fun _ =>
      inferInstanceAs (Subsingleton PUnit)⟩
  nsmul := nsmulRec

/-- The class of a Whitney sum is the sum of the classes. -/
theorem cls_whitneySum (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    (E.whitneySum F).cls = E.cls + F.cls :=
  rfl

/-- The class of a `G`-vector bundle with the fibres `0` is zero. -/
theorem cls_eq_zero (Z : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
    (hZ : ∀ x, Subsingleton (Z.Fiber x)) : Z.cls = 0 := by
  rw [← add_zero Z.cls]
  exact cls_eq_cls_iff.2 ⟨sumZeroIso _ Z hZ⟩

variable (𝕜 G X) in
/-- **The group `K_G(X)`**: the Grothendieck group of the `G`-vector bundles over `X`, with the
Whitney sum as addition. -/
abbrev KGroup : Type _ :=
  Algebra.GrothendieckAddGroup (IsoClasses.{u, v, w, t} 𝕜 G X)

section Pullback

variable {Y : Type u'} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (f : C(Y, X))
  (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)

/-- `f*(E ⊕ F) ≅ f*E ⊕ f*F` for an equivariant map `f`. -/
def pullbackSumIso (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    (E.whitneySum F).pullback (.id G) continuous_id f hf ≅
      (E.pullback (.id G) continuous_id f hf).whitneySum
        (F.pullback (.id G) continuous_id f hf) :=
  isoMk (fun e => ⟨e.proj, e.2⟩)
    (continuous_sum_iff.2 ⟨((E.whitneySum F).pullback (.id G) continuous_id f hf).continuous_proj,
      (continuous_pullback_iff continuous_id hf).2
        ⟨((E.whitneySum F).pullback (.id G) continuous_id f hf).continuous_proj,
          (E.continuous_sumFst F).comp
            ((E.whitneySum F).continuous_pullbackTo (.id G) continuous_id f hf)⟩,
      (continuous_pullback_iff continuous_id hf).2
        ⟨((E.whitneySum F).pullback (.id G) continuous_id f hf).continuous_proj,
          (E.continuous_sumSnd F).comp
            ((E.whitneySum F).continuous_pullbackTo (.id G) continuous_id f hf)⟩⟩)
    (fun y => ⟨.refl 𝕜 (E.Fiber (f y) × F.Fiber (f y)), fun _ => rfl⟩)
    fun g e => by
      have h := (E.whitneySum F).pullbackTo_smul (.id G) continuous_id f hf g e
      refine sum_ext rfl ?_ ?_
      · refine Eq.trans ?_ (sumFst_smul _ _ g _).symm
        refine pullback_ext continuous_id hf rfl ?_
        refine Eq.trans ?_ (E.pullbackTo_smul (.id G) continuous_id f hf g _).symm
        exact (congrArg (E.sumFst F) h).trans (E.sumFst_smul F g _)
      · refine Eq.trans ?_ (sumSnd_smul _ _ g _).symm
        refine pullback_ext continuous_id hf rfl ?_
        refine Eq.trans ?_ (F.pullbackTo_smul (.id G) continuous_id f hf g _).symm
        exact (congrArg (E.sumSnd F) h).trans (E.sumSnd_smul F g _)

/-- The additive map `[E] ↦ [f*E]` on isomorphism classes induced by an equivariant map
`f : Y → X`. -/
def pullbackClasses : IsoClasses.{u, v, w, t} 𝕜 G X →+ IsoClasses.{u', v, w, t} 𝕜 G Y where
  toFun := Quotient.map (fun E => E.pullback (.id G) continuous_id f hf) fun _ _ ⟨i⟩ =>
    ⟨(pullbackFunctor (.id G) continuous_id f hf).mapIso i⟩
  map_zero' := cls_eq_zero ((zeroBundle 𝕜 G X).pullback (.id G) continuous_id f hf) fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  map_add' := by
    rintro ⟨E⟩ ⟨F⟩
    exact cls_eq_cls_iff.2 ⟨pullbackSumIso f hf E F⟩

/-- The value of `pullbackClasses` on the class of `E` is the class of `f*E`. -/
@[simp]
theorem pullbackClasses_cls (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    pullbackClasses f hf E.cls = (E.pullback (.id G) continuous_id f hf).cls :=
  rfl

end Pullback

section InvariantPullback

variable {B : Type u'} [TopologicalSpace B] (p : C(X, B)) (hp : ∀ (g : G) (x : X), p (g • x) = p x)

/-- `p*(D ⊕ D') ≅ p*D ⊕ p*D'` for an invariant map `p : X → B`. -/
def invariantPullbackSumIso (D D' : TopVectorBundle.{u', v, w} 𝕜 B) :
    (D.whitneySum D').invariantPullback (G := G) p hp ≅
      (D.invariantPullback p hp).whitneySum (D'.invariantPullback p hp) :=
  isoMk (fun e => ⟨e.proj, e.2⟩)
    (TopVectorBundle.Hom.continuous (TopVectorBundle.pullbackSumIso p D D').hom |>.congr fun e =>
      TopVectorBundle.total_isoMk_hom ..)
    (fun x => ⟨.refl 𝕜 (D.Fiber (p x) × D'.Fiber (p x)), fun _ => rfl⟩)
    fun g e => by
      have h := (D.whitneySum D').invariantPullbackMap_smul p hp g e
      refine sum_ext rfl ?_ ?_
      · refine Eq.trans ?_ (sumFst_smul _ _ g _).symm
        refine TopVectorBundle.invariantPullback_ext rfl ?_
        let d : (D.invariantPullback (G := G) p hp).Total :=
          ⟨e.proj, (show D.Fiber (p e.proj) × D'.Fiber (p e.proj) from e.2).1⟩
        exact (congrArg (D.whitneyFst D') h).trans (D.invariantPullbackMap_smul p hp g d).symm
      · refine Eq.trans ?_ (sumSnd_smul _ _ g _).symm
        refine TopVectorBundle.invariantPullback_ext rfl ?_
        let d : (D'.invariantPullback (G := G) p hp).Total :=
          ⟨e.proj, (show D.Fiber (p e.proj) × D'.Fiber (p e.proj) from e.2).2⟩
        exact (congrArg (D.whitneySnd D') h).trans (D'.invariantPullbackMap_smul p hp g d).symm

/-- The additive map `[D] ↦ [p*D]` from the classes of vector bundles over `B` to the classes of
`G`-vector bundles over `X` which is induced by an invariant map `p : X → B`. -/
def invariantPullbackClasses :
    TopVectorBundle.IsoClasses.{u', v, w} 𝕜 B →+ IsoClasses.{u, v, w, t} 𝕜 G X where
  toFun := Quotient.map (fun D => D.invariantPullback p hp) fun _ _ ⟨i⟩ =>
    ⟨(TopVectorBundle.invariantPullbackFunctor 𝕜 p hp).mapIso i⟩
  map_zero' := cls_eq_zero ((TopVectorBundle.product 𝕜 B PUnit).invariantPullback p hp) fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  map_add' := by
    rintro ⟨D⟩ ⟨D'⟩
    exact cls_eq_cls_iff.2 ⟨invariantPullbackSumIso p hp D D'⟩

/-- The value of `invariantPullbackClasses` on the class of `D` is the class of `p*D`. -/
@[simp]
theorem invariantPullbackClasses_cls (D : TopVectorBundle.{u', v, w} 𝕜 B) :
    invariantPullbackClasses (G := G) p hp D.cls = (D.invariantPullback p hp).cls :=
  rfl

end InvariantPullback

end EquivariantVectorBundle

end TopComb
