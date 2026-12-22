module

public import TopComb.Algebra.CategoryModules.EIKFunctor

/-!
# Splitting the seven K-groups over an EI-category

T. tom Dieck, *Transformation Groups*, I.11, Proposition (11.29). Extension gives a homomorphism
from the direct sum indexed by any system of representatives of isomorphism classes. Splitting
at a single object recovers its coordinate, proving injectivity. Surjectivity follows by removing
one maximal class of generating objects at a time using the natural sequence (11.20). In degree
one this avoids assuming that an arbitrary automorphism preserves a chosen direct sum splitting.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {k : EIKKind} {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  [IsEICategory Γ]

namespace EIKGenerator

/-- The remaining generator after quotienting out the value at a maximal object. -/
def pointQuotientGen (A : EIKGenerator k R Γ) {x : Γ} (hx : IsModuleMaximal A.obj x) :
    EIKGenerator k R Γ where
  obj := (pointCokernel R x).obj A.obj
  finite := A.finite.pointCokernel x
  projective := hx.pointCokernel_projective A.projective
  free hk := (A.free hk).pointCokernel hx
  aut := (pointCokernel R x).mapIso A.aut
  trivial hk := by rw [Functor.mapIso_hom, A.trivial hk, (pointCokernel R x).map_id]

end EIKGenerator

namespace EIKGroup

variable (k R) in
/-- The map on classes induced by extension at one object. -/
def extension (x : Γ) : EIKGroup k R (PointCat x) →+ EIKGroup k R Γ :=
  map (induction_preservesFreeGenerators R (pointInclusion x))
    (induction_preservesRepresentableAutos R (pointInclusion x))

variable (k R) in
/-- The map on classes induced by splitting at one object. -/
def splitAt (x : Γ) : EIKGroup k R Γ →+ EIKGroup k R (PointCat x) :=
  map (splitting_preservesFreeGenerators R x) (splitting_preservesRepresentableAutos R x)

@[simp]
theorem splitAt_extension (x : Γ) (a : EIKGroup k R (PointCat x)) :
    splitAt k R x (extension k R x a) = a := by
  induction a using induction with
  | hz => simp
  | hg A =>
    unfold splitAt extension
    rw [map_cls, map_cls]
    let e := splittingExtensionIso R x
    refine cls_iso (A := (A.map (induction_preservesFreeGenerators R (pointInclusion x))).map
      (splitting_preservesFreeGenerators R x)) (B := A) (e.app A.obj) ?_
    exact e.hom.naturality A.aut.hom
  | hn _ h => rw [map_neg, map_neg, h]
  | ha _ _ h h' => rw [map_add, map_add, h, h']

theorem splitAt_extension_other {x y : Γ} (h : IsEmpty (y ≅ x))
    (a : EIKGroup k R (PointCat x)) : splitAt k R y (extension k R x a) = 0 := by
  induction a using induction with
  | hz => simp
  | hg A =>
    unfold splitAt extension
    rw [map_cls, map_cls]
    apply cls_zero
    exact (Functor.isZero_iff _).2 fun z =>
      ModuleCat.isZero_iff_subsingleton.2 (splitting_extension_subsingleton h A.obj z)
  | hn _ ha => rw [map_neg, map_neg, ha, neg_zero]
  | ha _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- Naturality identifies the term at a maximal object with the extension of its splitting,
including the action of the specified automorphism. -/
theorem cls_maximal (A : EIKGenerator k R Γ) {x : Γ} (hx : IsModuleMaximal A.obj x) :
    cls A = extension k R x (splitAt k R x (cls A)) + cls (A.pointQuotientGen hx) := by
  let E := inductionFunctor R (pointInclusion x)
  let U := restrictionFunctor R (pointInclusion x)
  let S := splitting R x
  let ε := pointCounit R x
  let e := hx.pointIso
  let f := A.aut.hom
  have hn : E.map (U.map f) ≫ e.hom = e.hom ≫ E.map (S.map f) := by
    change E.map (U.map f) ≫ E.map ((splittingProjection R x).app A.obj) =
      E.map ((splittingProjection R x).app A.obj) ≫ E.map (S.map f)
    rw [← E.map_comp, ← E.map_comp, (splittingProjection R x).naturality]
  have hi : E.map (S.map f) ≫ e.inv ≫ ε.app A.obj = (e.inv ≫ ε.app A.obj) ≫ f := by
    rw [← cancel_epi e.hom, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc e.hom, Iso.hom_inv_id_assoc]
    exact ε.naturality f
  unfold extension splitAt
  rw [map_cls, map_cls]
  exact cls_split
    (A := (A.map (splitting_preservesFreeGenerators R x)).map
      (induction_preservesFreeGenerators R (pointInclusion x))) (B := A)
    (C := A.pointQuotientGen hx) (i := hx.sequence.f) (p := hx.sequence.g)
    (hip := hx.sequence.zero) (hx.sequence_split A.projective).some hi
    ((pointQuotient R x).naturality f)

variable {ι : Type u} (v : ι → Γ)

variable (k R) in
/-- The direct sum of the point-category groups indexed by the representatives `v`. -/
abbrev pointSum := DirectSum ι fun i => EIKGroup k R (PointCat (v i))

variable [DecidableEq ι]

variable (k R) in
/-- The sum of all extension maps, defined on the direct sum even for infinite `ι`. -/
def extensionSum : pointSum k R v →+ EIKGroup k R Γ :=
  DirectSum.toAddMonoid fun i => extension k R (v i)

omit [IsEICategory Γ] in
@[simp]
theorem extensionSum_of (i : ι) (a : EIKGroup k R (PointCat (v i))) :
    extensionSum k R v (DirectSum.of (fun j => EIKGroup k R (PointCat (v j))) i a) =
      extension k R (v i) a :=
  DirectSum.toAddMonoid_of (fun j => extension k R (v j)) i a

theorem splitAt_extensionSum (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (i : ι) (a : pointSum k R v) :
    splitAt k R (v i) (extensionSum k R v a) = a i := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
  | of j z =>
    rw [extensionSum_of]
    by_cases hij : i = j
    · subst j
      rw [splitAt_extension, DirectSum.of_eq_same]
    · rw [splitAt_extension_other (y := v i) (x := v j)
        ⟨fun e => hij (unique _ _ ⟨e⟩)⟩, DirectSum.of_eq_of_ne _ _ _ hij]
  | add a b ha hb => rw [map_add, map_add, ha, hb, DirectSum.add_apply]

theorem extensionSum_injective (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j) :
    Function.Injective (extensionSum k R v) := by
  intro a b hab
  exact DirectSum.ext fun i => by
    rw [← splitAt_extensionSum v unique i a, ← splitAt_extensionSum v unique i b, hab]

/-- Removal of a maximal object strictly decreases the finite set of generating classes. -/
theorem cls_mem_extensionSum_range (A : EIKGenerator k R Γ) {s : Set Γ}
    (h : GeneratedIn A.obj s) (hs : s.Finite) (hv : s ⊆ Set.range v) :
    cls A ∈ (extensionSum k R v).range := by
  by_cases hne : s.Nonempty
  · obtain ⟨x, hxs, hx⟩ := exists_isMaximalIn hs hne
    let t := {y ∈ s | IsEmpty (x ≅ y)}
    have ht : t ⊂ s := ⟨fun _ hy => hy.1, fun h' => (h' hxs).2.false (Iso.refl x)⟩
    have hm := h.maximal hx
    rw [cls_maximal A hm]
    apply AddSubgroup.add_mem
    · obtain ⟨i, rfl⟩ := hv hxs
      exact AddMonoidHom.mem_range.2 ⟨_, extensionSum_of v i _⟩
    · exact cls_mem_extensionSum_range (A.pointQuotientGen hm)
        (h.pointCokernel hx) (hs.subset ht.1) (ht.1.trans hv)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne] at h
    rw [cls_zero h.empty]
    exact AddSubgroup.zero_mem _
termination_by s.ncard
decreasing_by exact Set.ncard_lt_ncard ht hs

theorem extensionSum_surjective (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) :
    Function.Surjective (extensionSum k R v) := by
  intro a
  change a ∈ (extensionSum k R v).range
  induction a using induction with
  | hz => exact AddSubgroup.zero_mem _
  | hg A =>
    obtain ⟨s, hs, h⟩ := A.finite.finiteType
    choose w hw using covers
    let t := (v ∘ w) '' s
    have ht : GeneratedIn A.obj t := h.replace fun y hy =>
      ⟨v (w y), ⟨y, hy, rfl⟩, ⟨(hw y).some.symm⟩⟩
    refine cls_mem_extensionSum_range v A ht (hs.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    exact ⟨w y, rfl⟩
  | hn _ h => exact AddSubgroup.neg_mem _ h
  | ha _ _ h h' => exact AddSubgroup.add_mem _ h h'

variable (k R) in
/-- **(11.29)** The sum of extensions is an isomorphism in all seven cases. -/
def extensionEquiv (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) :
    pointSum k R v ≃+ EIKGroup k R Γ :=
  AddEquiv.ofBijective (extensionSum k R v)
    ⟨extensionSum_injective v unique, extensionSum_surjective v covers⟩

/-- **(11.29)** The inverse has the splitting maps as its coordinates. -/
theorem extensionEquiv_symm_apply (unique : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (covers : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) (a : EIKGroup k R Γ) (i : ι) :
    (extensionEquiv k R v unique covers).symm a i = splitAt k R (v i) a := by
  let e := extensionEquiv k R v unique covers
  rw [← splitAt_extensionSum v unique i (e.symm a)]
  exact congrArg (splitAt k R (v i)) (e.apply_symm_apply _)

end EIKGroup

end TopComb
