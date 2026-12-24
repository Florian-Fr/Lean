module

public import TopComb.EquivariantHomotopy.StableLocalization.EulerClass
public import TopComb.EquivariantHomotopy.StableLocalization.VanishingMaps
public import TopComb.AdditiveInvariant.GComplex.Objects

/-!
# The localization theorem for stable equivariant theories

Let `G` be a finite group and `S` a class of complex representations which contains `0` and is
closed under direct sums and isomorphisms, given as a submonoid of `TopComb.ComplexRepClass G`. For
a stable cohomology theory `h^*` the localization `S⁻¹h^*(X)` at the Euler classes of the
representations in `S` is `TopComb.StableCohomologyTheory.Localized`; its elements are the fractions
`x / e(V)`, `V ∈ S`. The localization of a stable homology theory is
`TopComb.StableHomologyTheory.Localized`.

**The localization theorem** (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.9),
p. 194): for a pointed `G`-complex `X` of finite dimension the inclusion of `X^S`, with the base
point added, induces isomorphisms

* `S⁻¹h^*(X) → S⁻¹h^*(X^S)` (`TopComb.StableCohomologyTheory.bijective_localizedRes_localizedSub`),
* `S⁻¹h_*(X^S) → S⁻¹h_*(X)` (`TopComb.StableHomologyTheory.bijective_localizedPush_localizedSub`),

which preserve the degrees. More generally the inclusion of an invariant subspace `A` which contains
the base point induces isomorphisms, if `(X, A)` is a relative `G`-complex of finite dimension and
`X^S ⊆ A` (`bijective_localizedRes_sub`, `bijective_localizedPush_sub`).

The proof does not use the exactness of the theory: by
`TopComb.RelGCWComplex.exists_equivariantMap_zeroSet` there is a `G`-map `f : X → V`, `V ∈ S`, with
zero set `A`, and by `TopComb.PointedGSpace.exists_deformation_to_suspension` it yields a map
`X → S^V ∧ A` which is inverse to the inclusion up to the zero sections of `S^V ∧ X` and `S^V ∧ A`.
It induces a homomorphism in the other direction, such that both composites are the multiplication
with the Euler class of `V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G]

/-! ### The pointed subspaces -/

namespace PointedGSpace

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- An invariant subspace which contains the base point, as an object of the full subcategory
`C`. -/
abbrev subObj (X : C.FullSubcategory) (A : SubMulAction G X.obj) (hA : X.obj.pt ∈ A)
    (hAC : C (X.obj.sub A hA)) : C.FullSubcategory := ⟨X.obj.sub A hA, hAC⟩

/-- The inclusion of an invariant subspace which contains the base point, as a morphism of the full
subcategory `C`. -/
def subHom (X : C.FullSubcategory) (A : SubMulAction G X.obj) (hA : X.obj.pt ∈ A)
    (hAC : C (X.obj.sub A hA)) : subObj X A hA hAC ⟶ X := ObjectProperty.homMk (X.obj.subIncl A hA)

variable (S : AddSubmonoid (ComplexRepClass G))

/-- **The subspace `X^S`, with the base point added.** If all representations of the class `S` have
no trivial summand, then the base point belongs to `X^S`. -/
def localizedSub (X : PointedGSpace.{u} G) : SubMulAction G X where
  carrier := localizedSet S X ∪ {X.pt}
  smul_mem' g x hx := by
    rcases hx with hx | rfl
    · exact .inl (smul_mem_localizedSet g hx)
    · exact .inr (X.smul_pt g)

theorem pt_mem_localizedSub (X : PointedGSpace.{u} G) : X.pt ∈ localizedSub S X := .inr rfl

variable {S} in
/-- If no representation of the class `S` has a trivial summand, then the base point belongs to
`X^S`. -/
theorem coe_localizedSub (hS : ⊤ ∉ movableSubgroups S) (X : PointedGSpace.{u} G) :
    (localizedSub S X : Set X) = localizedSet S X := by
  refine union_eq_left.2 (singleton_subset_iff.2 ?_)
  have h : MulAction.stabilizer G X.pt = ⊤ := (Subgroup.eq_top_iff' _).2 X.smul_pt
  rw [localizedSet, mem_ofPred_eq, h]
  exact hS

variable {S} in
/-- If some representation of the class `S` has a trivial summand, then `X^S`, with the base point
added, is the base point. -/
theorem coe_localizedSub_of_top_mem (hS : ⊤ ∈ movableSubgroups S) (X : PointedGSpace.{u} G) :
    (localizedSub S X : Set X) = {X.pt} := by
  change localizedSet S X ∪ {X.pt} = {X.pt}
  rw [localizedSet_eq_empty hS, empty_union]

/-- For the class of the representations without trivial summand the subspace is the fixed point set
`X^G`. -/
theorem coe_localizedSub_withoutTrivialSummand [Finite G] (X : PointedGSpace.{u} G) :
    (localizedSub (withoutTrivialSummand G) X : Set X) = MulAction.fixedPoints G X := by
  rw [coe_localizedSub (mem_movableSubgroups_withoutTrivialSummand.not.2 fun h ↦ h rfl),
    localizedSet_withoutTrivialSummand]

/-- For a pointed `G`-complex `X` the pair of `X` and the subspace `X^S`, with the base point added,
is a relative `G`-complex of the same dimension. -/
theorem exists_relGCWComplex_localizedSub [TopologicalSpace G] {X : PointedGSpace.{u} G}
    [ContinuousSMul G X] (K : RelGCWComplex G (univ : Set X) {X.pt}) {d : ℕ}
    (hd : K.skeletonLT d = univ) :
    ∃ K' : RelGCWComplex G (univ : Set X) (localizedSub S X : Set X), K'.skeletonLT d = univ := by
  have h := isSubcomplex_localizedSet (S := S) K
  refine ⟨h.rel, ?_⟩
  rw [RelGCWComplex.IsSubcomplex.rel_skeletonLT, hd, union_univ]

/-- For a pointed `G`-complex `X` the subspace `X^S`, with the base point added, is a pointed
`G`-complex. -/
theorem isGComplex_localizedSub [TopologicalSpace G] {X : PointedGSpace.{u} G}
    [ContinuousSMul G X] (hX : isGComplex G X) :
    isGComplex G (X.sub (localizedSub S X) (pt_mem_localizedSub S X)) := by
  obtain ⟨K⟩ := hX
  have h := isSubcomplex_localizedSet (S := S) K
  let K' : RelGCWComplex G (localizedSub S X : Set X) {X.pt} := h.toRelGCWComplex
  refine ⟨(K'.toSubtype).copy rfl ?_⟩
  ext x
  exact Subtype.ext_iff

end PointedGSpace

variable [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A]

/-! ### Cohomology -/

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, v, w} C A) (hC : IsSuspensionStable C)
  (S : AddSubmonoid (ComplexRepClass G))

/-- **The localization `S⁻¹h^*(X)`** of a stable cohomology theory at the Euler classes of the
representations of the class `S` (T. tom Dieck, *Transformation Groups*, p. 194). -/
abbrev Localized (X : C.FullSubcategory) : Type _ := (T.eulerAction hC X).Localized S

/-- The group `(S⁻¹h^*(X))_a` of the fractions of degree `a`. -/
abbrev localizedPiece (X : C.FullSubcategory) (a : A) : AddSubgroup (T.Localized hC S X) :=
  (T.eulerAction hC X).piece S a

/-- The map `f^* : S⁻¹h^*(Y) → S⁻¹h^*(X)` of a pointed `G`-map `f : X → Y`. -/
def localizedRes {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    T.Localized hC S Y →ₗ[AddMonoidAlgebra ℤ (ComplexRepClass G)] T.Localized hC S X :=
  (T.eulerAction hC Y).localizedMap S (T.eulerAction hC X) (T.res f) (T.res_op hC f)

theorem localizedRes_frac {X Y : C.FullSubcategory} (f : X ⟶ Y) (y : T.Total Y) (s : S) :
    T.localizedRes hC S f ((T.eulerAction hC Y).frac y s) =
      (T.eulerAction hC X).frac (T.res f y) s :=
  (T.eulerAction hC Y).localizedMap_frac _ _ _ _

theorem localizedRes_id (X : C.FullSubcategory) (z) : T.localizedRes hC S (𝟙 X) z = z := by
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedRes_frac, res_id]

theorem localizedRes_comp {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (z) :
    T.localizedRes hC S (f ≫ g) z = T.localizedRes hC S f (T.localizedRes hC S g z) := by
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedRes_frac, localizedRes_frac, localizedRes_frac, res_comp]

/-- The localized theory is homotopy invariant. -/
theorem localizedRes_congr {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.localizedRes hC S f = T.localizedRes hC S g := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedRes_frac, localizedRes_frac, T.res_congr h]

/-- The canonical map `h^a(X) → S⁻¹h^*(X)`, `x ↦ x / 1`. -/
def toLocalized (X : C.FullSubcategory) (a : A) : (T.h a).obj (.op X) →+ T.Localized hC S X where
  toFun x := (T.eulerAction hC X).frac (.of _ a x) 0
  map_zero' := by rw [map_zero, GradedMonoidAction.frac_zero]
  map_add' x y := by rw [map_add, GradedMonoidAction.frac_add]

theorem toLocalized_mem (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x ∈ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).frac_of_mem_piece 0 (by rw [ZeroMemClass.coe_zero, map_zero, add_zero]) x

variable {S}

/-- An element is zero in the localization if and only if it is annihilated by an Euler class. -/
theorem toLocalized_eq_zero_iff (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x = 0 ↔
      ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ T.eulerMap hC V a X x = 0 := by
  refine ((T.eulerAction hC X).frac_eq_zero_iff).trans ⟨?_, ?_⟩
  · rintro ⟨⟨n, hn⟩, h⟩
    induction n using ComplexRepClass.induction with | _ V
    refine ⟨V, hn, DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _ ?_⟩
    rw [map_zero]
    exact (T.euler_of hC V X a x).symm.trans h
  · rintro ⟨V, hV, h⟩
    refine ⟨⟨_, hV⟩, (T.euler_of hC V X a x).trans ?_⟩
    rw [h, map_zero]

/-- The Euler classes of the representations of the class `S` act on the localization by
isomorphisms. -/
theorem bijective_denominator_smul (X : C.FullSubcategory) (s : S) :
    Function.Bijective fun z : T.Localized hC S X ↦
      (GradedMonoidAction.denominator s : AddMonoidAlgebra ℤ (ComplexRepClass G)) • z :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (GradedMonoidAction.denominators S) (T.eulerAction hC X).Total)
      (GradedMonoidAction.denominator s))

/-- The homomorphism of the localizations given by the inclusion of a pointed cofibration `A ⊆ X` is
an isomorphism, if there is a `G`-map `f : X → V`, `V ∈ S`, without zeros outside of `A`. -/
theorem bijective_localizedRes_of_map [TopologicalSpace G] (X : C.FullSubcategory)
    [ContinuousSMul G X.obj] (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B)
    (hBC : C (X.obj.sub B hB)) (hcof : IsGCofibration G (B : Set X.obj)) {V : ComplexRep G}
    (hV : ComplexRepClass.mk V ∈ S) (f : EquivariantMap G X.obj V) (hf : ∀ x ∉ B, f x ≠ 0) :
    Function.Bijective (T.localizedRes hC S (subHom X B hB hBC)) := by
  obtain ⟨ψ, h1, h2⟩ := X.obj.exists_deformation_to_suspension B hB V hcof f hf
  let ψ' : X ⟶ hC.obj V (subObj X B hB hBC) := ObjectProperty.homMk ψ
  refine GradedMonoidAction.bijective_localizedMap _ _ _ ⟨_, hV⟩
    ((T.res ψ').comp (T.susp hC V (subObj X B hB hBC))) (fun x ↦ ?_) fun y ↦ ?_
  · rw [AddMonoidHom.comp_apply, susp_naturality, ← res_comp]
    exact DFunLike.congr_fun (T.res_congr (f := ψ' ≫ suspHom hC V (subHom X B hB hBC))
      (g := zeroHom hC V X) h2) _
  · rw [AddMonoidHom.comp_apply, ← res_comp]
    exact DFunLike.congr_fun (T.res_congr (f := subHom X B hB hBC ≫ ψ')
      (g := zeroHom hC V (subObj X B hB hBC)) h1) _

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **The localization theorem for relative `G`-complexes, cohomology.** Let `X` be a pointed
`G`-space and `B` an invariant subspace which contains the base point, such that `(X, B)` is a
relative `G`-complex of finite dimension and `X^S ⊆ B`. Then the inclusion induces an isomorphism
`S⁻¹h^*(X) → S⁻¹h^*(B)`. -/
theorem bijective_localizedRes_sub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B) (hBC : C (X.obj.sub B hB))
    (K : RelGCWComplex G (univ : Set X.obj) (B : Set X.obj)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hS : localizedSet S X.obj ⊆ B) :
    Function.Bijective (T.localizedRes hC S (subHom X B hB hBC)) := by
  obtain ⟨V, hV, f, hf⟩ := K.exists_equivariantMap_zeroSet (S := S) hd fun x hx ↦
    not_not.1 fun h ↦ hx (hS h)
  exact T.bijective_localizedRes_of_map hC X B hB hBC K.isGCofibration hV f fun x hx ↦
    (hf x).not.2 hx

/-- **The localization theorem for stable cohomology theories** (T. tom Dieck, *Transformation
Groups*, III.(3.9), p. 194). Let `X` be a pointed `G`-complex of finite dimension. The inclusion of
`X^S`, with the base point added, induces an isomorphism `S⁻¹h^*(X) → S⁻¹h^*(X^S)`. -/
theorem bijective_localizedRes_localizedSub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS)) := by
  obtain ⟨K', hd'⟩ := exists_relGCWComplex_localizedSub S K hd
  exact T.bijective_localizedRes_sub hC X _ _ hXS K' hd' subset_union_left

/-- **The localization theorem in each degree, cohomology**: the isomorphisms
`(S⁻¹h^*(X))_a ≅ (S⁻¹h^*(X^S))_a`. -/
def localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    T.localizedPiece hC S X a ≃+ T.localizedPiece hC S (subObj X (localizedSub S X.obj) _ hXS) a :=
  (T.eulerAction hC X).pieceEquiv S (T.res (subHom X (localizedSub S X.obj) _ hXS))
    (T.res_op hC (subHom X (localizedSub S X.obj) _ hXS)) rfl
    (T.exists_res_of (subHom X (localizedSub S X.obj) _ hXS))
    (T.bijective_localizedRes_localizedSub hC X K hd hXS) a

theorem coe_localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A)
    (z : T.localizedPiece hC S X a) :
    (T.localizedPieceEquiv hC X K hd hXS a z : T.Localized hC S _) =
      T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS) z := rfl

end StableCohomologyTheory

/-! ### Homology -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, v, w} C A) (hC : IsSuspensionStable C)
  (S : AddSubmonoid (ComplexRepClass G))

/-- **The localization `S⁻¹h_*(X)`** of a stable homology theory at the Euler classes of the
representations of the class `S` (T. tom Dieck, *Transformation Groups*, p. 194). -/
abbrev Localized (X : C.FullSubcategory) : Type _ := (T.eulerAction hC X).Localized S

/-- The group `(S⁻¹h_*(X))_a` of the fractions of degree `a`. -/
abbrev localizedPiece (X : C.FullSubcategory) (a : A) : AddSubgroup (T.Localized hC S X) :=
  (T.eulerAction hC X).piece S a

/-- The map `f_* : S⁻¹h_*(X) → S⁻¹h_*(Y)` of a pointed `G`-map `f : X → Y`. -/
def localizedPush {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ (ComplexRepClass G)] T.Localized hC S Y :=
  (T.eulerAction hC X).localizedMap S (T.eulerAction hC Y) (T.push f) (T.push_op hC f)

theorem localizedPush_frac {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : T.Total X) (s : S) :
    T.localizedPush hC S f ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC Y).frac (T.push f x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

theorem localizedPush_id (X : C.FullSubcategory) (z) : T.localizedPush hC S (𝟙 X) z = z := by
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedPush_frac, push_id]

theorem localizedPush_comp {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (z) :
    T.localizedPush hC S (f ≫ g) z = T.localizedPush hC S g (T.localizedPush hC S f z) := by
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedPush_frac, localizedPush_frac, localizedPush_frac, push_comp]

/-- The localized theory is homotopy invariant. -/
theorem localizedPush_congr {X Y : C.FullSubcategory} {f g : X ⟶ Y} (h : Homotopic f.hom g.hom) :
    T.localizedPush hC S f = T.localizedPush hC S g := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedPush_frac, localizedPush_frac, T.push_congr h]

/-- The canonical map `h_a(X) → S⁻¹h_*(X)`, `x ↦ x / 1`. -/
def toLocalized (X : C.FullSubcategory) (a : A) : (T.h a).obj X →+ T.Localized hC S X where
  toFun x := (T.eulerAction hC X).frac (.of _ a x) 0
  map_zero' := by rw [map_zero, GradedMonoidAction.frac_zero]
  map_add' x y := by rw [map_add, GradedMonoidAction.frac_add]

theorem toLocalized_mem (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x ∈ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).frac_of_mem_piece 0 (by rw [ZeroMemClass.coe_zero, map_zero, add_zero]) x

variable {S}

/-- An element is zero in the localization if and only if it is annihilated by an Euler class. -/
theorem toLocalized_eq_zero_iff (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x = 0 ↔
      ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ T.eulerMap hC V a X x = 0 := by
  refine ((T.eulerAction hC X).frac_eq_zero_iff).trans ⟨?_, ?_⟩
  · rintro ⟨⟨n, hn⟩, h⟩
    induction n using ComplexRepClass.induction with | _ V
    refine ⟨V, hn, DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) _ ?_⟩
    rw [map_zero]
    exact (T.euler_of hC V X a x).symm.trans h
  · rintro ⟨V, hV, h⟩
    refine ⟨⟨_, hV⟩, (T.euler_of hC V X a x).trans ?_⟩
    rw [h, map_zero]

/-- The Euler classes of the representations of the class `S` act on the localization by
isomorphisms. -/
theorem bijective_denominator_smul (X : C.FullSubcategory) (s : S) :
    Function.Bijective fun z : T.Localized hC S X ↦
      (GradedMonoidAction.denominator s : AddMonoidAlgebra ℤ (ComplexRepClass G)) • z :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (GradedMonoidAction.denominators S) (T.eulerAction hC X).Total)
      (GradedMonoidAction.denominator s))

/-- The suspension homomorphisms are isomorphisms. -/
theorem susp_bijective (V : ComplexRep G) (X : C.FullSubcategory) :
    Function.Bijective (T.susp hC V X) :=
  ⟨T.susp_injective hC V X, shiftHom_surjective (add_right_surjective _) _ fun a ↦ by
    have := T.isIso_σRep V a X (hC.obj V X).property
    exact (ConcreteCategory.bijective_of_isIso (T.σRep V a X (hC.obj V X).property)).2⟩

/-- The homomorphism of the localizations given by the inclusion of a pointed cofibration `A ⊆ X` is
an isomorphism, if there is a `G`-map `f : X → V`, `V ∈ S`, without zeros outside of `A`. -/
theorem bijective_localizedPush_of_map [TopologicalSpace G] (X : C.FullSubcategory)
    [ContinuousSMul G X.obj] (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B)
    (hBC : C (X.obj.sub B hB)) (hcof : IsGCofibration G (B : Set X.obj)) {V : ComplexRep G}
    (hV : ComplexRepClass.mk V ∈ S) (f : EquivariantMap G X.obj V) (hf : ∀ x ∉ B, f x ≠ 0) :
    Function.Bijective (T.localizedPush hC S (subHom X B hB hBC)) := by
  obtain ⟨ψ, h1, h2⟩ := X.obj.exists_deformation_to_suspension B hB V hcof f hf
  let ψ' : X ⟶ hC.obj V (subObj X B hB hBC) := ObjectProperty.homMk ψ
  let e := AddEquiv.ofBijective _ (T.susp_bijective hC V (subObj X B hB hBC))
  have he : ∀ x, T.susp hC V (subObj X B hB hBC) (e.symm x) = x := e.apply_symm_apply
  refine GradedMonoidAction.bijective_localizedMap _ _ _ ⟨_, hV⟩
    (e.symm.toAddMonoidHom.comp (T.push ψ')) (fun x ↦ ?_) fun y ↦ ?_
  · refine T.susp_injective hC V _ ((he _).trans ?_)
    refine Eq.trans ?_ (T.susp_euler hC V _ x).symm
    rw [← push_comp]
    exact DFunLike.congr_fun (T.push_congr (f := subHom X B hB hBC ≫ ψ')
      (g := zeroHom hC V (subObj X B hB hBC)) h1) _
  · refine T.susp_injective hC V _ (Eq.trans ?_ (T.susp_euler hC V _ y).symm)
    refine (T.susp_naturality hC V (subHom X B hB hBC) _).trans ((congrArg _ (he _)).trans ?_)
    rw [← push_comp]
    exact DFunLike.congr_fun (T.push_congr (f := ψ' ≫ suspHom hC V (subHom X B hB hBC))
      (g := zeroHom hC V X) h2) _

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **The localization theorem for relative `G`-complexes, homology.** Let `X` be a pointed
`G`-space and `B` an invariant subspace which contains the base point, such that `(X, B)` is a
relative `G`-complex of finite dimension and `X^S ⊆ B`. Then the inclusion induces an isomorphism
`S⁻¹h_*(B) → S⁻¹h_*(X)`. -/
theorem bijective_localizedPush_sub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B) (hBC : C (X.obj.sub B hB))
    (K : RelGCWComplex G (univ : Set X.obj) (B : Set X.obj)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hS : localizedSet S X.obj ⊆ B) :
    Function.Bijective (T.localizedPush hC S (subHom X B hB hBC)) := by
  obtain ⟨V, hV, f, hf⟩ := K.exists_equivariantMap_zeroSet (S := S) hd fun x hx ↦
    not_not.1 fun h ↦ hx (hS h)
  exact T.bijective_localizedPush_of_map hC X B hB hBC K.isGCofibration hV f fun x hx ↦
    (hf x).not.2 hx

/-- **The localization theorem for stable homology theories** (T. tom Dieck, *Transformation
Groups*, III.(3.9), p. 194, for homology). Let `X` be a pointed `G`-complex of finite dimension. The
inclusion of `X^S`, with the base point added, induces an isomorphism
`S⁻¹h_*(X^S) → S⁻¹h_*(X)`. -/
theorem bijective_localizedPush_localizedSub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T.localizedPush hC S (subHom X (localizedSub S X.obj) _ hXS)) := by
  obtain ⟨K', hd'⟩ := exists_relGCWComplex_localizedSub S K hd
  exact T.bijective_localizedPush_sub hC X _ _ hXS K' hd' subset_union_left

/-- **The localization theorem in each degree, homology**: the isomorphisms
`(S⁻¹h_*(X^S))_a ≅ (S⁻¹h_*(X))_a`. -/
def localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    T.localizedPiece hC S (subObj X (localizedSub S X.obj) _ hXS) a ≃+ T.localizedPiece hC S X a :=
  (T.eulerAction hC (subObj X (localizedSub S X.obj) _ hXS)).pieceEquiv S
    (T.push (subHom X (localizedSub S X.obj) _ hXS))
    (T.push_op hC (subHom X (localizedSub S X.obj) _ hXS)) rfl
    (T.exists_push_of (subHom X (localizedSub S X.obj) _ hXS))
    (T.bijective_localizedPush_localizedSub hC X K hd hXS) a

theorem coe_localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) (z) :
    (T.localizedPieceEquiv hC X K hd hXS a z : T.Localized hC S X) =
      T.localizedPush hC S (subHom X (localizedSub S X.obj) _ hXS) z := rfl

end StableHomologyTheory

end TopComb
