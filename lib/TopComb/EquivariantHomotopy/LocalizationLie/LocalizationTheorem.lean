module

public import TopComb.EquivariantHomotopy.LocalizationLie.EulerActions
public import TopComb.EquivariantHomotopy.LocalizationLie.ZeroSets

/-!
# The localization theorem for stable theories of topological groups

Let `𝒜` be a class of complex representations of the topological group `G`, for instance the
continuous representations of a compact Lie group, and let `S` be a class of representations which
belong to `𝒜`, closed under direct sums. For a stable cohomology theory `h^*` with suspension
isomorphisms for the representations of `𝒜` the localization `S⁻¹h^*(X)` at the Euler classes of the
representations in `S` is `TopComb.StableCohomologyTheoryOver.Localized`; its elements are the
fractions `x / e(V)`, `V ∈ S`. The localization of a stable homology theory is
`TopComb.StableHomologyTheoryOver.Localized`.

**The localization theorem** (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.9),
p. 194): for a pointed `G`-complex `X` of finite dimension and finite orbit type the inclusion of
`X^S`, with the base point added, induces isomorphisms

* `S⁻¹h^*(X) → S⁻¹h^*(X^S)`
  (`TopComb.StableCohomologyTheoryOver.bijective_localizedRes_localizedSub`),
* `S⁻¹h_*(X^S) → S⁻¹h_*(X)`
  (`TopComb.StableHomologyTheoryOver.bijective_localizedPush_localizedSub`),

which preserve the degrees. More generally the inclusion of an invariant subspace `A` which contains
the base point induces isomorphisms, if `(X, A)` is a relative `G`-complex of finite dimension with
finitely many orbit types outside of `A` and `X^S ⊆ A` (`bijective_localizedRes_sub`,
`bijective_localizedPush_sub`). The representations of `S` are assumed to be continuous; `G` need
not be compact.

The proof is that for finite groups
(`TopComb.EquivariantHomotopy.StableLocalization.LocalizationTheorem`): there is a `G`-map
`X → V`, `V ∈ S`, with zero set `A`, and it yields a map `X → S^V ∧ A` which is inverse to the
inclusion up to the zero sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type v} [Group G]

/-- The isomorphism classes of `𝒜` which belong to `S`, as a submonoid of the monoid of the
isomorphism classes of `𝒜`. -/
abbrev _root_.AddSubmonoid.within (S : AddSubmonoid (ComplexRepClass G)) (𝒜 : AdmissibleReps G) :
    AddSubmonoid 𝒜.toAddSubmonoid := S.comap 𝒜.toAddSubmonoid.subtype

variable {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*}
  [AddCommGroup A] [DecidableEq A]

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A) (hC : IsSuspensionStable C)
  (S : AddSubmonoid (ComplexRepClass G))

/-- **The localization `S⁻¹h^*(X)`** of a stable cohomology theory at the Euler classes of the
representations of the class `S` (T. tom Dieck, *Transformation Groups*, p. 194). -/
abbrev Localized (X : C.FullSubcategory) : Type _ := (T.eulerAction hC X).Localized (S.within 𝒜)

/-- The group `(S⁻¹h^*(X))_a` of the fractions of degree `a`. -/
abbrev localizedPiece (X : C.FullSubcategory) (a : A) : AddSubgroup (T.Localized hC S X) :=
  (T.eulerAction hC X).piece (S.within 𝒜) a

/-- The map `f^* : S⁻¹h^*(Y) → S⁻¹h^*(X)` of a pointed `G`-map `f : X → Y`. -/
def localizedRes {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    T.Localized hC S Y →ₗ[AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid] T.Localized hC S X :=
  (T.eulerAction hC Y).localizedMap (S.within 𝒜) (T.eulerAction hC X) (T.res f) (T.res_op hC f)

/-- The map `f^*` on fractions: `x / s ↦ f^*(x) / s`. -/
theorem localizedRes_frac {X Y : C.FullSubcategory} (f : X ⟶ Y) (y : T.Total Y) (s : S.within 𝒜) :
    T.localizedRes hC S f ((T.eulerAction hC Y).frac y s) =
      (T.eulerAction hC X).frac (T.res f y) s :=
  (T.eulerAction hC Y).localizedMap_frac _ _ _ _

/-- The identity induces the identity. -/
theorem localizedRes_id (X : C.FullSubcategory) (z) : T.localizedRes hC S (𝟙 X) z = z := by
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedRes_frac, res_id]

/-- Functoriality: `(g f)^* = f^* g^*` on the localizations. -/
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

/-- The canonical map preserves the degrees. -/
theorem toLocalized_mem (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x ∈ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).frac_of_mem_piece 0 (by rw [ZeroMemClass.coe_zero, map_zero, add_zero]) x

variable {S}

/-- An element is zero in the localization if and only if it is annihilated by an Euler class. -/
theorem toLocalized_eq_zero_iff (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x = 0 ↔
      ∃ (V : ComplexRep G) (hV : V ∈ 𝒜), ComplexRepClass.mk V ∈ S ∧ T.eulerMap hC hV a X x = 0 := by
  refine ((T.eulerAction hC X).frac_eq_zero_iff).trans ⟨?_, ?_⟩
  · rintro ⟨⟨n, hn⟩, h⟩
    obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
    refine ⟨V, hV, hn, DirectSum.of_injective (β := fun a ↦ (T.h a).obj (.op X)) _ ?_⟩
    rw [map_zero]
    exact (T.euler_of hC hV X a x).symm.trans ((T.eulerAction_op hC X hV _).symm.trans h)
  · rintro ⟨V, hV, hVS, h⟩
    refine ⟨⟨classMk hV, hVS⟩, (T.eulerAction_op hC X hV _).trans ((T.euler_of hC hV X a x).trans
      ?_)⟩
    rw [h, map_zero]

/-- The Euler classes of the representations of the class `S` act on the localization by
isomorphisms. -/
theorem bijective_denominator_smul (X : C.FullSubcategory) (s : S.within 𝒜) :
    Function.Bijective fun z : T.Localized hC S X ↦
      (GradedMonoidAction.denominator s : AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid) • z :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (GradedMonoidAction.denominators (S.within 𝒜))
      (T.eulerAction hC X).Total)
      (GradedMonoidAction.denominator s))

/-- The homomorphism of the localizations given by the inclusion of a pointed cofibration `A ⊆ X` is
an isomorphism, if there is a `G`-map `f : X → V`, `V ∈ S`, without zeros outside of `A`. -/
theorem bijective_localizedRes_of_map [TopologicalSpace G] (X : C.FullSubcategory)
    [ContinuousSMul G X.obj] (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B)
    (hBC : C (X.obj.sub B hB)) (hcof : IsGCofibration G (B : Set X.obj)) {V : ComplexRep G}
    (hV : V ∈ 𝒜) (hVS : ComplexRepClass.mk V ∈ S) (f : EquivariantMap G X.obj V) (hf : ∀ x ∉ B,
      f x ≠ 0) :
    Function.Bijective (T.localizedRes hC S (subHom X B hB hBC)) := by
  obtain ⟨ψ, h1, h2⟩ := X.obj.exists_deformation_to_suspension B hB V hcof f hf
  let ψ' : X ⟶ hC.obj V (subObj X B hB hBC) := ObjectProperty.homMk ψ
  refine GradedMonoidAction.bijective_localizedMap _ _ _ ⟨classMk hV, hVS⟩
    ((T.res ψ').comp (T.susp hC hV (subObj X B hB hBC))) (fun x ↦ ?_) fun y ↦ ?_
  · refine Eq.trans ?_ (T.eulerAction_op hC X hV x).symm
    rw [AddMonoidHom.comp_apply, susp_naturality, ← res_comp]
    exact DFunLike.congr_fun (T.res_congr (f := ψ' ≫ suspHom hC V (subHom X B hB hBC))
      (g := zeroHom hC V X) h2) _
  · refine Eq.trans ?_ (T.eulerAction_op hC _ hV y).symm
    rw [AddMonoidHom.comp_apply, ← res_comp]
    exact DFunLike.congr_fun (T.res_congr (f := subHom X B hB hBC ≫ ψ')
      (g := zeroHom hC V (subObj X B hB hBC)) h1) _

variable [TopologicalSpace G] (hSA : S ≤ 𝒜.toAddSubmonoid)
  (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)

include hSA hSc

/-- **The localization theorem for relative `G`-complexes, cohomology.** Let `X` be a pointed
`G`-space and `B` an invariant subspace which contains the base point, such that `(X, B)` is a
relative `G`-complex of finite dimension with finitely many orbit types outside of `B`, and
`X^S ⊆ B`. Then the inclusion induces an isomorphism `S⁻¹h^*(X) → S⁻¹h^*(B)`. -/
theorem bijective_localizedRes_sub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B) (hBC : C (X.obj.sub B hB))
    (K : RelGCWComplex G (univ : Set X.obj) (B : Set X.obj)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (orbitTypeOf G '' (B : Set X.obj)ᶜ).Finite) (hS : localizedSet S X.obj ⊆ B) :
    Function.Bijective (T.localizedRes hC S (subHom X B hB hBC)) := by
  obtain ⟨V, hV, f, hf⟩ := K.exists_equivariantMap_zeroSet_of_finite_orbitTypes hSc hd hfin fun x
    hx ↦
    not_not.1 fun h ↦ hx (hS h)
  exact T.bijective_localizedRes_of_map hC X B hB hBC K.isGCofibration (hSA hV) hV f fun x hx ↦
    (hf x).not.2 hx

/-- **The localization theorem for stable cohomology theories** (T. tom Dieck, *Transformation
Groups*, III.(3.9), p. 194). Let `S` be a class of continuous representations which belong to `𝒜`
and `X` a pointed `G`-complex of finite dimension and finite orbit type. The inclusion of `X^S`,
with the base point added, induces an isomorphism `S⁻¹h^*(X) → S⁻¹h^*(X^S)`. -/
theorem bijective_localizedRes_localizedSub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS)) := by
  obtain ⟨K', hd'⟩ := exists_relGCWComplex_localizedSub S K hd
  exact T.bijective_localizedRes_sub hC hSA hSc X _ _ hXS K' hd'
    (hfin.subset (image_subset_range _ _)) subset_union_left

/-- **The localization theorem in each degree, cohomology**: the isomorphisms
`(S⁻¹h^*(X))_a ≅ (S⁻¹h^*(X^S))_a`. -/
def localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    T.localizedPiece hC S X a ≃+ T.localizedPiece hC S (subObj X (localizedSub S X.obj) _ hXS) a :=
  (T.eulerAction hC X).pieceEquiv (S.within 𝒜) (T.res (subHom X (localizedSub S X.obj) _ hXS))
    (T.res_op hC (subHom X (localizedSub S X.obj) _ hXS)) rfl
    (T.exists_res_of (subHom X (localizedSub S X.obj) _ hXS))
    (T.bijective_localizedRes_localizedSub hC hSA hSc X K hd hfin hXS) a

/-- The isomorphism of the groups of degree `a` is the restriction of the map induced by the
inclusion. -/
theorem coe_localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A)
    (z : T.localizedPiece hC S X a) :
    (T.localizedPieceEquiv hC hSA hSc X K hd hfin hXS a z : T.Localized hC S _) =
      T.localizedRes hC S (subHom X (localizedSub S X.obj) _ hXS) z := rfl

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A) (hC : IsSuspensionStable C)
  (S : AddSubmonoid (ComplexRepClass G))

/-- **The localization `S⁻¹h_*(X)`** of a stable homology theory at the Euler classes of the
representations of the class `S` (T. tom Dieck, *Transformation Groups*, p. 194). -/
abbrev Localized (X : C.FullSubcategory) : Type _ := (T.eulerAction hC X).Localized (S.within 𝒜)

/-- The group `(S⁻¹h_*(X))_a` of the fractions of degree `a`. -/
abbrev localizedPiece (X : C.FullSubcategory) (a : A) : AddSubgroup (T.Localized hC S X) :=
  (T.eulerAction hC X).piece (S.within 𝒜) a

/-- The map `f_* : S⁻¹h_*(X) → S⁻¹h_*(Y)` of a pointed `G`-map `f : X → Y`. -/
def localizedPush {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    T.Localized hC S X →ₗ[AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid] T.Localized hC S Y :=
  (T.eulerAction hC X).localizedMap (S.within 𝒜) (T.eulerAction hC Y) (T.push f) (T.push_op hC f)

/-- The map `f_*` on fractions: `x / s ↦ f_*(x) / s`. -/
theorem localizedPush_frac {X Y : C.FullSubcategory} (f : X ⟶ Y) (x : T.Total X) (s : S.within 𝒜) :
    T.localizedPush hC S f ((T.eulerAction hC X).frac x s) =
      (T.eulerAction hC Y).frac (T.push f x) s :=
  (T.eulerAction hC X).localizedMap_frac _ _ _ _

/-- The identity induces the identity. -/
theorem localizedPush_id (X : C.FullSubcategory) (z) : T.localizedPush hC S (𝟙 X) z = z := by
  obtain ⟨y, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  rw [localizedPush_frac, push_id]

/-- Functoriality: `(g f)_* = g_* f_*` on the localizations. -/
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

/-- The canonical map preserves the degrees. -/
theorem toLocalized_mem (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x ∈ T.localizedPiece hC S X a :=
  (T.eulerAction hC X).frac_of_mem_piece 0 (by rw [ZeroMemClass.coe_zero, map_zero, add_zero]) x

variable {S}

/-- An element is zero in the localization if and only if it is annihilated by an Euler class. -/
theorem toLocalized_eq_zero_iff (X : C.FullSubcategory) (a : A) (x) :
    T.toLocalized hC S X a x = 0 ↔
      ∃ (V : ComplexRep G) (hV : V ∈ 𝒜), ComplexRepClass.mk V ∈ S ∧ T.eulerMap hC hV a X x = 0 := by
  refine ((T.eulerAction hC X).frac_eq_zero_iff).trans ⟨?_, ?_⟩
  · rintro ⟨⟨n, hn⟩, h⟩
    obtain ⟨V, hV, rfl⟩ := exists_classMk_eq n
    refine ⟨V, hV, hn, DirectSum.of_injective (β := fun a ↦ (T.h a).obj X) _ ?_⟩
    rw [map_zero]
    exact (T.euler_of hC hV X a x).symm.trans ((T.eulerAction_op hC X hV _).symm.trans h)
  · rintro ⟨V, hV, hVS, h⟩
    refine ⟨⟨classMk hV, hVS⟩, (T.eulerAction_op hC X hV _).trans ((T.euler_of hC hV X a x).trans
      ?_)⟩
    rw [h, map_zero]

/-- The Euler classes of the representations of the class `S` act on the localization by
isomorphisms. -/
theorem bijective_denominator_smul (X : C.FullSubcategory) (s : S.within 𝒜) :
    Function.Bijective fun z : T.Localized hC S X ↦
      (GradedMonoidAction.denominator s : AddMonoidAlgebra ℤ 𝒜.toAddSubmonoid) • z :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (GradedMonoidAction.denominators (S.within 𝒜))
      (T.eulerAction hC X).Total)
      (GradedMonoidAction.denominator s))

/-- The suspension homomorphisms are isomorphisms. -/
theorem susp_bijective {V : ComplexRep G} (hV : V ∈ 𝒜) (X : C.FullSubcategory) :
    Function.Bijective (T.susp hC hV X) :=
  ⟨T.susp_injective hC hV X, shiftHom_surjective (add_right_surjective _) _ fun a ↦ by
    have := T.isIso_σRep V hV a X (hC.obj V X).property
    exact (ConcreteCategory.bijective_of_isIso (T.σRep V hV a X (hC.obj V X).property)).2⟩

/-- The homomorphism of the localizations given by the inclusion of a pointed cofibration `A ⊆ X` is
an isomorphism, if there is a `G`-map `f : X → V`, `V ∈ S`, without zeros outside of `A`. -/
theorem bijective_localizedPush_of_map [TopologicalSpace G] (X : C.FullSubcategory)
    [ContinuousSMul G X.obj] (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B)
    (hBC : C (X.obj.sub B hB)) (hcof : IsGCofibration G (B : Set X.obj)) {V : ComplexRep G}
    (hV : V ∈ 𝒜) (hVS : ComplexRepClass.mk V ∈ S) (f : EquivariantMap G X.obj V) (hf : ∀ x ∉ B,
      f x ≠ 0) :
    Function.Bijective (T.localizedPush hC S (subHom X B hB hBC)) := by
  obtain ⟨ψ, h1, h2⟩ := X.obj.exists_deformation_to_suspension B hB V hcof f hf
  let ψ' : X ⟶ hC.obj V (subObj X B hB hBC) := ObjectProperty.homMk ψ
  let e := AddEquiv.ofBijective _ (T.susp_bijective hC hV (subObj X B hB hBC))
  have he : ∀ x, T.susp hC hV (subObj X B hB hBC) (e.symm x) = x := e.apply_symm_apply
  refine GradedMonoidAction.bijective_localizedMap _ _ _ ⟨classMk hV, hVS⟩
    (e.symm.toAddMonoidHom.comp (T.push ψ')) (fun x ↦ ?_) fun y ↦ ?_
  · refine Eq.trans (T.susp_injective hC hV _ ((he _).trans ?_)) (T.eulerAction_op hC _ hV x).symm
    refine Eq.trans ?_ (T.susp_euler hC hV _ x).symm
    rw [← push_comp]
    exact DFunLike.congr_fun (T.push_congr (f := subHom X B hB hBC ≫ ψ')
      (g := zeroHom hC V (subObj X B hB hBC)) h1) _
  · refine Eq.trans (T.susp_injective hC hV _ (Eq.trans ?_ (T.susp_euler hC hV _ y).symm))
      (T.eulerAction_op hC _ hV y).symm
    refine (T.susp_naturality hC hV (subHom X B hB hBC) _).trans ((congrArg _ (he _)).trans ?_)
    rw [← push_comp]
    exact DFunLike.congr_fun (T.push_congr (f := ψ' ≫ suspHom hC V (subHom X B hB hBC))
      (g := zeroHom hC V X) h2) _

variable [TopologicalSpace G] (hSA : S ≤ 𝒜.toAddSubmonoid)
  (hSc : S ≤ (AdmissibleReps.continuous G).toAddSubmonoid)

include hSA hSc

/-- **The localization theorem for relative `G`-complexes, homology.** Let `X` be a pointed
`G`-space and `B` an invariant subspace which contains the base point, such that `(X, B)` is a
relative `G`-complex of finite dimension with finitely many orbit types outside of `B`, and
`X^S ⊆ B`. Then the inclusion induces an isomorphism `S⁻¹h_*(B) → S⁻¹h_*(X)`. -/
theorem bijective_localizedPush_sub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B) (hBC : C (X.obj.sub B hB))
    (K : RelGCWComplex G (univ : Set X.obj) (B : Set X.obj)) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (orbitTypeOf G '' (B : Set X.obj)ᶜ).Finite) (hS : localizedSet S X.obj ⊆ B) :
    Function.Bijective (T.localizedPush hC S (subHom X B hB hBC)) := by
  obtain ⟨V, hV, f, hf⟩ := K.exists_equivariantMap_zeroSet_of_finite_orbitTypes hSc hd hfin fun x
    hx ↦
    not_not.1 fun h ↦ hx (hS h)
  exact T.bijective_localizedPush_of_map hC X B hB hBC K.isGCofibration (hSA hV) hV f fun x hx ↦
    (hf x).not.2 hx

/-- **The localization theorem for stable homology theories** (T. tom Dieck, *Transformation
Groups*, III.(3.9), p. 194, for homology). Let `S` be a class of continuous representations which
belong to `𝒜` and `X` a pointed `G`-complex of finite dimension and finite orbit type. The inclusion
of `X^S`, with the base point added, induces an isomorphism `S⁻¹h_*(X^S) → S⁻¹h_*(X)`. -/
theorem bijective_localizedPush_localizedSub (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) :
    Function.Bijective (T.localizedPush hC S (subHom X (localizedSub S X.obj) _ hXS)) := by
  obtain ⟨K', hd'⟩ := exists_relGCWComplex_localizedSub S K hd
  exact T.bijective_localizedPush_sub hC hSA hSc X _ _ hXS K' hd'
    (hfin.subset (image_subset_range _ _)) subset_union_left

/-- **The localization theorem in each degree, homology**: the isomorphisms
`(S⁻¹h_*(X^S))_a ≅ (S⁻¹h_*(X))_a`. -/
def localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) :
    T.localizedPiece hC S (subObj X (localizedSub S X.obj) _ hXS) a ≃+ T.localizedPiece hC S X a :=
  (T.eulerAction hC (subObj X (localizedSub S X.obj) _ hXS)).pieceEquiv (S.within 𝒜)
    (T.push (subHom X (localizedSub S X.obj) _ hXS))
    (T.push_op hC (subHom X (localizedSub S X.obj) _ hXS)) rfl
    (T.exists_push_of (subHom X (localizedSub S X.obj) _ hXS))
    (T.bijective_localizedPush_localizedSub hC hSA hSc X K hd hfin hXS) a

/-- The isomorphism of the groups of degree `a` is the restriction of the map induced by the
inclusion. -/
theorem coe_localizedPieceEquiv (X : C.FullSubcategory) [ContinuousSMul G X.obj]
    (K : RelGCWComplex G (univ : Set X.obj) {X.obj.pt}) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : (range (orbitTypeOf G : X.obj → _)).Finite)
    (hXS : C (X.obj.sub (localizedSub S X.obj) (pt_mem_localizedSub S X.obj))) (a : A) (z) :
    (T.localizedPieceEquiv hC hSA hSc X K hd hfin hXS a z : T.Localized hC S X) =
      T.localizedPush hC S (subHom X (localizedSub S X.obj) _ hXS) z := rfl

end StableHomologyTheoryOver

end TopComb
