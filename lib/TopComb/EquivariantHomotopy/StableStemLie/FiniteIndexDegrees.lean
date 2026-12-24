module

public import TopComb.BurnsideRingLie.Restriction.MultiplicativeDegrees
public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideImage

/-!
# Multiplicative induction of stable self-maps of `S⁰` along subgroups of finite index

Let `K` be a subgroup of finite index of a group `G`, and let `V` be a complex representation of
`K`. A pointed `K`-map `f : S^V → S^V` induces the pointed `G`-map `m f : S^{m V} → S^{m V}` of the
sphere of the induced representation `m V = Hom_K(G, V)` (`TopComb.finiteIndexSphereMap`).

* `TopComb.finiteIndexIso`: the isomorphism `m U ⊕ m V ≅ m W` for `U ⊕ V ≅ W`.
* `TopComb.finiteIndexSphereMap_smash`: `m(f ∧ f') = m f ∧ m f'`.
* `TopComb.stemClass_finiteIndexSphereMap_id_smash`: `m(id ∧ f)` and `m f` represent the same
  element.
* `TopComb.stemDegreeAny_finiteIndexSphereMap`: `d_H [m f] = ∏ d_{K(i)}[f]`, the product over the
  `K`-orbits `K/K(i)` of `G/H`, without a condition on `V`.
* `TopComb.continuousSMul_finiteIndexRep`: if `K` is open and `V` is continuous, then `m V` is
  continuous.
* `TopComb.stemToBurnside_finiteIndexSphereMap`: for a compact Lie group `G` the image of `[m f]` in
  `A(G)` is the image of `[f]` under `ω₀ᴷ → A(K) → A(G)`, where the second map is the
  multiplicative induction `[X] ↦ [Hom_K(G, X)]`.

The statements are used for T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(2.17),
p. 245. For finite groups see `TopComb.stemMulInd`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint MulAction TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex Fintype.ofFinite

/-! ### Direct sums -/

section Sum

variable {G : Type*} [Group G] {K : Subgroup G} [K.FiniteIndex] {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [DistribMulAction K U] [SMulCommClass K ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction K V] [SMulCommClass K ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DistribMulAction K W] [SMulCommClass K ℂ W]
  (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (k : K) p, φ (k • p) = k • φ p)

/-- **The isomorphism** `m U ⊕ m V ≅ m W` induced by an isomorphism `U ⊕ V ≅ W`. -/
def finiteIndexIso : (FiniteIndexRep K U × FiniteIndexRep K V) ≃ₗ[ℂ] FiniteIndexRep K W where
  toFun p := fun q ↦ φ (p.1 q, p.2 q)
  map_add' p p' := funext fun q ↦ map_add φ (p.1 q, p.2 q) (p'.1 q, p'.2 q)
  map_smul' c p := funext fun q ↦ map_smul φ c (p.1 q, p.2 q)
  invFun w := (fun q ↦ (φ.symm (w q)).1, fun q ↦ (φ.symm (w q)).2)
  left_inv p := Prod.ext
    (funext fun q ↦ congrArg Prod.fst (φ.symm_apply_apply (p.1 q, p.2 q)))
    (funext fun q ↦ congrArg Prod.snd (φ.symm_apply_apply (p.1 q, p.2 q)))
  right_inv w := funext fun q ↦ φ.apply_symm_apply (w q)

omit [SMulCommClass K ℂ U] [SMulCommClass K ℂ V] [SMulCommClass K ℂ W] in
include hφ in
/-- The isomorphism `m U ⊕ m V ≅ m W` on functions `G → U ⊕ V`. -/
theorem finiteIndexIso_toFun (p : FiniteIndexRep K U × FiniteIndexRep K V) (a : G) :
    (finiteIndexIso φ p).toFun a = φ (p.1.toFun a, p.2.toFun a) :=
  (hφ (Coinduced.cosetFactor K a) _).symm

omit [SMulCommClass K ℂ U] [SMulCommClass K ℂ V] [SMulCommClass K ℂ W] in
include hφ in
theorem finiteIndexIso_smul (g : G) (p : FiniteIndexRep K U × FiniteIndexRep K V) :
    finiteIndexIso φ (g • p) = g • finiteIndexIso φ p := by
  refine FiniteIndexRep.toFun_injective (Coinduced.ext fun a ↦ ?_)
  rw [finiteIndexIso_toFun φ hφ, FiniteIndexRep.toFun_smul, Prod.smul_fst, Prod.smul_snd,
    FiniteIndexRep.toFun_smul, FiniteIndexRep.toFun_smul]
  exact (finiteIndexIso_toFun φ hφ p (a * g)).symm

omit [SMulCommClass K ℂ U] [SMulCommClass K ℂ V] [SMulCommClass K ℂ W] in
theorem sphereAdd_finiteIndexProj (y : Coinduced K (OnePoint U)) (y' : Coinduced K (OnePoint V)) :
    sphereAdd ((finiteIndexIso (K := K) φ).restrictScalars ℝ)
        (finiteIndexProj y, finiteIndexProj y') =
      finiteIndexProj (coindSphereAdd φ hφ y y') := by
  rcases exists_infty_or_exists_finiteIndexRep y with ⟨a, ha⟩ | ⟨u, hu⟩
  · rw [finiteIndexProj_infty ⟨a, ha⟩, finiteIndexProj_infty (y := coindSphereAdd φ hφ y y')
      ⟨a, (sphereAdd_eq_infty_iff _ _).2 (.inl ha)⟩]
    exact (sphereAdd_eq_infty_iff _ _).2 (.inl rfl)
  rcases exists_infty_or_exists_finiteIndexRep y' with ⟨a, ha⟩ | ⟨v, hv⟩
  · rw [finiteIndexProj_infty ⟨a, ha⟩, finiteIndexProj_infty (y := coindSphereAdd φ hφ y y')
      ⟨a, (sphereAdd_eq_infty_iff _ _).2 (.inr ha)⟩]
    exact (sphereAdd_eq_infty_iff _ _).2 (.inr rfl)
  rw [finiteIndexProj_coe hu, finiteIndexProj_coe hv]
  refine (finiteIndexProj_coe (v := finiteIndexIso φ (u, v)) fun a ↦ ?_).symm
  refine (congrArg₂ (fun x x' ↦ sphereAdd (φ.restrictScalars ℝ) (x, x')) (hu a) (hv a)).trans ?_
  exact congrArg OnePoint.some (finiteIndexIso_toFun φ hφ (u, v) a).symm

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [SMulCommClass K ℂ U] [SMulCommClass K ℂ V] [SMulCommClass K ℂ W] in
/-- **The map `m(f ∧ f')` is `m f ∧ m f'`.** -/
theorem finiteIndexSphereMap_smash (f : SphereSelfMap K U) (f' : SphereSelfMap K V) :
    finiteIndexSphereMap (sphereSmash (φ.restrictScalars ℝ) hφ f f') =
      sphereSmash ((finiteIndexIso (K := K) φ).restrictScalars ℝ)
        (finiteIndexIso_smul (K := K) φ hφ) (finiteIndexSphereMap f) (finiteIndexSphereMap f') := by
  refine sphereExtend_ext ((finiteIndexIso (K := K) φ).restrictScalars ℝ) fun p ↦ ?_
  obtain ⟨p, p'⟩ := p
  obtain ⟨y, rfl⟩ := finiteIndexProj_surjective p
  obtain ⟨y', rfl⟩ := finiteIndexProj_surjective p'
  refine Eq.trans ?_ (sphereSmash_sphereAdd ((finiteIndexIso (K := K) φ).restrictScalars ℝ)
    (finiteIndexIso_smul (K := K) φ hφ) (finiteIndexSphereMap f) (finiteIndexSphereMap f') _).symm
  rw [sphereAdd_finiteIndexProj φ hφ, finiteIndexSphereMap_proj, finiteIndexSphereMap_proj,
    finiteIndexSphereMap_proj, sphereAdd_finiteIndexProj φ hφ]
  exact congrArg finiteIndexProj (Coinduced.ext fun a ↦
    sphereSmash_sphereAdd (φ.restrictScalars ℝ) hφ f f' (y a, y' a))

omit [SMulCommClass K ℂ V] in
/-- `m(id) = id`. -/
theorem finiteIndexSphereMap_id :
    finiteIndexSphereMap (.id K ∞ : SphereSelfMap K V) = .id G ∞ :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    obtain ⟨y, rfl⟩ := finiteIndexProj_surjective z
    exact finiteIndexSphereMap_proj _ y)

/-- The maps `m(id ∧ f)` and `m f` represent the same element of `ω₀ᴳ`. -/
theorem stemClass_finiteIndexSphereMap_id_smash (f : SphereSelfMap K V) :
    stemClass (finiteIndexSphereMap (sphereSmash (φ.restrictScalars ℝ) hφ (.id K ∞) f)) =
      stemClass (finiteIndexSphereMap f) := by
  refine (congrArg stemClass (finiteIndexSphereMap_smash φ hφ (.id K ∞) f)).trans ?_
  rw [finiteIndexSphereMap_id]
  exact stemClass_id_smash (finiteIndexIso (K := K) φ) (finiteIndexIso_smul (K := K) φ hφ)
    (finiteIndexSphereMap f)

end Sum

/-! ### The degrees -/

section Degree

variable {G : Type} [Group G] {K : Subgroup G} [K.FiniteIndex] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V] [SMulCommClass K ℂ V]

/-- **The degrees of the class of `m f`** for a pointed `K`-map `f : S^V → S^V` and a subgroup `K`
of finite index: `d_H [m f] = ∏ d_{K(i)}[f]`, the product over the `K`-orbits `K/K(i)` of `G/H`.
There is no condition on `V`. -/
theorem stemDegreeAny_finiteIndexSphereMap (H : Subgroup G) (f : SphereSelfMap K V) :
    stemDegreeAny H (stemClass (finiteIndexSphereMap f)) =
      ∏ᶠ ω : CosetOrbits K H, stemDegreeAny (stabilizer K ω.out) (stemClass f) := by
  have hr : ∀ (k : K) p, LinearEquiv.refl ℂ (TrivialLine K × V) (k • p) =
    k • LinearEquiv.refl ℂ (TrivialLine K × V) p := fun _ _ ↦ rfl
  let f' : SphereSelfMap K (TrivialLine K × V) :=
    sphereSmash ((LinearEquiv.refl ℂ (TrivialLine K × V)).restrictScalars ℝ) hr (.id K ∞) f
  have hpos (L : Subgroup K) : 0 < finrank ℝ (repFixed (TrivialLine K × V) L) :=
    zero_lt_two.trans_le (two_le_finrank_line (V := V) L)
  obtain ⟨h1, h2⟩ := sphereFixedDegree_finiteIndexSphereMap H f' fun ω ↦ hpos _
  rw [← stemClass_finiteIndexSphereMap_id_smash _ hr f, ← stemClass_id_smash _ hr f]
  exact (stemDegreeFun_stemClass h1 _).trans (h2.trans (finprod_congr fun ω ↦
    (stemDegreeFun_stemClass (hpos _) f').symm))

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass K ℂ V] in
/-- If the subgroup `K` of finite index is open and the representation `V` of `K` is continuous,
then the induced representation `m V = Hom_K(G, V)` is continuous. -/
theorem continuousSMul_finiteIndexRep [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) [ContinuousSMul K V] : ContinuousSMul G (FiniteIndexRep K V) := by
  have := Coinduced.continuousSMul (X := V) hK
  let e : Coinduced K V ≃ₜ (Coinduced.RightCosets K → V) := Coinduced.homeomorphCoords
  exact ⟨e.continuous.comp (continuous_fst.smul (e.symm.continuous.comp continuous_snd))⟩

end Degree

/-! ### The comparison with the Burnside rings -/

section Burnside

open AdmissibleReps StableStemOver

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The induced representation `m V = Hom_K(G, V)` of `G`, for a subgroup `K` of finite index. -/
def ComplexRep.finiteIndex (K : Subgroup G) [K.FiniteIndex] (V : ComplexRep K) : ComplexRep G :=
  ⟨FiniteIndexRep K V⟩

/-- For a closed subgroup `K` of finite index the induced representation of a continuous
representation is continuous. -/
theorem finiteIndex_mem_continuous {K : Subgroup G} [K.FiniteIndex] (hK : IsClosed (K : Set G))
    {V : ComplexRep K} (hV : V ∈ continuous K) : V.finiteIndex K ∈ continuous G := by
  have := mem_continuous_iff.1 hV
  exact mem_continuous_iff.2 (continuousSMul_finiteIndexRep (V := V)
    (Subgroup.isOpen_of_isClosed_of_finiteIndex K hK))

omit [IsTopologicalGroup G] in
/-- **The degrees of the class of `m f`** in the ring `ω₀ᴳ` over the continuous representations:
`d_H [m f] = ∏ d_{K(i)}[f]`, the product over the `K`-orbits `K/K(i)` of `G/H`. -/
theorem stemDegreeOver_finiteIndexSphereMap {K : Subgroup G} [K.FiniteIndex] {V : ComplexRep K}
    (hV : V ∈ continuous K) (hV' : V.finiteIndex K ∈ continuous G) (f : SphereSelfMap K V)
    (H : Subgroup G) :
    stemDegreeOver (continuous G) H (stemClassOver hV' (finiteIndexSphereMap f)) =
      ∏ᶠ ω : CosetOrbits K H,
        stemDegreeOver (continuous K) (stabilizer K ω.out) (stemClassOver hV f) := by
  refine (congrArg (stemDegreeAny H) (toStableStem_stemClassOver hV' _)).trans
    ((stemDegreeAny_finiteIndexSphereMap (V := V) H f).trans (finprod_congr fun ω ↦ ?_))
  exact (congrArg (stemDegreeAny _) (toStableStem_stemClassOver hV f)).symm

variable [CompactSpace G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The multiplicative induction and the Burnside rings**: for a closed subgroup `K` of finite
index of a compact Lie group `G` and a pointed `K`-map `f : S^V → S^V` the image of `[m f]` in
`A(G)` is the image of `[f]` under `ω₀ᴷ → A(K) → A(G)`, where the second map is the multiplicative
induction `[X] ↦ [Hom_K(G, X)]`. -/
theorem stemToBurnside_finiteIndexSphereMap (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex]
    {V : ComplexRep K.toSubgroup} (hV : V ∈ continuous K.toSubgroup)
    (hV' : V.finiteIndex K.toSubgroup ∈ continuous G) (f : SphereSelfMap K.toSubgroup V) :
    stemToBurnside G (stemClassOver hV' (finiteIndexSphereMap f)) =
      LieBurnsideRing.mulInd K (stemToBurnside K.toSubgroup (stemClassOver hV f)) :=
  LieBurnsideRing.ext_mark fun H ↦ by
    rw [mark_stemToBurnside, stemDegreeOver_finiteIndexSphereMap hV, LieBurnsideRing.mark_mulInd]
    rfl

end Burnside

end TopComb
