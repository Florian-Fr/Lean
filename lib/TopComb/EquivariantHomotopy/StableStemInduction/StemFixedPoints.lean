module

public import TopComb.EquivariantHomotopy.StableSplitting.GeometricFixedPoints
public import TopComb.EquivariantHomotopy.StableStemInduction.HomomorphismRestriction

/-!
# Fixed points of stable self-maps of `S⁰`

Let `φ : K → W` be a surjective homomorphism of finite groups with kernel `N`. For a complex
representation `V` of `K` the fixed vectors `V^N` are a representation of `W`, and a pointed `K`-map
`f : S^V → S^V` induces a pointed `W`-map `f^N` of `S^{V^N} = (S^V)^N`. This gives a homomorphism of
rings `ω₀ᴷ → ω₀ᵂ`. For a subgroup `H` of a finite group `G`, with Weyl group `WH = NH/H`, the
restriction to `NH` followed by this homomorphism for `NH → WH` is the homomorphism `ω₀ᴳ → ω₀^{WH}`,
`[f] ↦ [f^H]`. It corresponds to the homomorphism `A(G) → A(WH)`, `[S] ↦ [S^H]`, of Burnside rings
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(2.13), pp. 243–244).

* `TopComb.IsFixedRep.sphereMap`: the map `f^N` for a model `U → V` of the fixed vectors.
* `TopComb.stemKernelFixed : ω₀ᴷ →+* ω₀ᵂ`, with `TopComb.stemKernelFixed_stemClass` and
  `TopComb.stemDegree_stemKernelFixed`: `d_L(z^N) = d_{φ⁻¹(L)}(z)`.
* `TopComb.stemFixedPoints H : ω₀ᴳ →+* ω₀^{WH}`, with `TopComb.stemFixedPoints_stemClass`.
* `TopComb.stemFixedPoints_burnsideStemEquiv`: the comparison with the Burnside rings.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-! ### The map of the fixed vectors -/

section Maps

variable {K W : Type*} [Group K] [Group W] {φ : K →* W} (hφ : Function.Surjective φ)
  {P₀ P U V L₀ L : Type*}
  [NormedAddCommGroup P₀] [NormedSpace ℂ P₀] [FiniteDimensional ℂ P₀] [DistribMulAction W P₀]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction W U]
  [NormedAddCommGroup L₀] [NormedSpace ℂ L₀] [FiniteDimensional ℂ L₀] [DistribMulAction W L₀]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] [DistribMulAction K P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L] [DistribMulAction K L]

/-- **The map `f^N : S^U → S^U`** of a pointed `K`-map `f : S^V → S^V`, where `ι : U → V` identifies
the representation `U` of `W` with the fixed vectors `V^N` of the kernel `N` of `φ : K → W`. -/
def IsFixedRep.sphereMap {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) (f : SphereSelfMap K V) :
    SphereSelfMap W U :=
  FixedModel.fixedMap hφ hι.model hι.model f

/-- The defining property `ι(f^N(u)) = f(ι(u))` of the map `f^N`. -/
theorem IsFixedRep.map_sphereMap {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) (f : SphereSelfMap K V)
    (u : OnePoint U) :
    OnePoint.map ι ((hι.sphereMap hφ f).1 u) = f.1 (OnePoint.map ι u) :=
  FixedModel.toMap_fixedMap hφ hι.model hι.model f u

/-- The map `f^N` is determined by the property `ι(f^N(u)) = f(ι(u))`. -/
theorem IsFixedRep.sphereMap_eq {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) {f : SphereSelfMap K V}
    {f₀ : SphereSelfMap W U} (h : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) :
    hι.sphereMap hφ f = f₀ :=
  Subtype.ext (EquivariantMap.ext fun u ↦ hι.model.injective
    ((hι.map_sphereMap hφ f u).trans (h u).symm))

/-- Homotopic maps `f` have homotopic maps `f^N`. -/
theorem IsFixedRep.sphereMap_homotopic {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι)
    {f f' : SphereSelfMap K V} (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (hι.sphereMap hφ f) (hι.sphereMap hφ f') :=
  FixedModel.homotopic_of hφ hι.model hι.model h (hι.map_sphereMap hφ f) (hι.map_sphereMap hφ f')

/-- The fixed point map of a smash product is the smash product of the fixed point maps. -/
theorem IsFixedRep.sphereMap_smash {ιP : P₀ →ₗ[ℂ] P} (hP : IsFixedRep φ ιP) {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep φ ι) {ιL : L₀ →ₗ[ℂ] L} (hL : IsFixedRep φ ιL) {e₀ : (P₀ × U) ≃ₗ[ℂ] L₀}
    (he₀ : ∀ (w : W) p, e₀ (w • p) = w • e₀ p) {e : (P × V) ≃ₗ[ℂ] L}
    (he : ∀ (k : K) p, e (k • p) = k • e p) (h : ∀ p u, ιL (e₀ (p, u)) = e (ιP p, ι u))
    (f : SphereSelfMap K P) (f' : SphereSelfMap K V) :
    hL.sphereMap hφ (sphereSmash (e.restrictScalars ℝ) he f f') =
      sphereSmash (e₀.restrictScalars ℝ) he₀ (hP.sphereMap hφ f) (hι.sphereMap hφ f') := by
  have h1 (p : OnePoint P₀ × OnePoint U) : OnePoint.map ιL (sphereAdd (e₀.restrictScalars ℝ) p) =
      sphereAdd (e.restrictScalars ℝ) (OnePoint.map ιP p.1, OnePoint.map ι p.2) := by
    obtain ⟨p, u⟩ := p
    cases p with
    | infty => rfl
    | coe p =>
      cases u with
      | infty => rfl
      | coe u => exact congrArg OnePoint.some (h p u)
  refine hL.sphereMap_eq hφ fun z ↦ ?_
  obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd (e₀.restrictScalars ℝ)).isQuotientMap.surjective z
  refine (congrArg (OnePoint.map ιL) (sphereSmash_sphereAdd (e₀.restrictScalars ℝ) he₀
    (hP.sphereMap hφ f) (hι.sphereMap hφ f') p)).trans ((h1 _).trans ?_)
  refine Eq.trans ?_ (congrArg (sphereSmash (e.restrictScalars ℝ) he f f').1 (h1 p)).symm
  refine Eq.trans ?_ (sphereSmash_sphereAdd (e.restrictScalars ℝ) he f f' _).symm
  exact congrArg (sphereAdd (e.restrictScalars ℝ))
    (Prod.ext (hP.map_sphereMap hφ f p.1) (hι.map_sphereMap hφ f' p.2))

variable [SMulCommClass W ℂ U]

include hφ in
/-- The element of `ω₀ᵂ` represented by `f^N` does not depend on the model of `V^N`. -/
theorem IsFixedRep.stemClass_sphereMap_eq {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U']
    [FiniteDimensional ℂ U'] [DistribMulAction W U'] [SMulCommClass W ℂ U'] {ι : U →ₗ[ℂ] V}
    (hι : IsFixedRep φ ι) {ι' : U' →ₗ[ℂ] V} (hι' : IsFixedRep φ ι') (f : SphereSelfMap K V) :
    stemClass (hι.sphereMap hφ f) = stemClass (hι'.sphereMap hφ f) := by
  obtain ⟨e, he, hs⟩ := hι.exists_equiv hι' hφ
  have h (u : OnePoint U) : OnePoint.map ι' (OnePoint.map e u) = OnePoint.map ι u := by
    cases u with
    | infty => rfl
    | coe u => exact congrArg OnePoint.some (he u)
  refine stemClass_eq_of_linearEquiv e hs fun u ↦ hι'.model.injective ?_
  refine (hι'.map_sphereMap hφ f _).trans ?_
  rw [h, ← hι.map_sphereMap hφ]
  exact (h _).symm

/-- The fixed point maps of `f` and of its suspension `id ∧ f` represent the same element. -/
theorem IsFixedRep.stemClass_sphereMap_id_smash [SMulCommClass W ℂ P₀] [SMulCommClass W ℂ L₀]
    {ιP : P₀ →ₗ[ℂ] P} (hP : IsFixedRep φ ιP) {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι)
    {ιL : L₀ →ₗ[ℂ] L} (hL : IsFixedRep φ ιL) {e : (P × V) ≃ₗ[ℂ] L}
    (he : ∀ (k : K) p, e (k • p) = k • e p) (f : SphereSelfMap K V) :
    stemClass (hL.sphereMap hφ (sphereSmash (e.restrictScalars ℝ) he (.id K ∞) f)) =
      stemClass (hι.sphereMap hφ f) := by
  have h₀ : ∀ (w : W) p, LinearEquiv.refl ℂ (P₀ × U) (w • p) =
    w • LinearEquiv.refl ℂ (P₀ × U) p := fun _ _ ↦ rfl
  have hs := hP.sum hι he
  have hid : hP.sphereMap hφ (.id K ∞) = .id W ∞ := hP.sphereMap_eq hφ fun _ ↦ rfl
  have h1 := hP.sphereMap_smash hφ hι hs h₀ he (fun _ _ ↦ rfl) (.id K ∞) f
  rw [hid] at h1
  exact (hL.stemClass_sphereMap_eq hφ hs _).trans
    ((congrArg stemClass h1).trans (stemClass_id_smash _ h₀ _))

/-- The function `f ↦ [f^N]` on self-maps of representation spheres. -/
def kernelFixedInvariant : StemInvariant K (StableStem W) where
  toFun {V} _ _ _ _ _ f := stemClass ((exists_fixedRep hφ V).choose_spec.choose_spec.sphereMap hφ f)
  homotopic h := stemClass_eq_of_homotopic (IsFixedRep.sphereMap_homotopic hφ _ h)
  id_smash _ he f := IsFixedRep.stemClass_sphereMap_id_smash hφ (exists_fixedRep hφ _
    ).choose_spec.choose_spec (exists_fixedRep hφ _).choose_spec.choose_spec _ he f

end Maps

/-! ### The homomorphism `ω₀ᴷ → ω₀ᵂ` -/

section Kernel

variable {K W : Type} [Group K] [Group W] {φ : K →* W} (hφ : Function.Surjective φ)

/-- The value of the function `[f] ↦ [f^N]` on `ω₀ᴷ`, for each model of the fixed vectors. -/
theorem lift_kernelFixedInvariant {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction W U] [SMulCommClass W ℂ U] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V] [SMulCommClass K ℂ V]
    {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) (f : SphereSelfMap K V) :
    (kernelFixedInvariant hφ).lift (stemClass f) = stemClass (hι.sphereMap hφ f) :=
  ((kernelFixedInvariant hφ).lift_stemClass f).trans (IsFixedRep.stemClass_sphereMap_eq hφ _ hι f)

/-- If `i : A → B` identifies the `W`-set `A` with the fixed points `B^N` of the kernel `N` of `φ`,
then `A^L` corresponds to `B^{φ⁻¹(L)}`. -/
theorem forall_mem_smul_eq_iff_comap {A B : Type*} [MulAction W A] [MulAction K B] {i : A → B}
    (hi : Function.Injective i) (hs : ∀ (k : K) a, i (φ k • a) = k • i a) (L : Subgroup W)
    (hφ : Function.Surjective φ) (a : A) :
    (∀ w ∈ L, w • a = a) ↔ ∀ k ∈ L.comap φ, k • i a = i a := by
  refine ⟨fun h k hk ↦ by rw [← hs, h _ hk], fun h w hw ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hφ w
  exact hi ((hs k a).trans (h k hw))

/-- **The degrees of the fixed point map**: `deg (f^N)^L = deg f^{φ⁻¹(L)}`. -/
theorem IsFixedRep.sphereFixedDegree_sphereMap {U V : Type} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction W U] [SMulCommClass W ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V]
    [SMulCommClass K ℂ V] {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) (f : SphereSelfMap K V)
    (L : Subgroup W) :
    finrank ℝ (repFixed U L) = finrank ℝ (repFixed V (L.comap φ)) ∧
      sphereFixedDegree (hι.sphereMap hφ f) L = sphereFixedDegree f (L.comap φ) := by
  have h1 := forall_mem_smul_eq_iff_comap hι.injective hι.map_smul L hφ
  have h2 := forall_mem_smul_eq_iff_comap (i := hι.model.toMap) hι.model.injective
    hι.model.map_smul L hφ
  have hker {k : K} (hk : φ k = 1) : k ∈ L.comap φ := by
    rw [Subgroup.mem_comap, hk]
    exact L.one_mem
  let d₀ : repFixed U L →ₗ[ℝ] repFixed V (L.comap φ) :=
    { toFun := fun u ↦ ⟨ι u.1, (h1 u.1).1 u.2⟩
      map_add' := fun u u' ↦ Subtype.ext (map_add ι u.1 u'.1)
      map_smul' := fun c u ↦ Subtype.ext (_root_.map_smul ι (c : ℂ) u.1) }
  have hd : Function.Bijective d₀ := by
    refine ⟨fun u u' h ↦ Subtype.ext (hι.injective (congrArg Subtype.val h)), fun v ↦ ?_⟩
    obtain ⟨u, hu⟩ := hι.exists_eq v.1 fun k hk ↦ v.2 k (hker hk)
    exact ⟨⟨u, (h1 u).2 fun k hk ↦ by rw [hu, v.2 k hk]⟩, Subtype.ext hu⟩
  let d := LinearEquiv.ofBijective d₀ hd
  let e₀ : MulAction.fixedPoints L (OnePoint U) →
      MulAction.fixedPoints (L.comap φ) (OnePoint V) := fun x ↦
    ⟨hι.model.toMap x.1, fun k ↦ (h2 x.1).1 (fun w hw ↦ x.2 ⟨w, hw⟩) k k.2⟩
  have he : Function.Bijective e₀ := by
    refine ⟨fun u u' h ↦ Subtype.ext (hι.model.injective (congrArg Subtype.val h)), fun v ↦ ?_⟩
    obtain ⟨u, hu⟩ := hι.model.exists_eq v.1 fun k hk ↦ v.2 ⟨k, hker hk⟩
    exact ⟨⟨u, fun w ↦ (h2 u).2 (fun k hk ↦ by rw [hu]; exact v.2 ⟨k, hk⟩) w w.2⟩, Subtype.ext hu⟩
  have hc : IsInducing e₀ := IsInducing.subtypeVal.of_comp_iff.1
    (hι.model.isClosedEmbedding.isInducing.comp IsInducing.subtypeVal)
  let e := (Equiv.ofBijective e₀ he).toHomeomorphOfIsInducing hc
  exact ⟨d.finrank_eq, sphereFixedDegree_eq_of_homeomorph d e fun x ↦ hι.map_sphereMap hφ f x.1⟩

variable [Finite K] [Finite W]

theorem stemDegree_lift_kernelFixedInvariant (L : Subgroup W) (z : StableStem K) :
    stemDegree L ((kernelFixedInvariant hφ).lift z) = stemDegree (L.comap φ) z := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass z z
  obtain ⟨N, ι, hι⟩ := exists_fixedRep hφ (TrivialLine K × M.Space)
  obtain ⟨h1, h2⟩ := hι.sphereFixedDegree_sphereMap hφ f L
  rw [lift_kernelFixedInvariant hφ hι, stemDegree_stemClass_line, ← h2]
  refine stemDegree_stemClass ?_ _
  rw [h1]
  exact zero_lt_two.trans_le (two_le_finrank_line (V := M.Space) _)

/-- **The fixed point homomorphism** `ω₀ᴷ → ω₀ᵂ`, `[f] ↦ [f^N]`, for a surjective homomorphism
`φ : K → W` of finite groups with kernel `N`. It is a homomorphism of rings. -/
def stemKernelFixed : StableStem K →+* StableStem W :=
  stemRingHomOfDegrees (kernelFixedInvariant hφ).lift (fun L ↦ L.comap φ)
    (stemDegree_lift_kernelFixedInvariant hφ)

/-- The fixed point homomorphism sends the class of `f : S^V → S^V` to the class of `f^N`, for each
representation `U` of `W` which is identified with `V^N` by a linear map `ι : U → V`. -/
theorem stemKernelFixed_stemClass {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction W U] [SMulCommClass W ℂ U] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction K V] [SMulCommClass K ℂ V]
    {ι : U →ₗ[ℂ] V} (hι : IsFixedRep φ ι) (f : SphereSelfMap K V) :
    stemKernelFixed hφ (stemClass f) = stemClass (hι.sphereMap hφ f) :=
  lift_kernelFixedInvariant hφ hι f

/-- **The degrees of the fixed point homomorphism**: `d_L(z^N) = d_{φ⁻¹(L)}(z)`. -/
theorem stemDegree_stemKernelFixed (L : Subgroup W) (z : StableStem K) :
    stemDegree L (stemKernelFixed hφ z) = stemDegree (L.comap φ) z :=
  stemDegree_lift_kernelFixedInvariant hφ L z

/-- Restriction along `φ : K → W` followed by the fixed points of the kernel is the identity. -/
theorem stemKernelFixed_stemPullback (z : StableStem W) :
    stemKernelFixed hφ (stemPullback φ z) = z :=
  stableStem_ext fun L ↦ by
    rw [stemDegree_stemKernelFixed, stemDegree_stemPullback,
      Subgroup.map_comap_eq_self_of_surjective hφ]

end Kernel

/-! ### The homomorphism `ω₀ᴳ → ω₀^{WH}` -/

section Weyl

variable {G : Type} [Group G] [Finite G] (H : Subgroup G)

/-- **The fixed point homomorphism** `ω₀ᴳ → ω₀^{WH}`, `[f] ↦ [f^H]` (T. tom Dieck, *Transformation
Groups*, p. 244), for a subgroup `H` of a finite group `G` with Weyl group `WH = NH/H`. It is a
homomorphism of rings. -/
def stemFixedPoints : StableStem G →+* StableStem H.WeylGroup :=
  (stemKernelFixed H.normalizerQuotientMk_surjective).comp
    (stemRes (Subgroup.normalizer (H : Set G)))

/-- The fixed point homomorphism on representatives: let the linear map `ι : U → V` identify the
representation `U` of `WH` with the fixed vectors `V^H` of the representation `V` of `G`. If the
pointed `WH`-map `f₀ : S^U → S^U` satisfies `ι(f₀(u)) = f(ι(u))`, then the class of the pointed
`G`-map `f : S^V → S^V` is sent to the class of `f₀`. -/
theorem stemFixedPoints_stemClass {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction H.WeylGroup U] [SMulCommClass H.WeylGroup ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
    [SMulCommClass G ℂ V] {ι : U →ₗ[ℂ] V} (hι : IsFixedRep H.normalizerQuotientMk ι)
    {f : SphereSelfMap G V} {f₀ : SphereSelfMap H.WeylGroup U}
    (h : ∀ u, OnePoint.map ι (f₀.1 u) = f.1 (OnePoint.map ι u)) :
    stemFixedPoints H (stemClass f) = stemClass f₀ := by
  rw [stemFixedPoints, RingHom.comp_apply, stemRes_stemClass, stemKernelFixed_stemClass _ hι]
  exact congrArg stemClass (hι.sphereMap_eq _ h)

/-- **The degrees of the fixed point homomorphism**: `d_L(z^H) = d_{L̃}(z)` for a subgroup `L` of
`WH` with preimage `L̃` in `NH`. -/
theorem stemDegree_stemFixedPoints (L : Subgroup H.WeylGroup) (z : StableStem G) :
    stemDegree L (stemFixedPoints H z) = stemDegree (weylPreimage H L) z := by
  rw [stemFixedPoints, RingHom.comp_apply, stemDegree_stemKernelFixed, stemDegree_stemRes]
  rfl

/-- **The isomorphisms `I_G` and the fixed points** (T. tom Dieck, *Transformation Groups*, p. 244,
with IV.(2.13)): `(I_G(x))^H = I_{WH}(x^H)`. -/
theorem stemFixedPoints_burnsideStemEquiv (x : BurnsideRing G) :
    stemFixedPoints H (burnsideStemEquiv G x) =
      burnsideStemEquiv H.WeylGroup (BurnsideRing.fixedPointHom H x) :=
  stableStem_ext fun L ↦ by
    rw [stemDegree_stemFixedPoints, stemDegree_burnsideStemEquiv, stemDegree_burnsideStemEquiv,
      BurnsideRing.mark_fixedPointHom]

/-- `I(S)^H = I(S^H)` for a finite `G`-set `S`. -/
theorem stemFixedPoints_stemIndex (S : Type) [MulAction G S] [Finite S] :
    stemFixedPoints H (stemIndex G S) = stemIndex H.WeylGroup (WeylFixed H S) := by
  rw [← burnsideStemEquiv_classOf, stemFixedPoints_burnsideStemEquiv,
    BurnsideRing.fixedPointHom_classOf, burnsideStemEquiv_classOf]

end Weyl

end TopComb
