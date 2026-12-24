module

public import TopComb.EquivariantHomotopy.StableSplitting.Inflation
public import TopComb.EquivariantHomotopy.StableStemInduction.StemInvariants
public import TopComb.EquivariantHomotopy.StableStemInduction.SubgroupRestriction

/-!
# Restriction of stable self-maps of `S⁰` along a homomorphism

Let `α : K → G` be a homomorphism of finite groups. A complex representation `V` of `G` is a
representation `α^*V` of `K` (`TopComb.Inflated α V`), and a pointed `G`-map `S^V → S^V` is a
pointed `K`-map of the sphere of `α^*V`. This gives a homomorphism of rings `ω₀ᴳ → ω₀ᴷ`, which
corresponds to the homomorphism `α^* : A(G) → A(K)` of Burnside rings (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, IV.(2.12), pp. 243–244).

* `TopComb.stemRingHomOfDegrees`: a map `F : ω₀ᴳ → ω₀ᴷ` with `d_L(F z) = d_{m(L)}(z)` is a
  homomorphism of rings.
* `TopComb.stemPullback α : ω₀ᴳ →+* ω₀ᴷ`, with `TopComb.stemPullback_stemClass` and
  `TopComb.stemDegree_stemPullback`: `d_L(α^* z) = d_{α(L)}(z)`.
* `TopComb.stemPullback_burnsideStemEquiv`: `α^* I_G = I_K α^*`.
* `TopComb.stemPullback_subtype`, `TopComb.stemPullback_comp`, `TopComb.stemPullback_id`: for the
  inclusion of a subgroup it is `TopComb.stemRes`, and `α ↦ α^*` is a contravariant functor.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-! ### Homomorphisms which are given by their degrees -/

section Degrees

variable {G K : Type} [Group G] [Group K] [Finite G] [Finite K]

/-- **A map `F : ω₀ᴳ → ω₀ᴷ` with `d_L(F z) = d_{m(L)}(z)`**, for a function `m` from the subgroups
of `K` to the subgroups of `G`, is a homomorphism of rings. -/
def stemRingHomOfDegrees (F : StableStem G → StableStem K) (m : Subgroup K → Subgroup G)
    (h : ∀ L z, stemDegree L (F z) = stemDegree (m L) z) : StableStem G →+* StableStem K where
  toFun := F
  map_one' := stableStem_ext fun L ↦ by rw [h, map_one, map_one]
  map_zero' := stableStem_ext fun L ↦ by rw [h, map_zero, map_zero]
  map_mul' z w := stableStem_ext fun L ↦ by rw [h, map_mul, map_mul, h, h]
  map_add' z w := stableStem_ext fun L ↦ by rw [h, map_add, map_add, h, h]

end Degrees

/-! ### The pullback of a self-map -/

section Maps

variable {G K : Type*} [Group G] [Group K] (α : K →* G)

section

variable {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]

/-- A pointed `G`-map `f : S^V → S^V`, considered as a pointed `K`-map of the sphere of the
representation `α^*V` of `K`. -/
def SphereSelfMap.pullback (f : SphereSelfMap G V) : SphereSelfMap K (Inflated α V) :=
  ⟨⟨⟨fun x : OnePoint V ↦ f.1 x, f.1.continuous⟩, fun k x ↦ f.1.map_smul (α k) x⟩, f.2⟩

theorem SphereSelfMap.pullback_apply (f : SphereSelfMap G V) (x : OnePoint V) :
    (SphereSelfMap.pullback α f).1 x = f.1 x := rfl

/-- Homotopic `G`-maps are homotopic as `K`-maps. -/
theorem SphereSelfMap.pullback_homotopic {f f' : SphereSelfMap G V}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (SphereSelfMap.pullback α f) (SphereSelfMap.pullback α f') := by
  obtain ⟨L, hL⟩ := h
  exact ⟨{
    toFun := L
    continuous_toFun := L.continuous
    map_zero_left := L.apply_zero
    map_one_left := L.apply_one
    prop' := fun t k x ↦ L.map_smul t (α k) x }, hL⟩

end

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DistribMulAction G W]

/-- The pullback of a smash product is the smash product of the pullbacks. -/
theorem SphereSelfMap.pullback_smash (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G U) (f' : SphereSelfMap G V) :
    SphereSelfMap.pullback α (sphereSmash (φ.restrictScalars ℝ) hφ f f') =
      sphereSmash ((inflIso α φ).restrictScalars ℝ) (fun k p ↦ hφ (α k) p)
        (SphereSelfMap.pullback α f) (SphereSelfMap.pullback α f') :=
  sphereExtend_ext ((inflIso α φ).restrictScalars ℝ) fun p ↦
    (sphereSmash_sphereAdd (φ.restrictScalars ℝ) hφ f f' p).trans
      (sphereSmash_sphereAdd ((inflIso α φ).restrictScalars ℝ) (fun k p ↦ hφ (α k) p)
        (SphereSelfMap.pullback α f) (SphereSelfMap.pullback α f') p).symm

/-- The function `f ↦ [α^* f]` on self-maps of representation spheres. -/
def pullbackInvariant : StemInvariant G (StableStem K) where
  toFun f := stemClass (SphereSelfMap.pullback α f)
  homotopic h := stemClass_eq_of_homotopic (SphereSelfMap.pullback_homotopic α h)
  id_smash φ hφ f := (congrArg stemClass (SphereSelfMap.pullback_smash α φ hφ (.id G ∞) f)).trans
    (stemClass_id_smash (inflIso α φ) (fun k p ↦ hφ (α k) p) (SphereSelfMap.pullback α f))

end Maps

/-! ### The homomorphism `ω₀ᴳ → ω₀ᴷ` -/

section Pullback

variable {G K : Type} [Group G] [Group K] (α : K →* G)

/-- The degrees of a pointed `G`-map `f : S^V → S^V`, considered as a `K`-map, are
`deg (α^* f)^L = deg f^{α(L)}`. -/
theorem sphereFixedDegree_pullback {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] (f : SphereSelfMap G V) (L : Subgroup K) :
    sphereFixedDegree (SphereSelfMap.pullback α f) L = sphereFixedDegree f (L.map α) := by
  have hr : ∀ v : V, (∀ k ∈ L, α k • v = v) ↔ ∀ g ∈ L.map α, g • v = v := fun v ↦ by
    refine ⟨?_, fun h k hk ↦ h _ ⟨k, hk, rfl⟩⟩
    rintro h _ ⟨k, hk, rfl⟩
    exact h k hk
  have hs : ∀ x : OnePoint V, (∀ k ∈ L, α k • x = x) ↔ ∀ g ∈ L.map α, g • x = x := fun x ↦ by
    refine ⟨?_, fun h k hk ↦ h _ ⟨k, hk, rfl⟩⟩
    rintro h _ ⟨k, hk, rfl⟩
    exact h k hk
  let d : repFixed (Inflated α V) L ≃ₗ[ℝ] repFixed V (L.map α) :=
    { toFun := fun v ↦ ⟨v.1, (hr v.1).1 v.2⟩
      invFun := fun v ↦ ⟨v.1, (hr v.1).2 v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : MulAction.fixedPoints L (OnePoint (Inflated α V)) ≃ₜ
      MulAction.fixedPoints (L.map α) (OnePoint V) :=
    (Homeomorph.refl (OnePoint V)).subtype fun x ↦
      ⟨fun h g ↦ (hs x).1 (fun k hk ↦ h ⟨k, hk⟩) g g.2, fun h k ↦
        (hs x).2 (fun g hg ↦ h ⟨g, hg⟩) k k.2⟩
  exact sphereFixedDegree_eq_of_homeomorph d e fun _ ↦ rfl

variable [Finite G] [Finite K]

/-- The degrees of the value of the function `pullbackInvariant` on `ω₀ᴳ`. -/
theorem stemDegree_lift_pullbackInvariant (L : Subgroup K) (z : StableStem G) :
    stemDegree L ((pullbackInvariant α).lift z) = stemDegree (L.map α) z := by
  obtain ⟨M, f, -, rfl, -⟩ := exists_common_stemClass z z
  have hL : 0 < finrank ℝ (repFixed (Inflated α (TrivialLine G × M.Space)) L) := by
    refine (zero_lt_two.trans_le (two_le_finrank_line (V := M.Space) (L.map α))).trans_le ?_
    let i : repFixed (TrivialLine G × M.Space) (L.map α) →ₗ[ℝ]
        repFixed (Inflated α (TrivialLine G × M.Space)) L :=
      { toFun := fun v ↦ ⟨v.1, fun k hk ↦ v.2 _ ⟨k, hk, rfl⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := i) fun v w h ↦
      Subtype.ext (congrArg (fun u : repFixed (Inflated α (TrivialLine G × M.Space)) L ↦ u.1) h)
  rw [StemInvariant.lift_stemClass, stemDegree_stemClass_line]
  exact (stemDegree_stemClass hL _).trans (sphereFixedDegree_pullback α f L)

/-- **The restriction** `α^* : ω₀ᴳ → ω₀ᴷ` along a homomorphism `α : K → G` of finite groups, a
homomorphism of rings: a pointed `G`-map `S^V → S^V` is considered as a `K`-map. -/
def stemPullback : StableStem G →+* StableStem K :=
  stemRingHomOfDegrees (pullbackInvariant α).lift (fun L ↦ L.map α)
    (stemDegree_lift_pullbackInvariant α)

/-- `α^*` sends the class of a pointed `G`-map `f : S^V → S^V` to the class of the same map,
considered as a pointed `K`-map. -/
theorem stemPullback_stemClass {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (f : SphereSelfMap G V) :
    stemPullback α (stemClass f) = stemClass (SphereSelfMap.pullback α f) :=
  (pullbackInvariant α).lift_stemClass f

/-- **The degrees of a restriction**: `d_L(α^* z) = d_{α(L)}(z)`. -/
theorem stemDegree_stemPullback (L : Subgroup K) (z : StableStem G) :
    stemDegree L (stemPullback α z) = stemDegree (L.map α) z :=
  stemDegree_lift_pullbackInvariant α L z

/-- **The isomorphisms `I_G` and the restriction along a homomorphism** (T. tom Dieck,
*Transformation Groups*, p. 244, with IV.(2.12)): `α^*(I_G(x)) = I_K(α^*(x))`. -/
theorem stemPullback_burnsideStemEquiv (x : BurnsideRing G) :
    stemPullback α (burnsideStemEquiv G x) = burnsideStemEquiv K (BurnsideRing.res α x) :=
  stableStem_ext fun L ↦ by
    rw [stemDegree_stemPullback, stemDegree_burnsideStemEquiv, stemDegree_burnsideStemEquiv,
      BurnsideRing.mark_res]

/-- `α^* I(S) = I(α^* S)` for a finite `G`-set `S`. -/
theorem stemPullback_stemIndex (S : Type) [MulAction G S] [Finite S] :
    stemPullback α (stemIndex G S) = stemIndex K (ResGSet α S) := by
  rw [← burnsideStemEquiv_classOf, stemPullback_burnsideStemEquiv, BurnsideRing.res_classOf,
    burnsideStemEquiv_classOf]

/-- For the inclusion of a subgroup `H` the homomorphism `α^*` is the restriction to `H`. -/
theorem stemPullback_subtype (H : Subgroup G) : stemPullback H.subtype = stemRes H :=
  RingHom.ext fun z ↦ stableStem_ext fun L ↦ by
    rw [stemDegree_stemPullback, stemDegree_stemRes]

/-- `(α β)^* = β^* α^*`. -/
theorem stemPullback_comp {J : Type} [Group J] [Finite J] (β : J →* K) :
    stemPullback (α.comp β) = (stemPullback β).comp (stemPullback α) :=
  RingHom.ext fun z ↦ stableStem_ext fun L ↦ by
    rw [RingHom.comp_apply, stemDegree_stemPullback, stemDegree_stemPullback,
      stemDegree_stemPullback, Subgroup.map_map]

variable (G) in
/-- The restriction along the identity is the identity. -/
theorem stemPullback_id : stemPullback (MonoidHom.id G) = RingHom.id (StableStem G) :=
  RingHom.ext fun z ↦ stableStem_ext fun L ↦ by
    rw [stemDegree_stemPullback, Subgroup.map_id, RingHom.id_apply]

end Pullback

end TopComb
