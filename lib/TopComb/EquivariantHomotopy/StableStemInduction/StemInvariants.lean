module

public import TopComb.EquivariantHomotopy.StableStem.DegreeHom

/-!
# Functions on the ring of stable self-maps of `S⁰`

Let `G` be a group. A function on the set `ω₀ᴳ` of stable self-maps of `S⁰` is given by a function
on the pointed `G`-maps `S^V → S^V`, for all complex representations `V`, which does not change
under homotopies and under suspension `f ↦ id ∧ f` (`TopComb.StemInvariant`,
`TopComb.StemInvariant.lift`). This is the universal property of the direct limit in T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 155.

* `TopComb.stemClass_eq_of_linearEquiv`: self-maps of `S^V` and `S^W` which correspond to each other
  under an isomorphism `V ≅ W` represent the same element of `ω₀ᴳ`.
* `TopComb.sphereFixedDegree_eq_of_homeomorph`: the comparison of the degrees of fixed point maps
  for two groups.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### Isomorphic representations -/

section Iso

variable {G : Type*} [Group G] {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

/-- Self-maps `f` of `S^V` and `f'` of `S^W` which correspond to each other under an isomorphism
`e : V ≅ W` of representations represent the same element of `ω₀ᴳ`. -/
theorem stemClass_eq_of_linearEquiv (e : V ≃ₗ[ℂ] W) (he : ∀ (g : G) v, e (g • v) = g • e v)
    {f : SphereSelfMap G V} {f' : SphereSelfMap G W}
    (h : ∀ x : OnePoint V, f'.1 (OnePoint.map e x) = OnePoint.map e (f.1 x)) :
    stemClass f = stemClass f' := by
  let φ : (PUnit.{1} × V) ≃ₗ[ℂ] W := LinearEquiv.uniqueProd.trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  have hs (x : OnePoint V) :
      sphereAdd (φ.restrictScalars ℝ) ((PUnit.unit : OnePoint PUnit.{1}), x) =
        OnePoint.map e x := by
    cases x <;> rfl
  rw [← stemClass_id_smash φ hφ f]
  refine congrArg stemClass (sphereExtend_ext (φ.restrictScalars ℝ) fun p ↦ ?_)
  refine (sphereSmash_sphereAdd (φ.restrictScalars ℝ) hφ _ f p).trans ?_
  obtain ⟨u, x⟩ := p
  cases u with
  | infty => exact f'.2.symm
  | coe u => exact (hs _).trans ((h x).symm.trans (congrArg f'.1 (hs x).symm))

end Iso

/-! ### The universal property of `ω₀ᴳ` -/

/-- **A function on self-maps of representation spheres** which is defined for all pointed `G`-maps
`f : S^V → S^V`, `V` a complex representation of `G`, and does not change under homotopies and under
suspension `f ↦ id ∧ f`. -/
structure StemInvariant (G : Type*) [Group G] (T : Type*) where
  /-- The value at `f : S^V → S^V`. -/
  toFun : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V], SphereSelfMap G V → T
  homotopic : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] {f f' : SphereSelfMap G V},
    PointedEquivariantHomotopic f f' → toFun f = toFun f'
  id_smash : ∀ {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [DistribMulAction G U] [SMulCommClass G ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]
    (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G V),
    toFun (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f) = toFun f

namespace StemInvariant

variable {G : Type*} [Group G] {T : Type*} (I : StemInvariant G T) {U V : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]

/-- The value at `f` depends only on the element of `ω₀ᴳ` represented by `f`. -/
theorem eq_of_stemClass_eq {f : SphereSelfMap G V} {f' : SphereSelfMap G U}
    (h : stemClass f = stemClass f') : I.toFun f = I.toFun f' := by
  have hr : ∀ (k : G) p, LinearEquiv.refl ℂ (U × V) (k • p) =
    k • LinearEquiv.refl ℂ (U × V) p := fun _ _ ↦ rfl
  have h1 : stemClass (sphereSmash ((LinearEquiv.refl ℂ (U × V)).restrictScalars ℝ) hr
      (.id G ∞) f) = stemClass (sphereSmash ((LinearEquiv.refl ℂ (U × V)).restrictScalars ℝ) hr
        f' (.id G ∞)) :=
    (stemClass_id_smash _ hr f).trans (h.trans (stemClass_smash_id _ hr f').symm)
  obtain ⟨M, hM⟩ := stemClass_eq_iff.1 h1
  have h2 := I.homotopic hM
  have h3 := I.id_smash (LinearEquiv.refl ℂ (M.Space × (U × V))) (fun (_ : G) _ ↦ rfl)
  refine (I.id_smash _ hr f).symm.trans ((h3 _).symm.trans (h2.trans ((h3 _).trans ?_)))
  refine (congrArg I.toFun
    (sphereSmash_swap ((LinearEquiv.refl ℂ (U × V)).restrictScalars ℝ) hr f' (.id G ∞))).trans ?_
  exact I.id_smash ((LinearEquiv.prodComm ℂ V U).trans (LinearEquiv.refl ℂ (U × V)))
    (fun _ _ ↦ rfl) f'

/-- **The function on `ω₀ᴳ`** which is given by a function on self-maps of representation
spheres. -/
def lift (z : StableStem G) : T := I.toFun (exists_stemClass_eq z).choose_spec.choose

/-- The value of the function on `ω₀ᴳ` at the element represented by `f`. -/
theorem lift_stemClass (f : SphereSelfMap G V) : I.lift (stemClass f) = I.toFun f :=
  I.eq_of_stemClass_eq (exists_stemClass_eq (stemClass f)).choose_spec.choose_spec

end StemInvariant

/-! ### Comparison of degrees for two groups -/

/-- Let `f` be a pointed `G`-map `S^V → S^V` and `f'` a pointed `G'`-map `S^W → S^W`. If the maps on
the fixed point sets `(S^V)^H` and `(S^W)^{H'}` correspond to each other under a homeomorphism, then
their degrees agree. -/
theorem sphereFixedDegree_eq_of_homeomorph {G G' : Type} [Group G] [Group G'] {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G' W] [SMulCommClass G' ℝ W]
    {f : SphereSelfMap G V} {f' : SphereSelfMap G' W} {H : Subgroup G} {H' : Subgroup G'}
    (d : repFixed V H ≃ₗ[ℝ] repFixed W H')
    (e : MulAction.fixedPoints H (OnePoint V) ≃ₜ MulAction.fixedPoints H' (OnePoint W))
    (he : ∀ x, (e (f.gMap.fixed H x)).1 = f'.1 (e x).1) :
    sphereFixedDegree f H = sphereFixedDegree f' H' := by
  rw [sphereFixedDegree, sphereFixedDegree, ← d.finrank_eq]
  exact selfMapDegree_eq_of_semiconj e fun x ↦ Subtype.ext (he x)

end TopComb
