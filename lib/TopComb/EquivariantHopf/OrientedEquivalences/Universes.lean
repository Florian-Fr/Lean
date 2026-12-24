module

public import TopComb.EquivariantHopf.OrientedEquivalences.Cancellation

/-!
# Cancellation for representations in arbitrary universes

The theorem on oriented homotopy equivalences of representation spheres of a finite group in
`TopComb.EquivariantHopf.OrientedEquivalences.Cancellation` is proved for groups and representations
in the lowest universe, as required by the equivariant Hopf theorem. Here the restriction is removed
by an isomorphism of the group with one in the lowest universe and by coordinates `V ≅ ℂⁿ`.

* `TopComb.UnitaryRep.exists_transport`: maps of representation spheres and their degrees under
  isomorphisms of the group and of the representations;
* `TopComb.UnitaryRep.exists_oriented_of_sum`: the cancellation of a summand.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

section Transport

variable {G G' : Type*} [Group G] [Group G'] {V W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}
  {ρ' : G' →* (V' ≃ₗᵢ[ℂ] V')} {σ' : G' →* (W' ≃ₗᵢ[ℂ] W')}

/-- An isometry which is equivariant along an isomorphism `c : G' → G` restricts to an isometry of
the fixed spaces of `c(H)` and `H`. -/
def fixedTransport (c : G' ≃* G) (a : V ≃ₗᵢ[ℂ] V') (ha : ∀ g v, a (ρ (c g) v) = ρ' g (a v))
    (H : Subgroup G') : fixed ρ (H.map c.toMonoidHom) ≃ₗᵢ[ℂ] fixed ρ' H where
  toFun v := ⟨a v, fun h hh ↦ by rw [← ha]; exact congrArg a (v.2 _ ⟨h, hh, rfl⟩)⟩
  invFun v := ⟨a.symm v, by
    rintro _ ⟨h, hh, rfl⟩
    refine a.injective ((ha h _).trans ?_)
    rw [a.apply_symm_apply]
    exact v.2 h hh⟩
  map_add' v w := Subtype.ext (map_add a (v : V) w)
  map_smul' z v := Subtype.ext (map_smul a z (v : V))
  left_inv v := Subtype.ext (a.symm_apply_apply v)
  right_inv v := Subtype.ext (a.apply_symm_apply v)
  norm_map' v := a.norm_map v

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
  [FiniteDimensional ℂ W']

/-- **Transport of maps.** Isomorphisms of the group and of the representations carry a `G`-map
`S(V) → S(W)` to a `G'`-map `S(V') → S(W')` with the corresponding degrees. -/
theorem exists_transport (c : G' ≃* G) (a : V ≃ₗᵢ[ℂ] V') (b : W ≃ₗᵢ[ℂ] W')
    (ha : ∀ g v, a (ρ (c g) v) = ρ' g (a v)) (hb : ∀ g w, b (σ (c g) w) = σ' g (b w))
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    ∃ f' : EquivariantMap G' (Sphere ρ') (Sphere σ'),
      ∀ H, fixedDegree f' H = fixedDegree f (H.map c.toMonoidHom) := by
  let F : RadialMap V' W' := ((RadialMap.ofIsometry (realIsometry b)).comp (radial f)).comp
    (RadialMap.ofIsometry (realIsometry a.symm))
  have hF (v : V) : F (a v) = b (radial f v) :=
    congrArg (fun x ↦ b (radial f x)) (a.symm_apply_apply v)
  have hG (g : G') (v : V') : F (ρ' g v) = σ' g (F v) := by
    obtain ⟨v, rfl⟩ := a.surjective v
    rw [← ha, hF, hF, radial_equivariant, hb]
  refine ⟨ofRadial F hG, fun H ↦ ?_⟩
  rw [fixedDegree_eq, fixedDegree_eq]
  refine RadialMap.complexDegree_congr (fixedTransport c a ha H) (fixedTransport c b hb H) _ _
    fun v ↦ Subtype.ext ?_
  rw [coe_fixedRadial, radial_ofRadial]
  exact hF v

/-- The representation in the coordinates given by an isometry, as a representation of an
isomorphic group. -/
def coordRep (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (c : G' ≃* G) (a : V ≃ₗᵢ[ℂ] V') : G' →* (V' ≃ₗᵢ[ℂ] V') where
  toFun g := (a.symm.trans (ρ (c g))).trans a
  map_one' := LinearIsometryEquiv.ext fun v ↦ by
    change a (ρ (c 1) (a.symm v)) = v
    rw [map_one, map_one]
    exact a.apply_symm_apply v
  map_mul' g h := LinearIsometryEquiv.ext fun v ↦ by
    change a (ρ (c (g * h)) (a.symm v)) = a (ρ (c g) (a.symm (a (ρ (c h) (a.symm v)))))
    rw [map_mul, map_mul, a.symm_apply_apply]
    rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
/-- The isometry is equivariant for the representation in coordinates. -/
theorem coordRep_apply (c : G' ≃* G) (a : V ≃ₗᵢ[ℂ] V') (g : G') (v : V) :
    a (ρ (c g) v) = coordRep ρ c a g (a v) :=
  congrArg (fun x ↦ a (ρ (c g) x)) (a.symm_apply_apply v).symm

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
/-- The inverse isometry is equivariant for the representation in coordinates. -/
theorem coordRep_symm_apply (c : G' ≃* G) (a : V ≃ₗᵢ[ℂ] V') (g : G) (v : V') :
    a.symm (coordRep ρ c a (c.symm g) v) = ρ g (a.symm v) := by
  refine (a.symm_apply_apply _).trans ?_
  rw [c.apply_symm_apply]
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ W'] in
/-- The sum of two isometries is equivariant for the sum of the representations in
coordinates. -/
theorem sumRep_coordRep (c : G' ≃* G) (a : V ≃ₗᵢ[ℂ] V') (b : W ≃ₗᵢ[ℂ] W') (g : G')
    (v : WithLp 2 (V × W)) : LinearIsometryEquiv.withLpProdCongr 2 a b (sumRep ρ σ (c g) v) =
      sumRep (coordRep ρ c a) (coordRep σ c b) g (LinearIsometryEquiv.withLpProdCongr 2 a b v) := by
  have h1 := coordRep_apply (ρ := ρ) c a g v.fst
  have h2 := coordRep_apply (ρ := σ) c b g v.snd
  exact congrArg (WithLp.toLp 2) (Prod.ext h1 h2)

end Transport

variable {G : Type*} [Group G] [Finite G] {V W U : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {τ : G →* (U ≃ₗᵢ[ℂ] U)}

omit [Finite G] in
/-- If `S(V)` and `S(W)` are oriented homotopy equivalent, so are `S(V ⊕ U)` and `S(W ⊕ U)`: take
the join with the identity of `S(U)`. -/
theorem fixedDegree_joinMap_idMap {g : EquivariantMap G (Sphere ρ) (Sphere σ)}
    (hg : ∀ H, fixedDegree g H = 1) (H : Subgroup G) :
    fixedDegree (joinMap g (idMap τ)) H = 1 := by
  rw [fixedDegree_joinMap (finrank_fixed_eq_of_fixedDegree_ne_zero
    (by rw [hg]; exact one_ne_zero)) rfl, fixedDegree_idMap, hg, mul_one]

/-- **Cancellation of a summand.** Let `V`, `W`, `U` be unitary representations of a finite group
`G`. If there is a `G`-map `f : S(V ⊕ U) → S(W ⊕ U)` with `d(f^H) = 1` for all subgroups `H`, then
there is a `G`-map `g : S(V) → S(W)` with `d(g^H) = 1` for all `H`. -/
theorem exists_oriented_of_sum
    (f : EquivariantMap G (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)))
    (hf : ∀ H, fixedDegree f H = 1) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 := by
  obtain ⟨G', _, _, ⟨c'⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  let c : G' ≃* G := c'.symm
  let a := (stdOrthonormalBasis ℂ V).repr
  let b := (stdOrthonormalBasis ℂ W).repr
  let u := (stdOrthonormalBasis ℂ U).repr
  obtain ⟨f', hf'⟩ := exists_transport (ρ' := sumRep (coordRep ρ c a) (coordRep τ c u))
    (σ' := sumRep (coordRep σ c b) (coordRep τ c u)) c
    (LinearIsometryEquiv.withLpProdCongr 2 a u) (LinearIsometryEquiv.withLpProdCongr 2 b u)
    (sumRep_coordRep c a u) (sumRep_coordRep c b u) f
  obtain ⟨g', hg'⟩ := exists_forall_fixedDegree_eq_one_of_sum f' fun H ↦ (hf' H).trans (hf _)
  obtain ⟨g, hg⟩ := exists_transport (ρ' := ρ) (σ' := σ) c.symm a.symm b.symm
    (coordRep_symm_apply c a) (coordRep_symm_apply c b) g'
  exact ⟨g, fun H ↦ (hg H).trans (hg' _)⟩

end TopComb.UnitaryRep
