module

public import TopComb.EquivariantHopf.RepresentationSpheres.UnitaryDegrees
public import TopComb.TransformationGroups.CircleDegrees.OrientedEquivalence
public import TopComb.TransformationGroups.CircleDegrees.OrthogonalJoin
import all TopComb.TransformationGroups.CircleDegrees.OrthogonalJoin

/-!
# Homotopy equivalences between the summands of two representation spheres

Let `V` and `W` be unitary representations of a finite commutative group `G`. For a subgroup `H` let
`V(H)` be the sum of the irreducible subrepresentations with kernel `H`. If `S(V)` and `S(W)` are
`G`-homotopy equivalent, then `S(V(H))` and `S(W(H))` are `G`-homotopy equivalent for all `H`
(T. tom Dieck, *Transformation Groups*, II(5.19), Exercise 1). With
`TopComb.UnitaryRep.exists_homotopyEquiv_of_kernelPart` this is an equivalence.

The fixed point dimensions give orthonormal bases of `V` and `W` with characters `χᵢ` and
`ψᵢ = χᵢ ^ mᵢ`, where the `mᵢ` are prime to the order of `G`. The power maps form a `G`-map
`S(V) → S(W)`. Its composition with a homotopy equivalence `S(W) → S(V)` is a self-map with the
degrees `± ∏ mᵢ`, the product over the `i` with `H ⊆ ker χᵢ`. These degrees are the marks of an
element of the Burnside ring, and therefore the product of the `mᵢ` with `ker χᵢ = H` is congruent
to `± 1` modulo `|G / H|`. By the equivariant Hopf theorem there is then a homotopy equivalence
`S(V(H)) → S(W(H))`.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction

namespace TopComb

open HomotopyRep

/-- Two descriptions of homotopies through `G`-maps. -/
theorem homotopicWith_iff_isGHomotopic {G X Y : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {f f' : C(X, Y)} :
    f.HomotopicWith f' (fun p ↦ ∀ (g : G) x, p (g • x) = g • p x) ↔ IsGHomotopic G f f' :=
  ⟨fun ⟨F⟩ ↦ ⟨F.toContinuousMap, fun g t x ↦ F.prop' t g x, F.map_zero_left, F.map_one_left⟩,
    fun ⟨F, hF, h0, h1⟩ ↦ ⟨⟨⟨F, h0, h1⟩, fun t g x ↦ hF g t x⟩⟩⟩

/-- Two descriptions of `G`-homotopy equivalences. -/
theorem exists_isEquivariantHomotopyEquiv_iff {G X Y : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] :
    (∃ f : C(X, Y), MilnorJoin.IsEquivariantHomotopyEquiv G f) ↔ GHomotopyEquivalent G X Y := by
  constructor
  · rintro ⟨f, hf, u, hu, h, h'⟩
    exact ⟨⟨f, hf⟩, ⟨u, hu⟩, homotopicWith_iff_isGHomotopic.1 h,
      homotopicWith_iff_isGHomotopic.1 h'⟩
  · rintro ⟨f, u, h, h'⟩
    exact ⟨f.1, f.2, u.1, u.2, homotopicWith_iff_isGHomotopic.2 h,
      homotopicWith_iff_isGHomotopic.2 h'⟩

namespace UnitaryRep

section Part

variable {G V ι : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {b : OrthonormalBasis ι ℂ V} {χ : ι → G →* Circle}

/-- The unit sphere of `V(K)` is the unit sphere of the sum of the characters `χᵢ` with kernel `K`,
for an orthonormal basis of eigenvectors with the characters `χᵢ`. -/
theorem gHomotopyEquivalent_partSphere (hb : ∀ g i, ρ g (b i) = (χ i g : ℂ) • b i)
    (K : Subgroup G) [DecidablePred fun i ↦ (χ i).ker = K] :
    GHomotopyEquivalent G (partSphere ρ (kernelPart ρ K) (map_mem_kernelPart K))
      (RepSphere (diagonalRep fun i : {i // (χ i).ker = K} ↦ χ i)) := by
  have hmem (i : ι) : b i ∈ kernelPart ρ (χ i).ker :=
    Submodule.mem_iSup_of_mem (⟨χ i, rfl⟩ : {ψ : G →* Circle // ψ.ker = (χ i).ker}) fun g ↦ hb g i
  obtain ⟨a, ha⟩ := exists_isometry_of_basis b (fun i ↦ (χ i).ker = K) (kernelPart ρ K)
    (fun i hi ↦ hi ▸ hmem i) fun i hi v hv ↦
      orthogonalFamily_kernelPart ρ hi ⟨b i, hmem i⟩ ⟨v, hv⟩
  let e : partSphere ρ (kernelPart ρ K) (map_mem_kernelPart K) ≃ₜ
      RepSphere (diagonalRep fun i : {i // (χ i).ker = K} ↦ χ i) :=
    { toFun := fun x ↦ ⟨a ⟨(x : Sphere ρ), x.2⟩, mem_sphere_zero_iff_norm.2
        ((a.norm_map _).trans (Sphere.norm_coe (x : Sphere ρ)))⟩
      invFun := fun y ↦ ⟨⟨(a.symm y.1 : V), mem_sphere_zero_iff_norm.2
        ((a.symm.norm_map _).trans (mem_sphere_zero_iff_norm.1 y.2))⟩, (a.symm y.1).2⟩
      left_inv := fun x ↦ Subtype.ext (Sphere.ext
        (congrArg (fun v : kernelPart ρ K ↦ (v : V)) (a.symm_apply_apply ⟨(x : Sphere ρ), x.2⟩)))
      right_inv := fun y ↦ Subtype.ext (a.apply_symm_apply y.1)
      continuous_toFun := (a.continuous.comp ((Sphere.continuous_coe.comp
        continuous_subtype_val).subtype_mk _)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp
        (a.symm.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  refine .of_homeomorph e fun g x ↦ Subtype.ext (PiLp.ext fun i ↦ ?_)
  change a ⟨ρ g (x : Sphere ρ), _⟩ i = χ i g * a ⟨(x : Sphere ρ), _⟩ i
  rw [ha, ha, repr_map_eq hb]

end Part

/-- The degrees of a self-map of `S(V)` are the marks of an element of the Burnside ring, for an
arbitrary universe of `V`. -/
theorem exists_mark_eq_fixedDegree_of_basis {G : Type} [Group G] [Finite G] {V : Type*} {n : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {b : OrthonormalBasis (Fin n) ℂ V} {χ : Fin n → G →* Circle}
    (hb : ∀ g i, ρ g (b i) = (χ i g : ℂ) • b i) (f : EquivariantMap G (Sphere ρ) (Sphere ρ)) :
    ∃ a : BurnsideRing G, ∀ H, BurnsideRing.mark H a = fixedDegree f H := by
  classical
  let ρ' : G →* (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun g ↦ (b.repr.symm.trans (ρ g)).trans b.repr
      map_one' := LinearIsometryEquiv.ext fun x ↦ by
        rw [map_one]
        exact b.repr.apply_symm_apply x
      map_mul' := fun g h ↦ LinearIsometryEquiv.ext fun x ↦ by
        change b.repr (ρ (g * h) (b.repr.symm x)) =
          b.repr (ρ g (b.repr.symm (b.repr (ρ h (b.repr.symm x)))))
        rw [map_mul, b.repr.symm_apply_apply]
        rfl }
  have hb' (g : G) (i : Fin n) : ρ' g (EuclideanSpace.basisFun (Fin n) ℂ i) =
      (χ i g : ℂ) • EuclideanSpace.basisFun (Fin n) ℂ i := by
    change b.repr (ρ g (b.repr.symm _)) = _
    rw [EuclideanSpace.basisFun_apply, b.repr_symm_single, hb, map_smul, b.repr_self]
  let i := powerMap hb' hb (m := 1) fun _ _ ↦ (zpow_one _).symm
  let j := powerMap hb hb' (m := 1) fun _ _ ↦ (zpow_one _).symm
  have hi (H) : fixedDegree i H = 1 := by
    rw [fixedDegree_powerMap _ _ _ fun _ ↦ rfl]
    exact Finset.prod_eq_one fun _ _ ↦ rfl
  have hj (H) : fixedDegree j H = 1 := by
    rw [fixedDegree_powerMap _ _ _ fun _ ↦ rfl]
    exact Finset.prod_eq_one fun _ _ ↦ rfl
  obtain ⟨a, ha⟩ := exists_mark_eq_fixedDegree (compMap j (compMap f i))
  have hd (H) := finrank_fixed_eq_of_fixedDegree_ne_zero (f := i) (H := H)
    (by rw [hi]; exact one_ne_zero)
  refine ⟨a, fun H ↦ ?_⟩
  rw [ha, fixedDegree_compMap (hd H) (hd H).symm, fixedDegree_compMap (hd H) rfl, hi, hj, one_mul,
    mul_one]

variable {G : Type} [CommGroup G] [Finite G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **The summands of homotopy equivalent representation spheres.** If `S(V)` and `S(W)` are
`G`-homotopy equivalent, then `S(V(K))` and `S(W(K))` are `G`-homotopy equivalent for every subgroup
`K` of the finite commutative group `G`. -/
theorem gHomotopyEquivalent_kernelPart (h : GHomotopyEquivalent G (Sphere ρ) (Sphere σ))
    (K : Subgroup G) :
    GHomotopyEquivalent G (partSphere ρ (kernelPart ρ K) (map_mem_kernelPart K))
      (partSphere σ (kernelPart σ K) (map_mem_kernelPart K)) := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hdim := finrank_fixed_eq_of_gHomotopyEquivalent h
  obtain ⟨n, b, c, χ', ψ', hb', hc', hk'⟩ := exists_eigenbasis_of_finrank_eq
    (fun _ ↦ continuous_of_discreteTopology) (fun _ ↦ continuous_of_discreteTopology) hdim
  let χ (i : Fin n) : G →* Circle := (χ' i).toMonoidHom
  let ψ (i : Fin n) : G →* Circle := (ψ' i).toMonoidHom
  have hb (g) (i) : ρ g (b i) = (χ i g : ℂ) • b i := hb' g i
  have hc (g) (i) : σ g (c i) = (ψ i g : ℂ) • c i := hc' g i
  have hk (i) : (χ i).ker = (ψ i).ker := hk' i
  choose m hm hψ using fun i ↦ exists_zpow_eq_of_ker_eq (hk i)
  obtain ⟨f, g, h1, h2⟩ := h
  -- the degrees of a homotopy equivalence are signs
  have hu (H : Subgroup G) : IsUnit (fixedDegree (ofGMap g) H) := by
    have h3 := fixedDegree_eq_of_isGHomotopic (f := f.comp g) (f' := GMap.id) h2 H
    have h4 : fixedDegree (ofGMap (ρ := σ) (σ := σ) GMap.id) H = 1 := by
      rw [fixedDegree_eq, ← RadialMap.complexDegree_id (V := fixed σ H)]
      refine congrArg RadialMap.complexDegree (RadialMap.ext fun v ↦ Subtype.ext ?_)
      exact DFunLike.congr_fun (RadialMap.ext_sphere (f := radial (ofGMap (ρ := σ) (σ := σ)
        GMap.id)) (g := RadialMap.id W) fun x ↦ radial_coe _ x) (v : W)
    have h5 : ofGMap (f.comp g) = compMap (ofGMap f) (ofGMap g) :=
      EquivariantMap.ext fun x ↦ (compMap_apply (ofGMap f) (ofGMap g) x).symm
    rw [h4, h5, fixedDegree_compMap (hdim H).symm (hdim H)] at h3
    exact IsUnit.of_mul_eq_one_right _ h3
  let F := powerMap hb hc hψ
  obtain ⟨a, ha⟩ := exists_mark_eq_fixedDegree_of_basis hb (compMap (ofGMap g) F)
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  obtain ⟨δ, hδ⟩ := BurnsideRing.exists_unit_modEq_of_mark_eq_prod
    (P := fun L ↦ ∏ i with (χ i).ker = L, m i)
    (fun L ↦ IsCoprime.prod_left fun i _ ↦ hm i) (fun H ↦ (hu H).unit) a (fun H ↦ by
      rw [ha, fixedDegree_compMap (hdim H) (hdim H).symm, fixedDegree_powerMap _ _ _ hk,
        IsUnit.unit_spec]
      refine congrArg _ ?_
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun i ↦ (χ i).ker)
        (t := Finset.univ.filter (H ≤ ·)) fun i hi ↦ by simpa using hi]
      refine Finset.prod_congr rfl fun L hL ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun i _ ↦ and_iff_right_iff_imp.2 fun h ↦ ?_
      rw [h]
      exact (Finset.mem_filter.1 hL).2) K
  rw [← Finset.prod_subtype_eq_prod_filter, Finset.subtype_univ] at hδ
  refine (gHomotopyEquivalent_partSphere hb K).trans (.trans ?_
    (gHomotopyEquivalent_partSphere hc K).symm)
  have hK : GHomotopyEquivalent G (RepSphere (diagonalRep fun i : {i // (χ i).ker = K} ↦ χ i))
      (RepSphere (diagonalRep fun i : {i // (χ i).ker = K} ↦ ψ i)) :=
    gHomotopyEquivalent_diagonalRep (fun i g ↦ hψ i g) (fun i ↦ i.2) (fun i ↦ (hk i).symm.trans i.2)
      δ hδ
  let w : {i // (χ i).ker = K} ≃ {i // (ψ i).ker = K} := Equiv.subtypeEquivRight fun i ↦ by rw [hk]
  refine hK.trans (.of_homeomorph (RepSphere.congr _ _
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ w)) fun g x ↦ RepSphere.congr_smul _ _ _ ?_ g x)
  exact fun _ _ ↦ rfl

end UnitaryRep

end TopComb
