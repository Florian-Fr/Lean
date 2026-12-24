module

public import TopComb.AdditiveInvariant.GComplex.OneCell
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.GeometricModels
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearSphereComplex
public import TopComb.TransformationGroups.HomogeneousExamples.Basic
public import TopComb.TransformationGroups.OrthogonalOrbitTypes

/-!
# Cell models of the unit spheres of representations

Let `G` be a compact Lie group and let `V` be an orthogonal representation of `G` of dimension `n`.
The unit sphere `S(V)` is a homogeneous space of the group `O(n)`, that is, a complex of `O(n)` with
one cell, and `G` acts through a homomorphism `G → O(n)`. In this way `S(V)` has a cell model. A
decomposition of `S(V)` into cells of the group `G` is not needed.

* `TopComb.RepSphere.weylRep`: the representation of `WK` on `V^K`; its unit sphere is `S(V)^K`.
* `TopComb.HomotopyRep.sphericalSpace_repSphere`: `S(V)` has spherical fixed sets.
* `TopComb.HomotopyRep.hasCellModel_repSphere`: `S(V)` has a cell model.
* `TopComb.HomotopyRep.linearTypes_le_cellModelTypes`: the types of the unit spheres of
  representations belong to the monoid of the types with cell models.

See T. tom Dieck, *Transformation Groups*, II (10.2) and (10.7), pp. 168–170.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module MulAction

namespace TopComb

open SubgroupSpace

namespace RepSphere

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (K : Subgroup G)

/-- An element of `NK` maps `V^K` to itself. -/
theorem map_mem_fixedSpace {n : G} (hn : n ∈ Subgroup.normalizer (K : Set G)) {v : V}
    (hv : v ∈ fixedSpace ρ K) : ρ n v ∈ fixedSpace ρ K := fun k hk => by
  have h1 : n⁻¹ * k * n ∈ K := by
    simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hn) k).mp hk
  have h2 : ρ (n * (n⁻¹ * k * n)) v = ρ n v := by
    rw [map_mul]
    exact congrArg (ρ n) (hv _ h1)
  have h3 : n * (n⁻¹ * k * n) = k * n := by group
  rw [h3, map_mul] at h2
  exact h2

/-- The action of `NK` on `V^K`. -/
def normalizerRep : Subgroup.normalizer (K : Set G) →* (fixedSpace ρ K ≃ₗᵢ[ℝ] fixedSpace ρ K) where
  toFun n :=
    { toFun := fun v => ⟨ρ n v, map_mem_fixedSpace ρ K n.2 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add (ρ n) u.1 v.1)
      map_smul' := fun r v => Subtype.ext (map_smul (ρ n) r v.1)
      invFun := fun v => ⟨ρ (n⁻¹ : G) v, map_mem_fixedSpace ρ K (inv_mem n.2) v.2⟩
      left_inv := fun v => Subtype.ext (by
        change ρ (n : G)⁻¹ (ρ n v.1) = v.1
        rw [map_inv]
        exact (ρ n).symm_apply_apply _)
      right_inv := fun v => Subtype.ext (by
        change ρ n (ρ (n : G)⁻¹ v.1) = v.1
        rw [map_inv]
        exact (ρ n).apply_symm_apply _)
      norm_map' := fun v => (ρ n).norm_map v.1 }
  map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext (by
    change ρ 1 v.1 = v.1
    rw [map_one]
    rfl)
  map_mul' n n' := LinearIsometryEquiv.ext fun v => Subtype.ext (by
    change ρ (n * n') v.1 = ρ n (ρ n' v.1)
    rw [map_mul]
    rfl)

/-- **The representation of `WK` on `V^K`.** -/
def weylRep : NormalizerQuotient K →* (fixedSpace ρ K ≃ₗᵢ[ℝ] fixedSpace ρ K) :=
  QuotientGroup.lift _ (normalizerRep ρ K) fun n hn => LinearIsometryEquiv.ext fun v =>
    Subtype.ext (v.2 n hn)

/-- The unit sphere of `V^K` is the fixed set `S(V)^K`. -/
def fixedHomeomorph : fixedPoints K (RepSphere ρ) ≃ₜ RepSphere (weylRep ρ K) where
  toFun x := ⟨⟨x.1.1, (mem_fixedPoints_iff ρ).mp x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, (mem_fixedPoints_iff ρ).mpr x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun x : fixedPoints K (RepSphere ρ) => (x.1.1 : V) :=
      (continuous_subtype_val (p := fun v : V => v ∈ Metric.sphere (0 : V) 1)).comp
        continuous_subtype_val
    exact (h.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun x : RepSphere (weylRep ρ K) => (x.1.1 : V) :=
      continuous_subtype_val.comp
        (continuous_subtype_val
          (p := fun v : fixedSpace ρ K => v ∈ Metric.sphere (0 : fixedSpace ρ K) 1))
    have h' : Continuous fun x : RepSphere (weylRep ρ K) => (⟨x.1.1, x.2⟩ : RepSphere ρ) :=
      h.subtype_mk _
    exact h'.subtype_mk _

/-- The homeomorphism `S(V)^K = S(V^K)` is compatible with the actions of `WK`. -/
theorem fixedHomeomorph_smul (w : NormalizerQuotient K) (x : fixedPoints K (RepSphere ρ)) :
    fixedHomeomorph ρ K (w • x) = w • fixedHomeomorph ρ K x := by
  induction w using QuotientGroup.induction_on with | H n => rfl

/-- The dimension function of the representation of `WK` on `V^K`. -/
theorem dim_weylRep : dim (weylRep ρ K) = HomotopyRep.weylDimFunction (dim ρ) K := by
  funext L
  have h : (fixedSpace (weylRep ρ K) L).map (fixedSpace ρ K).subtype =
      fixedSpace ρ (weylPreimage K L) := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩ g hg
      obtain ⟨hn, hL⟩ := mem_weylPreimage_iff.mp hg
      exact congrArg Subtype.val (hv _ hL)
    · intro hv
      refine ⟨⟨v, fun g hg => hv g (le_weylPreimage K L hg)⟩, fun w hw => ?_, rfl⟩
      induction w using QuotientGroup.induction_on with | H n =>
      exact Subtype.ext (hv n (mem_weylPreimage_iff.mpr ⟨n.2, hw⟩))
  exact (Submodule.finrank_map_subtype_eq _ _).symm.trans
    (congrArg (fun S : Submodule ℝ V => finrank ℝ S) h)

end RepSphere

namespace HomotopyRep

open GHType HomotopySphere

variable {G V : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Linear spheres.** The unit sphere of a continuous orthogonal representation of a compact Lie
group has spherical fixed sets, with the dimension function `H ↦ dim V^H` (T. tom Dieck,
*Transformation Groups*, II (10.2)). -/
theorem sphericalSpace_repSphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : Continuous fun p : G × V => ρ p.1 p.2) :
    SphericalSpace (RepSphere ρ) (RepSphere.dim ρ) := by
  let _ : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g g' v => by change ρ (g * g') v = ρ g (ρ g' v); rw [map_mul]; rfl }
  have : ContinuousSMul G V := ⟨hρ⟩
  have h : IsLinearIsometricAction G V :=
    ⟨fun g r v => (ρ g).map_smul r v, fun g v => (ρ g).norm_map v⟩
  have hc : (h.sphere : Set V) = Metric.sphere 0 1 := Set.ext fun v => by
    rw [SetLike.mem_coe, h.mem_sphere_iff, mem_sphere_zero_iff_norm]
  let e : h.sphere ≃ₜ RepSphere ρ := Homeomorph.setCongr hc
  exact (sphericalSpace_linear hG h fun g u v => (ρ g).map_add u v).of_homeomorph e fun _ _ => rfl

/-! ### The action of the orthogonal group -/

/-- The matrix of a linear isometry of `V` in an orthonormal basis. -/
def orthogonalMatrix {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    G →* Matrix.unitaryGroup (Fin n) ℝ where
  toFun g := ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (Unitary.linearIsometryEquiv.symm ((e.symm.trans (ρ g)).trans e)).1,
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (Unitary.linearIsometryEquiv.symm ((e.symm.trans (ρ g)).trans e)).2⟩
  map_one' := by
    refine Subtype.ext ((StarAlgEquiv.symm_apply_eq _).2 ?_)
    rw [Submonoid.coe_one, map_one, map_one]
    refine ContinuousLinearMap.ext fun v => ?_
    exact e.apply_symm_apply v
  map_mul' g g' := by
    refine Subtype.ext ((StarAlgEquiv.symm_apply_eq _).2 ?_)
    refine Eq.trans ?_ (map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) _ _).symm
    rw [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply, map_mul]
    refine ContinuousLinearMap.ext fun v => ?_
    change e (ρ g (ρ g' (e.symm v))) = e (ρ g (e.symm (e (ρ g' (e.symm v)))))
    rw [e.symm_apply_apply]

omit [TopologicalSpace G] [CompactSpace G] [FiniteDimensional ℝ V] in
/-- The action of the matrix of `ρ(g)` is the action of `ρ(g)`. -/
theorem orthogonalMatrix_smul {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G) (v : EuclideanSpace ℝ (Fin n)) :
    orthogonalMatrix e ρ g • v = e (ρ g (e.symm v)) :=
  congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A v)
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply
      (Unitary.linearIsometryEquiv.symm ((e.symm.trans (ρ g)).trans e)).1)

omit [CompactSpace G] [FiniteDimensional ℝ V] in
/-- The homomorphism `G → O(n)` given by a continuous representation is continuous. -/
theorem continuous_orthogonalMatrix {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : Continuous fun p : G × V => ρ p.1 p.2) :
    Continuous (orthogonalMatrix e ρ) := by
  have hc : Continuous fun g => (Unitary.linearIsometryEquiv.symm
      ((e.symm.trans (ρ g)).trans e)).1 :=
    continuous_clm_apply.2 fun v =>
      e.continuous.comp (hρ.comp (continuous_id.prodMk continuous_const))
  exact Continuous.subtype_mk ((LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap).comp hc) _

/-- **The unit sphere of a representation has a cell model.** Let `V ≠ 0` have dimension `n`. The
sphere `S(V)` is the homogeneous space `O(n)/O(n - 1)`, a complex of `O(n)` with one cell. -/
theorem hasCellModel_repSphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : Continuous fun p : G × V => ρ p.1 p.2) :
    HasCellModel G (RepSphere ρ) (RepSphere.dim ρ) := by
  have := hG.isTopologicalGroup
  have hS := sphericalSpace_repSphere hG ρ hρ
  rcases h0 : finrank ℝ V with - | m
  · have : Subsingleton V := finrank_zero_iff.mp h0
    have hd : RepSphere.dim ρ = closureDim 0 := funext fun H => finrank_zero_of_subsingleton
    have he : IsEmpty (RepSphere ρ) := ⟨fun x => by
      have := mem_sphere_zero_iff_norm.mp x.2
      rw [Subsingleton.elim x.1 0, norm_zero] at this
      exact zero_ne_one this⟩
    rw [hd]
    exact ⟨PEmpty, _, _, .of_homeomorph Homeomorph.empty fun _ x => (he.false x).elim,
      ⟨(ordinary_empty G).1.toGeometric.cellModel hG⟩⟩
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + m)) := 
    ((stdOrthonormalBasis ℝ V).reindex (finCongr (h0.trans (add_comm m 1)))).repr
  let φ := orthogonalMatrix e ρ
  let _ := unitarySphereMulAction ℝ (1 + m)
  have := isPretransitive_unitarySphere ℝ m
  have := continuousSMul_unitarySphere ℝ (1 + m)
  have hΓ : TopologicalGroup.IsFiniteDimRealLieGroup (Matrix.unitaryGroup (Fin (1 + m)) ℝ) :=
    isFiniteDimRealLieGroup_orthogonalGroup (1 + m)
  have := hΓ.isTopologicalGroup
  let x₀ := unitarySphereBasePoint ℝ m
  let Λ := stabilizer (Matrix.unitaryGroup (Fin (1 + m)) ℝ) x₀
  have hΛ : IsClosed (Λ : Set (Matrix.unitaryGroup (Fin (1 + m)) ℝ)) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  let a := homogeneousSpaceEquivariantHomeomorph x₀ Λ rfl (continuous_id.smul continuous_const)
  let b : OrbitRes φ Λ ≃ₜ RepSphere ρ := a.toHomeomorph.trans
    { toFun := fun x => ⟨e.symm x.1, RepSphere.mem_of_isometry e.symm x⟩
      invFun := fun x => ⟨e x.1, RepSphere.mem_of_isometry e x⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hb (g : G) (x : OrbitRes φ Λ) : b (g • x) = g • b x := by
    refine Subtype.ext ?_
    change e.symm (a (φ g • (show _ ⧸ Λ from x))).1 = ρ g (e.symm (a x).1)
    rw [a.map_smul]
    change e.symm (φ g • (a x).1) = _
    rw [orthogonalMatrix_smul, e.symm_apply_apply]
  have hT : SphericalSpace (OrbitRes φ Λ) (RepSphere.dim ρ) :=
    hS.of_homeomorph b.symm fun g x => b.injective (by
      rw [hb, b.apply_symm_apply, b.apply_symm_apply])
  let K := orbitComplex Λ hΛ
  refine ⟨OrbitRes φ Λ, _, _, (GHomotopyEquivalent.of_homeomorph b hb).symm, ⟨{
    Γ := Matrix.unitaryGroup (Fin (1 + m)) ℝ
    action := inferInstanceAs (MulAction _ (_ ⧸ Λ))
    continuousSMul := inferInstanceAs (ContinuousSMul _ (_ ⧸ Λ))
    isLie := hΓ
    hom := φ
    continuous_hom := continuous_orthogonalMatrix e ρ hρ
    smul_eq := fun _ _ => rfl
    complex := K
    bound := 1
    skeletonLT_bound := rfl
    orbitTypes := hT.orbitTypes
    spheres := hT.spheres
    orbitBound := fun n j H => ?_
    weyl := fun L hL hW => ?_ }⟩⟩
  · obtain ⟨p, hp, hp0, hpΛ⟩ := orbitComplex_cells Λ hΛ
    obtain rfl := hp ⟨n, j⟩
    obtain rfl : n = 0 := hp0
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hpΛ.symm
    have h1 : OrbitBound φ H Λ 0 (RepSphere.dim ρ H) := fun hne => by
      have h2 := (hasExpectedDimension_iff.mp (hT.dimension H)).1
      obtain ⟨d, hd⟩ : ∃ d, RepSphere.dim ρ H = d + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => by
          rw [h, hasCoveringDimLT_zero_iff] at h2
          exact h2.false ⟨_, hne.some_mem⟩
      rw [hd] at h2 ⊢
      exact ⟨d, h2, Nat.lt_succ_self d⟩
    exact hg ▸ h1.conj hΓ hΛ g
  · have := discreteTopology_normalizerQuotient hL
    refine ⟨RepSphere (RepSphere.weylRep ρ L), _, _, ?_, (GHomotopyEquivalent.weyl
      (.of_homeomorph b hb) L).trans (.of_homeomorph (RepSphere.fixedHomeomorph ρ L)
        (RepSphere.fixedHomeomorph_smul ρ L))⟩
    rw [← RepSphere.dim_weylRep]
    exact (ordinary_repSphere _).toGeometric

/-- The types of the unit spheres of representations belong to the monoid of the types with cell
models. -/
theorem linearTypes_le_cellModelTypes [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : linearTypes G ≤ cellModelTypes hG := by
  rintro _ ⟨V, _, _, _, ρ, hρ, rfl⟩
  exact ⟨⟨RepSphere ρ⟩, _, rfl, hasCellModel_repSphere hG ρ hρ.out⟩

end HomotopyRep

end TopComb
