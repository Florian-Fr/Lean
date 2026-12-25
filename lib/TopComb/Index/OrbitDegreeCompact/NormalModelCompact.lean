module

public import TopComb.EquivariantRetracts.StrataExtension.LinearSubspaces
public import TopComb.Index.OrbitDegree.NormalModelExists
public import TopComb.Index.OrbitDegreeCompact.GenericIsotropy

/-!
# Existence of normal models for compact Lie groups

Let `K` be a closed subgroup of a compact Lie group `G` which acts on `M` and by linear isometries
on `V`, and consider a linear chart for `K` at a point of `M^K`. If `dim M^L ≤ dim S(V^L)` for the
isotropy groups `L` of the action of `K` near this point, with equality for `L = K`, there is a
normal model for `K` in this chart. In the notation of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (pp. 44–46), the orbit type `(K)` belongs to `O_**(M, S(V))`.

* `TopComb.OrbitDegreeCompact.exists_sphere_map_of_isotropy`: maps between spheres of
  representations;
* `TopComb.OrbitDegreeCompact.exists_normalModel_of_isClosed`: normal models from inequalities for
  the coordinate space;
* `TopComb.OrbitDegreeCompact.exists_normalModel_of_dim`: normal models from the dimensions of the
  fixed sets.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeCompact

open OrbitDegree EquivHopf

section Representations

variable {Γ : Type*} [Group Γ] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthogonal representation as a linear representation. -/
def toRepresentation (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) : Representation ℝ Γ V where
  toFun g := (ρ g).toLinearEquiv.toLinearMap
  map_one' := by ext v; exact congrArg (fun u : V ≃ₗᵢ[ℝ] V => u v) (map_one ρ)
  map_mul' g h := by ext v; exact rep_mul_apply (ρ := ρ) g h v

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [FiniteDimensional ℝ V] [TopologicalSpace Γ] [CompactSpace Γ]

/-- **Equivariant maps between the unit spheres of orthogonal representations** of a compact Lie
group. If for the isotropy groups `L` of the points of the unit sphere of `T` the dimension of `T^L`
is at most the dimension of `V^L`, there is an equivariant map from the unit sphere of `T` to the
unit sphere of `V`. -/
theorem exists_sphere_map_of_isotropy (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V))
    (hθ : Continuous fun p : Γ × T => θ p.1 p.2) (hρ : Continuous fun p : Γ × V => ρ p.1 p.2)
    (h : ∀ t : T, t ≠ 0 → ∀ L : Subgroup Γ, (∀ g, g ∈ L ↔ θ g t = t) →
      finrank ℝ (fixedVec θ L) ≤ finrank ℝ (fixedVec ρ L)) :
    ∃ F : C(sphere (0 : T) 1, sphere (0 : V) 1), ∀ (g : Γ) (x y : sphere (0 : T) 1),
      (y : T) = θ g x → (F y : V) = ρ g (F x) := by
  let θ' := toRepresentation θ
  have hθ' : ∀ g v, ‖θ' g v‖ = ‖v‖ := fun g v => (θ g).norm_map v
  let _ := unitSphereAction θ' hθ'
  let _ := sphereAction ρ
  have : ContinuousSMul Γ (sphere (0 : V) 1) :=
    ⟨Continuous.subtype_mk (hρ.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _⟩
  have hU : ∀ g : Γ, ∀ v ∈ (⊥ : Submodule ℝ T), θ' g v ∈ (⊥ : Submodule ℝ T) := by
    intro g v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  have he : IsEmpty (sphereSubspace θ' hθ' hU) :=
    ⟨fun x => ne_zero_of_mem_unit_sphere x.1 ((Submodule.mem_bot ℝ).mp x.2)⟩
  have key (x : sphere (0 : T) 1) (_ : (x : T) ∉ (⊥ : Submodule ℝ T)) : IsConnBelow
      (finrank ℝ (repFixedSpace θ' (stabilizer Γ x)) - 1 - weylDim (stabilizer Γ x))
      (fixedPoints (stabilizer Γ x) (sphere (0 : V) 1)) := by
    let L := stabilizer Γ x
    have hst (g : Γ) : g ∈ L ↔ θ g x = x := by
      rw [mem_stabilizer_iff, Subtype.ext_iff]
      rfl
    have hx0 : (x : T) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have h₁ : finrank ℝ (fixedVec θ L) ≤ finrank ℝ (fixedVec ρ L) := h x hx0 L hst
    have h₂ : 0 < finrank ℝ (fixedVec θ L) :=
      finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, fun g hg => (hst g).mp hg⟩, fun h' =>
        hx0 (congrArg Subtype.val h')⟩
    have h₃ : finrank ℝ (repFixedSpace θ' L) = finrank ℝ (fixedVec θ L) := by
      have : repFixedSpace θ' L = fixedVec θ L := Submodule.ext fun v => mem_repFixedSpace θ'
      rw [this]
    let e : fixedPoints L (sphere (0 : V) 1) ≃ₜ sphere (0 : fixedVec ρ L) 1 :=
      { toFun := fun y => ⟨⟨(y : sphere (0 : V) 1), fun g hg => congrArg Subtype.val (y.2 ⟨g, hg⟩)⟩,
          mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp (y : sphere (0 : V) 1).2)⟩
        invFun := fun y => ⟨⟨y, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.2)⟩,
          fun g => Subtype.ext (y.1.2 g g.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine (IsConnBelow.homeomorph_iff e _).mpr (isConnBelow_sphere_of_finrank ?_)
    change finrank ℝ (repFixedSpace θ' L) - 1 - weylDim L < _
    rw [h₃]
    omega
  obtain ⟨F, hF, -⟩ := exists_extension_sphereSubspace (Y := sphere (0 : V) 1) θ' hθ' hU hΓ hθ
    key ⟨fun x => (he.false x).elim, continuous_of_const fun x => (he.false x).elim⟩
    fun _ x => (he.false x).elim
  refine ⟨F, fun g x y hy => ?_⟩
  have h₁ : y = g • x := Subtype.ext hy
  rw [h₁, hF]
  rfl

end Representations

variable {G : Type*} [Group G] [TopologicalSpace G] {M T V : Type} [TopologicalSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

omit [FiniteDimensional ℝ T] in
/-- The representation of a linear chart is continuous. -/
theorem continuous_rep (τ : LinearTube M T K a) : Continuous fun p : K × T => τ.rep p.1 p.2 := by
  rw [τ.isOpenEmbedding.isInducing.continuous_iff]
  have h : (τ.e ∘ fun p : K × T => τ.rep p.1 p.2) = fun p => (p.1 : G) • τ.e p.2 :=
    funext fun p => τ.apply_smul p.1 p.2
  rw [h]
  fun_prop

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hKc : IsClosed (K : Set G)) (hρ : Continuous fun p : G × V => ρ p.1 p.2)

include hG hKc hρ

/-- **Existence of normal models.** Let `T` be the representation of a linear chart for the closed
subgroup `K` of a compact Lie group. If `dim T^K + 1 = dim V^K`, and if `dim T^L + 1 ≤ dim V^L` for
the isotropy groups `L` of the vectors of `T` in `K`, there is a normal model. -/
theorem exists_normalModel_of_isClosed (τ : LinearTube M T K a)
    (hK : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K))
    (h : ∀ t : T, ∀ L : Subgroup K, (∀ k, k ∈ L ↔ τ.rep k t = t) →
      finrank ℝ (fixedVec τ.rep L) + 1 ≤ finrank ℝ (fixedVec (ρ.comp K.subtype) L)) :
    Nonempty (NormalModel τ ρ) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc.isCompact
  have htop : fixedVec (ρ.comp K.subtype) ⊤ = fixedVec ρ K :=
    Submodule.ext fun v => ⟨fun hv k hk => hv ⟨k, hk⟩ (Subgroup.mem_top _),
      fun hv k _ => hv k k.2⟩
  obtain ⟨F, hF⟩ := exists_sphere_map_of_isotropy
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hKc)
    (restrictOrthogonal τ.rep) (restrictOrthogonal (ρ.comp K.subtype))
    (Continuous.subtype_mk ((continuous_rep τ).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _)
    (Continuous.subtype_mk (hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _) fun t _ L hL => by
      have h₁ := h t L fun k => (hL k).trans Subtype.ext_iff
      have h₂ := finrank_fixedVec_restrictOrthogonal τ.rep L
      have h₃ := finrank_fixedVec_restrictOrthogonal (ρ.comp K.subtype) L
      have h₄ : finrank ℝ (fixedVec (ρ.comp K.subtype) ⊤) = finrank ℝ (fixedVec ρ K) := by rw [htop]
      change finrank ℝ τ.fix + _ = _ at h₂
      omega
  let N (t : T) : τ.fixᗮ := ⟨t - τ.proj t, τ.fix.sub_starProjection_mem_orthogonal t⟩
  have hNk (k : K) (t) : N (τ.rep k t) = restrictOrthogonal τ.rep k (N t) := Subtype.ext (by
    change τ.rep k t - τ.proj (τ.rep k t) = τ.rep k (t - τ.proj t)
    rw [τ.proj_rep, (τ.rep k).map_sub, (τ.proj t).2 k (Subgroup.mem_top k)])
  have hcone (k : K) (x : τ.fixᗮ) : normalCone F (restrictOrthogonal τ.rep k x) =
      restrictOrthogonal (ρ.comp K.subtype) k (normalCone F x) := by
    by_cases hx : x = 0
    · rw [hx, map_zero, normalCone_zero, map_zero]
    let z : sphere (0 : τ.fixᗮ) 1 := ⟨NormedSpace.normalize x,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
    let z' : sphere (0 : τ.fixᗮ) 1 := ⟨restrictOrthogonal τ.rep k z, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp z.2⟩
    have hxz : x = ‖x‖ • (z : τ.fixᗮ) := (NormedSpace.norm_smul_normalize x).symm
    have hxz' : restrictOrthogonal τ.rep k x = ‖x‖ • (z' : τ.fixᗮ) := by
      conv_lhs => rw [hxz, map_smul]
    rw [hxz', normalCone_smul_coe F (norm_nonneg _)]
    conv_rhs => rw [hxz, normalCone_smul_coe F (norm_nonneg _), map_smul]
    exact congrArg _ (hF k z z' rfl)
  exact ⟨{
    A := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_self]; exact hK)
    c := ⟨fun t => (normalCone F (N t) : V), by fun_prop⟩
    c_smul := fun k t => by
      change ((normalCone F (N (τ.rep k t)) : (fixedVec (ρ.comp K.subtype) ⊤)ᗮ) : V) = _
      rw [hNk, hcone]
      rfl
    c_mem := fun t => (Submodule.orthogonal_le htop.ge) (normalCone F (N t)).2
    c_add := fun t u hu => by
      have h₁ : N (t + u) = N t := Subtype.ext (by
        change t + u - τ.proj (t + u) = t - τ.proj t
        have h₂ : τ.proj u = ⟨u, hu⟩ := τ.proj_coe ⟨u, hu⟩
        rw [map_add, h₂, Submodule.coe_add]
        abel)
      change (normalCone F (N (t + u)) : V) = normalCone F (N t)
      rw [h₁]
    mem_of_c_eq_zero := fun t ht => by
      have h₁ : N t = 0 := (normalCone_eq_zero_iff F _).mp (Subtype.ext ht)
      have h₂ : t - τ.proj t = 0 := congrArg Subtype.val h₁
      rw [sub_eq_zero.mp h₂]
      exact (τ.proj t).2 }⟩

/-- **Normal models under the inequality of the dimensions.** Let `a` be a point of `M^K` in the
open set `O`, and let `dim M^L ≤ dim S(V^L)` for the subgroups `L = K ∩ G_y`, where `y` is a point
of `O`. If the dimensions are equal for `K` near `a`, there is a normal model in each linear chart
for `K` at `a`. -/
theorem exists_normalModel_of_dim [T2Space M] [CompactSpace M] (hM : IsLocallySmooth G M)
    (τ : LinearTube M T K a) {O : Set M} (hO : IsOpen O) (ha : a ∈ O)
    (hK : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K))
    (hd : ∀ y ∈ O, ∀ n : ℕ,
      (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (K ⊓ stabilizer G y) M) →
        n + 1 ≤ finrank ℝ (fixedVec ρ (K ⊓ stabilizer G y))) :
    Nonempty (NormalModel τ ρ) := by
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hG hM
  refine exists_normalModel_of_isClosed hG hKc hρ τ hK fun t L hL => ?_
  -- a point near `a` with the isotropy group `L` in `K`
  obtain ⟨δ, hδ, hy⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.e (δ • t) ∈ O := by
    have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, τ.e (δ • t) ∈ O := by
      refine (by fun_prop : Continuous fun δ : ℝ => τ.e (δ • t)).continuousAt.eventually_mem
        (hO.mem_nhds ?_)
      rwa [zero_smul, τ.apply_zero]
    have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, τ.e (δ • t) ∈ O := h₁.filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, h₂, h₃⟩ := (h₂.and self_mem_nhdsWithin).exists
    exact ⟨δ, h₃, h₂⟩
  let L' := K ⊓ stabilizer G (τ.e (δ • t))
  have hst (k : K) : k ∈ L ↔ (k : G) ∈ L' := by
    have h₁ : (k : G) • τ.e (δ • t) = τ.e (δ • t) ↔ k ∈ L := by
      rw [← τ.apply_smul, τ.isOpenEmbedding.injective.eq_iff, map_smul,
        (smul_right_injective T hδ.ne').eq_iff, hL]
    exact h₁.symm.trans ⟨fun h => ⟨k.2, h⟩, fun h => h.2⟩
  have h₂ : fixedVec (ρ.comp K.subtype) L = fixedVec ρ L' :=
    Submodule.ext fun v => ⟨fun hv g hg => hv ⟨g, hg.1⟩ ((hst ⟨g, hg.1⟩).mpr hg),
      fun hv k hk => hv k ((hst k).mp hk)⟩
  let e := (toEuclidean (E := fixedVec τ.rep L)).symm
  let f : fixedVec τ.rep L → fixedSubMulAction L' M := fun s => ⟨τ.e s, fun g hg => by
    rw [← τ.apply_smul ⟨g, hg.1⟩, s.2 _ ((hst ⟨g, hg.1⟩).mpr hg)]⟩
  have hf : IsEmbedding f := by
    have h : IsEmbedding fun s : fixedVec τ.rep L => τ.e s :=
      τ.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
    exact IsEmbedding.subtypeVal.of_comp_iff.mp h
  have h₃ := IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding
    (hf.comp e.toHomeomorph.isEmbedding) (x := 0) (m := finrank ℝ (fixedVec τ.rep L))
    ⟨id, IsOpenEmbedding.id, 0, rfl⟩
  rw [h₂]
  exact hd _ hy _ h₃

end TopComb.OrbitDegreeCompact
