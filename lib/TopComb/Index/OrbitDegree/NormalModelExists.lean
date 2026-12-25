module

public import TopComb.Index.OrbitDegree.TubeExtension
public import TopComb.Index.EquivHopf.FixedSphereDegree
public import TopComb.Index.EquivHopf.NormalCone

/-!
# Existence of normal models

Let a finite group `G` act on `M` with a linear chart at a point for the group `K`, and let `V` be
an orthogonal representation of `G`. If for all isotropy groups `L ⊆ K` of points of the chart the
dimension of the fixed set of `L` is at most the dimension of the unit sphere of `V^L`, with
equality for `K`, there is a normal model: the unit sphere of the normal directions of `T^K` has an
equivariant map to the unit sphere of the orthogonal complement of `V^K`, and the cone over this map
is the map of the normal directions. In the notation of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (pp. 44–46), the orbit type `(K)` belongs to `O_**(M, S(V))` if
it belongs to `O_*(M, S(V))`, provided that the inequality of the dimensions holds.

* `TopComb.OrbitDegree.exists_equivariant_sphere_map`: maps between spheres of representations;
* `TopComb.OrbitDegree.exists_normalModel`: existence of normal models.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegree

open EquivHopf

section Representations

variable {Γ : Type*} [Group Γ] {T V : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The action on the unit sphere of an orthogonal representation. -/
@[implicit_reducible]
def sphereAction (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) : MulAction Γ (sphere (0 : V) 1) where
  smul g x := ⟨ρ g (x : V), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  one_smul x := Subtype.ext (by change ρ 1 (x : V) = x; rw [map_one]; rfl)
  mul_smul g h x := Subtype.ext (rep_mul_apply g h (x : V))

theorem finrank_fixedVec_map_conj (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) (H : Subgroup Γ) (g : Γ) :
    finrank ℝ (fixedVec ρ (H.map (MulAut.conj g).toMonoidHom)) = finrank ℝ (fixedVec ρ H) := by
  have h : fixedVec ρ (H.map (MulAut.conj g).toMonoidHom) =
      (fixedVec ρ H).map (ρ g).toLinearEquiv.toLinearMap := by
    ext v
    constructor
    · intro hv
      refine ⟨ρ g⁻¹ v, fun h hh => ?_, rep_apply_inv_self g v⟩
      have h₁ : ρ (g * h * g⁻¹) v = v := hv _ ⟨h, hh, rfl⟩
      conv_rhs => rw [← h₁]
      rw [← rep_mul_apply, ← rep_mul_apply]
      congr 2
      group
    · rintro ⟨w, hw, rfl⟩ - ⟨h, hh, rfl⟩
      change ρ (g * h * g⁻¹) (ρ g w) = ρ g w
      rw [← rep_mul_apply, inv_mul_cancel_right, rep_mul_apply, hw h hh]
  rw [h]
  exact LinearEquiv.finrank_eq ((ρ g).toLinearEquiv.submoduleMap (fixedVec ρ H)).symm

variable [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] [Finite Γ]

/-- **Equivariant maps between the unit spheres of orthogonal representations.** If for the isotropy
groups `L` of the points of the unit sphere of `T` the dimension of `T^L` is at most the dimension
of `V^L`, there is an equivariant map from the unit sphere of `T` to the unit sphere of `V`. -/
theorem exists_equivariant_sphere_map (θ : Γ →* (T ≃ₗᵢ[ℝ] T)) (ρ : Γ →* (V ≃ₗᵢ[ℝ] V))
    (h : ∀ t : T, t ≠ 0 → ∀ L : Subgroup Γ, (∀ g, g ∈ L ↔ θ g t = t) →
      finrank ℝ (fixedVec θ L) ≤ finrank ℝ (fixedVec ρ L)) :
    ∃ F : C(sphere (0 : T) 1, sphere (0 : V) 1), ∀ (g : Γ) (x y : sphere (0 : T) 1),
      (y : T) = θ g x → (F y : V) = ρ g (F x) := by
  classical
  let _ := sphereAction θ
  let _ := sphereAction ρ
  have : ContinuousConstSMul Γ (sphere (0 : T) 1) :=
    ⟨fun g => ((θ g).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have : ContinuousConstSMul Γ (sphere (0 : V) 1) :=
    ⟨fun g => ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _⟩
  choose R hR using fun t : OrbitType Γ => Quotient.exists_rep t
  let n (t : OrbitType Γ) : ℕ := finrank ℝ (fixedVec θ (R t)) - 1
  have hn (L : Subgroup Γ) : n (OrbitType.mk L) = finrank ℝ (fixedVec θ L) - 1 := by
    obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (hR (OrbitType.mk L))
    have h₁ := finrank_fixedVec_map_conj θ (R (OrbitType.mk L)) g
    rw [hg] at h₁
    exact congrArg (· - 1) h₁.symm
  have hst (x : sphere (0 : T) 1) (g : Γ) : g ∈ stabilizer Γ x ↔ θ g x = x := by
    rw [mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  have hd (x : sphere (0 : T) 1) : HasCoveringDimLE
      (pointsOfType Γ (stabilizer Γ x) : Set (sphere (0 : T) 1)) (n (orbitTypeOf Γ x)) := by
    -- the points of one orbit type lie in finitely many spheres
    let L := stabilizer Γ x
    let S : Set (sphere (0 : T) 1) := pointsOfType Γ L
    let A (g : Γ) : Set S := {y | ((y : sphere (0 : T) 1) : T) ∈
      fixedVec θ (L.map (MulAut.conj g).toMonoidHom)}
    refine hasCoveringDimLE_of_countable_isLocallyClosed_cover (A := A) (fun g => ?_) ?_
      fun g => ?_
    · have hc : IsClosed (fixedVec θ (L.map (MulAut.conj g).toMonoidHom) : Set T) :=
        Submodule.isClosed_of_finiteDimensional _
      exact (hc.preimage (by fun_prop : Continuous fun y : S =>
        ((y : sphere (0 : T) 1) : T))).isLocallyClosed
    · refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
      obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (show OrbitType.mk L =
        OrbitType.mk (stabilizer Γ (y : sphere (0 : T) 1)) from y.2.symm)
      refine ⟨g, fun k hk => ?_⟩
      rw [hg] at hk
      exact (hst _ _).mp hk
    · have h₁ : HasCoveringDimLE (sphere (0 : fixedVec θ (L.map (MulAut.conj g).toMonoidHom)) 1)
          (n (orbitTypeOf Γ x)) := by
        refine hasCoveringDimLE_sphere ?_
        rw [finrank_fixedVec_map_conj]
        change _ ≤ n (OrbitType.mk L) + 1
        rw [hn]
        omega
      have h₂ : IsEmbedding (fun y : A g => (⟨⟨((y : S) : sphere (0 : T) 1), y.2⟩,
          mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp
            ((y : S) : sphere (0 : T) 1).2)⟩ :
          sphere (0 : fixedVec θ (L.map (MulAut.conj g).toMonoidHom)) 1)) := by
        refine (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff.mp
          (?_ : IsEmbedding fun y : A g => (((y : S) : sphere (0 : T) 1) : T))
        exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
      exact h₂.hasCoveringDimLE h₁
  have hy (x : sphere (0 : T) 1) : IsENR (fixedSubMulAction (stabilizer Γ x) (sphere (0 : V) 1)) ∧
      IsConnBelow (n (orbitTypeOf Γ x))
        (fixedSubMulAction (stabilizer Γ x) (sphere (0 : V) 1)) := by
    let L := stabilizer Γ x
    have hx0 : (x : T) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have h₁ : finrank ℝ (fixedVec θ L) ≤ finrank ℝ (fixedVec ρ L) := h x hx0 L (hst x)
    have h₂ : 0 < finrank ℝ (fixedVec θ L) :=
      finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, fun g hg => (hst x g).mp hg⟩, fun h' =>
        hx0 (congrArg Subtype.val h')⟩
    let e : sphere (0 : fixedVec ρ L) 1 ≃ₜ fixedSubMulAction L (sphere (0 : V) 1) :=
      { toFun := fun y => ⟨⟨y, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.2)⟩,
          fun g hg => Subtype.ext (y.1.2 g hg)⟩
        invFun := fun y => ⟨⟨(y : sphere (0 : V) 1), fun g hg => congrArg Subtype.val (y.2 g hg)⟩,
          mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp (y : sphere (0 : V) 1).2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨IsENR.of_homeomorph (Or.inr (isEuclideanNeighborhoodRetract_sphere _ (by omega))) e,
      (IsConnBelow.homeomorph_iff e.symm _).mpr (isConnBelow_sphere_of_finrank ?_)⟩
    change n (OrbitType.mk L) < _
    rw [hn]
    omega
  obtain ⟨F, hF⟩ := exists_equivariant_map_of_orbitTypes n hd hy
  refine ⟨F, fun g x y hy => ?_⟩
  have h₁ : y = g • x := Subtype.ext hy
  rw [h₁, hF]
  rfl

omit [FiniteDimensional ℝ V] [Finite Γ] in
/-- The restriction of an orthogonal representation to the orthogonal complement of the fixed
vectors. -/
def restrictOrthogonal (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) : Γ →* ((fixedVec ρ ⊤)ᗮ ≃ₗᵢ[ℝ] (fixedVec ρ ⊤)ᗮ) where
  toFun g :=
    { toFun := fun v => ⟨ρ g v, rep_mem_orthogonal (Subgroup.mem_top g) v.2⟩
      invFun := fun v => ⟨ρ g⁻¹ v, rep_mem_orthogonal (Subgroup.mem_top g⁻¹) v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun _ => Subtype.ext (rep_inv_apply_self g _)
      right_inv := fun _ => Subtype.ext (rep_apply_inv_self g _)
      norm_map' := fun v => (ρ g).norm_map v }
  map_one' := by
    ext v
    change ρ 1 v = v
    rw [map_one]
    rfl
  map_mul' g h := by
    ext v
    change ρ (g * h) v = ρ g (ρ h v)
    exact rep_mul_apply g h _

omit [Finite Γ] [FiniteDimensional ℝ T] [NormedAddCommGroup T] [InnerProductSpace ℝ T] in
theorem finrank_fixedVec_restrictOrthogonal (ρ : Γ →* (V ≃ₗᵢ[ℝ] V)) (L : Subgroup Γ) :
    finrank ℝ (fixedVec ρ ⊤) + finrank ℝ (fixedVec (restrictOrthogonal ρ) L) =
      finrank ℝ (fixedVec ρ L) := by
  have hle : fixedVec ρ ⊤ ≤ fixedVec ρ L := fun v hv g _ => hv g (Subgroup.mem_top g)
  rw [← Submodule.finrank_add_inf_finrank_orthogonal hle]
  congr 1
  refine LinearEquiv.finrank_eq
    { toFun := fun v => ⟨v.1, v.1.2, fun g hg => congrArg Subtype.val (v.2 g hg)⟩
      invFun := fun v => ⟨⟨v.1, v.2.1⟩, fun g hg => Subtype.ext (v.2.2 g hg)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Representations

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} [Finite K] {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- **Existence of normal models.** Let `T` be the representation of a linear chart for `K`. If
`dim T^K + 1 = dim V^K`, and if `dim T^L + 1 ≤ dim V^L` for the isotropy groups `L` of the vectors
of `T` in `K`, there is a normal model. -/
theorem exists_normalModel (τ : LinearTube M T K a)
    (hK : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K))
    (h : ∀ t : T, ∀ L : Subgroup K, (∀ k, k ∈ L ↔ τ.rep k t = t) →
      finrank ℝ (fixedVec τ.rep L) + 1 ≤ finrank ℝ (fixedVec (ρ.comp K.subtype) L)) :
    Nonempty (NormalModel τ ρ) := by
  have htop : fixedVec (ρ.comp K.subtype) ⊤ = fixedVec ρ K :=
    Submodule.ext fun v => ⟨fun hv k hk => hv ⟨k, hk⟩ (Subgroup.mem_top _),
      fun hv k _ => hv k k.2⟩
  obtain ⟨F, hF⟩ := exists_equivariant_sphere_map (restrictOrthogonal τ.rep)
    (restrictOrthogonal (ρ.comp K.subtype)) fun t _ L hL => by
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
    · let z : sphere (0 : τ.fixᗮ) 1 := ⟨NormedSpace.normalize x,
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

end TopComb.OrbitDegree
