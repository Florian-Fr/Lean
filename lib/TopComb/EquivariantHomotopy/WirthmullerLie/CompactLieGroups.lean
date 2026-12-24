module

public import TopComb.EquivariantHomotopy.WirthmullerLie.ExponentialSection
public import TopComb.EquivariantHomotopy.WirthmullerLie.RescaledSections
public import TopComb.EquivariantHomotopy.WirthmullerLie.TangentRepresentation
public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedSpaces
public import TopComb.CompactLie.Stabilizer

/-!
# The Wirthmüller isomorphism for compact Lie groups

Let `H` be a closed subgroup of a compact Lie group `G`, and let `L` be a representation of `H` with
invariant norm and with an equivariant isomorphism `θ` to the tangent space of `G/H` at `eH`.
Stable homotopy groups are formed over all continuous finite-dimensional complex representations of
`G` and of `H`.

* `TopComb.IsTangentSection`: the local sections `l ↦ exp(r ι(l))` of `G → G/H`, where `r > 0` and
  `ι : L → 𝔤` is an equivariant lift of `θ`.
* `TopComb.exists_isTangentSection`: such sections exist, and there are a representation of `G` and
  an equivariant tubular neighbourhood of an orbit `G/H` in it.
* `TopComb.StableClassesOver.wirthmullerCompactLie` is **the Wirthmüller isomorphism**
  `ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)` for a pointed `G`-space `X` and a pointed `H`-space `Y`
  (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Proposition (6.14), p. 149).
* `TopComb.StableClassesOver.wirthmullerCompactLie_stableClassOver`: it is given by the construction
  (6.13), for each representation, each orbit `G/H` in it and each tubular neighbourhood of this
  orbit; and `TopComb.StableClassesOver.tubeClass_eq_of_isTangentSection` is the independence of
  these choices.
* `TopComb.StableClassesOver.wirthmullerCompactLie_mapHom`: it is natural in `X` and `Y`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function Manifold Module TauCeti TauCeti.Lie

open scoped ContDiff Manifold

universe u v

namespace TopComb

/-! ### Representations with a given isotropy group -/

/-- **Closed subgroups are isotropy groups.** For a closed subgroup `H` of a compact Lie group `G`
there is a point with isotropy group `H` in a continuous complex representation of `G`. -/
theorem exists_complexRep_isotropy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G] [CompactSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ V : ComplexRep G, V ∈ AdmissibleReps.continuous G ∧ ∃ v : V, ∀ g : G, g • v = v ↔ g ∈ H := by
  obtain ⟨m, ρ, v, hρ, hv⟩ := exists_orthogonalHom_stabilizer_eq_of_lieGroup I H hH
  let A : G → Matrix (Fin m) (Fin m) ℂ := fun g ↦
    (ρ g : Matrix (Fin m) (Fin m) ℝ).map (Complex.ofRealHom : ℝ →+* ℂ)
  have hA₁ : A 1 = 1 := by simp [A]
  have hA : ∀ g h, A (g * h) = A g * A h := fun g h ↦ by
    simp only [A, map_mul, Submonoid.coe_mul, Matrix.map_mul]
  let _ : DistribMulAction G (Fin m → ℂ) :=
    { smul := fun g x ↦ (A g).mulVec x
      one_smul := fun x ↦ by
        change (A 1).mulVec x = x
        rw [hA₁, Matrix.one_mulVec]
      mul_smul := fun g h x ↦ by
        change (A (g * h)).mulVec x = (A g).mulVec ((A h).mulVec x)
        rw [hA, Matrix.mulVec_mulVec]
      smul_zero := fun g ↦ Matrix.mulVec_zero _
      smul_add := fun g x y ↦ Matrix.mulVec_add _ x y }
  have hs : ∀ (g : G) (x : Fin m → ℂ), g • x = (A g).mulVec x := fun _ _ ↦ rfl
  have : SMulCommClass G ℂ (Fin m → ℂ) := ⟨fun g c x ↦ Matrix.mulVec_smul (A g) c x⟩
  have hAc : Continuous A := (continuous_subtype_val.comp hρ).matrix_map Complex.continuous_ofReal
  have hc : ContinuousSMul G (Fin m → ℂ) :=
    ⟨(hAc.comp continuous_fst).matrix_mulVec continuous_snd⟩
  refine ⟨⟨Fin m → ℂ⟩, AdmissibleReps.mem_continuous_iff.2 hc, fun i ↦ ((v i : ℝ) : ℂ),
    fun g ↦ ?_⟩
  have h1 : (A g).mulVec (fun i ↦ ((v i : ℝ) : ℂ)) = fun i ↦
      (((ρ g : Matrix (Fin m) (Fin m) ℝ).mulVec v i : ℝ) : ℂ) :=
    funext fun i ↦ (RingHom.map_mulVec Complex.ofRealHom _ _ i).symm
  rw [← SetLike.mem_coe, ← hv]
  change (A g).mulVec (fun i ↦ ((v i : ℝ) : ℂ)) = _ ↔ _
  rw [h1]
  constructor
  · intro h
    refine PiLp.ext fun i ↦ ?_
    exact Complex.ofReal_injective (congrFun h i)
  · intro h
    refine funext fun i ↦ congrArg _ ?_
    exact congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) h

/-! ### Tangent sections -/

section Sections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G]
  {H : Subgroup G} (hH : IsClosed (H : Set G)) {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [DistribMulAction H L]

/-- **The local sections `l ↦ exp(r ι(l))` of `G → G/H`**, where `ι : L → 𝔤` is an equivariant lift
of the isomorphism `θ` of `L` to the tangent representation of `G/H`, and `r > 0`. -/
def IsTangentSection (θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H) (s : LocalSection H L) : Prop :=
  ∃ ι : L →ₗ[ℝ] LeftInvariantDerivation I G, IsTangentLift I hH θ.toLinearMap ι ∧
    ∃ r > (0 : ℝ), ∀ l, s l = lieExp (I := I) (r • ι l)

variable {I hH} [CompactSpace G] [FiniteDimensional ℝ L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}

/-- Two equivariant lifts of `θ` define, for small `r`, local sections with common tubular
neighbourhoods of the orbit of a point with isotropy group `H`. -/
theorem exists_common_orbitTube (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
    {ι ι' : L →ₗ[ℝ] LeftInvariantDerivation I G} (hι : IsTangentLift I hH θ.toLinearMap ι)
    (hι' : IsTangentLift I hH θ.toLinearMap ι') {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [ContinuousSMul G V] {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] (hW : ∀ (h : H) (w : W), ‖h • w‖ = ‖w‖) (j : W →ₗ[ℝ] V)
    (hj : Injective j) (hjH : ∀ (h : H) w, j (h • w) = (h : G) • j w)
    (hjc : IsCompl (LinearMap.range (orbitDifferential I v ∘ₗ ι)) (LinearMap.range j)) :
    ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ s s' : LocalSection H L,
      (∀ l, s l = lieExp (I := I) (r • ι l)) ∧ (∀ l, s' l = lieExp (I := I) (r • ι' l)) ∧
        ∃ (T : OrbitTube s V W) (T' : OrbitTube s' V W), T'.point = T.point ∧ T'.sum = T.sum := by
  have h1 : orbitDifferential I v ∘ₗ ι' = orbitDifferential I v ∘ₗ ι := LinearMap.ext fun l ↦ by
    refine sub_eq_zero.1 ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, orbitDifferential_eq_zero_iff I hv,
      ← cosetDifferential_eq_zero_iff I hH, map_sub, hι.cosetDifferential_apply,
      hι'.cosetDifferential_apply, sub_self]
  obtain ⟨r₀, hr₀, h⟩ := exists_orbitTube_lieExp hL hι.map_smul hι.isCompl.1 hι.isCompl.2 hv hW j hj
    hjH hjc
  obtain ⟨r₀', hr₀', h'⟩ := exists_orbitTube_lieExp hL hι'.map_smul hι'.isCompl.1 hι'.isCompl.2 hv
    hW j hj hjH (by rw [h1]; exact hjc)
  refine ⟨min r₀ r₀', lt_min hr₀ hr₀', fun r h2 h3 ↦ ?_⟩
  obtain ⟨s, hs, T, hT, hTs⟩ := h r h2 (h3.trans (min_le_left _ _))
  obtain ⟨s', hs', T', hT', hTs'⟩ := h' r h2 (h3.trans (min_le_right _ _))
  refine ⟨s, s', hs, hs', T, T', hT'.trans hT.symm, LinearEquiv.ext fun p ↦ ?_⟩
  obtain ⟨l, w⟩ := p
  have h4 : orbitDifferential I v (ι' l) = orbitDifferential I v (ι l) := LinearMap.congr_fun h1 l
  rw [hTs, hTs', h4]

/-- **The tubular neighbourhood of the orbit of a point.** Let `v` be a point with isotropy group
`H` in a continuous representation `V` of the compact Lie group `G`. There are a local section of
`G → G/H` of the form `l ↦ exp(r ι(l))` on the tangent representation `L`, a representation `W` of
`H` with an invariant norm, and a tubular neighbourhood of the orbit of `v` with fibre `W`
(T. tom Dieck, *Transformation Groups*, p. 148). -/
theorem exists_orbitTube_of_isotropy (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l) {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContinuousSMul G V] {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H) :
    ∃ (s : LocalSection H L) (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (_ : DistribMulAction H W) (_ : SMulCommClass H ℝ W)
      (T : OrbitTube s V W), IsTangentSection I hH θ s ∧ T.point = v := by
  obtain ⟨ι, hι⟩ := exists_isTangentLift θ hθ
  obtain ⟨W, i₁, i₂, i₃, i₄, i₅, hW, j, hj, hjH, hjc⟩ :=
    exists_normal_representation hι.map_smul hv
  obtain ⟨r₀, hr₀, h⟩ := exists_orbitTube_lieExp hL hι.map_smul hι.isCompl.1 hι.isCompl.2 hv hW j hj
    hjH hjc
  obtain ⟨s, hs, T, hT, -⟩ := h r₀ hr₀ le_rfl
  exact ⟨s, W, i₁, i₂, i₃, i₄, i₅, T, ⟨ι, hι, r₀, hr₀, hs⟩, hT⟩

/-- **Existence of equivariant tubular neighbourhoods.** For a compact Lie group `G` and a closed
subgroup `H` there are a local section of `G → G/H` of the form `l ↦ exp(r ι(l))` on the tangent
representation `L`, a continuous complex representation `V` of `G` and a tubular neighbourhood of an
orbit `G/H` in `V` (T. tom Dieck, *Transformation Groups*, p. 148). -/
theorem exists_isTangentSection (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l) :
    ∃ s : LocalSection H L, IsTangentSection I hH θ s ∧
      s.HasTube (AdmissibleReps.continuous G) := by
  obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy I hH
  have := V.smulCommClass_real
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨s, W, _, _, _, _, _, T, hs, -⟩ := exists_orbitTube_of_isotropy (V := V) hL hθ hv
  exact ⟨s, hs, ⟨V, hV, W, T⟩⟩

end Sections

namespace StableClassesOver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} [CompactSpace H]
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}

variable (H) in
omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [CompactSpace H] in
/-- Continuous representations of `G` restrict to continuous representations of `H`. -/
theorem continuous_le_comap_subtype :
    AdmissibleReps.continuous G ≤ (AdmissibleReps.continuous H).comap H.subtype :=
  AdmissibleReps.continuous_le_comap H.subtype continuous_subtype_val

/-- **The projection homomorphism** `ω₀ᴳ(X; G₊ ∧_H Y) → ω₀ᴴ(X; S^L ∧ Y)` is the same for all
sections `l ↦ exp(r ι(l))`. -/
theorem projectHom_eq_of_isTangentSection {s s' : LocalSection H L}
    (hs : IsTangentSection I hH θ s) (hs' : IsTangentSection I hH θ s') :
    (projectHom s (continuous_le_comap_subtype H) : StableClassesOver (AdmissibleReps.continuous G)
      hx₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) →+ StableClassesOver
        (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) =
      projectHom s' (continuous_le_comap_subtype H) := by
  obtain ⟨ι, hι, r, hr, hsr⟩ := hs
  obtain ⟨ι', hι', r', hr', hsr'⟩ := hs'
  obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy I hH
  have := V.smulCommClass_real
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨W, _, _, _, _, _, hW, j, hj, hjH, hjc⟩ :=
    exists_normal_representation (V := V) hι.map_smul hv
  obtain ⟨r₀, hr₀, h⟩ := exists_common_orbitTube s.norm_smul hι hι' hv hW j hj hjH hjc
  let q := min r₀ (min r r')
  have hq : 0 < q := lt_min hr₀ (lt_min hr hr')
  have hqr : q ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hqr' : q ≤ r' := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u, u', hu, hu', T, T', hp, hT⟩ := h q hq (min_le_left _ _)
  refine (projectHom_eq_of_rescaled s u _ (div_pos hq hr) ((div_le_one hr).2 hqr) fun l ↦ ?_).trans
    ((projectHom_eq_of_tube _ T T' hp hT le_rfl hV
      (AdmissibleReps.isCofinalAlong_continuous hH)).trans
        (projectHom_eq_of_rescaled s' u' _ (div_pos hq hr') ((div_le_one hr').2 hqr')
          fun l ↦ ?_).symm)
  · rw [hu, hsr, map_smul, smul_smul, mul_div_cancel₀ q hr.ne']
  · rw [hu', hsr', map_smul, smul_smul, mul_div_cancel₀ q hr'.ne']

/-- **The Wirthmüller isomorphism for compact Lie groups** `ω₀ᴴ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_H Y)`, for
a closed subgroup `H` of `G` and a representation `L` of `H` with invariant norm and with an
isomorphism `θ` to the tangent representation of `G/H` (T. tom Dieck, *Transformation Groups*,
Proposition (6.14), p. 149). -/
def wirthmullerCompactLie (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l) :
    StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀) ≃+
      StableClassesOver (AdmissibleReps.continuous G) hx₀
        (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
  wirthmullerLie (exists_isTangentSection hL hθ).choose (continuous_le_comap_subtype H) le_rfl
    (AdmissibleReps.isCofinalAlong_continuous hH) (exists_isTangentSection hL hθ).choose_spec.2

variable (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)

/-- The composite of the Wirthmüller isomorphism with the projection homomorphism of each section
`l ↦ exp(r ι(l))` is the homomorphism induced by the reflection `-1` of `S^L`. -/
theorem projectHom_wirthmullerCompactLie {s : LocalSection H L} (hs : IsTangentSection I hH θ s)
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) :
    (projectHom s (continuous_le_comap_subtype H) (wirthmullerCompactLie hL hθ z :
      StableClassesOver (AdmissibleReps.continuous G) hx₀
        (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
          StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) =
      mapHom (.id H x₀) (negSmash hy₀ L) z := by
  rw [projectHom_eq_of_isTangentSection hs (exists_isTangentSection hL hθ).choose_spec.1]
  exact projectHom_wirthmullerLie _ _ _ _ _ z

include hL hθ in
/-- The projection homomorphism of each section `l ↦ exp(r ι(l))` is bijective. -/
theorem bijective_projectHom_of_isTangentSection {s : LocalSection H L}
    (hs : IsTangentSection I hH θ s) : Bijective (projectHom s (continuous_le_comap_subtype H) :
      StableClassesOver (AdmissibleReps.continuous G) hx₀
        (PointedInduced.smul_base (H := H) (x₀ := y₀)) →
          StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) := by
  rw [projectHom_eq_of_isTangentSection hs (exists_isTangentSection hL hθ).choose_spec.1]
  exact bijective_projectHom_of_hasTube _ _ le_rfl (AdmissibleReps.isCofinalAlong_continuous hH)
    (exists_isTangentSection hL hθ).choose_spec.2

/-- **The Wirthmüller isomorphism is given by the construction (6.13)** of T. tom Dieck,
*Transformation Groups*, p. 148: for each continuous representation `V` of `G`, each orbit `G/H` in
`V` and each tubular neighbourhood `T` of this orbit, the class of an `H`-map
`f : S^U ∧ X → S^U ∧ (S^L ∧ Y)` is mapped to the class of
`S^V ∧ S^U ∧ X → S^V ∧ (G₊ ∧_H (S^U ∧ Y)) ≅ S^V ∧ S^U ∧ (G₊ ∧_H Y)`. -/
theorem wirthmullerCompactLie_stableClassOver {s : LocalSection H L}
    (hs : IsTangentSection I hH θ s) {V : ComplexRep G} (hV : V ∈ AdmissibleReps.continuous G)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction H W] [SMulCommClass H ℝ W] (T : OrbitTube s V W) {U : ComplexRep G}
    (hU : U ∈ AdmissibleReps.continuous G)
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base) :
    (wirthmullerCompactLie hL hθ (stableClassOver (V := U.res H.subtype)
      (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) (.mk f) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) :
          StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) =
      tubeClass s T le_rfl hV hU f := by
  have := V.smulCommClass_real
  refine (bijective_projectHom_of_isTangentSection (hy₀ := hy₀) hL hθ hs).1 ?_
  exact (projectHom_wirthmullerCompactLie hL hθ hs _).trans
    (projectHom_tubeClass s _ T le_rfl hV hU f).symm

include hL hθ in
/-- **Independence of the choices** in the construction (6.13) of T. tom Dieck, *Transformation
Groups*, p. 148: the class in `ω₀ᴳ(X; G₊ ∧_H Y)` depends only on the stable class of the `H`-map,
and not on the representation, on the orbit and on the tubular neighbourhood. -/
theorem tubeClass_eq_of_isTangentSection {s s' : LocalSection H L} (hs : IsTangentSection I hH θ s)
    (hs' : IsTangentSection I hH θ s') {V V' : ComplexRep G}
    (hV : V ∈ AdmissibleReps.continuous G) (hV' : V' ∈ AdmissibleReps.continuous G) {W W' : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    [DistribMulAction H W'] [SMulCommClass H ℝ W'] (T : OrbitTube s V W) (T' : OrbitTube s' V' W')
    {U U' : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G)
    (hU' : U' ∈ AdmissibleReps.continuous G)
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base)
    (f' : PointedEquivariantMap H (RepSuspension H U' (resFix H hx₀))
      (RepSuspension H U' (suspBase L hy₀)) Smash.base Smash.base)
    (hf : (stableClassOver (V := U.res H.subtype)
      (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) (.mk f) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) =
      stableClassOver (V := U'.res H.subtype)
        (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU')) (.mk f')) :
    (tubeClass s T le_rfl hV hU f : StableClassesOver (AdmissibleReps.continuous G) hx₀
      PointedInduced.smul_base) = tubeClass s' T' le_rfl hV' hU' f' :=
  (wirthmullerCompactLie_stableClassOver hL hθ hs hV T hU f).symm.trans ((congrArg _ hf).trans
    (wirthmullerCompactLie_stableClassOver hL hθ hs' hV' T' hU' f'))

/-- **Naturality of the Wirthmüller isomorphism** in the pointed `G`-space `X` and in the pointed
`H`-space `Y`. -/
theorem wirthmullerCompactLie_mapHom {X' : Type*} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {x₀' : X'} {hx₀' : ∀ g : G, g • x₀' = x₀'} {Y' : Type*}
    [TopologicalSpace Y'] [MulAction H Y'] [ContinuousSMul H Y'] {y₀' : Y'}
    {hy₀' : ∀ h : H, h • y₀' = y₀'} (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap H Y Y' y₀ y₀')
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) :
    (wirthmullerCompactLie hL hθ (mapHom (α.res H) (repSmashMap hy₀ hy₀' L β) z :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀') (suspBase L hy₀')) :
        StableClassesOver (AdmissibleReps.continuous G) hx₀' PointedInduced.smul_base) =
      mapHom α (InducedSpace.inducedMap β) (wirthmullerCompactLie hL hθ z :
        StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) :=
  wirthmullerLie_mapHom _ _ _ _ _ α β z

end StableClassesOver

end TopComb
