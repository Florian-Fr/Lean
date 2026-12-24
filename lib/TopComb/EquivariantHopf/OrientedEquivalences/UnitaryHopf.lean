module

public import TopComb.EquivariantHopf.RepresentationSpheres.UnitaryDegrees
public import TopComb.EquivariantHopf.CircleTargets.Classification
public import TopComb.GCW.HopfTheorem.Conjugation
public import TopComb.TransformationGroups.CircleDegrees.TorusDegree

/-!
# The equivariant Hopf theorem for unit spheres of unitary representations

Let `V` and `W` be unitary representations of a finite group `G` with `dim V^H = dim W^H` for all
subgroups `H`. The unit spheres satisfy the assumptions of the equivariant Hopf theorem,
T. tom Dieck, *Transformation Groups*, II(4.10), (4.11). The degrees `d(f^H)` in this theorem are
the degrees `TopComb.UnitaryRep.fixedDegree` for the canonical orientations of the complex vector
spaces `V^H` and `W^H`.

* `TopComb.UnitaryRep.geometric_sphere`: the unit sphere as a homotopy representation;
* `TopComb.UnitaryRep.hopfAssumptions_sphere`, `TopComb.UnitaryRep.exists_complexOrientation`: the
  assumptions and the orientations;
* `TopComb.UnitaryRep.fixedDegree_mapConjSubgroup`: degrees at conjugate subgroups agree;
* `TopComb.UnitaryRep.fixedDegree_modEq_of_family`: degrees at larger groups determine `d(f^H)`
  modulo `|WH|`;
* `TopComb.UnitaryRep.exists_fixedDegree_eq_of_family`: all integers in the class are realized.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction
open TopComb.RelGCWComplex (isotropyIn)

namespace TopComb.UnitaryRep

open HomotopyRep ConeCohomology HomotopySphere

attribute [local instance] InnerProductSpace.complexToReal

/-! ### Conjugate subgroups -/

section Conjugation

variable {G : Type} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- The translation `V^H → V^K` by `g`, for `K = g H g⁻¹`. -/
def conjIsometry (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (g : G) {H K : Subgroup G}
    (hK : mapConjSubgroup g H = K) : fixed ρ H ≃ₗᵢ[ℂ] fixed ρ K where
  toFun v := ⟨ρ g v, fun k hk ↦ by
    subst hK
    obtain ⟨h, hh, rfl⟩ := hk
    change (ρ (g * h * g⁻¹)) (ρ g v) = ρ g v
    have h1 : ρ (g * h * g⁻¹) (ρ g v) = ρ (g * h * g⁻¹ * g) v := by rw [map_mul ρ _ g]; rfl
    rw [h1, inv_mul_cancel_right, map_mul]
    exact congrArg (ρ g) (v.2 h hh)⟩
  invFun v := ⟨ρ g⁻¹ v, fun h hh ↦ by
    subst hK
    have h1 : ρ h (ρ g⁻¹ v) = ρ (g⁻¹ * (g * h * g⁻¹)) v := by
      rw [show g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ by group, map_mul]
      rfl
    rw [h1, map_mul]
    exact congrArg (ρ g⁻¹) (v.2 _ ⟨h, hh, rfl⟩)⟩
  map_add' v w := Subtype.ext (map_add (ρ g) (v : V) w)
  map_smul' c v := Subtype.ext (map_smul (ρ g) c (v : V))
  left_inv v := Subtype.ext (by
    change ρ g⁻¹ (ρ g v) = v
    rw [map_inv]
    exact (ρ g).symm_apply_apply v)
  right_inv v := Subtype.ext (by
    change ρ g (ρ g⁻¹ v) = v
    rw [map_inv]
    exact (ρ g).apply_symm_apply v)
  norm_map' v := (ρ g).norm_map v

/-- The degrees at conjugate subgroups agree: `d(f^K) = d(f^H)` for `K = g H g⁻¹`. -/
theorem fixedDegree_mapConjSubgroup (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (g : G)
    (H : Subgroup G) : fixedDegree f (mapConjSubgroup g H) = fixedDegree f H := by
  rw [fixedDegree_eq, fixedDegree_eq]
  exact RadialMap.complexDegree_congr (conjIsometry ρ g rfl) (conjIsometry σ g rfl) _ _
    fun v ↦ Subtype.ext (radial_equivariant f g (v : V))

/-- If `V^H = V^L` and `W^H = W^L`, then `d(f^H) = d(f^L)`. -/
theorem fixedDegree_eq_of_fixed_eq (f : EquivariantMap G (Sphere ρ) (Sphere σ)) {H L : Subgroup G}
    (hV : fixed ρ H = fixed ρ L) (hW : fixed σ H = fixed σ L) :
    fixedDegree f H = fixedDegree f L :=
  fixedDegree_pullback (MonoidHom.id G) f (H := H) hV hW

omit [FiniteDimensional ℂ V] in
/-- The fixed spaces become smaller for larger groups. -/
theorem fixed_antitone {H L : Subgroup G} (h : H ≤ L) : fixed ρ L ≤ fixed ρ H :=
  fun _ hv g hg ↦ hv g (h hg)

/-- If `H ≤ L`, `dim V^H = dim V^L` and `dim W^H = dim W^L`, then `d(f^H) = d(f^L)`. -/
theorem fixedDegree_eq_of_finrank_eq (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    {H L : Subgroup G} (h : H ≤ L) (hV : finrank ℂ (fixed ρ L) = finrank ℂ (fixed ρ H))
    (hW : finrank ℂ (fixed σ L) = finrank ℂ (fixed σ H)) : fixedDegree f H = fixedDegree f L :=
  fixedDegree_eq_of_fixed_eq f (Submodule.eq_of_le_of_finrank_eq (fixed_antitone h) hV).symm
    (Submodule.eq_of_le_of_finrank_eq (fixed_antitone h) hW).symm

/-- The degree of the map of empty spheres is `1`: if `V^H = W^H = 0`, then `d(f^H) = 1`. -/
theorem fixedDegree_of_finrank_eq_zero (f : EquivariantMap G (Sphere ρ) (Sphere σ))
    {H : Subgroup G} (hV : finrank ℂ (fixed ρ H) = 0) (hW : finrank ℂ (fixed σ H) = 0) :
    fixedDegree f H = 1 := by
  have := finrank_zero_iff.1 hV
  have := finrank_zero_iff.1 hW
  rw [fixedDegree_eq]
  exact RadialMap.complexDegree_of_subsingleton _

/-- The degrees at `H` of two maps which agree on `S(V)^H` are equal. -/
theorem fixedDegree_congr {f f' : EquivariantMap G (Sphere ρ) (Sphere σ)} {H : Subgroup G}
    (h : ∀ x ∈ fixedPoints H (Sphere ρ), f x = f' x) : fixedDegree f H = fixedDegree f' H := by
  refine congrArg complexSphereDegree (ContinuousMap.ext fun x ↦
    (fixedSphereHomeomorph σ H).injective ?_)
  rw [fixedSphereHomeomorph_fixedSphereMap, fixedSphereHomeomorph_fixedSphereMap]
  exact Subtype.ext (h _ (fixedSphereHomeomorph ρ H x).2)

end Conjugation

/-! ### The assumptions of the Hopf theorem -/

section Hopf

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}

variable (ρ) in
/-- The dimension function `H ↦ dim V^H` over the real numbers. -/
def realDim (H : Subgroup G) : ℕ := finrank ℝ (fixed ρ H)

omit [FiniteDimensional ℂ V] in
/-- The real dimension of `V^H` is twice the complex dimension. -/
theorem realDim_eq (H : Subgroup G) : realDim ρ H = 2 * finrank ℂ (fixed ρ H) :=
  finrank_real_of_complex _

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Representations with the same complex dimensions of the fixed spaces have the same dimension
function. -/
theorem realDim_congr (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) :
    realDim ρ = realDim σ := funext fun H ↦ by rw [realDim_eq, realDim_eq, h]

/-- The canonical orientations of `V^H` and `W^H` as generators of the cohomology groups of the
fixed point sets, for `dim_ℝ V^H = m + 2`. -/
theorem exists_complexOrientation_one {H : Subgroup G}
    (h : finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) {m : ℕ} (hm : realDim ρ H = m + 2) :
    ∃ (a : CohomologyOrientation (fixedPoints H (Sphere ρ)) (m + 1))
      (b : CohomologyOrientation (fixedPoints H (Sphere σ)) (m + 1)),
      ∀ f : GMap G (Sphere ρ) (Sphere σ), mapDegree a b (f.fixed H) = fixedDegree (ofGMap f) H := by
  let J := isometryOfFinrankEq h
  have hi : HasIndex (sphere (0 : fixed ρ H) 1) (m + 2) := RadialMap.hasIndex_sphere hm
  obtain ⟨s⟩ := HomotopySphere.nonempty_sphere_cohomologyOrientation m
  have hs : HasIndex (TopCat.sphere.{0} (m + 1)) (m + 2) := ⟨Homeomorph.ulift.toHomotopyEquiv⟩
  obtain ⟨t⟩ := nonempty_equiv_int hs
  obtain ⟨c⟩ := nonempty_equiv_int hi
  obtain ⟨a, ha⟩ := exists_orientationsAgree s t hi c
  let e := fixedSphereHomeomorph ρ H
  let j : sphere (0 : fixed ρ H) 1 ≃ₜ sphere (0 : fixed σ H) 1 :=
    { toFun := (RadialMap.ofIsometry (realIsometry J)).sphereMap
      invFun := (RadialMap.ofIsometry (realIsometry J.symm)).sphereMap
      left_inv := fun x ↦ Subtype.ext (J.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (J.apply_symm_apply x)
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  refine ⟨a.congr e, a.congr (j.trans (fixedSphereHomeomorph σ H)), fun f ↦ ?_⟩
  let F : RadialMap (fixed ρ H) (fixed ρ H) :=
    (RadialMap.ofIsometry (realIsometry J.symm)).comp (fixedRadial (ofGMap f) H)
  have h1 : mapDegree (a.congr e) (a.congr (j.trans (fixedSphereHomeomorph σ H))) (f.fixed H) =
      mapDegree a a F.sphereMap := by
    refine mapDegree_congr a a e _ _ _ fun x ↦ ?_
    refine (fixedSphereHomeomorph_fixedSphereMap (ofGMap f) H x).symm.trans ?_
    exact congrArg (fixedSphereHomeomorph σ H) (j.apply_symm_apply _).symm
  have h2 : finrank ℝ (fixed ρ H) ≠ 1 := by
    change realDim ρ H ≠ 1
    omega
  rw [h1, mapDegree_eq_coneDegree ha ha, coneDegree_self hi, ← hm]
  refine (RadialMap.coneDegree_sphereMap h2 F).trans ?_
  rw [fixedDegree_eq, ← RadialMap.complexDegree_eq_degree]
  exact RadialMap.complexDegree_congr (.refl ℂ _) J.symm _ _ fun v ↦ rfl

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]

variable (ρ) in
/-- The unit sphere of a unitary representation of a finite group is a homotopy representation. -/
theorem geometric_sphere : Geometric (Sphere ρ) (realDim ρ) :=
  (ordinary_repSphere (realRep ρ)).toGeometric

/-- **The assumptions II(4.10)** hold for `S(V)` and `S(W)` if `dim V^H = dim W^H` for all `H`. The
dimension of `S(V)^H` is `dim_ℝ V^H - 1`. -/
theorem hopfAssumptions_sphere (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    [ContinuousSMul G (Sphere ρ)] [ContinuousSMul G (Sphere σ)]
    (K : GCWComplex.{0, 0} G (univ : Set (Sphere ρ))) :
    HopfAssumptions K (Sphere σ) fun H ↦ realDim ρ H - 1 :=
  hopfAssumptions (geometric_sphere ρ) (realDim_congr h ▸ geometric_sphere σ) K

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- **The canonical orientations.** There are orientations of `S(V)` and `S(W)` for which the
degrees in the equivariant Hopf theorem are the degrees `d(f^H)` for the orientations given by the
complex structures. -/
theorem exists_complexOrientation (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) :
    ∃ O : HopfOrientation G (Sphere ρ) (Sphere σ) fun H ↦ realDim ρ H - 1,
      ∀ (H : Subgroup G) (hH : H ∈ hopfSupport (Sphere ρ) (Sphere σ) fun H ↦ realDim ρ H - 1)
        (h0 : 0 < realDim ρ H - 1) (f : GMap G (Sphere ρ) (Sphere σ)),
        O.degree hH h0 f = fixedDegree (ofGMap f) H := by
  have key (H : Subgroup G) (h0 : 0 < realDim ρ H - 1) :
      ∃ (a : CohomologyOrientation (fixedPoints H (Sphere ρ)) (realDim ρ H - 1))
        (b : CohomologyOrientation (fixedPoints H (Sphere σ)) (realDim ρ H - 1)),
        ∀ f : GMap G (Sphere ρ) (Sphere σ),
          mapDegree a b (f.fixed H) = fixedDegree (ofGMap f) H := by
    obtain ⟨m, hm⟩ : ∃ m, realDim ρ H = m + 2 := ⟨realDim ρ H - 2, by omega⟩
    rw [show realDim ρ H - 1 = m + 1 by omega]
    exact exists_complexOrientation_one (h H) hm
  choose a b hab using key
  exact ⟨⟨fun H _ h0 ↦ a H h0, fun H _ h0 ↦ b H h0⟩, fun H _ h0 f ↦ hab H h0 f⟩

variable {H : Subgroup G} {𝔉 : Set (Subgroup G)}

/-- If `H` is an isotropy group of `S(V)` and `H < L`, then `dim_ℝ V^L + 2 ≤ dim_ℝ V^H`. -/
theorem realDim_add_two_le (hH : H ∈ isotropyTypes G (Sphere ρ)) {L : Subgroup G} (hL : H < L) :
    realDim ρ L + 2 ≤ realDim ρ H := by
  have h1 := (ordinary_repSphere (realRep ρ)).strict
  obtain ⟨x, rfl⟩ := hH
  have h2 : realDim ρ L < realDim ρ (stabilizer G x) := h1 x L (isClosed_discrete _) hL
  rw [realDim_eq, realDim_eq] at h2 ⊢
  omega

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [FiniteDimensional ℂ V] in
/-- For an isotropy group `H` of `S(V)` the space `V^H` is not zero. -/
theorem two_le_realDim [FiniteDimensional ℂ V] (hH : H ∈ isotropyTypes G (Sphere ρ)) :
    2 ≤ realDim ρ H := by
  obtain ⟨x, rfl⟩ := hH
  rw [realDim_eq]
  have : Nontrivial (fixed ρ (stabilizer G x)) :=
    ⟨⟨(x : V), fun g hg ↦ congrArg Subtype.val hg⟩, 0, fun h ↦ by
      have h1 : (x : V) = 0 := congrArg Subtype.val h
      have h2 := Sphere.norm_coe x
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2⟩
  have := finrank_pos (R := ℂ) (M := fixed ρ (stabilizer G x))
  omega

/-- The set `S(V)^{>H}` lies in the skeleton of dimension `dim S(V)^H - 2`. -/
theorem fixedAbove_subset_skeletonLT (K : GCWComplex.{0, 0} G (univ : Set (Sphere ρ)))
    (hH : H ∈ isotropyTypes G (Sphere ρ)) :
    fixedAbove H (Sphere ρ) ⊆ K.skeletonLT (realDim ρ H - 1 - 1) := by
  rintro x ⟨hx, hne⟩
  have h1 : H < stabilizer G x := lt_of_le_of_ne (fun g hg ↦ hx ⟨g, hg⟩) (Ne.symm hne)
  have h2 := realDim_add_two_le hH h1
  exact K.skeletonLT_mono (by omega)
    ((geometric_sphere ρ).fixedPoints_subset K (stabilizer G x) fun g ↦ g.2)

/-- **II(4.11)(iii) for representation spheres.** Let `f₀, f₁ : S(V) → S(W)` be `G`-maps and `H` an
isotropy group of `S(V)`. If `d(f₀^L) = d(f₁^L)` for all groups `L` in a closed family which
contains all groups larger than `H`, then `d(f₀^H) ≡ d(f₁^H)` modulo `|WH|`. -/
theorem fixedDegree_modEq_of_family (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (f₀ f₁ : EquivariantMap G (Sphere ρ) (Sphere σ)) (hH : H ∈ isotropyTypes G (Sphere ρ))
    (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉)
    (hd : ∀ L ∈ 𝔉, fixedDegree f₀ L = fixedDegree f₁ L) :
    fixedDegree f₀ H ≡ fixedDegree f₁ H [ZMOD Nat.card (NormalizerQuotient H)] := by
  have hX := geometric_sphere ρ
  have := hX.continuous
  have := (geometric_sphere σ).continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  have A := hopfAssumptions_sphere h K
  obtain ⟨O, hO⟩ := exists_complexOrientation h
  have h0 {L : Subgroup G} (hL : L ∈ isotropyTypes G (Sphere ρ)) : 0 < realDim ρ L - 1 := by
    have := two_le_realDim hL
    omega
  let F₀ : GMap G (Sphere ρ) (Sphere σ) := ⟨f₀.toContinuousMap, f₀.map_smul⟩
  let F₁ : GMap G (Sphere ρ) (Sphere σ) := ⟨f₁.toContinuousMap, f₁.map_smul⟩
  obtain ⟨k, hk⟩ := A.exists_isGHomotopyOn_of_pos O
    (fun L hL ↦ ⟨h0 hL.1, fixedAbove_subset_skeletonLT K hL.1⟩) F₀ F₁ h𝔉 fun L hL hL𝔉 ↦ by
      rw [hO, hO]
      exact hd L hL𝔉
  have hs : H ∈ hopfSupport (Sphere ρ) (Sphere σ) fun H ↦ realDim ρ H - 1 :=
    mem_hopfSupport (realDim_congr h ▸ geometric_sphere σ) hH (h0 hH)
  have h1 := A.degree_modEq_of_isGHomotopyOn_of_pos O hs (h0 hH) h𝔉 hH' hk
  rwa [hO, hO] at h1

/-- **II(4.11)(ii) for representation spheres.** Let `f : S(V) → S(W)` be a `G`-map and `H` an
isotropy group of `S(V)`. Every integer congruent to `d(f^H)` modulo `|WH|` is the degree `d(k^H)`
of a `G`-map `k` with `d(k^L) = d(f^L)` for all groups `L` in a closed family `𝔉` which contains all
groups larger than `H`, but not `H`. -/
theorem exists_fixedDegree_eq_of_family (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) (hH : H ∈ isotropyTypes G (Sphere ρ))
    (h𝔉 : IsClosedFamily 𝔉) (hH𝔉 : H ∉ 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) {d : ℤ}
    (hd : d ≡ fixedDegree f H [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ k : EquivariantMap G (Sphere ρ) (Sphere σ), fixedDegree k H = d ∧
      ∀ L ∈ 𝔉, fixedDegree k L = fixedDegree f L := by
  have hX := geometric_sphere ρ
  have := hX.continuous
  have := (geometric_sphere σ).continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨O, hO⟩ := exists_complexOrientation h
  have h0 : 0 < realDim ρ H - 1 := by
    have := two_le_realDim hH
    omega
  let F : GMap G (Sphere ρ) (Sphere σ) := ⟨f.toContinuousMap, f.map_smul⟩
  have hs : H ∈ hopfSupport (Sphere ρ) (Sphere σ) fun H ↦ realDim ρ H - 1 :=
    mem_hopfSupport (realDim_congr h ▸ geometric_sphere σ) hH h0
  obtain ⟨k, h1, h2⟩ := (hopfAssumptions_sphere h K).exists_degree_eq_of_family_of_pos O hs h0
    ((fixedAbove_subset_skeletonLT K hH).trans (K.skeletonLT_mono (Nat.sub_le _ _))) h𝔉 hH𝔉 hH' F
    (d := d) (by rw [hO]; exact hd)
  refine ⟨ofGMap k, by rw [← h1, hO], fun L hL ↦ fixedDegree_congr fun x hx ↦ h2 x ?_⟩
  exact h𝔉.mono L hL _ fun g hg ↦ hx ⟨g, hg⟩

/-- There is a `G`-map `S(V) → S(W)` if `dim V^H = dim W^H` for all `H`. -/
theorem nonempty_equivariantMap (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H)) :
    Nonempty (EquivariantMap G (Sphere ρ) (Sphere σ)) := by
  have hX := geometric_sphere ρ
  have := hX.continuous
  have := (geometric_sphere σ).continuous
  obtain ⟨K, -⟩ := hX.bounded
  obtain ⟨⟨f⟩⟩ := (hopfAssumptions_sphere h K).nonempty_gHomotopySet
  exact ⟨ofGMap f⟩

end Hopf

end TopComb.UnitaryRep
