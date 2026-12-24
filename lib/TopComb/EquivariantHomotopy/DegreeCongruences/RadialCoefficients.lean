module

public import TopComb.EquivariantHomotopy.DegreeCongruences.DiagonalRepresentations
public import TopComb.EquivariantHopf.OrientedEquivalences.Cancellation
public import TopComb.Homotopy.Sphere
public import TopComb.TransformationGroups.CircleDegrees.DirectSums

/-!
# Coefficients of equivariant radial maps in the representation ring

Let `V` and `W` be unitary representations of a finite group `G`, and let `b_V`, `b_W` be Bott
classes. An equivariant map `F : S^V → S^W` gives an element `a_F` of `R(G)` with
`F^* b_W = a_F b_V`. The structure `TopComb.UnitaryRep.RadialCoefficients` consists of elements
`a_F` for all norm-preserving homogeneous maps `F` which have the formal properties of these
elements: the character equation at the origin, multiplicativity, naturality in the group, homotopy
invariance, and `a_F = 1` for isometries.

These properties determine `a_F` for the trivial group: it is the degree of `F`, and it is zero if
`dim V < dim W` (`TopComb.UnitaryRep.RadialCoefficients.degree_eq_complexDegree`,
`TopComb.UnitaryRep.RadialCoefficients.degree_eq_zero_of_lt`). For the proof a map is replaced by a
homotopic map with an action of the cyclic groups `ℤ/m` for all `m`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (5.1)–(5.6), pp. 133–134.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti

namespace TopComb

/-! ### Homotopies of radial maps -/

/-- A homotopy of maps of unit spheres defines a homotopy of the radial extensions. -/
theorem RadialMap.continuous_ofSphereMap_prod {T E F : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : T → C(sphere (0 : E) 1, sphere (0 : F) 1))
    (hc : Continuous fun p : T × sphere (0 : E) 1 ↦ h p.1 p.2) :
    Continuous fun p : T × E ↦ RadialMap.ofSphereMap (h p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, v⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, RadialMap.map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [RadialMap.norm_map]
    have h1 : Continuous fun p : T × E ↦ ‖p.2‖ := by fun_prop
    simpa only [norm_zero] using h1.tendsto (t, (0 : E))
  · have hU : IsOpen {p : T × E | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    refine ContinuousOn.continuousAt (s := {p : T × E | p.2 ≠ 0}) ?_ (hU.mem_nhds hv)
    rw [continuousOn_iff_continuous_domRestrict]
    have hn (p : {p : T × E | p.2 ≠ 0}) : ‖p.1.2‖ ≠ 0 := norm_ne_zero_iff.2 p.2
    let u : {p : T × E | p.2 ≠ 0} → sphere (0 : E) 1 := fun p ↦ ⟨‖p.1.2‖⁻¹ • p.1.2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn p)]⟩
    have hu : Continuous u := by
      refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ hn) ?_) _ <;> fun_prop
    have h2 : Continuous fun p : {p : T × E | p.2 ≠ 0} ↦
        ‖p.1.2‖ • ((h p.1.1 (u p) : sphere (0 : F) 1) : F) := by
      refine Continuous.smul (by fun_prop) (continuous_subtype_val.comp ?_)
      exact hc.comp ((continuous_fst.comp continuous_subtype_val).prodMk hu)
    refine h2.congr fun p ↦ ?_
    change _ = RadialMap.ofSphereMap (h p.1.1) p.1.2
    rw [← RadialMap.ofSphereMap_coe, ← RadialMap.map_smul _ (norm_nonneg _)]
    refine congrArg _ ?_
    change ‖p.1.2‖ • ‖p.1.2‖⁻¹ • p.1.2 = p.1.2
    rw [smul_smul, mul_inv_cancel₀ (hn p), one_smul]

theorem RadialMap.ofSphereMap_sphereMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (F' : RadialMap E F) :
    RadialMap.ofSphereMap F'.sphereMap = F' :=
  RadialMap.ext_sphere fun x ↦ (RadialMap.ofSphereMap_coe _ x).trans (F'.coe_sphereMap x)

namespace UnitaryRep

/-! ### The coefficients -/

/-- **Coefficients of equivariant radial maps**: elements `coeff F` of `R(G)` for the equivariant
radial maps `F : V → W` between unitary representations of finite groups, with the formal
properties of the elements defined by Bott classes. -/
structure RadialCoefficients where
  /-- The element `a_F` of `R(G)`. -/
  coeff : ∀ {G : Type} [Group G] [Finite G] {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W)) (F : RadialMap V W)
    (_ : ∀ g v, F (ρ g v) = σ g (F v)), repRing ℂ G
  /-- The restriction to the origin. -/
  coeff_det : ∀ {G : Type} [Group G] [Finite G] {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W)) (F : RadialMap V W)
    (hF : ∀ g v, F (ρ g v) = σ g (F v)) (g : G), repRingCharacter ℂ G (coeff ρ σ F hF) g *
      LinearMap.det (1 - toRep ρ g) = LinearMap.det (1 - toRep σ g)
  /-- Multiplicativity. -/
  coeff_comp : ∀ {G : Type} [Group G] [Finite G] {V W X : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W)) (τ : G →* (X ≃ₗᵢ[ℂ] X)) (F : RadialMap V W)
    (hF : ∀ g v, F (ρ g v) = σ g (F v)) (F' : RadialMap W X) (hF' : ∀ g v, F' (σ g v) = τ g (F' v))
    (h : ∀ g v, F'.comp F (ρ g v) = τ g (F'.comp F v)),
    coeff ρ τ (F'.comp F) h = coeff σ τ F' hF' * coeff ρ σ F hF
  /-- Naturality in the group. -/
  coeff_res : ∀ {G H : Type} [Group G] [Finite G] [Group H] [Finite H] {V W : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V))
    (σ : G →* (W ≃ₗᵢ[ℂ] W)) (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) (φ : H →* G),
    coeff (ρ.comp φ) (σ.comp φ) F (fun h ↦ hF (φ h)) = repRingRes ℂ φ (coeff ρ σ F hF)
  /-- Homotopy invariance. -/
  coeff_homotopic : ∀ {G : Type} [Group G] [Finite G] {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))
    (h : unitInterval → RadialMap V W)
    (_ : Continuous fun p : unitInterval × V ↦ h p.1 p.2) (hh : ∀ t g v, h t (ρ g v) = σ g (h t v)),
    coeff ρ σ (h 0) (hh 0) = coeff ρ σ (h 1) (hh 1)
  /-- The normalization for isometries. -/
  coeff_isometry : ∀ {G : Type} [Group G] [Finite G] {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W)) (e : V ≃ₗᵢ[ℂ] W)
    (he : ∀ g v, RadialMap.ofIsometry (realIsometry e) (ρ g v) =
      σ g (RadialMap.ofIsometry (realIsometry e) v)),
    coeff ρ σ (RadialMap.ofIsometry (realIsometry e)) he = 1

namespace RadialCoefficients

variable (B : RadialCoefficients)

section Values

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] {V W X : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X]

/-- The value of the character of `a_F` at `g`. -/
def val (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W)) (F : RadialMap V W)
    (hF : ∀ g v, F (ρ g v) = σ g (F v)) (g : G) : ℂ := repRingCharacter ℂ G (B.coeff ρ σ F hF) g

variable {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {τ : G →* (X ≃ₗᵢ[ℂ] X)}

theorem val_comp {F : RadialMap V W} (hF : ∀ g v, F (ρ g v) = σ g (F v)) {F' : RadialMap W X}
    (hF' : ∀ g v, F' (σ g v) = τ g (F' v)) {K : RadialMap V X}
    (hK : ∀ g v, K (ρ g v) = τ g (K v)) (h : ∀ v, K v = F' (F v)) (g : G) :
    B.val ρ τ K hK g = B.val σ τ F' hF' g * B.val ρ σ F hF g := by
  obtain rfl : K = F'.comp F := RadialMap.ext h
  rw [val, B.coeff_comp ρ σ τ F hF F' hF', map_mul]
  rfl

theorem val_res {F : RadialMap V W} (hF : ∀ g v, F (ρ g v) = σ g (F v)) (φ : H →* G)
    {ρ' : H →* (V ≃ₗᵢ[ℂ] V)} {σ' : H →* (W ≃ₗᵢ[ℂ] W)} (hF' : ∀ g v, F (ρ' g v) = σ' g (F v))
    (hρ : ∀ h, ρ' h = ρ (φ h)) (hσ : ∀ h, σ' h = σ (φ h)) (h : H) :
    B.val ρ' σ' F hF' h = B.val ρ σ F hF (φ h) := by
  obtain rfl : ρ' = ρ.comp φ := MonoidHom.ext hρ
  obtain rfl : σ' = σ.comp φ := MonoidHom.ext hσ
  rw [val, B.coeff_res ρ σ F hF φ, repRingCharacter_repRingRes_apply]
  rfl

theorem val_isometry (e : V ≃ₗᵢ[ℂ] W) {F : RadialMap V W} (hF : ∀ g v, F (ρ g v) = σ g (F v))
    (he : ∀ v, F v = e v) (g : G) : B.val ρ σ F hF g = 1 := by
  obtain rfl : F = RadialMap.ofIsometry (realIsometry e) := RadialMap.ext he
  rw [val, B.coeff_isometry, map_one, Pi.one_apply]

/-- The value of the character at `1` is an integer. -/
theorem exists_int_val_one {F : RadialMap V W} (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    ∃ z : ℤ, B.val ρ σ F hF 1 = z := by
  obtain ⟨V', W', h⟩ := SplitK0.exists_eq_sub (B.coeff ρ σ F hF)
  refine ⟨finrank ℂ V'.V - finrank ℂ W'.V, ?_⟩
  rw [val, h, map_sub, Pi.sub_apply, repRingCharacter_of, repRingCharacter_of, FDRep.char_one,
    FDRep.char_one, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- The coefficient of a radial map without group action, an integer. -/
def degree (F : RadialMap V W) : ℤ :=
  (B.exists_int_val_one (G := Unit) (ρ := 1) (σ := 1) (F := F) fun _ _ ↦ rfl).choose

theorem val_one_eq_degree {F : RadialMap V W} (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    B.val ρ σ F hF 1 = B.degree F := by
  rw [degree, ← (B.exists_int_val_one (G := Unit) (ρ := 1) (σ := 1) (F := F)
    fun _ _ ↦ rfl).choose_spec]
  refine ((B.val_res hF (1 : Unit →* G) (fun _ _ ↦ rfl) (fun _ ↦ ?_) (fun _ ↦ ?_) 1).trans
    ?_).symm
  · exact (map_one ρ).symm
  · exact (map_one σ).symm
  · rfl

/-- For trivial actions the coefficient is constant. -/
theorem val_eq_degree_of_trivial {F : RadialMap V W} (hF : ∀ g v, F (ρ g v) = σ g (F v))
    (hρ : ∀ g, ρ g = 1) (hσ : ∀ g, σ g = 1) (g : G) : B.val ρ σ F hF g = B.degree F := by
  rw [B.val_res (G := Unit) (ρ := 1) (σ := 1) (fun _ _ ↦ rfl) (1 : G →* Unit) hF hρ hσ]
  exact B.val_one_eq_degree _

theorem degree_comp (F' : RadialMap W X) (F : RadialMap V W) :
    B.degree (F'.comp F) = B.degree F' * B.degree F := by
  have h := B.val_comp (G := Unit) (ρ := 1) (σ := 1) (τ := 1) (F := F) (fun _ _ ↦ rfl) (F' := F')
    (fun _ _ ↦ rfl) (K := F'.comp F) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 1
  have h' : (B.degree (F'.comp F) : ℂ) = B.degree F' * B.degree F :=
    (B.val_one_eq_degree _).symm.trans (h.trans
      (congrArg₂ _ (B.val_one_eq_degree _) (B.val_one_eq_degree _)))
  exact_mod_cast h'

theorem degree_isometry (e : V ≃ₗᵢ[ℂ] W) :
    B.degree (RadialMap.ofIsometry (realIsometry e)) = 1 := by
  have h := B.val_isometry (G := Unit) (ρ := 1) (σ := 1) e
    (F := RadialMap.ofIsometry (realIsometry e)) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 1
  have h' : (B.degree (RadialMap.ofIsometry (realIsometry e)) : ℂ) = 1 :=
    (B.val_one_eq_degree _).symm.trans h
  exact_mod_cast h'

/-- The degree is invariant under isometries of the source and of the target. -/
theorem degree_congr {V' W' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [FiniteDimensional ℂ V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    [FiniteDimensional ℂ W'] (a : V ≃ₗᵢ[ℂ] V') (b : W ≃ₗᵢ[ℂ] W') (F : RadialMap V W)
    (F' : RadialMap V' W') (h : ∀ v, F' (a v) = b (F v)) : B.degree F' = B.degree F := by
  have h1 : F'.comp (RadialMap.ofIsometry (realIsometry a)) =
      (RadialMap.ofIsometry (realIsometry b)).comp F := RadialMap.ext h
  have h2 := congrArg B.degree h1
  rwa [degree_comp, degree_comp, degree_isometry, degree_isometry, mul_one, one_mul] at h2

/-- Radial maps with homotopic restrictions to the unit spheres have the same degree. -/
theorem degree_eq_of_homotopic {F F' : RadialMap V W} (h : F.sphereMap.Homotopic F'.sphereMap) :
    B.degree F = B.degree F' := by
  obtain ⟨H⟩ := h
  let k : unitInterval → C(sphere (0 : V) 1, sphere (0 : W) 1) := fun t ↦ H.toContinuousMap.curry t
  have h0 : RadialMap.ofSphereMap (k 0) = F := by
    rw [← F.ofSphereMap_sphereMap]
    exact congrArg _ (ContinuousMap.ext fun x ↦ H.apply_zero x)
  have h1 : RadialMap.ofSphereMap (k 1) = F' := by
    rw [← F'.ofSphereMap_sphereMap]
    exact congrArg _ (ContinuousMap.ext fun x ↦ H.apply_one x)
  have h2 := B.coeff_homotopic (G := Unit) (1 : Unit →* (V ≃ₗᵢ[ℂ] V)) (1 : Unit →* (W ≃ₗᵢ[ℂ] W))
    (fun t ↦ RadialMap.ofSphereMap (k t))
    (RadialMap.continuous_ofSphereMap_prod k H.continuous) fun _ _ _ ↦ rfl
  have h3 := congrArg (fun x ↦ repRingCharacter ℂ Unit x 1) h2
  have h4 : (B.degree (RadialMap.ofSphereMap (k 0)) : ℂ) = B.degree (RadialMap.ofSphereMap (k 1)) :=
    (B.val_one_eq_degree _).symm.trans (h3.trans (B.val_one_eq_degree _))
  rw [h0, h1] at h4
  exact_mod_cast h4

end Values

/-! ### Diagonal representations -/

section Diagonal

variable {H : Type} [Group H] [Finite H] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The coefficient of the inclusion of coordinates on which the group acts trivially is the Euler
class of the complement. -/
theorem val_coordInclusion (j : κ ↪ ι) [DecidablePred fun i ↦ ∃ k, j k = i] (χ : ι → H →* Circle)
    (hχ : ∀ k, χ (j k) = 1) (h : H) :
    B.val (diagRep fun k ↦ χ (j k)) (diagRep χ) (coordInclusion j) (coordInclusion_diagRep j χ) h =
      ∏ i with ¬ ∃ k, j k = i, (1 - (χ i h : ℂ)) := by
  classical
  have hY {G : Type} [Group G] (ψ : ι → G →* Circle) (g : G) :
      repRingCharacter ℂ G (∏ i with ¬ ∃ k, j k = i, (1 - lineClass (ψ i))) g =
        ∏ i with ¬ ∃ k, j k = i, (1 - (ψ i g : ℂ)) := by
    rw [map_prod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply, repRingCharacter_lineClass]
  refine (congrFun (repRingCharacter_eq_of_extensions fun m _ ↦ ?_) h).trans (hY χ h)
  let ψ : ι → H × CyclicGroup m →* Circle := fun i ↦
    if ∃ k, j k = i then (rootCharacter m).comp (.snd _ _) else (χ i).comp (.fst _ _)
  have hψ (k : κ) : ψ (j k) = (rootCharacter m).comp (.snd _ _) := ite_eq_left ⟨k, rfl⟩
  have hψ' {i : ι} (hi : ¬ ∃ k, j k = i) : ψ i = (χ i).comp (.fst _ _) := ite_eq_right hi
  have h1 (i : ι) (g : H) : ψ i (g, 1) = χ i g := by
    by_cases hi : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [hψ, hχ]
      exact map_one (rootCharacter m)
    · rw [hψ' hi]
      rfl
  refine ⟨B.coeff (diagRep fun k ↦ ψ (j k)) (diagRep ψ) (coordInclusion j)
    (coordInclusion_diagRep j ψ), ∏ i with ¬ ∃ k, j k = i, (1 - lineClass (ψ i)),
    fun g ↦ ?_, fun g ↦ ?_, fun g l hl ↦ ?_⟩
  · refine (B.val_res (coordInclusion_diagRep j ψ) (.inl H (CyclicGroup m))
      (coordInclusion_diagRep j χ) (fun g ↦ ?_) (fun g ↦ ?_) g).symm
    · exact LinearIsometryEquiv.ext fun x ↦ PiLp.ext fun k ↦
        congrArg (fun z : Circle ↦ (z : ℂ) * x k) (h1 (j k) g).symm
    · exact LinearIsometryEquiv.ext fun x ↦ PiLp.ext fun i ↦
        congrArg (fun z : Circle ↦ (z : ℂ) * x i) (h1 i g).symm
  · rw [hY, hY]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [h1]
  · rw [hY]
    have h2 := B.coeff_det (diagRep fun k ↦ ψ (j k)) (diagRep ψ) (coordInclusion j)
      (coordInclusion_diagRep j ψ) (g, l)
    rw [det_diagRep_one, det_diagRep_one, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i ↦ ∃ k, j k = i), mul_comm] at h2
    have h3 : ∏ i with ∃ k, j k = i, (1 - (ψ i (g, l) : ℂ)) = ∏ k, (1 - (ψ (j k) (g, l) : ℂ)) := by
      refine (Finset.prod_of_injOn j j.injective.injOn (fun k _ ↦ ?_) (fun i hi hi' ↦ ?_)
        fun k _ ↦ rfl).symm
      · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, rfl⟩)
      · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hi).2
        exact absurd ⟨k, Finset.mem_coe.2 (Finset.mem_univ _), hk⟩ hi'
    rw [h3] at h2
    refine mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun k _ ↦ ?_) h2
    rw [hψ]
    exact sub_ne_zero.2 (Ne.symm (rootCharacter_ne_one hl))

end Diagonal

/-! ### The degree -/

/-- A virtual character of `ℤ/m` which vanishes outside of the unit element, for all `m`. -/
theorem int_eq_of_cyclicGroup {k l : ℤ} (h : ∀ (m : ℕ) [NeZero m],
    ∃ x : repRing ℂ (CyclicGroup m), repRingCharacter ℂ _ x 1 = ((k - l : ℤ) : ℂ) ∧
      ∀ j, j ≠ 1 → repRingCharacter ℂ _ x j = 0) : k = l := by
  have h1 : (fun _ : Unit ↦ ((k - l : ℤ) : ℂ)) = 0 := eq_zero_of_cyclicExtensions fun m _ ↦ by
    obtain ⟨x, hx, hx'⟩ := h m
    refine ⟨repRingRes ℂ (.snd Unit (CyclicGroup m)) x, fun g j ↦ ?_⟩
    rw [repRingCharacter_repRingRes_apply]
    split_ifs with hj
    · rw [hj]; exact hx
    · exact hx' j hj
  have h2 := congrFun h1 ()
  exact sub_eq_zero.1 (Int.cast_injective (α := ℂ) (h2.trans Int.cast_zero.symm))

/-- The inclusion `ℂⁿ → ℂʳ`, `n < r`, has degree zero. -/
theorem degree_coordInclusion {n r : ℕ} (hnr : n < r) (j : Fin n ↪ Fin r) :
    B.degree (coordInclusion j) = 0 := by
  classical
  refine int_eq_of_cyclicGroup fun m _ ↦ ?_
  let ψ : Fin r → CyclicGroup m →* Circle := fun i ↦ if ∃ k, j k = i then rootCharacter m else 1
  refine ⟨B.coeff (diagRep fun k ↦ ψ (j k)) (diagRep ψ) (coordInclusion j)
    (coordInclusion_diagRep j ψ), ?_, fun l hl ↦ ?_⟩
  · rw [sub_zero]
    exact B.val_one_eq_degree _
  · have h := B.coeff_det (diagRep fun k ↦ ψ (j k)) (diagRep ψ) (coordInclusion j)
      (coordInclusion_diagRep j ψ) l
    obtain ⟨i, hi⟩ : ∃ i, ¬ ∃ k, j k = i := by
      by_contra hc
      push Not at hc
      have := Fintype.card_le_of_surjective j hc
      rw [Fintype.card_fin, Fintype.card_fin] at this
      omega
    have h0 : ∏ i, (1 - (ψ i l : ℂ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [show ψ i = 1 from ite_eq_right hi, MonoidHom.one_apply, Circle.coe_one, sub_self]
    rw [det_diagRep_one, det_diagRep_one, h0] at h
    refine (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.2 fun k _ ↦ ?_)
    rw [show ψ (j k) = rootCharacter m from ite_eq_left ⟨k, rfl⟩]
    exact sub_ne_zero.2 (Ne.symm (rootCharacter_ne_one hl))

/-- The degree of a coordinatewise power map with exponent `k` on one coordinate. -/
theorem degree_pows {n : ℕ} (k : ℤ) :
    B.degree (RadialMap.pows (Function.update 1 (0 : Fin (n + 1)) k)) = k := by
  classical
  let t : Fin (n + 1) → ℤ := Function.update 1 0 k
  refine int_eq_of_cyclicGroup fun m _ ↦ ?_
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  let ζ := rootCharacter m
  let ψ : Fin (n + 1) → CyclicGroup m →* Circle := fun i ↦ (zpowGroupHom (t i)).comp ζ
  have hpow (g : CyclicGroup m) : (ζ g) ^ m = 1 := by
    rw [← map_pow]
    refine (congrArg ζ ?_).trans (map_one ζ)
    exact Multiplicative.toAdd.injective (by rw [toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero,
      zero_mul, toAdd_one])
  have hF (g : CyclicGroup m) (v : EuclideanSpace ℂ (Fin (n + 1))) :
      RadialMap.pows t (diagRep (fun _ ↦ ζ) g v) = diagRep ψ g (RadialMap.pows t v) := by
    refine PiLp.ext fun i ↦ ?_
    rw [RadialMap.pows_apply, diagRep_apply, diagRep_apply, RadialMap.pow_mul,
      RadialMap.pows_apply]
    exact congrArg (· * _) (Circle.coe_zpow _ _).symm
  let a := B.coeff (diagRep fun _ ↦ ζ) (diagRep ψ) (RadialMap.pows t) hF
  let k₀ := (k % m).toNat
  let q := k / m
  let y : repRing ℂ (CyclicGroup m) := ∑ i ∈ Finset.range k₀, lineClass ζ ^ i +
    (q : repRing ℂ (CyclicGroup m)) * ∑ i ∈ Finset.range m, lineClass ζ ^ i
  have hk₀ : (k₀ : ℤ) = k % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  have hy (g : CyclicGroup m) : repRingCharacter ℂ _ y g =
      ∑ i ∈ Finset.range k₀, (ζ g : ℂ) ^ i + q * ∑ i ∈ Finset.range m, (ζ g : ℂ) ^ i := by
    have h1 (s : Finset ℕ) : repRingCharacter ℂ _ (∑ i ∈ s, lineClass ζ ^ i) g =
        ∑ i ∈ s, (ζ g : ℂ) ^ i := by
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_pow, Pi.pow_apply, repRingCharacter_lineClass]
    rw [map_add, map_mul, map_intCast, Pi.add_apply, Pi.mul_apply, h1, h1]
    rfl
  refine ⟨a - y, ?_, fun g hg ↦ ?_⟩
  · have h1 : repRingCharacter ℂ _ a 1 = B.degree (RadialMap.pows t) := B.val_one_eq_degree hF
    rw [map_sub, Pi.sub_apply, h1, hy, map_one, Circle.coe_one]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h2 : (k : ℂ) = k₀ + q * m := by
      have h3 : k = k₀ + q * m := by rw [hk₀]; exact (Int.emod_add_ediv_mul k m).symm
      exact_mod_cast congrArg (Int.cast (R := ℂ)) h3
    rw [Int.cast_sub, h2]
  · have h1 := B.coeff_det (diagRep fun _ ↦ ζ) (diagRep ψ) (RadialMap.pows t) hF g
    have hz : (ζ g : ℂ) ≠ 1 := rootCharacter_ne_one hg
    have hz' : 1 - (ζ g : ℂ) ≠ 0 := sub_ne_zero.2 hz.symm
    rw [det_diagRep_one, det_diagRep_one, Fin.prod_univ_succ, Fin.prod_univ_succ] at h1
    have h2 (i : Fin n) : ψ i.succ g = ζ g := by
      change ζ g ^ t i.succ = ζ g
      rw [show t i.succ = 1 from Function.update_of_ne (Fin.succ_ne_zero i) _ _, zpow_one]
    simp only [h2] at h1
    rw [← mul_assoc] at h1
    have h3 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun (_ : Fin n) _ ↦ hz') h1
    have h4 : (ψ 0 g : ℂ) = (ζ g : ℂ) ^ k₀ := by
      change ((ζ g ^ t 0 : Circle) : ℂ) = _
      rw [show t 0 = k from Function.update_self _ _ _, ← Circle.coe_pow]
      refine congrArg _ ?_
      have h5 : k = k₀ + m * q := by rw [hk₀]; exact (Int.emod_add_mul_ediv k m).symm
      conv_lhs => rw [h5]
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hpow, one_zpow, mul_one]
    rw [map_sub, Pi.sub_apply, sub_eq_zero, hy]
    refine mul_right_cancel₀ hz' ?_
    rw [h3, h4, add_mul, mul_assoc, geom_sum_mul_neg, geom_sum_mul_neg, ← Circle.coe_pow (ζ g) m,
      hpow, Circle.coe_one, sub_self, mul_zero, add_zero]

section Degree

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The coefficient for the trivial group is the degree**, for spaces of the same dimension. -/
theorem degree_eq_complexDegree (h : finrank ℂ V = finrank ℂ W) (F : RadialMap V W) :
    B.degree F = F.complexDegree := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ V = n := ⟨_, rfl⟩
  let a : V ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := isometryOfFinrankEq (by simpa using hn)
  let b : W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := isometryOfFinrankEq (by simpa using h.symm.trans hn)
  let F' : RadialMap (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
    ((RadialMap.ofIsometry (realIsometry b)).comp F).comp
      (RadialMap.ofIsometry (realIsometry a.symm))
  have hF (v : V) : F' (a v) = b (F v) := congrArg (fun x ↦ b (F x)) (a.symm_apply_apply v)
  rw [← B.degree_congr a b F F' hF, ← RadialMap.complexDegree_congr a b F F' hF,
    RadialMap.complexDegree_eq_degree]
  cases n with
  | zero =>
    rw [RadialMap.degree_of_subsingleton]
    have h0 : F' = RadialMap.ofIsometry (realIsometry (.refl ℂ _)) :=
      RadialMap.ext fun x ↦ Subsingleton.elim _ _
    rw [h0]
    exact B.degree_isometry _
  | succ n =>
    let P := RadialMap.pows (Function.update 1 (0 : Fin (n + 1)) F'.degree)
    have hP : P.degree = F'.degree := by
      have h1 := RadialMap.degree_prod_pows (E := EuclideanSpace ℂ (Fin 0))
        (by rw [finrank_zero_of_subsingleton]; exact zero_ne_one) (RadialMap.id _)
        (Function.update 1 (0 : Fin (n + 1)) F'.degree)
      rw [RadialMap.degree_prod_of_subsingleton, RadialMap.degree_id, one_mul,
        Finset.prod_update_of_mem (Finset.mem_univ _)] at h1
      simpa using h1
    have h2 : F'.sphereMap.Homotopic P.sphereMap := by
      let f₀ := ofRadial (ρ := (1 : Unit →* _)) (σ := (1 : Unit →* _)) F' fun _ _ ↦ rfl
      let f₁ := ofRadial (ρ := (1 : Unit →* _)) (σ := (1 : Unit →* _)) P fun _ _ ↦ rfl
      obtain ⟨H, -, h0, h1⟩ := isGHomotopic_of_fixedDegree_eq (fun _ ↦ rfl) (f₀ := f₀) (f₁ := f₁)
        fun K ↦ by
          obtain rfl : K = ⊥ := Subsingleton.elim _ _
          rw [fixedDegree_bot, fixedDegree_bot, degree_eq, degree_eq,
            show radial f₀ = F' from radial_ofRadial _ _, show radial f₁ = P from
            radial_ofRadial _ _, RadialMap.complexDegree_eq_degree,
            RadialMap.complexDegree_eq_degree, hP]
      exact ⟨⟨H, h0, h1⟩⟩
    rw [B.degree_eq_of_homotopic h2]
    exact B.degree_pows _

/-- **The coefficient for the trivial group is zero** if `dim V < dim W`. -/
theorem degree_eq_zero_of_lt (h : finrank ℂ V < finrank ℂ W) (F : RadialMap V W) :
    B.degree F = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ V = n := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, finrank ℂ W = r := ⟨_, rfl⟩
  rw [hn, hr] at h
  let a : V ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := isometryOfFinrankEq (by simpa using hn)
  let b : W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r) := isometryOfFinrankEq (by simpa using hr)
  let F' : RadialMap (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin r)) :=
    ((RadialMap.ofIsometry (realIsometry b)).comp F).comp
      (RadialMap.ofIsometry (realIsometry a.symm))
  have hF (v : V) : F' (a v) = b (F v) := congrArg (fun x ↦ b (F x)) (a.symm_apply_apply v)
  rw [← B.degree_congr a b F F' hF, ← B.degree_coordInclusion h (Fin.castLEEmb h.le)]
  cases n with
  | zero => exact congrArg _ (RadialMap.ext_sphere fun x ↦ absurd (norm_eq_of_mem_sphere x) (by
      rw [Subsingleton.elim (x : EuclideanSpace ℂ (Fin 0)) 0, norm_zero]
      exact zero_ne_one))
  | succ n =>
    have hd (k : ℕ) : finrank ℝ (EuclideanSpace ℂ (Fin k)) = 2 * k := by
      rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    have key (f : C(sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
        sphere (0 : EuclideanSpace ℂ (Fin r)) 1)) : f.Nullhomotopic :=
      nullhomotopic_sphere_of_lt (n := 2 * n + 1) (m := 2 * r - 1) (by omega) (by omega)
        (by rw [hd]; ring) (by rw [hd]; omega) f
    obtain ⟨y, hy⟩ := key F'.sphereMap
    obtain ⟨y', hy'⟩ := key (coordInclusion (Fin.castLEEmb h.le)).sphereMap
    have hpc : PathConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin r)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (Module.lt_rank_of_lt_finrank (by rw [hd]; omega)) _ zero_le_one)
    have hne : Nonempty (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    refine B.degree_eq_of_homotopic (hy.trans (.trans ?_ hy'.symm))
    exact ContinuousMap.homotopic_const_iff.2 (hpc.joined y y')

end Degree

end RadialCoefficients

end UnitaryRep

end TopComb
