module

public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicGroup
public import TopComb.TransformationGroups.TwoOrbitExamples.SingularBundle
public import TopComb.TransformationGroups.KnotSpaceFundamental
public import TopComb.TransformationGroups.UnitaryOverDiskClutching
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
public import PaperLib.AlgebraicTopology.Sphere.HopfClassification

/-!
# `Sp(n)`-spaces over `D⁵` with orbit types `Sp(n)/Sp(n - 1)` and `Sp(n)/Sp(n - 2)`

The quaternionic case of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Example V.5.2 (p. 252), `n = m + 2`. Let `W` be an `Sp(n)`-space over `D⁵` with orbit
type `Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior. The points of its singular
bundle `σ` over `S⁴` with isotropy group `Sp(n - 1)` form a principal `S³`-bundle over `S⁴`. Over
the two closed hemispheres it has sections `a₊`, `a₋`, and `a₋(q) = diag(φ(q), 1, …, 1) a₊(q)` over
the equator `S³`; the class of `φ` in `[S³, S³] = π₃(S³) = ℤ` is its degree.

* `TopComb.DiskFive`, `TopComb.SphereFour`: the unit ball and the unit sphere of `ℍ × ℝ = ℝ⁵`.
* `TopComb.quatDiskOrbitType m`: the orbit structure on `D⁵`.
* `TopComb.QuatSections`, `TopComb.QuatSections.clutching`: sections over the hemispheres and the
  clutching function `φ : S³ → S³`.
* `TopComb.quatClutchingDegree`: the degree of `φ`, independent of the sections.
* `TopComb.quatOverDisk_equivalent_iff`: two such `Sp(n)`-spaces over `D⁵` are equivalent if and
  only if their clutching degrees are equal.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology Quaternion Module unitInterval

namespace TopComb

/-! ### Self-maps of `S³` -/

/-- **The sphere `S³`**, the group of unit quaternions. -/
abbrev QuatSphere : Type := sphere (0 : ℍ[ℝ]) 1

/-- The disk `D⁴`, the closed unit ball of `ℍ`. -/
abbrev QuatBall : Type := closedBall (0 : ℍ[ℝ]) 1

instance : ContractibleSpace QuatBall :=
  (convex_closedBall (0 : ℍ[ℝ]) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

/-- The inclusion `S³ → D⁴`. -/
def quatToBall : C(QuatSphere, QuatBall) :=
  ⟨fun q => ⟨q, sphere_subset_closedBall q.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem two_le_finrank_quaternion : 2 ≤ finrank ℝ ℍ[ℝ] := by
  rw [Quaternion.finrank_eq_four]
  norm_num

instance : PathConnectedSpace QuatSphere := by
  refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← finrank_eq_rank, Quaternion.finrank_eq_four]
  norm_num

/-- A map `S³ → S³` that extends over `D⁴` is homotopic to the constant map `1`. -/
theorem homotopic_one_of_extends (α : C(QuatBall, QuatSphere)) :
    (α.comp quatToBall).Homotopic 1 := by
  obtain ⟨c, hc⟩ := (id_nullhomotopic QuatBall).comp_right α
  rw [ContinuousMap.comp_id] at hc
  refine (hc.comp (.refl quatToBall)).trans ?_
  let γ := (PathConnectedSpace.joined c 1).somePath
  exact ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

/-- Pointwise products of homotopic maps to `S³` are homotopic. -/
theorem homotopic_mul_quatSphere {X : Type*} [TopologicalSpace X] {f f' g g' : C(X, QuatSphere)}
    (hf : f.Homotopic f') (hg : g.Homotopic g') : (f * g).Homotopic (f' * g') :=
  .comp (.refl ⟨fun p : QuatSphere × QuatSphere => p.1 * p.2, continuous_mul⟩) (hf.prodMk hg)

/-! ### The disk `D⁵` -/

/-- **The disk `D⁵`**, the closed unit ball of `ℍ × ℝ = ℝ⁵`. -/
abbrev DiskFive : Type := closedBall (0 : WithLp 2 (ℍ[ℝ] × ℝ)) 1

/-- **The sphere `S⁴`**, the unit sphere of `ℍ × ℝ = ℝ⁵`. -/
abbrev SphereFour : Type := sphere (0 : WithLp 2 (ℍ[ℝ] × ℝ)) 1

theorem finrank_quat_prod_real : finrank ℝ (WithLp 2 (ℍ[ℝ] × ℝ)) = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × ℝ)).finrank_eq, finrank_prod, Quaternion.finrank_eq_four,
    finrank_self]

instance : ConnectedSpace SphereFour := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← finrank_eq_rank, finrank_quat_prod_real]
  norm_num

instance : ContractibleSpace DiskFive :=
  (convex_closedBall (0 : WithLp 2 (ℍ[ℝ] × ℝ)) 1).contractibleSpace ⟨0, by simp⟩

/-- **The collar `(b, s) ↦ (1 - s/4) b` of `S⁴ = ∂D⁵`.** -/
def diskFiveCollar : BoundaryCollar SphereFour DiskFive := closedBallCollar (WithLp 2 (ℍ[ℝ] × ℝ))

theorem diskFiveCollar_bottom (b : SphereFour) :
    ((diskFiveCollar.bottom b : DiskFive) : WithLp 2 (ℍ[ℝ] × ℝ)) = b :=
  closedBallCollar_bottom _ b

theorem mem_range_diskFiveCollar_bottom (x : DiskFive) :
    x ∈ range diskFiveCollar.bottom ↔ ‖(x : WithLp 2 (ℍ[ℝ] × ℝ))‖ = 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [diskFiveCollar_bottom, mem_sphere_zero_iff_norm.1 b.2]
  · exact fun hx => ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, Subtype.ext (diskFiveCollar_bottom _)⟩

/-- `dim (I × S⁴) ≤ 5`. -/
theorem hasCoveringDimLE_unitInterval_prod_sphereFour : HasCoveringDimLE (I × SphereFour) 5 := by
  have h := hasCoveringDimLE_unitSphere (WithLp 2 (ℍ[ℝ] × ℝ))
  rw [finrank_quat_prod_real] at h
  exact ((Homeomorph.prodComm I SphereFour).hasCoveringDimLE _).2
    (h.prod_Icc_of_paracompact (0 : ℝ) 1)

variable (m : ℕ)

open Classical in
/-- **The orbit structure of the quaternionic Example V.5.2**: orbit type `Sp(n)/Sp(n - 1)` over
`S⁴` and `Sp(n)/Sp(n - 2)` over the interior of `D⁵`, `n = m + 2`. -/
def quatDiskOrbitType (x : DiskFive) : OrbitType (QuatUnitary (Fin 2 ⊕ Fin m)) :=
  if ‖(x : WithLp 2 (ℍ[ℝ] × ℝ))‖ = 1 then OrbitType.mk (quatStabOne m)
  else OrbitType.mk (quatStabTwo m)

theorem quatDiskOrbitType_bottom (b : SphereFour) :
    quatDiskOrbitType m (diskFiveCollar.bottom b) = OrbitType.mk (quatStabOne m) := by
  rw [quatDiskOrbitType, ite_eq_left ((mem_range_diskFiveCollar_bottom _).1 ⟨b, rfl⟩)]

theorem quatDiskOrbitType_onI_zero (b : SphereFour) :
    quatDiskOrbitType m (diskFiveCollar.onI (b, 0)) = OrbitType.mk (quatStabOne m) :=
  quatDiskOrbitType_bottom m b

theorem quatDiskOrbitType_of_notMem {x : DiskFive} (hx : x ∉ range diskFiveCollar.bottom) :
    quatDiskOrbitType m x = OrbitType.mk (quatStabTwo m) := by
  rw [quatDiskOrbitType, ite_eq_right fun h => hx ((mem_range_diskFiveCollar_bottom x).2 h)]

variable {m}

/-! ### Hemispheres -/

/-- The height `√(1 - |z|²)` over a point of `D⁴`. -/
def quatHeight (z : ℍ[ℝ]) : ℝ := √(1 - ‖z‖ ^ 2)

theorem quatHeight_sq {z : ℍ[ℝ]} (hz : ‖z‖ ≤ 1) : quatHeight z ^ 2 = 1 - ‖z‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg z])

theorem quatHeight_nonneg (z : ℍ[ℝ]) : 0 ≤ quatHeight z := Real.sqrt_nonneg _

theorem continuous_quatHeight : Continuous quatHeight := by
  unfold quatHeight
  fun_prop

theorem quatHeight_coe (q : QuatSphere) : quatHeight (q : ℍ[ℝ]) = 0 := by
  rw [quatHeight, mem_sphere_zero_iff_norm.1 q.2]
  simp

/-- The point `(z, ε √(1 - |z|²))` of `ℍ × ℝ`. -/
def quatHemiPoint (ε : ℝ) (z : ℍ[ℝ]) : WithLp 2 (ℍ[ℝ] × ℝ) :=
  WithLp.toLp 2 (z, ε * quatHeight z)

theorem norm_quatHemiPoint {ε : ℝ} (hε : ε ^ 2 = 1) {z : ℍ[ℝ]} (hz : ‖z‖ ≤ 1) :
    ‖quatHemiPoint ε z‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (quatHemiPoint ε z)
  change _ = ‖z‖ ^ 2 + ‖ε * quatHeight z‖ ^ 2 at h
  rw [Real.norm_eq_abs, sq_abs, mul_pow, hε, one_mul, quatHeight_sq hz, add_sub_cancel] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- **The closed hemispheres** `D⁴ → S⁴`, `z ↦ (z, ε √(1 - |z|²))` for `ε = ±1`. -/
def quatHemisphere {ε : ℝ} (hε : ε ^ 2 = 1) : C(QuatBall, SphereFour) :=
  ⟨fun z => ⟨quatHemiPoint ε z, mem_sphere_zero_iff_norm.2
    (norm_quatHemiPoint hε (mem_closedBall_zero_iff.1 z.2))⟩, by
    refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 _ _).comp ?_) _
    exact continuous_subtype_val.prodMk
      (continuous_const.mul (continuous_quatHeight.comp continuous_subtype_val))⟩

theorem quatHemisphere_injective {ε : ℝ} (hε : ε ^ 2 = 1) :
    Function.Injective (quatHemisphere hε) := fun _ _ h =>
  Subtype.ext (congrArg (fun x : SphereFour => (x : WithLp 2 (ℍ[ℝ] × ℝ)).fst) h)

theorem isClosedEmbedding_quatHemisphere {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsClosedEmbedding (quatHemisphere hε) :=
  (quatHemisphere hε).continuous.isClosedEmbedding (quatHemisphere_injective hε)

/-- The two hemispheres agree on the equator. -/
theorem quatHemisphere_quatToBall (q : QuatSphere) :
    quatHemisphere hemisphereSign_one (quatToBall q) =
      quatHemisphere hemisphereSign_neg_one (quatToBall q) := by
  refine Subtype.ext ?_
  change quatHemiPoint 1 (q : ℍ[ℝ]) = quatHemiPoint (-1) (q : ℍ[ℝ])
  rw [quatHemiPoint, quatHemiPoint, quatHeight_coe, mul_zero, mul_zero]

/-- Points of both hemispheres lie on the equator. -/
theorem exists_quatSphere_of_hemisphere_eq {z w : QuatBall}
    (h : quatHemisphere hemisphereSign_one z = quatHemisphere hemisphereSign_neg_one w) :
    ∃ q : QuatSphere, quatToBall q = z ∧ z = w := by
  have hzw : z = w :=
    Subtype.ext (congrArg (fun x : SphereFour => (x : WithLp 2 (ℍ[ℝ] × ℝ)).fst) h)
  subst hzw
  have h2 := congrArg (fun x : SphereFour => (x : WithLp 2 (ℍ[ℝ] × ℝ)).snd) h
  change 1 * quatHeight z = -1 * quatHeight z at h2
  have hh : quatHeight z = 0 := by linarith
  have hsq := quatHeight_sq (mem_closedBall_zero_iff.1 z.2)
  rw [hh] at hsq
  have hn : ‖(z : ℍ[ℝ])‖ = 1 := by nlinarith [norm_nonneg (z : ℍ[ℝ])]
  exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hn⟩, rfl, rfl⟩

/-- **The two hemispheres cover `S⁴`.** -/
theorem range_quatHemisphere_union :
    range (quatHemisphere hemisphereSign_one) ∪ range (quatHemisphere hemisphereSign_neg_one) =
      univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx := WithLp.prod_norm_sq_eq_of_L2 (x : WithLp 2 (ℍ[ℝ] × ℝ))
  rw [mem_sphere_zero_iff_norm.1 x.2, Real.norm_eq_abs, sq_abs, one_pow] at hx
  have hz : ‖x.1.fst‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _)]
    nlinarith [sq_nonneg x.1.snd]
  have hheight : quatHeight x.1.fst = |x.1.snd| := by
    rw [quatHeight, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  have key {ε : ℝ} (hε : ε ^ 2 = 1) (he : ε * |x.1.snd| = x.1.snd) :
      quatHemisphere hε ⟨x.1.fst, mem_closedBall_zero_iff.2 hz⟩ = x := by
    refine Subtype.ext ?_
    change WithLp.toLp 2 (x.1.fst, ε * quatHeight x.1.fst) = x.1
    rw [hheight, he]
    rfl
  rcases le_total 0 x.1.snd with h | h
  · exact Or.inl ⟨_, key hemisphereSign_one (by rw [abs_of_nonneg h, one_mul])⟩
  · exact Or.inr ⟨_, key hemisphereSign_neg_one (by rw [abs_of_nonpos h]; ring)⟩

/-! ### Quaternion coordinates -/

section Coord

variable {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
  [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) F] [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) F]
  [T2Space F]

/-- Two families of points with isotropy group `Sp(n - 1)`, pointwise in one orbit. -/
def IsQuatRelated (a b : Y → F) : Prop :=
  ∀ y, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a y) = quatStabOne m ∧
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (b y) = quatStabOne m ∧
      b y ∈ orbit (QuatUnitary (Fin 2 ⊕ Fin m)) (a y)

/-- **The quaternion coordinate** of `b` relative to `a`: the continuous function `q : Y → S³` with
`diag(q(y), 1, …, 1) a(y) = b(y)`. -/
def quatCoord (a b : C(Y, F)) (h : IsQuatRelated (m := m) a b) : C(Y, QuatSphere) where
  toFun y := (existsUnique_quatU_smul (h y).1 (h y).2.1 (h y).2.2).exists.choose
  continuous_toFun := by
    refine continuous_of_isClosed_graph ?_
    have : Function.graph (fun y => (existsUnique_quatU_smul (h y).1 (h y).2.1
        (h y).2.2).exists.choose) =
        {q : Y × QuatSphere | quatU (m := m) q.2 • a q.1 = b q.1} := by
      ext ⟨y, z⟩
      change _ = z ↔ _
      have hu := existsUnique_quatU_smul (h y).1 (h y).2.1 (h y).2.2
      exact ⟨fun e => e ▸ hu.exists.choose_spec, fun e => (hu.unique e
        hu.exists.choose_spec).symm⟩
    rw [this]
    exact isClosed_eq ((continuous_quatU.comp continuous_snd).smul
      (a.continuous.comp continuous_fst)) (b.continuous.comp continuous_fst)

theorem quatCoord_smul (a b : C(Y, F)) (h : IsQuatRelated (m := m) a b) (y : Y) :
    quatU (m := m) (quatCoord a b h y) • a y = b y :=
  (existsUnique_quatU_smul (h y).1 (h y).2.1 (h y).2.2).exists.choose_spec

theorem quatCoord_eq_iff (a b : C(Y, F)) (h : IsQuatRelated (m := m) a b) (y : Y)
    (z : QuatSphere) : quatCoord a b h y = z ↔ quatU (m := m) z • a y = b y :=
  ⟨fun e => e ▸ quatCoord_smul a b h y, fun e =>
    ((existsUnique_quatU_smul (h y).1 (h y).2.1 (h y).2.2).unique (quatCoord_smul a b h y) e)⟩

end Coord

/-! ### Sections over the hemispheres and the clutching function -/

variable {F F' : Type*} [TopologicalSpace F] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) F]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) F] [T2Space F] [TopologicalSpace F']
  [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) F'] [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) F']
  [T2Space F'] {τ : SphereFour → OrbitType (QuatUnitary (Fin 2 ⊕ Fin m))}

/-- **Sections over the hemispheres**: maps `a₊, a₋ : D⁴ → σ` over the upper and lower closed
hemispheres of `S⁴`, with isotropy group `Sp(n - 1)`. -/
structure QuatSections (s : SpaceOver τ F) where
  /-- The section over the upper hemisphere. -/
  up : C(QuatBall, F)
  /-- The section over the lower hemisphere. -/
  down : C(QuatBall, F)
  proj_up : ∀ z, s.proj (up z) = quatHemisphere hemisphereSign_one z
  proj_down : ∀ z, s.proj (down z) = quatHemisphere hemisphereSign_neg_one z
  stabilizer_up : ∀ z, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (up z) = quatStabOne m
  stabilizer_down : ∀ z, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (down z) = quatStabOne m

theorem nonempty_quatSections (s : SpaceOver τ F) (hτ : ∀ b, τ b = OrbitType.mk (quatStabOne m)) :
    Nonempty (QuatSections s) := by
  have key {ε : ℝ} (hε : ε ^ 2 = 1) : ∃ a : C(QuatBall, F), ∀ z,
      s.proj (a z) = quatHemisphere hε z ∧
        stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a z) = quatStabOne m := by
    have hk := (isClosedEmbedding_quatHemisphere hε).isEmbedding
    obtain ⟨r, hr⟩ := SpaceOver.exists_section_of_contractibleSpace
      (isFiniteDimRealLieGroup_quatUnitary _) HereditarilyParacompact.of_metrizableSpace
      (s.restrictAlong hk) (fun z => hτ _)
    refine ⟨⟨fun z => (r z : F), continuous_subtype_val.comp r.continuous⟩, fun z => ⟨?_, ?_⟩⟩
    · change s.proj (r z : F) = _
      rw [← s.apply_restrictAlong_proj hk, (hr z).1]
    · change stabilizer _ (r z : F) = _
      rw [← SubMulAction.stabilizer_of_subMul, (hr z).2]
  obtain ⟨a, ha⟩ := key hemisphereSign_one
  obtain ⟨b, hb⟩ := key hemisphereSign_neg_one
  exact ⟨⟨a, b, fun z => (ha z).1, fun z => (hb z).1, fun z => (ha z).2, fun z => (hb z).2⟩⟩

namespace QuatSections

variable {s : SpaceOver τ F} (c : QuatSections s)

omit [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) F] [T2Space F] in
theorem isQuatRelated :
    IsQuatRelated (m := m) (c.up.comp quatToBall) (c.down.comp quatToBall) := fun z =>
  ⟨c.stabilizer_up _, c.stabilizer_down _, s.mem_orbit_of_proj_eq (by
    change s.proj (c.up (quatToBall z)) = s.proj (c.down (quatToBall z))
    rw [c.proj_up, c.proj_down, quatHemisphere_quatToBall])⟩

/-- **The clutching function** `φ : S³ → S³`, `a₋(q) = diag(φ(q), 1, …, 1) a₊(q)` on the
equator. -/
def clutching : C(QuatSphere, QuatSphere) :=
  quatCoord _ _ c.isQuatRelated

theorem clutching_smul (q : QuatSphere) :
    quatU (m := m) (c.clutching q) • c.up (quatToBall q) = c.down (quatToBall q) :=
  quatCoord_smul _ _ c.isQuatRelated q

theorem clutching_eq_iff (q u : QuatSphere) :
    c.clutching q = u ↔ quatU (m := m) u • c.up (quatToBall q) = c.down (quatToBall q) :=
  quatCoord_eq_iff _ _ c.isQuatRelated q u

/-- **The clutching functions of two pairs of sections are homotopic**: `φ' = β φ α⁻¹` with maps
`α, β` that extend over `D⁴`. -/
theorem homotopic_clutching (c' : QuatSections s) : c'.clutching.Homotopic c.clutching := by
  have hup : IsQuatRelated (m := m) c.up c'.up := fun z =>
    ⟨c.stabilizer_up z, c'.stabilizer_up z,
      s.mem_orbit_of_proj_eq (by rw [c.proj_up, c'.proj_up])⟩
  have hdown : IsQuatRelated (m := m) c.down c'.down := fun z =>
    ⟨c.stabilizer_down z, c'.stabilizer_down z,
      s.mem_orbit_of_proj_eq (by rw [c.proj_down, c'.proj_down])⟩
  set α := quatCoord c.up c'.up hup
  set β := quatCoord c.down c'.down hdown
  have key : c'.clutching = β.comp quatToBall * c.clutching * α⁻¹.comp quatToBall := by
    ext1 z
    rw [clutching_eq_iff]
    simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.inv_apply,
      map_mul, map_inv, mul_smul]
    rw [← quatCoord_smul c.up c'.up hup, inv_smul_smul, clutching_smul, quatCoord_smul]
  have h := homotopic_mul_quatSphere (homotopic_mul_quatSphere (homotopic_one_of_extends β)
    (.refl c.clutching)) (homotopic_one_of_extends α⁻¹)
  rwa [← key, one_mul, mul_one] at h

/-- Sections transported along an equivalence. -/
def map {s' : SpaceOver τ F'} (θ : EquivariantHomeomorph (QuatUnitary (Fin 2 ⊕ Fin m)) F F')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) : QuatSections s' where
  up := ⟨fun z => θ (c.up z), θ.continuous.comp c.up.continuous⟩
  down := ⟨fun z => θ (c.down z), θ.continuous.comp c.down.continuous⟩
  proj_up z := (hθ _).trans (c.proj_up z)
  proj_down z := (hθ _).trans (c.proj_down z)
  stabilizer_up z := (stabilizer_equivariantHomeomorph θ _).trans (c.stabilizer_up z)
  stabilizer_down z := (stabilizer_equivariantHomeomorph θ _).trans (c.stabilizer_down z)

theorem clutching_map {s' : SpaceOver τ F'}
    (θ : EquivariantHomeomorph (QuatUnitary (Fin 2 ⊕ Fin m)) F F')
    (hθ : ∀ w, s'.proj (θ w) = s.proj w) : (c.map θ hθ).clutching = c.clutching := by
  ext1 z
  rw [clutching_eq_iff]
  change quatU _ • θ (c.up _) = θ (c.down _)
  rw [← θ.map_smul, c.clutching_smul]

end QuatSections

/-- **The class of the singular bundle in `π₃(S³) = ℤ`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 252)): for an `Sp(n)`-space `σ` over `S⁴` with orbit type
`Sp(n)/Sp(n - 1)`, the degree of the clutching function of the principal `S³`-bundle of the points
with isotropy group `Sp(n - 1)`, for any sections over the hemispheres. -/
def quatClutchingDegree (s : SpaceOver τ F) (hτ : ∀ b, τ b = OrbitType.mk (quatStabOne m)) : ℤ :=
  (Classical.choice (nonempty_quatSections s hτ)).clutching.sphereDegree

theorem quatClutchingDegree_eq {s : SpaceOver τ F} (hτ : ∀ b, τ b = OrbitType.mk (quatStabOne m))
    (c : QuatSections s) : quatClutchingDegree s hτ = c.clutching.sphereDegree :=
  (c.homotopic_clutching _).sphereDegree_eq

/-- **Equivalent spaces have the same clutching degree.** -/
theorem quatClutchingDegree_eq_of_equivalent {s : SpaceOver τ F} {s' : SpaceOver τ F'}
    (hτ : ∀ b, τ b = OrbitType.mk (quatStabOne m)) (h : s.Equivalent s') :
    quatClutchingDegree s hτ = quatClutchingDegree s' hτ := by
  obtain ⟨θ, hθ⟩ := h
  let c := Classical.choice (nonempty_quatSections s hτ)
  rw [quatClutchingDegree_eq hτ c, quatClutchingDegree_eq hτ (c.map θ hθ), c.clutching_map]

omit [T2Space F'] in
/-- The equivariant map `g a(z) ↦ g a'(z)` over a hemisphere, for sections with isotropy group
`Sp(n - 1)`. -/
theorem exists_equivariantMap_quatHemisphere (s : SpaceOver τ F) (s' : SpaceOver τ F') {ε : ℝ}
    (hε : ε ^ 2 = 1) (a : C(QuatBall, F)) (a' : C(QuatBall, F'))
    (ha : ∀ z, s.proj (a z) = quatHemisphere hε z ∧
      stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a z) = quatStabOne m)
    (ha' : ∀ z, s'.proj (a' z) = quatHemisphere hε z ∧
      stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a' z) = quatStabOne m) :
    ∃ f : EquivariantMap (QuatUnitary (Fin 2 ⊕ Fin m)) (s.part (range (quatHemisphere hε))) F',
      (∀ w, s'.proj (f w) = s.proj w) ∧
      ∀ (w : s.part (range (quatHemisphere hε))) (g : QuatUnitary (Fin 2 ⊕ Fin m)) (z : QuatBall),
        (w : F) = g • a z → f w = g • a' z := by
  have hS : ∀ w ∈ s.part (range (quatHemisphere hε)),
      ∃ (g : QuatUnitary (Fin 2 ⊕ Fin m)) (z : QuatBall), w = g • a z := fun w hw => by
    obtain ⟨z, hz⟩ := hw
    obtain ⟨g, hg⟩ := s.mem_orbit_of_proj_eq (w := a z) (w' := w) (by rw [(ha z).1, hz])
    exact ⟨g, z, hg.symm⟩
  obtain ⟨f, hf⟩ := exists_equivariantMap_of_sections (s.part (range (quatHemisphere hε))) a a'
    (fun z => ⟨z, (ha z).1.symm⟩) hS fun g g' z z' h => by
      have hzz : z = z' := quatHemisphere_injective hε (by
        have := congrArg s.proj h
        rwa [s.proj_smul, s.proj_smul, (ha z).1, (ha z').1] at this)
      subst hzz
      exact smul_eq_smul_of_stabilizer_le ((ha z).2.trans (ha' z).2.symm).le h
  refine ⟨f, fun w => ?_, hf⟩
  obtain ⟨g, z, hw⟩ := hS w w.2
  rw [hf w g z hw, s'.proj_smul, hw, s.proj_smul, (ha z).1, (ha' z).1]

/-- **Spaces with equal clutching degrees are equivalent.** -/
theorem equivalent_of_quatClutchingDegree_eq {s : SpaceOver τ F} {s' : SpaceOver τ F'}
    (hτ : ∀ b, τ b = OrbitType.mk (quatStabOne m))
    (h : quatClutchingDegree s hτ = quatClutchingDegree s' hτ) : s.Equivalent s' := by
  let c := Classical.choice (nonempty_quatSections s hτ)
  let c' := Classical.choice (nonempty_quatSections s' hτ)
  have hψ : (c'.clutching * c.clutching⁻¹).Nullhomotopic := by
    refine ⟨1, ?_⟩
    have h1 := homotopic_mul_quatSphere ((ContinuousMap.homotopic_iff_sphereDegree_eq
      two_le_finrank_quaternion).2 h.symm) (.refl c.clutching⁻¹)
    rwa [mul_inv_cancel] at h1
  obtain ⟨α, hα'⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1 hψ
  have hα (u) : α (quatToBall u) = c'.clutching u * (c.clutching u)⁻¹ := hα' u
  let d : C(QuatBall, F') := ⟨fun z => quatU (m := m) (α z)⁻¹ • c'.down z,
    ((continuous_quatU.comp (α.continuous.inv)).smul c'.down.continuous)⟩
  have hd : ∀ z, s'.proj (d z) = quatHemisphere hemisphereSign_neg_one z ∧
      stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (d z) = quatStabOne m := fun z =>
    ⟨(s'.proj_smul _ _).trans (c'.proj_down z), stabilizer_quatU_smul (c'.stabilizer_down z) _⟩
  have hdz : ∀ u : QuatSphere, d (quatToBall u) =
      quatU (m := m) (c.clutching u) • c'.up (quatToBall u) := fun u => by
    change quatU (m := m) (α _)⁻¹ • c'.down _ = _
    rw [← c'.clutching_smul, hα, smul_smul, ← map_mul quatU]
    congr 2
    group
  obtain ⟨f₁, hf₁, hf₁'⟩ := exists_equivariantMap_quatHemisphere s s' hemisphereSign_one c.up
    c'.up (fun z => ⟨c.proj_up z, c.stabilizer_up z⟩)
    (fun z => ⟨c'.proj_up z, c'.stabilizer_up z⟩)
  obtain ⟨f₂, hf₂, hf₂'⟩ := exists_equivariantMap_quatHemisphere s s' hemisphereSign_neg_one
    c.down d (fun z => ⟨c.proj_down z, c.stabilizer_down z⟩) hd
  refine SpaceOver.equivalent_of_closed_cover s s'
    (isClosedEmbedding_quatHemisphere hemisphereSign_one).isClosed_range
    (isClosedEmbedding_quatHemisphere hemisphereSign_neg_one).isClosed_range
    range_quatHemisphere_union f₁ f₂ hf₁ hf₂ fun w hw₁ hw₂ => ?_
  obtain ⟨z, hz⟩ := hw₁
  obtain ⟨z', hz'⟩ := hw₂
  obtain ⟨u, rfl, rfl⟩ := exists_quatSphere_of_hemisphere_eq (hz.trans hz'.symm)
  obtain ⟨g, hg⟩ := s.mem_orbit_of_proj_eq (w := c.up (quatToBall u)) (w' := w)
    (by rw [c.proj_up, hz])
  obtain ⟨g', hg'⟩ := s.mem_orbit_of_proj_eq (w := c.down (quatToBall u)) (w' := w)
    (by rw [c.proj_down, hz'])
  rw [hf₁' _ g _ hg.symm, hf₂' _ g' _ hg'.symm, hdz, smul_smul]
  refine smul_eq_smul_of_stabilizer_le (x := c.up (quatToBall u))
    ((c.stabilizer_up (quatToBall u)).trans (c'.stabilizer_up (quatToBall u)).symm).le ?_
  rw [← smul_smul, c.clutching_smul]
  exact hg.trans hg'.symm

/-- **`Sp(n)`-spaces over `S⁴` with orbit type `Sp(n)/Sp(n - 1)` are classified by their class in
`π₃(S³) = ℤ`** (Bredon, *Introduction to Compact Transformation Groups*, p. 252). -/
theorem equivalent_iff_quatClutchingDegree_eq {s : SpaceOver τ F} {s' : SpaceOver τ F'}
    (hτ : ∀ b, τ b = OrbitType.mk (quatStabOne m)) :
    s.Equivalent s' ↔ quatClutchingDegree s hτ = quatClutchingDegree s' hτ :=
  ⟨quatClutchingDegree_eq_of_equivalent hτ, equivalent_of_quatClutchingDegree_eq hτ⟩

/-! ### Classification over `D⁵` -/

variable {W W' : Type*} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] [T2Space W] [TopologicalSpace W']
  [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W'] [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W']
  [T2Space W']

/-- **The class in `π₃(S³) = ℤ` of an `Sp(n)`-space over `D⁵`**: the clutching degree of its
singular bundle over `S⁴`. -/
abbrev quatClass (s : SpaceOver (quatDiskOrbitType m) W) : ℤ :=
  quatClutchingDegree (s.singularPart diskFiveCollar) (quatDiskOrbitType_onI_zero m)

/-- **Example V.5.2 for `Sp(n)`, classification** (Bredon, *Introduction to Compact Transformation
Groups*, p. 252). Let `n = m + 2`. Two Hausdorff `Sp(n)`-spaces over `D⁵` with orbit type
`Sp(n)/Sp(n - 1)` over `S⁴` and `Sp(n)/Sp(n - 2)` over the interior are equivalent if and only if
their singular bundles have the same class in `π₃(S³) = ℤ`. -/
theorem quatOverDisk_equivalent_iff (s : SpaceOver (quatDiskOrbitType m) W)
    (s' : SpaceOver (quatDiskOrbitType m) W') : s.Equivalent s' ↔ quatClass s = quatClass s' := by
  obtain ⟨e⟩ := exists_quatFixedHomeomorph (m := m)
  rw [quatClass, quatClass, ← equivalent_iff_quatClutchingDegree_eq]
  exact equivalent_iff_singularPart_equivalent (isFiniteDimRealLieGroup_quatUnitary _)
    isClosed_quatStabTwo HereditarilyParacompact.of_metrizableSpace
    HereditarilyParacompact.of_metrizableSpace (quatDiskOrbitType_bottom m)
    (fun _ => quatDiskOrbitType_of_notMem m) hasCoveringDimLE_unitInterval_prod_sphereFour
    (isEuclideanNeighborhoodRetract_sphere _ (by rw [finrank_quat_pair]; norm_num))
    (isConnBelow_sphere_of_finrank (by rw [finrank_quat_pair]; norm_num)) e s s'

end TopComb
