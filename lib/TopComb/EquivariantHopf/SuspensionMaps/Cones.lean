module

public import TopComb.EquivariantHopf.SuspensionMaps.Unreduced
public import TopComb.GCW.HopfTheorem.MapDegree
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration

/-!
# The fixed sets of an unreduced suspension

Let `X` be a `G`-space and `H` a subgroup of `G`. The fixed set `(σX)^H` is covered by two open
cones over `X^H`, with intersection homotopy equivalent to `X^H`. T. tom Dieck, *Transformation
Groups*, p. 129.

* `TopComb.GUSuspension.fixedSuspensionIso`: the suspension isomorphism
  `Hᵏ(X^H; ℤ) ≅ Hᵏ⁺¹((σX)^H; ℤ)` for `k ≥ 1`, and its naturality
  `TopComb.GUSuspension.fixedSuspensionIso_natural`.
* `TopComb.GUSuspension.simplyConnected_fixedPoints`: if `X^H` is path connected, `(σX)^H` is simply
  connected.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

/-- A loop in a simply connected open set `V` with a second simply connected open set `W`, such that
`V ∪ W` is the whole space and `W ∩ V` is path connected, is null-homotopic. -/
theorem homotopic_refl_of_open_union {S : Type*} [TopologicalSpace S] {V W : Set S}
    (hVo : IsOpen V) (hWo : IsOpen W) (hVW : V ∪ W = univ) (hV : IsSimplyConnected V)
    (hW : IsSimplyConnected W) (h : IsPathConnected (W ∩ V)) {a : S} (ha : a ∈ V)
    (γ : Path a a) : γ.Homotopic (Path.refl a) := by
  obtain ⟨δ, hδ, hγ⟩ := γ.exists_range_subset_homotopic (V := V) (W := fun _ : Unit ↦ W)
    (fun y ↦ ((hVW.ge (mem_univ y)).imp (hVo.mem_nhds ·) fun hy ↦ ⟨(), hWo.mem_nhds hy⟩))
    (fun _ ↦ hW) (fun _ ↦ h) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) ha ha
  obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hV).2 a δ
    fun t ↦ hδ ⟨t, rfl⟩
  exact hγ.trans ⟨F⟩

/-- A space which is the union of two simply connected open subsets with path connected
intersection is simply connected. -/
theorem simplyConnectedSpace_of_open_union {S : Type*} [TopologicalSpace S] {V W : Set S}
    (hVo : IsOpen V) (hWo : IsOpen W) (hVW : V ∪ W = univ) (hV : IsSimplyConnected V)
    (hW : IsSimplyConnected W) (h : IsPathConnected (W ∩ V)) : SimplyConnectedSpace S := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · rw [pathConnectedSpace_iff_univ, ← hVW]
    refine hV.isPathConnected.union hW.isPathConnected ?_
    rw [inter_comm]
    exact h.nonempty
  · intro a γ
    rcases hVW.ge (mem_univ a) with ha | ha
    · exact homotopic_refl_of_open_union hVo hWo hVW hV hW h ha γ
    · exact homotopic_refl_of_open_union hWo hVo ((union_comm _ _).trans hVW) hW hV
        (inter_comm W V ▸ h) ha γ

namespace GUSuspension

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X]

/-! ### Changing the height -/

/-- The homotopy `[t, x] ↦ [θ(s, t), x]` of `σX`, for a function `θ` which fixes the end points of
the interval. -/
def changeHeight (θ : C(I × I, I)) (h0 : ∀ s, θ (s, 0) = 0) (h1 : ∀ s, θ (s, 1) = 1) :
    C(I × GUSuspension X, GUSuspension X) :=
  lift₂ ⟨fun p ↦ mk (θ (p.1, p.2.1)) p.2.2, by fun_prop⟩ (fun b ↦ .const _ (pole X b))
    (fun s x ↦ (congrArg (mk · x) (h0 s)).trans (mk_zero x))
    fun s x ↦ (congrArg (mk · x) (h1 s)).trans (mk_one x)

theorem height_changeHeight (θ : C(I × I, I)) (h0 h1) (s : I) (z : GUSuspension X) :
    height (changeHeight θ h0 h1 (s, z)) = θ (s, height z) := by
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
  · rfl
  · cases b
    · exact (h0 s).symm
    · exact (h1 s).symm

theorem changeHeight_of_eq (θ : C(I × I, I)) (h0 h1) (s : I) (z : GUSuspension X)
    (h : θ (s, height z) = height z) : changeHeight θ h0 h1 (s, z) = z := by
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
  · exact congrArg (mk · x) h
  · rfl

theorem changeHeight_smul [MulAction G X] (θ : C(I × I, I)) (h0 h1) (s : I) (g : G)
    (z : GUSuspension X) :
    changeHeight θ h0 h1 (s, g • z) = g • changeHeight θ h0 h1 (s, z) := by
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl

/-- The function `max((1 - s) t, 3 t - 2)`. -/
def lowerHeight : C(I × I, I) where
  toFun p := ⟨max ((1 - (p.1 : ℝ)) * p.2) (3 * p.2 - 2), by
    obtain ⟨⟨s, h0, h1⟩, ⟨t, h2, h3⟩⟩ := p
    refine ⟨le_max_of_le_left (mul_nonneg (sub_nonneg.2 h1) h2), max_le ?_ ?_⟩
    · change (1 - s) * t ≤ 1
      nlinarith
    · change 3 * t - 2 ≤ 1
      linarith⟩
  continuous_toFun := by fun_prop

/-- The function `min(1 - (1 - s) (1 - t), 3 t)`. -/
def upperHeight : C(I × I, I) where
  toFun p := ⟨min (1 - (1 - (p.1 : ℝ)) * (1 - p.2)) (3 * p.2), by
    obtain ⟨⟨s, h0, h1⟩, ⟨t, h2, h3⟩⟩ := p
    refine ⟨le_min ?_ ?_, min_le_of_left_le ?_⟩
    · change 0 ≤ 1 - (1 - s) * (1 - t)
      nlinarith
    · change 0 ≤ 3 * t
      linarith
    · change 1 - (1 - s) * (1 - t) ≤ 1
      nlinarith⟩
  continuous_toFun := by fun_prop

theorem lowerHeight_zero (s : I) : lowerHeight (s, 0) = 0 :=
  Subtype.ext (by simp [lowerHeight])

theorem lowerHeight_one (s : I) : lowerHeight (s, 1) = 1 :=
  Subtype.ext (by
    change max ((1 - (s : ℝ)) * 1) (3 * 1 - 2) = 1
    rw [max_eq_right (by linarith [s.2.1])]
    norm_num)

theorem upperHeight_zero (s : I) : upperHeight (s, 0) = 0 :=
  Subtype.ext (by
    change min (1 - (1 - (s : ℝ)) * (1 - 0)) (3 * 0) = 0
    rw [min_eq_right (by linarith [s.2.1])]
    norm_num)

theorem upperHeight_one (s : I) : upperHeight (s, 1) = 1 :=
  Subtype.ext (by
    change min (1 - (1 - (s : ℝ)) * (1 - 1)) (3 * 1) = 1
    norm_num)

theorem lowerHeight_start (t : I) : lowerHeight (0, t) = t :=
  Subtype.ext (by
    change max ((1 - (0 : ℝ)) * t) (3 * t - 2) = t
    rw [max_eq_left (by linarith [t.2.2])]
    ring)

theorem upperHeight_start (t : I) : upperHeight (0, t) = t :=
  Subtype.ext (by
    change min (1 - (1 - (0 : ℝ)) * (1 - t)) (3 * t) = t
    rw [min_eq_left (by linarith [t.2.1])]
    ring)

theorem lowerHeight_lt {s t : I} (h : (t : ℝ) < 2 / 3) : (lowerHeight (s, t) : ℝ) < 2 / 3 := by
  change max ((1 - (s : ℝ)) * t) (3 * t - 2) < 2 / 3
  exact max_lt (by nlinarith [s.2.1, s.2.2, t.2.1]) (by linarith)

theorem lt_upperHeight {s t : I} (h : (1 : ℝ) / 3 < t) : (1 : ℝ) / 3 < upperHeight (s, t) := by
  change (1 : ℝ) / 3 < min (1 - (1 - (s : ℝ)) * (1 - t)) (3 * t)
  exact lt_min (by nlinarith [s.2.1, s.2.2, t.2.2]) (by linarith)

theorem lowerHeight_end {t : I} (h : (t : ℝ) < 2 / 3) : lowerHeight (1, t) = 0 :=
  Subtype.ext (by
    change max ((1 - (1 : ℝ)) * t) (3 * t - 2) = 0
    rw [max_eq_left (by linarith)]
    ring)

theorem upperHeight_end {t : I} (h : (1 : ℝ) / 3 < t) : upperHeight (1, t) = 1 :=
  Subtype.ext (by
    change min (1 - (1 - (1 : ℝ)) * (1 - t)) (3 * t) = 1
    rw [min_eq_left (by linarith)]
    ring)

/-! ### The coordinate on the open cylinder -/

/-- The points of `σX` outside the poles. -/
abbrev cylinderPart (X : Type) [TopologicalSpace X] : Set (GUSuspension X) :=
  {z | height z ≠ 0 ∧ height z ≠ 1}

theorem isClosed_suspensionEnds : IsClosed (suspensionEnds X) := by
  have h : suspensionEnds X = (fun p : GCyl X ↦ (GCyl.homeomorphProd p).1) ⁻¹' {0, 1} := rfl
  rw [h]
  exact (toFinite _).isClosed.preimage (continuous_fst.comp GCyl.homeomorphProd.continuous)

/-- The coordinate `x` of a point `[t, x]` outside the poles. -/
theorem exists_coordinate : ∃ c : C(cylinderPart X, X), ∀ z, mk (height z.1) (c z) = z.1 := by
  have he := AdjunctionSpace.isOpenEmbedding_inl_compl (f := suspensionEndsMap X)
    (isClosed_suspensionEnds (X := X))
  have hr (z : cylinderPart X) : z.1 ∈ range fun x : ((suspensionEnds X)ᶜ : Set (GCyl X)) ↦
      (AdjunctionSpace.inl (x : GCyl X) :
        AdjunctionSpace (suspensionEnds X) (suspensionEndsMap X)) := by
    obtain ⟨z, h0, h1⟩ := z
    rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨⟨(t, x), not_or.2 ⟨h0, h1⟩⟩, rfl⟩
    · cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
  let e := he.isEmbedding.toHomeomorph
  refine ⟨⟨fun z ↦ (GCyl.homeomorphProd (e.symm ⟨z.1, hr z⟩).1).2, ?_⟩, fun z ↦ ?_⟩
  · exact continuous_snd.comp (GCyl.homeomorphProd.continuous.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val hr))))
  · have h : mk (e.symm ⟨z.1, hr z⟩).1.1 (e.symm ⟨z.1, hr z⟩).1.2 = z.1 :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z.1, hr z⟩)
    have h' : (e.symm ⟨z.1, hr z⟩).1.1 = height z.1 := congrArg height h
    rw [← h']
    exact h

/-- The coordinate `x` of a point `[t, x]` outside the poles, as a continuous map. -/
def coordinate (X : Type) [TopologicalSpace X] : C(cylinderPart X, X) :=
  exists_coordinate.choose

theorem mk_coordinate (z : cylinderPart X) : mk (height z.1) (coordinate X z) = z.1 :=
  exists_coordinate.choose_spec z

theorem coordinate_eq {t : I} {x : X} (h : mk t x ∈ cylinderPart X) :
    coordinate X ⟨mk t x, h⟩ = x :=
  ((mk_eq_mk_iff h.1 h.2).1 (mk_coordinate ⟨mk t x, h⟩)).2

/-! ### The cones in a fixed set -/

variable [MulAction G X] (H : Subgroup G)

omit [TopologicalSpace X] in
theorem mk_mem_fixedPoints (t : I) (x : MulAction.fixedPoints H X) :
    mk t (x : X) ∈ MulAction.fixedPoints H (GUSuspension X) :=
  fun h ↦ congrArg (mk t) (x.2 h)

theorem coordinate_mem_fixedPoints {z : GUSuspension X}
    (hz : z ∈ MulAction.fixedPoints H (GUSuspension X)) (h : z ∈ cylinderPart X) :
    coordinate X ⟨z, h⟩ ∈ MulAction.fixedPoints H X := by
  intro g
  have h1 := mk_coordinate ⟨z, h⟩
  have h2 : mk (height z) ((g : G) • coordinate X ⟨z, h⟩) = mk (height z) (coordinate X ⟨z, h⟩) :=
    (congrArg ((g : G) • ·) h1).trans ((hz g).trans h1.symm)
  exact ((mk_eq_mk_iff h.1 h.2).1 h2).2

variable (X)

/-- The open lower cone in `(σX)^H`. -/
def lowerCone : Set (MulAction.fixedPoints H (GUSuspension X)) :=
  {z | (height z.1 : ℝ) < 2 / 3}

/-- The open upper cone in `(σX)^H`. -/
def upperCone : Set (MulAction.fixedPoints H (GUSuspension X)) :=
  {z | (1 : ℝ) / 3 < height z.1}

theorem isOpen_lowerCone : IsOpen (lowerCone X H) :=
  isOpen_lt (by fun_prop) continuous_const

theorem isOpen_upperCone : IsOpen (upperCone X H) :=
  isOpen_lt continuous_const (by fun_prop)

theorem lowerCone_union_upperCone : lowerCone X H ∪ upperCone X H = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  rcases lt_or_ge (height z.1 : ℝ) (2 / 3) with h | h
  · exact .inl h
  · exact .inr (show (1 : ℝ) / 3 < height z.1 by linarith)

theorem changeHeight_mem_fixedPoints (θ : C(I × I, I)) (h0 h1) (s : I) {z : GUSuspension X}
    (hz : z ∈ MulAction.fixedPoints H (GUSuspension X)) :
    changeHeight θ h0 h1 (s, z) ∈ MulAction.fixedPoints H (GUSuspension X) := fun h ↦
  (changeHeight_smul θ h0 h1 s (h : G) z).symm.trans
    (congrArg (fun z ↦ changeHeight θ h0 h1 (s, z)) (hz h))

instance : ContractibleSpace (lowerCone X H) := by
  rw [contractible_iff_id_nullhomotopic]
  let R := changeHeight (X := X) lowerHeight lowerHeight_zero lowerHeight_one
  refine ⟨⟨⟨pole X false, fun _ ↦ rfl⟩, by
    change ((0 : I) : ℝ) < 2 / 3
    norm_num⟩, ⟨⟨⟨fun p ↦
      ⟨⟨R (p.1, p.2.1.1), changeHeight_mem_fixedPoints X H _ _ _ _ p.2.1.2⟩, ?_⟩, ?_⟩,
      fun z ↦ ?_, fun z ↦ ?_⟩⟩⟩
  · change (height (R (p.1, p.2.1.1)) : ℝ) < 2 / 3
    rw [height_changeHeight]
    exact lowerHeight_lt p.2.2
  · fun_prop
  · exact Subtype.ext (Subtype.ext (changeHeight_of_eq _ _ _ _ _ (lowerHeight_start _)))
  · refine Subtype.ext (Subtype.ext (height_eq_zero_iff.1 ?_))
    exact (height_changeHeight _ _ _ _ _).trans (lowerHeight_end z.2)

instance : ContractibleSpace (upperCone X H) := by
  rw [contractible_iff_id_nullhomotopic]
  let R := changeHeight (X := X) upperHeight upperHeight_zero upperHeight_one
  refine ⟨⟨⟨pole X true, fun _ ↦ rfl⟩, by
    change (1 : ℝ) / 3 < ((1 : I) : ℝ)
    norm_num⟩, ⟨⟨⟨fun p ↦
      ⟨⟨R (p.1, p.2.1.1), changeHeight_mem_fixedPoints X H _ _ _ _ p.2.1.2⟩, ?_⟩, ?_⟩,
      fun z ↦ ?_, fun z ↦ ?_⟩⟩⟩
  · change (1 : ℝ) / 3 < height (R (p.1, p.2.1.1))
    rw [height_changeHeight]
    exact lt_upperHeight p.2.2
  · fun_prop
  · exact Subtype.ext (Subtype.ext (changeHeight_of_eq _ _ _ _ _ (upperHeight_start _)))
  · refine Subtype.ext (Subtype.ext (height_eq_one_iff.1 ?_))
    exact (height_changeHeight _ _ _ _ _).trans (upperHeight_end z.2)

theorem mem_cylinderPart (z : (lowerCone X H ∩ upperCone X H : Set _)) :
    z.1.1 ∈ cylinderPart X := by
  have h0 : (height z.1.1 : ℝ) < 2 / 3 := z.2.1
  have h1 : (1 : ℝ) / 3 < height z.1.1 := z.2.2
  constructor
  · intro h
    rw [h] at h1
    norm_num at h1
  · intro h
    rw [h] at h0
    norm_num at h0

/-- The projection of the intersection of the cones to `X^H`. -/
def middleProjection : C((lowerCone X H ∩ upperCone X H : Set _), MulAction.fixedPoints H X) :=
  ⟨fun z ↦ ⟨coordinate X ⟨z.1.1, mem_cylinderPart X H z⟩,
    coordinate_mem_fixedPoints H z.1.2 (mem_cylinderPart X H z)⟩, by fun_prop⟩

/-- The point `1/2` of the interval. -/
def middlePoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The inclusion of `X^H` at the height `1/2`. -/
def middleInclusion : C(MulAction.fixedPoints H X, (lowerCone X H ∩ upperCone X H : Set _)) :=
  ⟨fun x ↦ ⟨⟨mk middlePoint x, mk_mem_fixedPoints H _ x⟩, by
    constructor
    · change (1 : ℝ) / 2 < 2 / 3
      norm_num
    · change (1 : ℝ) / 3 < 1 / 2
      norm_num⟩, by fun_prop⟩

theorem middleHomotopy_mem (p : I × (lowerCone X H ∩ upperCone X H : Set _)) :
    (⟨mk (convexI (p.1, middlePoint, height p.2.1.1)) (middleProjection X H p.2),
      mk_mem_fixedPoints H _ _⟩ : MulAction.fixedPoints H (GUSuspension X)) ∈
        lowerCone X H ∩ upperCone X H := by
  have h0 : (height p.2.1.1 : ℝ) < 2 / 3 := p.2.2.1
  have h1 : (1 : ℝ) / 3 < height p.2.1.1 := p.2.2.2
  have h2 := p.1.2.1
  have h3 := p.1.2.2
  constructor
  · change (1 - (p.1 : ℝ)) * (1 / 2) + p.1 * height p.2.1.1 < 2 / 3
    nlinarith
  · change (1 : ℝ) / 3 < (1 - (p.1 : ℝ)) * (1 / 2) + p.1 * height p.2.1.1
    nlinarith

/-- `X^H` is homotopy equivalent to the intersection of the cones. -/
def middleEquiv : ContinuousMap.HomotopyEquiv (lowerCone X H ∩ upperCone X H : Set _)
    (MulAction.fixedPoints H X) where
  toFun := middleProjection X H
  invFun := middleInclusion X H
  left_inv := by
    refine ⟨⟨⟨fun p ↦ ⟨_, middleHomotopy_mem X H p⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _⟩, fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · refine Subtype.ext (Subtype.ext ?_)
      change mk (convexI (0, middlePoint, height z.1.1)) _ = _
      rw [convexI_zero]
      rfl
    · refine Subtype.ext (Subtype.ext ?_)
      change mk (convexI (1, middlePoint, height z.1.1)) _ = _
      rw [convexI_one]
      exact mk_coordinate ⟨z.1.1, mem_cylinderPart X H z⟩
  right_inv := by
    rw [show (middleProjection X H).comp (middleInclusion X H) = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ Subtype.ext (coordinate_eq _)]

/-- If `X^H` is path connected, `(σX)^H` is simply connected. -/
theorem simplyConnected_fixedPoints [PathConnectedSpace (MulAction.fixedPoints H X)] :
    SimplyConnectedSpace (MulAction.fixedPoints H (GUSuspension X)) := by
  refine simplyConnectedSpace_of_open_union (isOpen_lowerCone X H) (isOpen_upperCone X H)
    (lowerCone_union_upperCone X H) ?_ ?_ ?_
  · exact (inferInstance : SimplyConnectedSpace (lowerCone X H))
  · exact (inferInstance : SimplyConnectedSpace (upperCone X H))
  · rw [inter_comm, isPathConnected_iff_pathConnectedSpace]
    exact (middleEquiv X H).symm.pathConnectedSpace

/-! ### The suspension isomorphism -/

attribute [local instance 2000] ModuleCat.instLinear

open Fundamental (Z)

/-- The connecting morphism of the Mayer-Vietoris sequence of the two cones. -/
def coneConnecting (k : ℕ) :
    integralCohomology (lowerCone X H ∩ upperCone X H : Set _) k ⟶
      integralCohomology (MulAction.fixedPoints H (GUSuspension X)) (k + 1) :=
  TopCat.singularCohomologyMayerVietorisδ
    (X := TopCat.of (MulAction.fixedPoints H (GUSuspension X))) Z ℤ Z (isOpen_lowerCone X H)
    (isOpen_upperCone X H) (lowerCone_union_upperCone X H) k (k + 1) rfl

theorem isIso_coneConnecting {k : ℕ} (hk : 0 < k) : IsIso (coneConnecting X H k) := by
  have hz (m : ℕ) (hm : 0 < m) : IsZero
      ((TopCat.of (lowerCone X H)).singularCohomology Z ℤ Z m ⊞
        (TopCat.of (upperCone X H)).singularCohomology Z ℤ Z m) :=
    (biprod_isZero_iff _ _).2 ⟨isZero_singularCohomology_of_contractibleSpace _ _ _ _ hm.ne',
      isZero_singularCohomology_of_contractibleSpace _ _ _ _ hm.ne'⟩
  have h1 : Mono (coneConnecting X H k) :=
    (TopCat.singularCohomologyMayerVietoris_exact₃ Z ℤ Z (isOpen_lowerCone X H)
      (isOpen_upperCone X H) (lowerCone_union_upperCone X H) k (k + 1) rfl).mono_g
        ((hz k hk).eq_of_src _ _)
  have h2 : Epi (coneConnecting X H k) :=
    (TopCat.singularCohomologyMayerVietoris_exact₁ Z ℤ Z (isOpen_lowerCone X H)
      (isOpen_upperCone X H) (lowerCone_union_upperCone X H) k (k + 1) rfl).epi_f
        ((hz (k + 1) k.succ_pos).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The homomorphism `Hᵏ(X^H; ℤ) → Hᵏ⁺¹((σX)^H; ℤ)`. -/
def fixedSuspensionHom (k : ℕ) : integralCohomology (MulAction.fixedPoints H X) k →ₗ[ℤ]
    integralCohomology (MulAction.fixedPoints H (GUSuspension X)) (k + 1) :=
  (coneConnecting X H k).hom ∘ₗ integralPullback (middleProjection X H) k

/-- A homotopy equivalence induces isomorphisms on cohomology. -/
theorem _root_.TopComb.bijective_integralPullback {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (e : ContinuousMap.HomotopyEquiv U V) (k : ℕ) :
    Function.Bijective (integralPullback e.toFun k) := by
  constructor
  · refine Function.LeftInverse.injective (g := integralPullback e.invFun k) fun v ↦ ?_
    rw [← integralPullback_comp, integralPullback_eq_of_homotopic e.right_inv, integralPullback_id]
  · refine Function.RightInverse.surjective (g := integralPullback e.invFun k) fun v ↦ ?_
    rw [← integralPullback_comp, integralPullback_eq_of_homotopic e.left_inv, integralPullback_id]

theorem bijective_fixedSuspensionHom {k : ℕ} (hk : 0 < k) :
    Function.Bijective (fixedSuspensionHom X H k) := by
  have := isIso_coneConnecting X H hk
  exact (ConcreteCategory.bijective_of_isIso (coneConnecting X H k)).comp
    (bijective_integralPullback (middleEquiv X H) k)

/-- **The suspension isomorphism** `Hᵏ(X^H; ℤ) ≅ Hᵏ⁺¹((σX)^H; ℤ)` for `k ≥ 1`. -/
def fixedSuspensionIso {k : ℕ} (hk : 0 < k) : integralCohomology (MulAction.fixedPoints H X) k ≃ₗ[ℤ]
    integralCohomology (MulAction.fixedPoints H (GUSuspension X)) (k + 1) :=
  .ofBijective (fixedSuspensionHom X H k) (bijective_fixedSuspensionHom X H hk)

variable {X H} in
/-- **Naturality of the suspension isomorphism** for a map `F : (σX)^H → (σY)^K` which preserves
the height and has the form `[t, x] ↦ [t, φ(x)]`. -/
theorem fixedSuspensionIso_natural {G' Y : Type} [Group G'] [TopologicalSpace Y] [MulAction G' Y]
    {K : Subgroup G'} {k : ℕ} (hk : 0 < k)
    (F : C(MulAction.fixedPoints H (GUSuspension X), MulAction.fixedPoints K (GUSuspension Y)))
    (φ : C(MulAction.fixedPoints H X, MulAction.fixedPoints K Y))
    (hF : ∀ z, height (F z).1 = height z.1)
    (hφ : ∀ t (x : MulAction.fixedPoints H X),
      (F ⟨mk t x, mk_mem_fixedPoints H t x⟩ : GUSuspension Y) = mk t (φ x : Y))
    (v : integralCohomology (MulAction.fixedPoints K Y) k) :
    integralPullback F (k + 1) (fixedSuspensionIso Y K hk v) =
      fixedSuspensionIso X H hk (integralPullback φ k v) := by
  have hU : MapsTo F (lowerCone X H) (lowerCone Y K) := fun z hz ↦
    (congrArg Subtype.val (hF z)).trans_lt hz
  have hV : MapsTo F (upperCone X H) (upperCone Y K) := fun z hz ↦
    lt_of_lt_of_eq hz (congrArg Subtype.val (hF z)).symm
  let F' : C((lowerCone X H ∩ upperCone X H : Set _), (lowerCone Y K ∩ upperCone Y K : Set _)) :=
    ⟨(hU.inter_inter hV).restrict, F.continuous.restrict (hU.inter_inter hV)⟩
  have h1 := TopCat.singularCohomologyMayerVietorisδ_naturality Z ℤ Z
    (isOpen_lowerCone X H) (isOpen_upperCone X H) (lowerCone_union_upperCone X H)
    (isOpen_lowerCone Y K) (isOpen_upperCone Y K) (lowerCone_union_upperCone Y K)
    (TopCat.ofHom F) hU hV k (k + 1) rfl
  have h2 := ConcreteCategory.congr_hom h1 (integralPullback (middleProjection Y K) k v)
  refine h2.trans (congrArg (coneConnecting X H k).hom ?_)
  change integralPullback F' k _ = _
  rw [← integralPullback_comp]
  refine Eq.trans ?_ (integralPullback_comp φ (middleProjection X H) k v)
  refine congrArg (fun f ↦ integralPullback f k v) (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
  have h3 : z.1 = ⟨mk (height z.1.1) (middleProjection X H z), mk_mem_fixedPoints H _ _⟩ :=
    Subtype.ext (mk_coordinate ⟨z.1.1, mem_cylinderPart X H z⟩).symm
  have h4 : (F z.1).1 = mk (height z.1.1) (φ (middleProjection X H z) : Y) :=
    (congrArg (fun z ↦ (F z).1) h3).trans (hφ _ _)
  change coordinate Y ⟨(F z.1).1, _⟩ = _
  have hm := mem_cylinderPart Y K (F' z)
  change (F z.1).1 ∈ _ at hm
  simp only [h4]
  exact coordinate_eq _

end GUSuspension

end TopComb
