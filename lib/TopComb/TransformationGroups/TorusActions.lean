module

public import TopComb.Cech.NewmanDiameter
public import TopComb.TransformationGroups.CoveringAction
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Manifold.Topology
public import TopComb.TransformationGroups.OrbitFundamentalGroup

/-!
# Actions on tori: Theorem IV.9.2 and freeness

Section IV.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 214–216. The torus is `Tᵏ = (ℝ/ℤ)ᵏ`, encoded as `Fin k → AddCircle (1 : ℝ)`, with the
universal covering `cover k : ℝᵏ → Tᵏ` (`ℝᵏ = EuclideanSpace ℝ (Fin k)`), a homomorphism with
kernel the lattice `ℤᵏ` (`cover_eq_zero_iff`); the deck transformations are the translations by
`ℤᵏ`.

* `isCoveringMap_cover`: `ℝᵏ → Tᵏ` is a covering map.
* `exists_forall_dist_le`: maps `f g` of `ℝᵏ`, continuous in `(g, y)` for `g` in a compact space
  and commuting with the translations by `ℤᵏ`, move points by a bounded amount (the cube `[0, 1]ᵏ`
  is a compact fundamental domain).
* `lift_add_sub`, `lift_sub_lift`: a lift of a map of `Tᵏ` moves lattice translates by a constant,
  and two lifts of one map differ by a constant.
* For an action of `G` on `Tᵏ` fixing `x = p e₀`, the action lifts to `ℝᵏ` fixing `e₀` (Theorem
  I.9.2, `isLiftInvariant_cover`, `lift`). The elements whose lift commutes with the translations
  form a closed subgroup `commSubgroup e₀ hfix`; for a compact Lie group acting effectively it is
  trivial (`eq_one_of_mem_commSubgroup`): it acts effectively on `ℝᵏ` with orbits of bounded
  diameter, which Corollary III.9.7 (`Cech.false_of_forall_dist_le`) excludes.
* `mem_commSubgroup_of_forall_mapOfEq`: an element acting trivially on `π₁(Tᵏ, x)` lies in
  `commSubgroup`: its lift fixes the fibre over `x`, by homotopy lifting of the loops covered by
  the segments from `e₀` to `e₀ + m`.
* `eq_one_of_forall_mapOfEq_eq`, `injective_mapOfEq`: Theorem IV.9.2.
* `exists_lift_prod`: a homotopy `c s • ·` of maps of `Tᵏ` starting at the identity, over a simply
  connected parameter space, lifts to a homotopy of maps of `ℝᵏ` commuting with the translations.
* `eq_one_of_smul_eq`: compact connected Lie groups act freely on tori (first part of Theorem
  IV.9.3). The book deduces it from Proposition IV.9.1 and the commutativity of `π₁(Tᵏ)`; here the
  lift of an element of the isotropy group commuting with the translations comes from a path to it
  in `G`, through `exists_lift_prod`.
-/

@[expose] public section

noncomputable section

open Set Topology Function

open scoped Manifold

namespace TopComb.Torus

variable {k : ℕ}

/-- **The covering `ℝᵏ → Tᵏ`**: the homomorphism `y ↦ (y i mod 1)ᵢ` of `ℝᵏ` onto
`Tᵏ = (ℝ/ℤ)ᵏ`. -/
def cover (k : ℕ) : EuclideanSpace ℝ (Fin k) →+ (Fin k → AddCircle (1 : ℝ)) where
  toFun y i := (y i : AddCircle (1 : ℝ))
  map_zero' := by funext i; simp
  map_add' y z := by funext i; simp

/-- The covering in coordinates. -/
theorem cover_apply (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    cover k y i = (y i : AddCircle (1 : ℝ)) :=
  rfl

/-- **The kernel of the covering is `ℤᵏ`**: `p m = 0` if and only if all coordinates of `m` are
integers. -/
theorem cover_eq_zero_iff {m : EuclideanSpace ℝ (Fin k)} :
    cover k m = 0 ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = m i := by
  simp only [funext_iff, Pi.zero_apply, cover_apply, AddCircle.coe_eq_zero_iff, zsmul_one]

/-- The covering `ℝᵏ → Tᵏ` is an open quotient map. -/
theorem isOpenQuotientMap_cover : IsOpenQuotientMap (cover k) :=
  (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
    (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.isOpenQuotientMap

/-- The covering `ℝᵏ → Tᵏ` is continuous. -/
theorem continuous_cover : Continuous (cover k) :=
  isOpenQuotientMap_cover.continuous

/-- The covering `ℝᵏ → Tᵏ` is onto. -/
theorem surjective_cover : Surjective (cover k) :=
  isOpenQuotientMap_cover.surjective

/-- **The lattice `ℤᵏ` is discrete**: the ball of radius `1` about a lattice point meets the
lattice in that point only. -/
theorem isDiscrete_ker_cover : IsDiscrete ((cover k).ker : Set (EuclideanSpace ℝ (Fin k))) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun m hm ↦
    ⟨Metric.ball m 1, Metric.isOpen_ball, ?_⟩
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨Metric.mem_ball_self one_pos, hm⟩, ?_⟩
  rintro m' ⟨hd, hm'⟩
  have h₁ := cover_eq_zero_iff.1 hm
  have h₂ := cover_eq_zero_iff.1 (show cover k m' = 0 from hm')
  ext i
  obtain ⟨a, ha⟩ := h₁ i
  obtain ⟨b, hb⟩ := h₂ i
  have hlt : |m' i - m i| < 1 := by
    refine lt_of_le_of_lt ?_ (Metric.mem_ball.1 hd)
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (m' - m) i
  rw [← ha, ← hb, ← Int.cast_sub, ← Int.cast_abs] at hlt
  have : |b - a| < 1 := by exact_mod_cast hlt
  rw [← ha, ← hb, show b = a by grind]

/-- **`ℝᵏ → Tᵏ` is a covering map**, the quotient map of `ℝᵏ` by the discrete subgroup `ℤᵏ`. -/
theorem isCoveringMap_cover : IsCoveringMap (cover k) :=
  (isOpenQuotientMap_cover.isQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    isDiscrete_ker_cover).isCoveringMap

/-- The torus is locally path connected, as a quotient of `ℝᵏ`. -/
instance instLocallyPathConnectedSpace :
    LocallyPathConnectedSpace (Fin k → AddCircle (1 : ℝ)) :=
  (isOpenQuotientMap_cover (k := k)).isQuotientMap.locallyPathConnectedSpace

/-- The unit cube `[0, 1]ᵏ` of `ℝᵏ`, a fundamental domain of the lattice `ℤᵏ`. -/
def cube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm '' Set.pi univ fun _ ↦ Icc 0 1

/-- The cube `[0, 1]ᵏ` is compact. -/
theorem isCompact_cube : IsCompact (cube k) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous

/-- Every point of `ℝᵏ` is a point of the cube plus a point of the lattice `ℤᵏ`. -/
theorem exists_mem_cube_add (y : EuclideanSpace ℝ (Fin k)) :
    ∃ z ∈ cube k, ∃ m, cover k m = 0 ∧ y = z + m := by
  refine ⟨(EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ Int.fract (y i),
    mem_image_of_mem _ fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (⌊y i⌋ : ℝ),
    cover_eq_zero_iff.2 fun i ↦ ⟨⌊y i⌋, rfl⟩, ?_⟩
  ext i
  change y i = Int.fract (y i) + ⌊y i⌋
  rw [Int.fract_add_floor]

/-- **Bounded orbits from a fundamental domain**: if a compact space `G` acts on `ℝᵏ` (any
continuous family of maps `f g`) commuting with the translations by `ℤᵏ`, then the distances
`d(f g y, f h y)` are bounded. -/
theorem exists_forall_dist_le {G : Type*} [TopologicalSpace G] [CompactSpace G]
    (f : G → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (hf : Continuous fun q : G × EuclideanSpace ℝ (Fin k) ↦ f q.1 q.2)
    (hcomm : ∀ g y m, cover k m = 0 → f g (y + m) = f g y + m) :
    ∃ C, ∀ y g h, dist (f g y) (f h y) ≤ C := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1
    ((isCompact_univ.prod isCompact_cube).image hf).isBounded
  refine ⟨C, fun y g h ↦ ?_⟩
  obtain ⟨z, hz, m, hm, rfl⟩ := exists_mem_cube_add y
  rw [hcomm g z m hm, hcomm h z m hm, dist_add_right]
  exact hC ⟨(g, z), ⟨mem_univ _, hz⟩, rfl⟩ ⟨(h, z), ⟨mem_univ _, hz⟩, rfl⟩

/-- **Lifts move lattice translates by a constant**: if `f : ℝᵏ → ℝᵏ` covers a map `φ` of `Tᵏ`
and `m ∈ ℤᵏ`, then `f (y + m) - f y` does not depend on `y`. -/
theorem lift_add_sub {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hf : Continuous f) {φ : (Fin k → AddCircle (1 : ℝ)) → Fin k → AddCircle (1 : ℝ)}
    (hφ : ∀ y, cover k (f y) = φ (cover k y)) {m : EuclideanSpace ℝ (Fin k)}
    (hm : cover k m = 0) (y : EuclideanSpace ℝ (Fin k)) : f (y + m) - f y = f m - f 0 := by
  have h := isCoveringMap_cover.eq_of_comp_eq (g₁ := fun y ↦ f (y + m) - f y)
    (g₂ := fun _ ↦ f m - f 0) (by fun_prop) continuous_const ?_ 0 (by simp)
  · exact congrFun h y
  · funext y
    simp only [comp_apply, map_sub, hφ, map_add, hm, add_zero, sub_self, map_zero]

/-- A Lie group is semilocally simply connected (it has charts in `ℝᵈ`). -/
theorem semilocallySimplyConnectedSpace_of_isFiniteDimRealLieGroup {G : Type*} [Group G]
    [TopologicalSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    TauCeti.SemilocallySimplyConnectedSpace G := by
  obtain ⟨-, d, cs, -⟩ := hG
  exact ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) G

/-- The segment from `e` to `e + m` in `ℝᵏ`. -/
def segment (e m : EuclideanSpace ℝ (Fin k)) : Path e (e + m) where
  toFun t := e + (t : ℝ) • m
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The loop of `Tᵏ` at `p e` covered by the segment from `e` to `e + m`, for `m ∈ ℤᵏ`. -/
def segmentLoop (e : EuclideanSpace ℝ (Fin k)) {m : EuclideanSpace ℝ (Fin k)}
    (hm : cover k m = 0) : Path (cover k e) (cover k e) :=
  ((segment e m).map continuous_cover).cast rfl (by rw [map_add, hm, add_zero])

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G]
  [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]

/-- The condition of Theorem I.9.2 holds for the covering `ℝᵏ → Tᵏ`, as `ℝᵏ` is simply
connected: an action of `G` on `Tᵏ` fixing `x = p e₀` lifts to an action on `ℝᵏ` fixing `e₀`. -/
theorem isLiftInvariant_cover (e₀ : EuclideanSpace ℝ (Fin k))
    (hfix : ∀ g : G, g • cover k e₀ = cover k e₀) :
    IsLiftInvariant isCoveringMap_cover e₀ hfix := by
  intro g
  rw [TauCeti.FundamentalGroup.map_range_eq_bot_of_simplyConnectedSpace, Subgroup.map_bot]

/-- The lift `g̃` of `x ↦ g x` to `ℝᵏ` fixing `e₀`. -/
abbrev lift (e₀ : EuclideanSpace ℝ (Fin k)) (hfix : ∀ g : G, g • cover k e₀ = cover k e₀) (g : G) :
    C(EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k)) :=
  stationaryLift (isLiftInvariant_cover e₀ hfix) g

/-- **The elements whose lift commutes with the deck group**: the subgroup of the `g ∈ G` whose
lift `g̃` fixing `e₀` commutes with the translations by `ℤᵏ`. -/
def commSubgroup (e₀ : EuclideanSpace ℝ (Fin k)) (hfix : ∀ g : G, g • cover k e₀ = cover k e₀) :
    Subgroup G where
  carrier := {g | ∀ y m, cover k m = 0 → lift e₀ hfix g (y + m) = lift e₀ hfix g y + m}
  one_mem' y m _ := by simp only [stationaryLift_one]
  mul_mem' {g h} hg hh y m hm := by
    simp only [stationaryLift_mul, hh y m hm, hg _ m hm]
  inv_mem' {g} hg y m hm := by
    have h₁ := hg (lift e₀ hfix g⁻¹ y) m hm
    rw [← stationaryLift_mul, mul_inv_cancel, stationaryLift_one] at h₁
    have h₂ := congrArg (lift e₀ hfix g⁻¹) h₁
    rwa [← stationaryLift_mul, inv_mul_cancel, stationaryLift_one, eq_comm] at h₂

/-- Membership in `commSubgroup`. -/
theorem mem_commSubgroup {e₀ : EuclideanSpace ℝ (Fin k)}
    {hfix : ∀ g : G, g • cover k e₀ = cover k e₀} {g : G} :
    g ∈ commSubgroup e₀ hfix ↔
      ∀ y m, cover k m = 0 → lift e₀ hfix g (y + m) = lift e₀ hfix g y + m :=
  Iff.rfl

/-- **`commSubgroup` is closed**, as the lifted action is continuous (Theorem I.9.2). -/
theorem isClosed_commSubgroup [IsTopologicalGroup G] [LocallyPathConnectedSpace G]
    [TauCeti.SemilocallySimplyConnectedSpace G] (e₀ : EuclideanSpace ℝ (Fin k))
    (hfix : ∀ g : G, g • cover k e₀ = cover k e₀) :
    IsClosed (commSubgroup e₀ hfix : Set G) := by
  have hc := continuous_stationaryLift (isLiftInvariant_cover e₀ hfix)
  have hc' : ∀ y, Continuous fun g : G ↦ lift e₀ hfix g y := fun y ↦
    hc.comp (continuous_id.prodMk continuous_const)
  change IsClosed {g | ∀ y m, cover k m = 0 → _}
  simp only [ofPred_forall]
  exact isClosed_iInter fun y ↦ isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    isClosed_eq (hc' _) ((hc' y).add continuous_const)

end Lift

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G]
  [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]

/-- If `g` fixes `x = p e₀` and acts trivially on `π₁(Tᵏ, x)`, then its lift `g̃` fixing `e₀` fixes
the fibre over `x`: `g̃ (e₀ + m) = e₀ + m` for `m ∈ ℤᵏ`. The segment from `e₀` to `e₀ + m` covers a
loop `γ`, and `g̃` carries it to the lift of `g γ`, which is homotopic to `γ`. -/
theorem lift_add_eq_of_forall_mapOfEq {e₀ : EuclideanSpace ℝ (Fin k)}
    {hfix : ∀ g : G, g • cover k e₀ = cover k e₀} {g : G}
    (hg : ∀ γ, FundamentalGroup.mapOfEq ⟨(g • ·), continuous_const_smul g⟩ (hfix g) γ = γ)
    {m : EuclideanSpace ℝ (Fin k)} (hm : cover k m = 0) :
    lift e₀ hfix g (e₀ + m) = e₀ + m := by
  set q := segmentLoop e₀ hm
  have h := hg (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  rw [FundamentalGroup.mapOfEq_apply] at h
  have h' := congrArg CategoryTheory.End.asHom h
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) _).cast _ _ =
    Path.Homotopic.Quotient.mk q at h'
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.eq] at h'
  obtain ⟨H⟩ := h'
  have hl := isCoveringMap_cover.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ e₀
    (by simp [q, segmentLoop, segment]) (by simp [q, segmentLoop, segment])
  have key : ∀ (γ : C(unitInterval, Fin k → AddCircle (1 : ℝ))) (h₀ : γ 0 = cover k e₀)
      (Γ : C(unitInterval, EuclideanSpace ℝ (Fin k))), cover k ∘ Γ = γ → Γ 0 = e₀ →
      isCoveringMap_cover.liftPath γ e₀ h₀ = Γ := fun γ h₀ Γ h₁ h₂ ↦
    ((isCoveringMap_cover.eq_liftPath_iff' h₀).2 ⟨h₁, h₂⟩).symm
  rw [key _ _ ((lift e₀ hfix g).comp (segment e₀ m).toContinuousMap) ?_ ?_,
    key _ _ (segment e₀ m).toContinuousMap ?_ ?_] at hl
  · simpa [segment] using hl
  · rfl
  · simp [segment]
  · funext t
    simp [q, segmentLoop, segment, stationaryLift_proj]
  · simp [segment, stationaryLift_base]

end Lift

/-- **Two lifts of one map differ by a constant**: if `f₁, f₂ : ℝᵏ → ℝᵏ` cover the same map of
`Tᵏ`, then `f₁ y - f₂ y` does not depend on `y`. -/
theorem lift_sub_lift {f₁ f₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h : ∀ y, cover k (f₁ y) = cover k (f₂ y))
    (y : EuclideanSpace ℝ (Fin k)) : f₁ y - f₂ y = f₁ 0 - f₂ 0 := by
  have := isCoveringMap_cover.eq_of_comp_eq (g₁ := fun y ↦ f₁ y - f₂ y)
    (g₂ := fun _ ↦ f₁ 0 - f₂ 0) (by fun_prop) continuous_const ?_ 0 rfl
  · exact congrFun this y
  · funext y
    simp only [comp_apply, map_sub, h, sub_self]

/-- If two lifts of one map of `Tᵏ` are given and one commutes with the translations by `ℤᵏ`, so
does the other. -/
theorem add_eq_of_lift {f₁ f₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h : ∀ y, cover k (f₁ y) = cover k (f₂ y))
    (hf₂ : ∀ y m, cover k m = 0 → f₂ (y + m) = f₂ y + m) (y m : EuclideanSpace ℝ (Fin k))
    (hm : cover k m = 0) : f₁ (y + m) = f₁ y + m := by
  have a := lift_sub_lift h₁ h₂ h (y + m)
  have b := lift_sub_lift h₁ h₂ h y
  rw [hf₂ y m hm] at a
  rw [← b] at a
  linear_combination (norm := abel_nf) a

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G]
  [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]

/-- If `g` fixes `x = p e₀` and acts trivially on `π₁(Tᵏ, x)`, then its lift `g̃` fixing `e₀`
commutes with the translations by `ℤᵏ` (Bredon, p. 215: the action of `G` on `π₁` is identified
with conjugation of the deck group). -/
theorem mem_commSubgroup_of_forall_mapOfEq {e₀ : EuclideanSpace ℝ (Fin k)}
    {hfix : ∀ g : G, g • cover k e₀ = cover k e₀} {g : G}
    (hg : ∀ γ, FundamentalGroup.mapOfEq ⟨(g • ·), continuous_const_smul g⟩ (hfix g) γ = γ) :
    g ∈ commSubgroup e₀ hfix := by
  intro y m hm
  have hp : ∀ y, cover k (lift e₀ hfix g y) = g • cover k y := stationaryLift_proj _ g
  have h₁ := lift_add_sub (lift e₀ hfix g).continuous hp hm y
  have h₂ := lift_add_sub (lift e₀ hfix g).continuous hp hm e₀
  rw [lift_add_eq_of_forall_mapOfEq hg hm, stationaryLift_base, add_sub_cancel_left] at h₂
  rw [← h₂] at h₁
  rw [eq_add_of_sub_eq' h₁, add_comm]

/-- **Lifting a homotopy that starts at the identity.** For a map `c : S → G` from a simply
connected, locally path connected space with `c s₀ = 1`, the map `(s, y) ↦ c s • p y` lifts to
`Φ : S × ℝᵏ → ℝᵏ` with `Φ (s₀, y) = y`, and every `Φ (s, ·)` commutes with the translations by
`ℤᵏ`. -/
theorem exists_lift_prod {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] (c : C(S, G)) {s₀ : S} (hc : c s₀ = 1) :
    ∃ Φ : C(S × EuclideanSpace ℝ (Fin k), EuclideanSpace ℝ (Fin k)),
      (∀ y, Φ (s₀, y) = y) ∧ (∀ s y, cover k (Φ (s, y)) = c s • cover k y) ∧
        ∀ s y m, cover k m = 0 → Φ (s, y + m) = Φ (s, y) + m := by
  let f : C(S × EuclideanSpace ℝ (Fin k), Fin k → AddCircle (1 : ℝ)) :=
    ⟨fun q ↦ c q.1 • cover k q.2,
      (c.continuous.comp continuous_fst).smul (continuous_cover.comp continuous_snd)⟩
  obtain ⟨Φ, ⟨hΦ₀, hΦ⟩, -⟩ := existsUnique_lift_prod isCoveringMap_cover f s₀
    (ContinuousMap.id _) (fun a ↦ by simp [f, hc]) 0
  have hp : ∀ s y, cover k (Φ (s, y)) = c s • cover k y := fun s y ↦ congrFun hΦ (s, y)
  have hid : ∀ y, Φ (s₀, y) = y := by
    have := isCoveringMap_cover.eq_of_comp_eq (g₁ := fun y ↦ Φ (s₀, y)) (g₂ := id)
      (by fun_prop) continuous_id (funext fun y ↦ by simp [hp, hc]) 0 hΦ₀
    exact congrFun this
  refine ⟨Φ, hid, hp, fun s y m hm ↦ ?_⟩
  have := isCoveringMap_cover.eq_of_comp_eq (g₁ := fun q : S × EuclideanSpace ℝ (Fin k) ↦
      Φ (q.1, q.2 + m)) (g₂ := fun q ↦ Φ q + m) (by fun_prop) (by fun_prop)
    (funext fun q ↦ by simp [hp, hm]) (s₀, 0) (by simp [hid])
  exact congrFun this (s, y)

end Lift

/-- **The core of Theorem IV.9.2**: let a compact Lie group `G` act continuously and effectively
on `Tᵏ` fixing `x = p e₀`. If the lift `g̃` of `g ∈ G` fixing `e₀` commutes with the translations by
`ℤᵏ`, then `g = 1`. Otherwise the elements with this property form a nontrivial compact Lie group
acting effectively on `ℝᵏ` with orbits of bounded diameter, contradicting Corollary III.9.7. -/
theorem eq_one_of_mem_commSubgroup {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G (Fin k → AddCircle (1 : ℝ))]
    [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))] [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))]
    {e₀ : EuclideanSpace ℝ (Fin k)} {hfix : ∀ g : G, g • cover k e₀ = cover k e₀} {g : G}
    (hg : g ∈ commSubgroup e₀ hfix) : g = 1 := by
  by_contra hne
  have := hG.isTopologicalGroup
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have := semilocallySimplyConnectedSpace_of_isFiniteDimRealLieGroup hG
  set K := commSubgroup e₀ hfix
  have hK := isClosed_commSubgroup e₀ hfix
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : Nontrivial K := ⟨⟨⟨g, hg⟩, 1, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hc := continuous_stationaryLift (isLiftInvariant_cover e₀ hfix)
  have hcK : Continuous fun q : K × EuclideanSpace ℝ (Fin k) ↦ lift e₀ hfix q.1 q.2 :=
    hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨C, hC⟩ := exists_forall_dist_le (fun h : K ↦ lift e₀ hfix h) hcK
    fun h y m hm ↦ h.2 y m hm
  refine Cech.false_of_forall_dist_le K (isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK)
    (fun h : K ↦ lift e₀ hfix h) (fun y ↦ stationaryLift_one (isLiftInvariant_cover e₀ hfix) y)
    (fun a b y ↦ stationaryLift_mul (isLiftInvariant_cover e₀ hfix) (a : G) b y) hcK
    (fun a b hab ↦ ?_) C hC
  refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := Fin k → AddCircle (1 : ℝ))
    fun z ↦ ?_)
  obtain ⟨y, rfl⟩ := surjective_cover z
  rw [← stationaryLift_proj (isLiftInvariant_cover e₀ hfix),
    ← stationaryLift_proj (isLiftInvariant_cover e₀ hfix)]
  exact congrArg (cover k) (hab y)

/-- **Effective actions on `π₁` of tori** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.9.2 (p. 215)). Let a
compact Lie group `G` act continuously and effectively on `Tᵏ` with a stationary point `x`. If
`g ∈ G` acts trivially on `π₁(Tᵏ, x)`, then `g = 1`. -/
theorem eq_one_of_forall_mapOfEq_eq {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G (Fin k → AddCircle (1 : ℝ))]
    [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))] [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))]
    {x : Fin k → AddCircle (1 : ℝ)} (hx : ∀ g : G, g • x = x) {g : G}
    (hg : ∀ γ, FundamentalGroup.mapOfEq ⟨(g • ·), continuous_const_smul g⟩ (hx g) γ = γ) :
    g = 1 := by
  obtain ⟨e₀, rfl⟩ := surjective_cover x
  exact eq_one_of_mem_commSubgroup hG (mem_commSubgroup_of_forall_mapOfEq hg)

/-- **Compact connected Lie groups act freely on tori** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.9.3 (p. 216), first part). Let a compact connected Lie group
`G` act continuously and effectively on `Tᵏ`. Then the action is free. For `g` in the isotropy
group `G_x`, a path from `1` to `g` lifts to a homotopy on `ℝᵏ` ending at a lift of `g` that
commutes with the translations by `ℤᵏ`; so does the lift fixing a point over `x`, and Theorem
IV.9.2 applies to `G_x`. -/
theorem eq_one_of_smul_eq {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [ConnectedSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [MulAction G (Fin k → AddCircle (1 : ℝ))] [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))]
    [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))] {g : G} {x : Fin k → AddCircle (1 : ℝ)}
    (hgx : g • x = x) : g = 1 := by
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨e₀, rfl⟩ := surjective_cover x
  let H := MulAction.stabilizer G (cover k e₀)
  have hH : IsClosed (H : Set G) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hfix : ∀ h : H, h • cover k e₀ = cover k e₀ := fun h ↦ h.2
  have hg : g ∈ H := MulAction.mem_stabilizer_iff.2 hgx
  suffices h : (⟨g, hg⟩ : H) = 1 from congrArg Subtype.val h
  refine eq_one_of_mem_commSubgroup (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH)
    (hfix := hfix) ?_
  let γ := PathConnectedSpace.somePath (1 : G) g
  obtain ⟨Φ, hΦ₀, hΦp, hΦm⟩ := exists_lift_prod (k := k)
    ⟨γ.extend, γ.continuous_extend⟩ (s₀ := (0 : ℝ)) (by simp)
  refine add_eq_of_lift (lift e₀ hfix ⟨g, hg⟩).continuous
    (f₂ := fun y ↦ Φ (1, y)) (by fun_prop) (fun y ↦ ?_) (hΦm 1)
  rw [stationaryLift_proj (isLiftInvariant_cover e₀ hfix), hΦp]
  simp

/-- **Theorem IV.9.2, as injectivity** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.9.2 (p. 215)). Let a compact Lie group `G` act continuously and effectively on `Tᵏ`
with a stationary point `x`. Then `G` acts effectively on `π₁(Tᵏ, x)`: the map sending `g` to the
automorphism of `π₁(Tᵏ, x)` induced by `y ↦ g y` is injective. -/
theorem injective_mapOfEq {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G (Fin k → AddCircle (1 : ℝ))]
    [ContinuousSMul G (Fin k → AddCircle (1 : ℝ))] [FaithfulSMul G (Fin k → AddCircle (1 : ℝ))]
    {x : Fin k → AddCircle (1 : ℝ)} (hx : ∀ g : G, g • x = x) :
    Injective fun g : G ↦ FundamentalGroup.mapOfEq ⟨(g • ·), continuous_const_smul g⟩ (hx g) := by
  intro g h hgh
  have hgh' : ∀ γ, FundamentalGroup.mapOfEq ⟨(g • ·), continuous_const_smul g⟩ (hx g) γ =
      FundamentalGroup.mapOfEq ⟨(h • ·), continuous_const_smul h⟩ (hx h) γ :=
    fun γ ↦ DFunLike.congr_fun hgh γ
  have key : ∀ γ, FundamentalGroup.mapOfEq ⟨((h⁻¹ * g) • ·), continuous_const_smul _⟩
      (hx (h⁻¹ * g)) γ = γ := by
    intro γ
    have e₁ : (⟨((h⁻¹ * g) • ·), continuous_const_smul _⟩ : C(_, Fin k → AddCircle (1 : ℝ))) =
        (⟨(h⁻¹ • ·), continuous_const_smul _⟩ : C(_, Fin k → AddCircle (1 : ℝ))).comp
          ⟨(g • ·), continuous_const_smul g⟩ := by
      ext y : 1
      exact mul_smul _ _ _
    have e₂ : (⟨(h⁻¹ • ·), continuous_const_smul _⟩ : C(_, Fin k → AddCircle (1 : ℝ))).comp
          ⟨(h • ·), continuous_const_smul h⟩ = ContinuousMap.id _ := by
      ext y : 1
      exact inv_smul_smul _ _
    rw [FundamentalGroup.mapOfEq_congr e₁ _ (by rw [← e₁]; exact hx _),
      ← FundamentalGroup.mapOfEq_comp _ _ (hx g) (hx h⁻¹), hgh']
    exact FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id _ _ (hx h) (hx h⁻¹) e₂ γ
  have := eq_one_of_forall_mapOfEq_eq hG hx key
  rwa [inv_mul_eq_one, eq_comm] at this

end TopComb.Torus
