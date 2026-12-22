module

public import TopComb.TransformationGroups.StraighteningDeformation

/-!
# The Straightening Lemma: the deformation of cross sections

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Lemma V.4.1
(pp. 238–241). For a compact Lie group `G` and closed subgroups `H ⊆ K`, the image of
`[N(H) ∩ N(K)]/H` in `Homeo_I^G(M_π)`, `π : G/H → G/K`, is a strong deformation retract
(`TopComb.exists_strongDeformationRetraction_straighteningGroup`).

Through the cross-section model `TopComb.sectionHomeomorph` the deformation is built on cross
sections `σ(t) = [t, x(t)]`, in three steps, from the deformation `F` of
`TopComb.exists_straighteningDeformation`:

* `D₁` applies `F` to the coordinates (`TopComb.pushMap`);
* `D₂` makes `σ` constant near the base, `t ↦ [t, x(min(t, c))]`, `c` decreasing from `1` to
  `1 - f(σ)`, where `f` is the explicit continuous function `TopComb.sectionBound`;
* `D₃` makes the coordinate constant: `t ↦ [t, x(max(t, b))]`, `b` increasing from `0` to
  `1 - f(σ)`.

The constant cross sections `t ↦ [t, a]`, `a ∈ [N(H) ∩ N(K)]/H`, are fixed throughout; they are
the cross sections of the image of `[N(H) ∩ N(K)]/H`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Function unitInterval TauCeti TauCeti.MappingCylinder
  TopComb.MappingCylinder TopologicalGroup
open scoped TopComb.CompactOpenHomeomorph

namespace TopComb

section Points

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

include hH in
theorem mkCyl_mem_straightPoints_iff {u : I} (hu : (u : ℝ) < 1) {x : G ⧸ H} :
    mkCyl π₀ (u, x) ∈ straightPoints hHK ↔ x ∈ fixedCosets H := by
  constructor
  · intro h
    refine mem_fixedCosets_of_stabilizer_eq ?_
    rw [← stabilizer_mkCyl hHK hu]
    exact h.1 (height_lt_one_of_mkCyl hu x)
  · intro h
    refine ⟨fun _ => ?_, fun h1 => ?_⟩
    · rw [stabilizer_mkCyl hHK hu]
      exact stabilizer_eq_of_mem_fixedCosets hH h
    · rw [height_mkCyl] at h1
      have h1' : u = 1 := h1
      rw [h1'] at hu
      exact absurd hu (by simp)

include hK in
theorem mkBase_mem_straightPoints_iff {y : G ⧸ K} :
    mkBase π₀ y ∈ straightPoints hHK ↔ y ∈ fixedCosets K := by
  constructor
  · intro h
    refine mem_fixedCosets_of_stabilizer_eq ?_
    rw [← stabilizer_mkBase hHK]
    exact h.2 (height_mkBase _)
  · intro h
    refine ⟨fun h1 => absurd h1 (by simp [height_mkBase]), fun _ => ?_⟩
    rw [stabilizer_mkBase]
    exact stabilizer_eq_of_mem_fixedCosets hK h

include hH in
theorem cylCoord_mem_fixedCosets {m : Mπ} (hm : m ∈ straightPoints hHK)
    (h1 : (height π₀ m : ℝ) < 1) : cylCoord π₀ m ∈ fixedCosets H := by
  rw [← mkCyl_height_cylCoord h1] at hm
  exact (mkCyl_mem_straightPoints_iff hHK hH h1).1 hm

include hH hK in
theorem mkCyl_mem_straightPoints_of_mem {x : G ⧸ H} (hx : x ∈ straightCore hHK) (u : I) :
    mkCyl π₀ (u, x) ∈ straightPoints hHK := by
  by_cases hu : (u : ℝ) < 1
  · exact (mkCyl_mem_straightPoints_iff hHK hH hu).2 hx.1
  · obtain rfl : u = 1 := le_antisymm le_one' (not_lt.1 (by simpa using hu))
    rw [mkCyl_one]
    exact (mkBase_mem_straightPoints_iff hHK hK).2 hx.2

include hH hK in
/-- **Continuity at the base.** Let `Ψ : I × G/H → Z` be a map with `Ψ(t, x) = z` whenever `x`
is fixed by `H` and `π(x) = y`, `y` fixed by `K`. Then near `y`, the points of `M_π` with
isotropy group `H` have coordinates `x` with `Ψ(t, x)` near `z`. -/
theorem eventually_mkBase {Z : Type*} [TopologicalSpace Z] {Ψ : I × G ⧸ H → Z}
    (hΨ : Continuous Ψ) {y : G ⧸ K} {z : Z}
    (hz : ∀ x ∈ fixedCosets H, cosetProjection hHK x = y → ∀ t, Ψ (t, x) = z)
    {W : Set Z} (hW : W ∈ 𝓝 z) :
    ∀ᶠ m in 𝓝 (mkBase π₀ y), m ∈ straightPoints hHK → (height π₀ m : ℝ) < 1 →
      ∀ t, Ψ (t, cylCoord π₀ m) ∈ W := by
  have : IsClosed (K : Set G) := hK
  obtain ⟨W', hW', hW'W⟩ := exists_nhds_forall_mem_of_isCompact (T := I)
    (ψ := fun p : (G ⧸ H) × I => Ψ (p.2, p.1)) (isClosed_fixedCosets hH).isCompact
    (cosetProjection hHK).continuous (hΨ.comp continuous_swap) (fun x hx hxy t => hz x hx hxy t) hW
  have hproj : Tendsto (proj π₀) (𝓝 (mkBase π₀ y)) (𝓝 y) := by
    have := (proj π₀).continuous.tendsto (mkBase π₀ y)
    rwa [proj_mkBase] at this
  filter_upwards [hproj hW'] with m hm hms h1 t
  refine hW'W _ (cylCoord_mem_fixedCosets hHK hH hms h1) ?_ t
  have : proj π₀ m = cosetProjection hHK (cylCoord π₀ m) := proj_eq_cylCoord h1
  rw [← this]
  exact hm

end Points

/-! ### Applying a deformation of `G/H` to the coordinates -/

section Push

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- The deformation `F` of `G/H` applied to the coordinates of `M_π`:
`(t, [s, x]) ↦ [s, F(t, x)]` for `s < 1`, fixing the base. -/
def pushMap (F : C(I × G ⧸ H, G ⧸ H))
    (q : I × TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) : Mπ :=
  if (height π₀ q.2 : ℝ) < 1 then mkCyl π₀ (height π₀ q.2, F (q.1, cylCoord π₀ q.2)) else q.2

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem pushMap_of_lt (F : C(I × G ⧸ H, G ⧸ H)) (t : I) {m : Mπ}
    (h : (height π₀ m : ℝ) < 1) :
    pushMap hHK F (t, m) = mkCyl π₀ (height π₀ m, F (t, cylCoord π₀ m)) :=
  ite_eq_left h

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem pushMap_of_not_lt (F : C(I × G ⧸ H, G ⧸ H)) (t : I) {m : Mπ}
    (h : ¬ (height π₀ m : ℝ) < 1) : pushMap hHK F (t, m) = m :=
  ite_eq_right h

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem pushMap_mkCyl (F : C(I × G ⧸ H, G ⧸ H)) (t : I) {u : I} (hu : (u : ℝ) < 1)
    (x : G ⧸ H) : pushMap hHK F (t, mkCyl π₀ (u, x)) = mkCyl π₀ (u, F (t, x)) := by
  rw [pushMap_of_lt hHK F t (height_lt_one_of_mkCyl hu x), height_mkCyl, cylCoord_mkCyl hu]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem height_pushMap (F : C(I × G ⧸ H, G ⧸ H)) (t : I) (m : Mπ) :
    height π₀ (pushMap hHK F (t, m)) = height π₀ m := by
  by_cases h : (height π₀ m : ℝ) < 1
  · rw [pushMap_of_lt hHK F t h, height_mkCyl]
  · rw [pushMap_of_not_lt hHK F t h]

include hH hK in
theorem continuousOn_pushMap (F : C(I × G ⧸ H, G ⧸ H))
    (hF : ∀ t, ∀ x ∈ straightCore hHK, F (t, x) = x) :
    ContinuousOn (pushMap hHK F) (univ ×ˢ straightPoints hHK) := by
  rintro ⟨t, m⟩ ⟨-, hm⟩
  by_cases h1 : (height π₀ m : ℝ) < 1
  · have hV : IsOpen ((univ : Set I) ×ˢ {m : Mπ | (height π₀ m : ℝ) < 1}) :=
      isOpen_univ.prod isOpen_height_lt_one
    have hg : ContinuousOn
        (fun q : I × Mπ => mkCyl π₀ (height π₀ q.2, F (q.1, cylCoord π₀ q.2)))
        ((univ : Set I) ×ˢ {m : Mπ | (height π₀ m : ℝ) < 1}) :=
      (mkCyl π₀).continuous.comp_continuousOn
        (((height π₀).continuous.comp continuous_snd).continuousOn.prodMk
          (F.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
            (continuousOn_cylCoord.comp continuous_snd.continuousOn fun q hq => hq.2))))
    refine ((hg.continuousAt (hV.mem_nhds ⟨mem_univ t, h1⟩)).congr ?_).continuousWithinAt
    filter_upwards [hV.mem_nhds ⟨mem_univ t, h1⟩] with q hq
    exact (pushMap_of_lt hHK F q.1 hq.2).symm
  · rcases eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨⟨u, x⟩, hu, rfl⟩
    swap
    · exact absurd (height_lt_one_of_mkCyl hu x) h1
    have hy : y ∈ fixedCosets K := (mkBase_mem_straightPoints_iff hHK hK).1 hm
    have : IsClosed (K : Set G) := hK
    rw [ContinuousWithinAt, pushMap_of_not_lt hHK F t h1, nhds_mkBase, tendsto_comap_iff]
    refine Tendsto.prodMk_nhds ?_ ?_
    · have := ((height π₀).continuous.comp continuous_snd).tendsto (t, mkBase π₀ y)
      rw [Function.comp_apply, height_mkBase] at this
      refine (this.mono_left nhdsWithin_le_nhds).congr fun q => ?_
      exact (height_pushMap hHK F q.1 q.2).symm
    · rw [Filter.tendsto_def]
      intro W hW
      have hev := eventually_mkBase hHK hH hK
        (Ψ := fun q : I × G ⧸ H => cosetProjection hHK (F q))
        ((cosetProjection hHK).continuous.comp F.continuous)
        (fun x hx hxy t' => by
          rw [hF t' x ⟨hx, hxy ▸ hy⟩, hxy]) hW
      have hproj : Tendsto (proj π₀) (𝓝 (mkBase π₀ y)) (𝓝 y) := by
        have := (proj π₀).continuous.tendsto (mkBase π₀ y)
        rwa [proj_mkBase] at this
      have h2 : ∀ᶠ q : I × Mπ in 𝓝[univ ×ˢ straightPoints hHK] (t, mkBase π₀ y),
          q.2 ∈ straightPoints hHK ∧ proj π₀ q.2 ∈ W ∧ (q.2 ∈ straightPoints hHK →
            (height π₀ q.2 : ℝ) < 1 → ∀ t', cosetProjection hHK (F (t', cylCoord π₀ q.2)) ∈ W) := by
        refine (eventually_nhdsWithin_of_forall (s := univ ×ˢ straightPoints hHK)
          (a := (t, mkBase π₀ y)) fun q (hq : q ∈ univ ×ˢ straightPoints hHK) => hq.2).and ?_
        refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        exact (continuous_snd.tendsto (t, mkBase π₀ y)).eventually
          ((hproj.eventually_mem hW).and hev)
      filter_upwards [h2] with q ⟨hq, hqW, hqF⟩
      simp only [mem_preimage]
      by_cases hq1 : (height π₀ q.2 : ℝ) < 1
      · rw [pushMap_of_lt hHK F q.1 hq1, proj_mkCyl]
        exact hqF hq hq1 q.1
      · rw [pushMap_of_not_lt hHK F q.1 hq1]
        exact hqW

include hH in
theorem pushMap_mem_straightPoints (F : C(I × G ⧸ H, G ⧸ H))
    (hFH : ∀ t, ∀ x ∈ fixedCosets H, F (t, x) ∈ fixedCosets H) (t : I) {m : Mπ}
    (hm : m ∈ straightPoints hHK) : pushMap hHK F (t, m) ∈ straightPoints hHK := by
  by_cases h1 : (height π₀ m : ℝ) < 1
  · rw [pushMap_of_lt hHK F t h1]
    exact (mkCyl_mem_straightPoints_iff hHK hH h1).2
      (hFH t _ (cylCoord_mem_fixedCosets hHK hH hm h1))
  · rwa [pushMap_of_not_lt hHK F t h1]

/-- The function `δ` of the coordinates of `M_π` off the base, `0` on the base. -/
def coordDist (δ : C(G ⧸ H, ℝ))
    (m : TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap) : ℝ :=
  if (height π₀ m : ℝ) < 1 then δ (cylCoord π₀ m) else 0

include hH hK in
theorem continuousOn_coordDist (δ : C(G ⧸ H, ℝ)) (hδ : ∀ x ∈ straightCore hHK, δ x = 0) :
    ContinuousOn (coordDist hHK δ) (straightPoints hHK) := by
  intro m hm
  by_cases h1 : (height π₀ m : ℝ) < 1
  · have hg : ContinuousOn (fun m : Mπ => δ (cylCoord π₀ m)) {m : Mπ | (height π₀ m : ℝ) < 1} :=
      δ.continuous.comp_continuousOn continuousOn_cylCoord
    refine ((hg.continuousAt (isOpen_height_lt_one.mem_nhds h1)).congr ?_).continuousWithinAt
    filter_upwards [isOpen_height_lt_one.mem_nhds h1] with q hq
    exact (ite_eq_left hq).symm
  · rcases eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨⟨u, x⟩, hu, rfl⟩
    swap
    · exact absurd (height_lt_one_of_mkCyl hu x) h1
    have hy : y ∈ fixedCosets K := (mkBase_mem_straightPoints_iff hHK hK).1 hm
    rw [ContinuousWithinAt, show coordDist hHK δ (mkBase π₀ y) = 0 from ite_eq_right h1,
      Filter.tendsto_def]
    intro W hW
    have hev := eventually_mkBase hHK hH hK (Ψ := fun q : I × G ⧸ H => δ q.2)
      (δ.continuous.comp continuous_snd)
      (fun x hx hxy _ => hδ x ⟨hx, hxy ▸ hy⟩) hW
    filter_upwards [eventually_nhdsWithin_of_forall (s := straightPoints hHK) (a := mkBase π₀ y)
      fun q (hq : q ∈ straightPoints hHK) => hq,
      nhdsWithin_le_nhds hev] with q hq hqW
    by_cases hq1 : (height π₀ q : ℝ) < 1
    · rw [mem_preimage, coordDist, ite_eq_left hq1]
      exact hqW hq hq1 0
    · rw [mem_preimage, coordDist, ite_eq_right hq1]
      exact mem_of_mem_nhds hW

end Push

/-! ### Deforming cross sections -/

section Sections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- The data of `TopComb.exists_straighteningDeformation`: a deformation `F` of `G/H` fixing
`A = [N(H) ∩ N(K)]/H` and keeping `N(H)/H` in itself, and `δ ≥ 0`, vanishing on `A`, such that
`F` moves `{δ < η}` into `A` at time `1`. -/
structure StraighteningData where
  /-- The deformation of `G/H`. -/
  F : C(I × G ⧸ H, G ⧸ H)
  /-- The function measuring the distance from `A`. -/
  δ : C(G ⧸ H, ℝ)
  /-- The radius of the neighbourhood of `A` carried into `A` by `F` at time `1`. -/
  η : ℝ
  pos : 0 < η
  le_one : η ≤ 1
  zero : ∀ x, F (0, x) = x
  fix : ∀ t, ∀ x ∈ straightCore hHK, F (t, x) = x
  mapsTo : ∀ t, ∀ x ∈ fixedCosets H, F (t, x) ∈ fixedCosets H
  one : ∀ x, δ x < η → F (1, x) ∈ straightCore hHK
  dist_zero : ∀ x ∈ straightCore hHK, δ x = 0

theorem nonempty_straighteningData (hG : IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : Nonempty (StraighteningData hHK) := by
  obtain ⟨F, δ, η, h1, h2, h3, h4, h5, h6, h7⟩ := exists_straighteningDeformation hHK hG hH hK
  exact ⟨⟨F, δ, η, h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The constant cross section `t ↦ [t, a]`. -/
def constSection (a : G ⧸ H) : C(I, Mπ) :=
  (mkCyl π₀).comp ⟨fun u => (u, a), by fun_prop⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem constSection_apply (a : G ⧸ H) (u : I) : constSection hHK a u = mkCyl π₀ (u, a) :=
  rfl

/-- The constant cross sections `t ↦ [t, a]` with `a ∈ [N(H) ∩ N(K)]/H`. -/
def constSections : Set (straightSections hHK) :=
  {τ | ∃ a ∈ straightCore hHK, τ.1 = constSection hHK a}

/-- A map into the space of cross sections, given by its values. -/
def toSections {Z : Type*} [TopologicalSpace Z] (D : Z → I → Mπ)
    (hD : Continuous fun q : Z × I => D q.1 q.2)
    (hmem : ∀ z u, height π₀ (D z u) = u ∧ D z u ∈ straightPoints hHK) :
    C(Z, straightSections hHK) :=
  ⟨fun z => ⟨ContinuousMap.curry ⟨fun q : Z × I => D q.1 q.2, hD⟩ z, hmem z⟩,
    (ContinuousMap.curry ⟨fun q : Z × I => D q.1 q.2, hD⟩).continuous.subtype_mk _⟩

omit [CompactSpace G] in
@[simp]
theorem toSections_apply {Z : Type*} [TopologicalSpace Z] (D : Z → I → Mπ)
    (hD : Continuous fun q : Z × I => D q.1 q.2)
    (hmem : ∀ z u, height π₀ (D z u) = u ∧ D z u ∈ straightPoints hHK) (z : Z) (u : I) :
    (toSections hHK D hD hmem z).1 u = D z u :=
  rfl

omit [CompactSpace G] in
theorem continuous_sectionEval : Continuous fun q : straightSections hHK × I => q.1.1 q.2 :=
  ContinuousEval.continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- A homotopy relative to `S`, from its values. -/
def homotopyRelOfFix {X : Type*} [TopologicalSpace X] {S : Set X} {f₀ f₁ : C(X, X)}
    (D : C(I × X, X)) (h0 : ∀ x, D (0, x) = f₀ x) (h1 : ∀ x, D (1, x) = f₁ x)
    (hfix : ∀ t, ∀ x ∈ S, D (t, x) = x) (hS : ∀ x ∈ S, f₀ x = x) : f₀.HomotopyRel f₁ S where
  toFun := D
  continuous_toFun := D.continuous
  map_zero_left := h0
  map_one_left := h1
  prop' t x hx := (hfix t x hx).trans (hS x hx).symm

/-- The end `x ↦ D(1, x)` of a homotopy. -/
def homotopyEnd {X : Type*} [TopologicalSpace X] (D : C(I × X, X)) : C(X, X) :=
  D.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩

variable {hHK} (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (D : StraighteningData hHK)

/-! #### The deformation `D₁` -/

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem pushMap_zero (m : Mπ) : pushMap hHK D.F (0, m) = m := by
  by_cases h1 : (height π₀ m : ℝ) < 1
  · rw [pushMap_of_lt hHK D.F 0 h1, D.zero, mkCyl_height_cylCoord h1]
  · exact pushMap_of_not_lt hHK D.F 0 h1

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem pushMap_mkCyl_of_mem (t u : I) {a : G ⧸ H} (ha : a ∈ straightCore hHK) :
    pushMap hHK D.F (t, mkCyl π₀ (u, a)) = mkCyl π₀ (u, a) := by
  by_cases hu : (u : ℝ) < 1
  · rw [pushMap_mkCyl hHK D.F t hu, D.fix t a ha]
  · exact pushMap_of_not_lt hHK D.F t (by rwa [height_mkCyl])

/-- **The deformation `D₁`**: the deformation `F` applied to the coordinates of cross
sections. -/
def pushSections : C(I × straightSections hHK, straightSections hHK) :=
  toSections hHK (fun p u => pushMap hHK D.F (p.1, p.2.1 u))
    ((continuousOn_pushMap hHK hH hK D.F D.fix).comp_continuous
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_sectionEval hHK).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      fun q => ⟨mem_univ _, (q.1.2.2 q.2).2⟩)
    fun p u => ⟨(height_pushMap hHK D.F _ _).trans (p.2.2 u).1,
      pushMap_mem_straightPoints hHK hH D.F D.mapsTo _ (p.2.2 u).2⟩

theorem pushSections_apply (t : I) (τ : straightSections hHK) (u : I) :
    (pushSections hH hK D (t, τ)).1 u = pushMap hHK D.F (t, τ.1 u) :=
  rfl

theorem pushSections_zero (τ : straightSections hHK) : pushSections hH hK D (0, τ) = τ :=
  Subtype.ext (ContinuousMap.ext fun _ => pushMap_zero D _)

theorem pushSections_fix (t : I) {τ : straightSections hHK} (hτ : τ ∈ constSections hHK) :
    pushSections hH hK D (t, τ) = τ := by
  obtain ⟨a, ha, hτa⟩ := hτ
  refine Subtype.ext (ContinuousMap.ext fun u => ?_)
  rw [pushSections_apply, hτa, constSection_apply, pushMap_mkCyl_of_mem D t u ha]

/-! #### The function `f` -/

/-- The function `u ↦ max(1 - u, η - δ(x(u)))` of a cross section `σ(u) = [u, x(u)]`. -/
def boundFunction (τ : straightSections hHK) (u : I) : ℝ :=
  max (1 - (u : ℝ)) (D.η - coordDist hHK D.δ (τ.1 u))

include hH hK in
theorem continuous_boundFunction :
    Continuous fun q : straightSections hHK × I => boundFunction D q.1 q.2 :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).max
    (continuous_const.sub ((continuousOn_coordDist hHK hH hK D.δ D.dist_zero).comp_continuous
      (continuous_sectionEval hHK) fun q => (q.1.2 q.2).2))

/-- **The function `f(σ)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 240):
half the minimum over `u` of `max(1 - u, η - δ(x(u)))`, for `σ(u) = [u, x(u)]`. -/
def sectionBound (τ : straightSections hHK) : ℝ :=
  sInf (boundFunction D τ '' univ) / 2

include hH hK in
theorem continuous_sectionBound : Continuous (sectionBound D) :=
  (isCompact_univ.continuous_sInf (continuous_boundFunction hH hK D)).div_const 2

omit [CompactSpace G] in
theorem coordDist_one (τ : straightSections hHK) : coordDist hHK D.δ (τ.1 1) = 0 := by
  have h : ¬ (height π₀ (τ.1 1) : ℝ) < 1 := by
    rw [(τ.2 1).1]
    simp
  exact ite_eq_right h

include hH hK in
theorem sectionBound_pos (τ : straightSections hHK) : 0 < sectionBound D τ := by
  have hc : Continuous (boundFunction D τ) :=
    (continuous_boundFunction hH hK D).comp (continuous_const.prodMk continuous_id)
  obtain ⟨u, -, hu⟩ := (isCompact_univ.image hc).sInf_mem (univ_nonempty.image _)
  rw [sectionBound, ← hu]
  refine half_pos ?_
  by_cases h1 : (u : ℝ) < 1
  · exact lt_max_of_lt_left (by linarith)
  · obtain rfl : u = 1 := le_antisymm le_one' (not_lt.1 (by simpa using h1))
    refine lt_max_of_lt_right ?_
    rw [coordDist_one D τ, sub_zero]
    exact D.pos

include hH hK in
theorem sectionBound_le (τ : straightSections hHK) : sectionBound D τ ≤ 1 / 2 := by
  have hc : Continuous (boundFunction D τ) :=
    (continuous_boundFunction hH hK D).comp (continuous_const.prodMk continuous_id)
  have h := csInf_le (isCompact_univ.image hc).bddBelow (mem_image_of_mem _ (mem_univ 1))
  have h1 : boundFunction D τ 1 = D.η := by
    rw [boundFunction, coordDist_one D τ, Set.Icc.coe_one, sub_self, sub_zero,
      max_eq_right D.pos.le]
  rw [sectionBound]
  linarith [D.le_one]

include hH hK in
theorem coordDist_lt (τ : straightSections hHK) {u : I}
    (hu : 1 - (u : ℝ) ≤ sectionBound D τ) : coordDist hHK D.δ (τ.1 u) < D.η := by
  have hc : Continuous (boundFunction D τ) :=
    (continuous_boundFunction hH hK D).comp (continuous_const.prodMk continuous_id)
  have h := csInf_le (isCompact_univ.image hc).bddBelow (mem_image_of_mem _ (mem_univ u))
  have hpos := sectionBound_pos hH hK D τ
  rw [sectionBound] at hu hpos
  by_contra hE
  have : boundFunction D τ u = 1 - u :=
    max_eq_left (by linarith [not_lt.1 hE, u.2.2])
  linarith

/-- Near the base, after `D₁` the coordinates lie in `[N(H) ∩ N(K)]/H`. -/
theorem exists_pushSections_one (τ : straightSections hHK) {v : I} (hv : (v : ℝ) < 1)
    (hvf : 1 - (v : ℝ) ≤ sectionBound D τ) :
    ∃ a ∈ straightCore hHK, (pushSections hH hK D (1, τ)).1 v = mkCyl π₀ (v, a) := by
  have hE := coordDist_lt hH hK D τ hvf
  have hh : (height π₀ (τ.1 v) : ℝ) < 1 := by rw [(τ.2 v).1]; exact hv
  rw [coordDist, ite_eq_left hh] at hE
  refine ⟨_, D.one _ hE, ?_⟩
  rw [pushSections_apply, pushMap_of_lt hHK D.F 1 hh, (τ.2 v).1]

/-! #### The deformation `D₂` -/

/-- The height `1 - s f(σ)`. -/
def cutLevel (s : I) (τ : straightSections hHK) : I :=
  Set.projIcc 0 1 zero_le_one (1 - sectionBound D τ * s)

include hH hK in
theorem coe_cutLevel (s : I) (τ : straightSections hHK) :
    (cutLevel D s τ : ℝ) = 1 - sectionBound D τ * s := by
  have h0 := (sectionBound_pos hH hK D τ).le
  have h1 := sectionBound_le hH hK D τ
  rw [cutLevel, Set.projIcc_of_mem]
  constructor <;> nlinarith [s.2.1, s.2.2]

include hH hK in
theorem continuous_cutLevel : Continuous fun p : I × straightSections hHK => cutLevel D p.1 p.2 :=
  continuous_projIcc.comp (continuous_const.sub (((continuous_sectionBound hH hK D).comp
    continuous_snd).mul (continuous_subtype_val.comp continuous_fst)))

/-- **The deformation `D₂`**: `σ ↦ (u ↦ [u, x(min(u, 1 - s f(σ)))])`, applied after `D₁`. -/
def flattenSections : C(I × straightSections hHK, straightSections hHK) :=
  toSections hHK (fun p u => raise π₀ (u, (pushSections hH hK D (1, p.2)).1
      (min u (cutLevel D p.1 p.2))))
    ((raise π₀).continuous.comp (continuous_snd.prodMk ((continuous_sectionEval hHK).comp
      (((pushSections hH hK D).continuous.comp (continuous_const.prodMk
        (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.min ((continuous_cutLevel hH hK D).comp continuous_fst))))))
    fun p u => by
      set τ' := pushSections hH hK D (1, p.2)
      refine ⟨?_, ?_⟩
      · rw [height_raise, (τ'.2 _).1]
        exact max_eq_right (min_le_left _ _)
      by_cases hu : u ≤ cutLevel D p.1 p.2
      · rw [min_eq_left hu, raise_of_le (le_of_eq (τ'.2 u).1.symm)]
        exact (τ'.2 u).2
      · have hc : (cutLevel D p.1 p.2 : ℝ) < 1 :=
          lt_of_lt_of_le (not_le.1 hu) le_one'
        rw [min_eq_right (not_le.1 hu).le]
        obtain ⟨a, ha, hτa⟩ := exists_pushSections_one hH hK D p.2 hc (by
          rw [coe_cutLevel hH hK D]
          nlinarith [p.1.2.2, sectionBound_pos hH hK D p.2])
        rw [hτa, raise_mkCyl, max_eq_right (not_le.1 hu).le]
        exact mkCyl_mem_straightPoints_of_mem hHK hH hK ha u

theorem flattenSections_apply (s : I) (τ : straightSections hHK) (u : I) :
    (flattenSections hH hK D (s, τ)).1 u =
      raise π₀ (u, (pushSections hH hK D (1, τ)).1 (min u (cutLevel D s τ))) :=
  rfl

theorem flattenSections_zero (τ : straightSections hHK) :
    flattenSections hH hK D (0, τ) = pushSections hH hK D (1, τ) := by
  refine Subtype.ext (ContinuousMap.ext fun u => ?_)
  have hc : cutLevel D 0 τ = 1 := by
    rw [cutLevel, Set.Icc.coe_zero, mul_zero, sub_zero]
    exact Set.projIcc_right _
  rw [flattenSections_apply, hc, min_eq_left le_one',
    raise_of_le (le_of_eq ((pushSections hH hK D (1, τ)).2 u).1.symm)]

theorem flattenSections_fix (s : I) {τ : straightSections hHK} (hτ : τ ∈ constSections hHK) :
    flattenSections hH hK D (s, τ) = τ := by
  refine Subtype.ext (ContinuousMap.ext fun u => ?_)
  obtain ⟨a, ha, hτa⟩ := id hτ
  rw [flattenSections_apply, pushSections_fix hH hK D 1 hτ, hτa, constSection_apply,
    constSection_apply, raise_mkCyl, max_eq_right (min_le_left _ _)]

/-! #### The deformation `D₃` -/

/-- The height `s (1 - f(σ))`. -/
def sweepLevel (s : I) (τ : straightSections hHK) : I :=
  Set.projIcc 0 1 zero_le_one ((1 - sectionBound D τ) * s)

include hH hK in
theorem coe_sweepLevel (s : I) (τ : straightSections hHK) :
    (sweepLevel D s τ : ℝ) = (1 - sectionBound D τ) * s := by
  have h0 := (sectionBound_pos hH hK D τ).le
  have h1 := sectionBound_le hH hK D τ
  rw [sweepLevel, Set.projIcc_of_mem]
  constructor <;> nlinarith [s.2.1, s.2.2]

include hH hK in
theorem sweepLevel_lt_one (s : I) (τ : straightSections hHK) : (sweepLevel D s τ : ℝ) < 1 := by
  have h0 := sectionBound_pos hH hK D τ
  have h1 := sectionBound_le hH hK D τ
  rw [coe_sweepLevel hH hK D]
  nlinarith [mul_le_mul_of_nonneg_left s.2.2 (by linarith : 0 ≤ 1 - sectionBound D τ)]

include hH hK in
theorem continuous_sweepLevel :
    Continuous fun p : I × straightSections hHK => sweepLevel D p.1 p.2 :=
  continuous_projIcc.comp ((continuous_const.sub ((continuous_sectionBound hH hK D).comp
    continuous_snd)).mul (continuous_subtype_val.comp continuous_fst))

/-- The cross section after `D₁` and `D₂`. -/
def flatSection (τ : straightSections hHK) : straightSections hHK :=
  flattenSections hH hK D (1, τ)

theorem continuous_flatSection : Continuous (flatSection hH hK D) :=
  (flattenSections hH hK D).continuous.comp (continuous_const.prodMk continuous_id)

open scoped Classical in
/-- The values of `D₃`: `u ↦ σ(u)` for `u ≥ b`, `u ↦ [u, x(b)]` for `u < b`. -/
def sweepValue (p : I × straightSections hHK) (u : I) : Mπ :=
  if sweepLevel D p.1 p.2 ≤ u then (flatSection hH hK D p.2).1 u
  else mkCyl π₀ (u, cylCoord π₀ ((flatSection hH hK D p.2).1 (sweepLevel D p.1 p.2)))

theorem continuous_sweepValue :
    Continuous fun q : (I × straightSections hHK) × I => sweepValue hH hK D q.1 q.2 := by
  have hev : Continuous fun q : (I × straightSections hHK) × I =>
      (flatSection hH hK D q.1.2).1 (sweepLevel D q.1.1 q.1.2) :=
    (continuous_sectionEval hHK).comp (((continuous_flatSection hH hK D).comp
      (continuous_snd.comp continuous_fst)).prodMk
      ((continuous_sweepLevel hH hK D).comp continuous_fst))
  have hlt : ∀ q : (I × straightSections hHK) × I,
      (height π₀ ((flatSection hH hK D q.1.2).1 (sweepLevel D q.1.1 q.1.2)) : ℝ) < 1 :=
    fun q => by
      rw [((flatSection hH hK D q.1.2).2 _).1]
      exact sweepLevel_lt_one hH hK D _ _
  refine Continuous.if_le ?_ ?_ ((continuous_sweepLevel hH hK D).comp continuous_fst)
    continuous_snd ?_
  · exact (continuous_sectionEval hHK).comp (((continuous_flatSection hH hK D).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  · exact (mkCyl π₀).continuous.comp (continuous_snd.prodMk
      (continuousOn_cylCoord.comp_continuous hev hlt))
  · intro q (hq : sweepLevel D q.1.1 q.1.2 = q.2)
    have h := hlt q
    rw [hq] at h ⊢
    set τ := flatSection hH hK D q.1.2
    calc τ.1 q.2 = mkCyl π₀ (height π₀ (τ.1 q.2), cylCoord π₀ (τ.1 q.2)) :=
          (mkCyl_height_cylCoord h).symm
      _ = _ := by rw [(τ.2 q.2).1]

theorem sweepValue_mem (p : I × straightSections hHK) (u : I) :
    height π₀ (sweepValue hH hK D p u) = u ∧ sweepValue hH hK D p u ∈ straightPoints hHK := by
  set τ'' := flatSection hH hK D p.2
  by_cases hu : sweepLevel D p.1 p.2 ≤ u
  · rw [sweepValue, ite_eq_left hu]
    exact τ''.2 u
  · rw [sweepValue, ite_eq_right hu]
    have hb := sweepLevel_lt_one hH hK D p.1 p.2
    have hu1 : (u : ℝ) < 1 := lt_trans (not_le.1 hu) hb
    have hh : (height π₀ (τ''.1 (sweepLevel D p.1 p.2)) : ℝ) < 1 := by
      rw [(τ''.2 _).1]
      exact hb
    exact ⟨height_mkCyl _, (mkCyl_mem_straightPoints_iff hHK hH hu1).2
      (cylCoord_mem_fixedCosets hHK hH (τ''.2 _).2 hh)⟩

/-- **The deformation `D₃`** ("Alexander deformation"): `σ ↦ (u ↦ [u, x(max(u, b))])` with
`b = s (1 - f(σ))`, applied after `D₁` and `D₂`. -/
def sweepSections : C(I × straightSections hHK, straightSections hHK) :=
  toSections hHK (sweepValue hH hK D) (continuous_sweepValue hH hK D) (sweepValue_mem hH hK D)

theorem sweepSections_zero (τ : straightSections hHK) :
    sweepSections hH hK D (0, τ) = flattenSections hH hK D (1, τ) := by
  refine Subtype.ext (ContinuousMap.ext fun u => ?_)
  have hb : sweepLevel D 0 τ = 0 := by
    rw [sweepLevel, Set.Icc.coe_zero, mul_zero]
    exact Set.projIcc_left _
  change sweepValue hH hK D (0, τ) u = _
  rw [sweepValue, hb, ite_eq_left (nonneg' : (0 : I) ≤ u)]
  rfl

theorem sweepSections_fix (s : I) {τ : straightSections hHK} (hτ : τ ∈ constSections hHK) :
    sweepSections hH hK D (s, τ) = τ := by
  refine Subtype.ext (ContinuousMap.ext fun u => ?_)
  have hτ' : flatSection hH hK D τ = τ := flattenSections_fix hH hK D 1 hτ
  obtain ⟨a, ha, hτa⟩ := id hτ
  change sweepValue hH hK D (s, τ) u = _
  rw [sweepValue, hτ', hτa]
  split_ifs
  · rfl
  · rw [constSection_apply, constSection_apply, cylCoord_mkCyl (sweepLevel_lt_one hH hK D s τ)]

theorem sweepSections_one_mem (τ : straightSections hHK) :
    sweepSections hH hK D (1, τ) ∈ constSections hHK := by
  set c := sweepLevel D 1 τ
  have hc : (c : ℝ) = 1 - sectionBound D τ := by
    rw [coe_sweepLevel hH hK D, Set.Icc.coe_one, mul_one]
  have hcc : cutLevel D 1 τ = c := by
    apply Subtype.ext
    rw [coe_cutLevel hH hK D, hc, Set.Icc.coe_one, mul_one]
  obtain ⟨a, ha, hτa⟩ := exists_pushSections_one hH hK D τ (sweepLevel_lt_one hH hK D 1 τ)
    (by rw [hc]; simp)
  have hflat : ∀ u, c ≤ u → (flatSection hH hK D τ).1 u = mkCyl π₀ (u, a) := by
    intro u hu
    change (flattenSections hH hK D (1, τ)).1 u = _
    rw [flattenSections_apply, hcc, min_eq_right hu, hτa, raise_mkCyl, max_eq_right hu]
  refine ⟨a, ha, ContinuousMap.ext fun u => ?_⟩
  change sweepValue hH hK D (1, τ) u = _
  rw [sweepValue, constSection_apply]
  split_ifs with hu
  · exact hflat u hu
  · rw [hflat c le_rfl, cylCoord_mkCyl (sweepLevel_lt_one hH hK D 1 τ)]

/-! #### The deformation of cross sections -/

/-- **The deformation of the space of cross sections** onto the constant cross sections
`t ↦ [t, a]`, `a ∈ [N(H) ∩ N(K)]/H`, fixing them: `D₁`, then `D₂`, then `D₃`. -/
def sectionDeformation :
    (ContinuousMap.id (straightSections hHK)).HomotopyRel
      (homotopyEnd (sweepSections hH hK D)) (constSections hHK) :=
  ((homotopyRelOfFix (pushSections hH hK D) (pushSections_zero hH hK D) (fun _ => rfl)
      (fun t _ hτ => pushSections_fix hH hK D t hτ) fun _ _ => rfl).trans
    (homotopyRelOfFix (f₀ := homotopyEnd (pushSections hH hK D)) (flattenSections hH hK D)
      (flattenSections_zero hH hK D) (fun _ => rfl) (fun t _ hτ => flattenSections_fix hH hK D t hτ)
      fun _ hτ => pushSections_fix hH hK D 1 hτ)).trans
    (homotopyRelOfFix (f₀ := homotopyEnd (flattenSections hH hK D)) (sweepSections hH hK D)
      (sweepSections_zero hH hK D) (fun _ => rfl) (fun t _ hτ => sweepSections_fix hH hK D t hτ)
      fun _ hτ => flattenSections_fix hH hK D 1 hτ)

end Sections

/-! ### `[N(H) ∩ N(K)]/H` in `Homeo_I^G(M_π)` -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

instance normal_subgroupOf_normalizer_inf (H K : Subgroup G) :
    (H.subgroupOf (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact (Subgroup.mem_normalizer_iff.1 (Subgroup.mem_inf.1 g.2).1 n).1 hn⟩

variable [CompactSpace G] {H K : Subgroup G} (hHK : H ≤ K)

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap

/-- **`[N(H) ∩ N(K)]/H` as a subgroup of `Homeo_I^G(M_π)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 238): the isomorphism of `[N(H) ∩ N(K)]/H` onto the image of the
action of `N(H) ∩ N(K)` on `M_π` by right translations. -/
def straighteningQuotientEquiv :
    (↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) ⧸
      H.subgroupOf (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) ≃*
      (straighteningHom hHK).range :=
  (QuotientGroup.quotientMulEquivOfEq (straighteningHom_ker hHK).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

omit [CompactSpace G] in
@[simp]
theorem straighteningQuotientEquiv_mk
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    (straighteningQuotientEquiv hHK n : straighteningGroup hHK) = straighteningHom hHK n :=
  rfl

/-- **`Homeo_I^G(M_π)` is a topological group** (Bredon, *Introduction to Compact Transformation
Groups*, p. 238): for a compact group `G` and closed subgroups `H ⊆ K`, with the compact-open
topology. -/
theorem isTopologicalGroup_straighteningGroup (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : IsTopologicalGroup (straighteningGroup hHK) := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have := MappingCylinder.compactSpace π₀
  infer_instance

theorem continuous_straighteningHom (hG : IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    Continuous (straighteningHom hHK) := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have : T2Space G := hG.t2Space
  set P := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have hPc : IsClosed (P : Set G) := (isClosed_normalizer hH).inter (isClosed_normalizer hK)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc.isCompact
  refine continuous_induced_rng.2 ?_
  change Continuous fun n : P => ((straighteningHom hHK n : straighteningGroup hHK) : Mπ ≃ₜ Mπ)
  rw [continuous_homeomorph_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  let Q : P × (I × G) → P × Mπ := fun p => (p.1, cylinderQuotientMap hHK p.2)
  have hQ : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous
    (fun p => by
      obtain ⟨q, hq⟩ := surjective_cylinderQuotientMap hHK p.2
      exact ⟨(p.1, q), Prod.ext rfl hq⟩)
    (continuous_fst.prodMk ((cylinderQuotientMap hHK).continuous.comp continuous_snd))
  rw [hQ.continuous_iff]
  have : (Function.uncurry fun n : P =>
      (((straighteningHom hHK n : straighteningGroup hHK) : Mπ ≃ₜ Mπ) : C(Mπ, Mπ))) ∘ Q =
      fun p : P × (I × G) => mkCyl π₀ (p.2.1, ((p.2.2 * (p.1 : G)⁻¹ : G) : G ⧸ H)) := by
    funext p
    exact straighteningHom_apply_mkCyl hHK p.1 p.2.1 p.2.2
  rw [this]
  exact (mkCyl π₀).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_quot_mk.comp ((continuous_snd.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst).inv)))

/-- **The embedding of `[N(H) ∩ N(K)]/H` in `Homeo_I^G(M_π)`** (Bredon, *Introduction to Compact
Transformation Groups*, p. 238): for a compact Lie group `G` and closed subgroups `H ⊆ K`, the
monomorphism of `[N(H) ∩ N(K)]/H` into `Homeo_I^G(M_π)` is a closed embedding. -/
theorem isClosedEmbedding_straighteningQuotient (hG : IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    IsClosedEmbedding fun x : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) ⧸
        H.subgroupOf (Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)) =>
      (straighteningQuotientEquiv hHK x : straighteningGroup hHK) := by
  have := t2Space_cylinder (hHK := hHK) hH hK
  have : T2Space G := hG.t2Space
  set P := Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G)
  have hPc : IsClosed (P : Set G) := (isClosed_normalizer hH).inter (isClosed_normalizer hK)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPc.isCompact
  refine Continuous.isClosedEmbedding ?_ (fun x y hxy => ?_)
  · refine (QuotientGroup.isQuotientMap_mk (H.subgroupOf P)).continuous_iff.2 ?_
    exact continuous_straighteningHom hHK hG hH hK
  · exact (straighteningQuotientEquiv hHK).injective (Subtype.ext hxy)

variable (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))

theorem sectionHomeomorph_straighteningHom
    (n : ↥(Subgroup.normalizer (H : Set G) ⊓ Subgroup.normalizer (K : Set G))) :
    (sectionHomeomorph hHK hH hK (straighteningHom hHK n) : C(I, Mπ)) =
      constSection hHK (((n : G)⁻¹ : G) : G ⧸ H) := by
  ext u
  rw [sectionHomeomorph_apply_apply, identitySection_apply, straighteningHom_apply_mkCyl, one_mul,
    constSection_apply]

theorem sectionHomeomorph_mem_constSections_iff (φ : straighteningGroup hHK) :
    sectionHomeomorph hHK hH hK φ ∈ constSections hHK ↔ φ ∈ (straighteningHom hHK).range := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨n, hn, rfl⟩ := (mem_straightCore_iff hHK hH hK).1 ha
    refine ⟨⟨n⁻¹, Subgroup.inv_mem _ hn⟩, (sectionHomeomorph hHK hH hK).injective
      (Subtype.ext ?_)⟩
    rw [sectionHomeomorph_straighteningHom, h]
    change constSection hHK (((n⁻¹)⁻¹ : G) : G ⧸ H) = _
    rw [inv_inv]
  · rintro ⟨n, rfl⟩
    exact ⟨_, (mk_mem_straightCore_iff hHK hH hK).2 (Subgroup.inv_mem _ n.2),
      sectionHomeomorph_straighteningHom hHK hH hK n⟩

include hH hK in
/-- **The Straightening Lemma** (Bredon, *Introduction to Compact Transformation Groups*, Lemma
V.4.1, p. 238). For a compact Lie group `G` and closed subgroups `H ⊆ K`, the image of
`[N(H) ∩ N(K)]/H` (`TopComb.straighteningQuotientEquiv`) is a strong deformation retract of
`Homeo_I^G(M_π)`, `π : G/H → G/K`: there is a retraction `r` onto it and a homotopy from the
identity to `r` fixing it. -/
theorem exists_strongDeformationRetraction_straighteningGroup (hG : IsFiniteDimRealLieGroup G) :
    ∃ r : C(straighteningGroup hHK, ((straighteningHom hHK).range : Set (straighteningGroup hHK))),
      (∀ x : ((straighteningHom hHK).range : Set (straighteningGroup hHK)), r x = x) ∧
      Nonempty ((ContinuousMap.id (straighteningGroup hHK)).HomotopyRel
        ((ContinuousMap.subtypeVal _).comp r)
        ((straighteningHom hHK).range : Set (straighteningGroup hHK))) := by
  obtain ⟨D⟩ := nonempty_straighteningData hHK hG hH hK
  set e := sectionHomeomorph hHK hH hK
  set Φ := sectionDeformation hH hK D
  refine exists_strong_deformation_retraction_of_homotopy
    (F := fun p => e.symm (Φ (p.1, e p.2))) ?_ (fun φ => ?_) (fun φ => ?_) (fun t φ hφ => ?_)
  · exact e.symm.continuous.comp
      (Φ.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · change e.symm (Φ (0, e φ)) = φ
    rw [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.id_apply, e.symm_apply_apply]
  · change e.symm (Φ (1, e φ)) ∈ (straighteningHom hHK).range
    rw [ContinuousMap.HomotopyWith.apply_one, ← sectionHomeomorph_mem_constSections_iff hHK hH hK,
      e.apply_symm_apply]
    exact sweepSections_one_mem hH hK D (e φ)
  · change e.symm (Φ (t, e φ)) = φ
    rw [Φ.eq_fst t ((sectionHomeomorph_mem_constSections_iff hHK hH hK φ).2 hφ),
      ContinuousMap.id_apply, e.symm_apply_apply]

end Main

end TopComb
