module

public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoinAssoc
public import TopComb.EquivariantHomotopy.HomotopyRepLie.SublevelRetracts

/-!
# Joins of equivariant neighbourhood retracts

Let `G` be a compact Lie group. The join of two compact `G`-ENRs is a compact `G`-ENR
(`IsGENR.pairJoin`). In particular it has the `G`-homotopy type of a `G`-complex, without a
condition on the products `G/H × G/K`; compare T. tom Dieck, *Transformation Groups*, II (10.4) and
(10.7).

For a compact `G`-ENR `X`, an equivariant retract of a neighbourhood `N` in the representation `V`,
the points `(t x, t)` of `V × ℝ` form a cone on `X`. Let `φ` be an invariant function on `V` which
is `1` on `X` and has support in `N`. The function `A(v, t) = t φ(v / t)` extends the coordinate `t`
of the cone, and where it is positive the retraction of `v / t` is defined (`ConeCoordinates`).
From the functions `A` and `A'` for `X` and `Y` one obtains the weight `A / (A + A')` and an
equivariant retraction onto the join.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped Manifold ContDiff unitInterval

namespace TopComb

universe u v

/-- **Coordinates of a cone.** A `G`-ENR `space`, a map `κ : X × I → space` which is constant on
`X × 0`, an invariant function `A ≥ 0` with `A(κ(x, t)) = t`, and a map `q` from the set `A > 0` to
`X` with `q(κ(x, t)) = x` for `t > 0`. -/
structure ConeCoordinates (G : Type u) [Group G] [TopologicalSpace G] (X : Type v)
    [TopologicalSpace X] [MulAction G X] where
  /-- The surrounding space. -/
  space : Type
  /-- Its topology. -/
  [top : TopologicalSpace space]
  /-- The action. -/
  [act : MulAction G space]
  isGENR : IsGENR G space
  /-- The map from `X × I`. -/
  cone : X → I → space
  continuous_cone : Continuous fun p : X × I ↦ cone p.1 p.2
  cone_zero : ∀ x x', cone x 0 = cone x' 0
  cone_smul : ∀ (g : G) x t, cone (g • x) t = g • cone x t
  /-- The extension of the coordinate `t`. -/
  weight : space → ℝ
  continuous_weight : Continuous weight
  weight_nonneg : ∀ z, 0 ≤ weight z
  weight_smul : ∀ (g : G) z, weight (g • z) = weight z
  weight_cone : ∀ x t, weight (cone x t) = t
  /-- The retraction to `X`. -/
  point : space → X
  continuousOn_point : ContinuousOn point {z | 0 < weight z}
  point_smul : ∀ (g : G) z, 0 < weight z → point (g • z) = g • point z
  point_cone : ∀ x t, 0 < t → point (cone x t) = x

attribute [instance] ConeCoordinates.top ConeCoordinates.act

section Existence

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- The function `(v, t) ↦ t φ(v / t)` for `t > 0`, extended by zero, is continuous if `φ` is
continuous and bounded by `1`. -/
theorem continuous_max_mul_comp_inv_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : V → ℝ} (hφ : Continuous φ) (h0 : ∀ v, 0 ≤ φ v) (h1 : ∀ v, φ v ≤ 1) :
    Continuous fun z : V × ℝ ↦ max z.2 0 * φ (z.2⁻¹ • z.1) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  by_cases hz : z.2 = 0
  · have h2 : (fun z : V × ℝ ↦ max z.2 0 * φ (z.2⁻¹ • z.1)) z = 0 := by simp [hz]
    change Filter.Tendsto _ _ (𝓝 ((fun z : V × ℝ ↦ max z.2 0 * φ (z.2⁻¹ • z.1)) z))
    rw [h2]
    refine squeeze_zero (g := fun z : V × ℝ ↦ max z.2 0)
      (fun w ↦ mul_nonneg (le_max_right _ _) (h0 _))
      (fun w ↦ mul_le_of_le_one_right (le_max_right _ _) (h1 _)) ?_
    have h3 : Continuous fun z : V × ℝ ↦ max z.2 0 := by fun_prop
    have h4 := h3.tendsto z
    simpa [hz] using h4
  · have h2 : ContinuousAt (fun z : V × ℝ ↦ z.2⁻¹ • z.1) z :=
      (continuousAt_snd.inv₀ hz).smul continuousAt_fst
    exact (by fun_prop : Continuous fun z : V × ℝ ↦ max z.2 0).continuousAt.mul
      (hφ.continuousAt.comp h2)

/-- Cone coordinates for an equivariant retract `X` of an invariant open subset `N` of a
representation `V`. -/
theorem nonempty_coneCoordinates_of_retraction
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [ContinuousSMul G V] {X : Type v} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    {e : X → V} {N : Set V} {r : V → X} (he : Continuous e)
    (heG : ∀ (g : G) x, e (g • x) = g • e x) (hN : IsOpen N) (heN : ∀ x, e x ∈ N)
    (hNG : ∀ (g : G), ∀ v ∈ N, g • v ∈ N) (hr : ContinuousOn r N) (hre : ∀ x, r (e x) = x)
    (hrG : ∀ (g : G), ∀ v ∈ N, r (g • v) = g • r v) : Nonempty (ConeCoordinates G X) := by
  have := hG.isTopologicalGroup
  let _ : DistribMulAction G ℝ :=
    { smul := fun _ t ↦ t
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  have htriv (g : G) (t : ℝ) : g • t = t := rfl
  have : SMulCommClass G ℝ ℝ := ⟨fun _ _ _ ↦ rfl⟩
  have : ContinuousSMul G ℝ := ⟨continuous_snd⟩
  obtain ⟨φ, hφ, hφG, hφ0, hφ1, hsupp, U, -, -, hXU, hU1⟩ : ∃ χ : V → ℝ,
      ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧
        (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ tsupport χ ⊆ N ∧
          ∃ U : Set V, IsOpen U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
            range e ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
    obtain ⟨-, d, cs, hL⟩ := hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hL
    have : ContMDiffSMul (𝓡 d) 𝓘(ℝ, V) ∞ G V := contMDiffSMul_of_continuousSMul (𝓡 d) G V
    refine exists_invariant_contMDiff_cutoff (𝓡 d) (isCompact_range he).isClosed ?_ hN
      (fun g v hv ↦ hNG g v hv) (range_subset_iff.2 fun x ↦ heN x)
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, heG g x⟩
  have hinv (g : G) (v : V) (t : ℝ) : t⁻¹ • g • v = g • t⁻¹ • v :=
    (smul_comm g _ v).symm
  have hpos {z : V × ℝ} (hz : 0 < max z.2 0 * φ (z.2⁻¹ • z.1)) :
      0 < z.2 ∧ z.2⁻¹ • z.1 ∈ N := by
    constructor
    · by_contra h
      rw [max_eq_right (not_lt.1 h), zero_mul] at hz
      exact lt_irrefl _ hz
    · refine hsupp (subset_tsupport φ fun h ↦ ?_)
      rw [h, mul_zero] at hz
      exact lt_irrefl _ hz
  refine ⟨{
    space := V × ℝ
    isGENR := (isGENR_representation G _).prod hG (isGENR_representation G ℝ)
    cone := fun x t ↦ ((t : ℝ) • e x, t)
    continuous_cone := ?_
    cone_zero := fun x x' ↦ by simp
    cone_smul := fun g x t ↦ Prod.ext ?_ rfl
    weight := fun z ↦ max z.2 0 * φ (z.2⁻¹ • z.1)
    continuous_weight := continuous_max_mul_comp_inv_smul hφ.continuous hφ0 hφ1
    weight_nonneg := fun z ↦ mul_nonneg (le_max_right _ _) (hφ0 _)
    weight_smul := fun g z ↦ ?_
    weight_cone := fun x t ↦ ?_
    point := fun z ↦ r (z.2⁻¹ • z.1)
    continuousOn_point := ?_
    point_smul := fun g z hz ↦ ?_
    point_cone := fun x t ht ↦ ?_ }⟩
  · fun_prop
  · change (t : ℝ) • e (g • x) = g • (t : ℝ) • e x
    rw [smul_comm g (t : ℝ), heG]
  · change max z.2 0 * φ (z.2⁻¹ • g • z.1) = _
    rw [hinv, hφG]
  · change max (t : ℝ) 0 * φ ((t : ℝ)⁻¹ • (t : ℝ) • e x) = t
    rcases eq_or_ne (t : ℝ) 0 with h | h
    · rw [h, max_self, zero_mul]
    · rw [inv_smul_smul₀ h, hU1 _ (hXU (mem_range_self x)), mul_one, max_eq_left t.2.1]
  · refine hr.comp (fun z hz ↦ ?_) fun z hz ↦ (hpos hz).2
    exact ((continuousAt_snd.inv₀ (hpos hz).1.ne').smul continuousAt_fst).continuousWithinAt
  · change r (z.2⁻¹ • g • z.1) = _
    rw [hinv]
    exact hrG g _ (hpos hz).2
  · change r ((t : ℝ)⁻¹ • (t : ℝ) • e x) = x
    rw [inv_smul_smul₀ (show (t : ℝ) ≠ 0 from (show (0 : ℝ) < t from ht).ne'), hre]

/-- **Cones on compact `G`-ENRs.** A nonempty compact `G`-ENR has cone coordinates. -/
theorem IsGENR.nonempty_coneCoordinates (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {X : Type v} [TopologicalSpace X] [MulAction G X] [CompactSpace X] [Nonempty X]
    (hX : IsGENR G X) : Nonempty (ConeCoordinates G X) := by
  rcases hX with h | ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · exact (not_isEmpty_of_nonempty X h).elim
  let _ : DistribMulAction G (EuclideanSpace ℝ (Fin m)) :=
    { orthogonalMulAction ρ with
      smul_zero := fun g ↦ map_zero (orthogonalOp ρ g)
      smul_add := fun g ↦ map_add (orthogonalOp ρ g) }
  have : SMulCommClass G ℝ (EuclideanSpace ℝ (Fin m)) :=
    ⟨fun g c v ↦ map_smul (orthogonalOp ρ g) c v⟩
  have hc : ContinuousSMul G (EuclideanSpace ℝ (Fin m)) := continuousSMul_orthogonalMulAction ρ hρ
  exact nonempty_coneCoordinates_of_retraction hG he.continuous heG hN
    (range_subset_iff.1 heN) hNG hr hre hrG

end Existence

section Join

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- For nonempty compact Hausdorff spaces the join is a quotient of `X × Y × I`. -/
theorem PairJoin.isQuotientMap_mk' [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [Nonempty X] [Nonempty Y] :
    IsQuotientMap fun p : X × Y × I ↦ PairJoin.mk' p.1 p.2.1 p.2.2 := by
  refine PairJoin.continuous_mk'.isClosedMap.isQuotientMap PairJoin.continuous_mk' fun p ↦ ?_
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨(if h : 0 < p.wt then p.fst h else x₀, if h : p.wt < 1 then p.snd h else y₀, p.wt), ?_⟩
  exact PairJoin.ext rfl (fun h _ ↦ dite_eq_left h) fun h _ ↦ dite_eq_left h

/-- The join of compact Hausdorff spaces is compact. -/
instance PairJoin.compactSpace [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    CompactSpace (PairJoin X Y) := by
  rcases isEmpty_or_nonempty Y with h | hY
  · exact (PairJoin.emptyRight (X := X) (Y := Y)).symm.compactSpace
  rcases isEmpty_or_nonempty X with h | hX
  · exact ((PairJoin.emptyRight (X := Y) (Y := X)).symm.trans (PairJoin.comm Y X)).compactSpace
  exact ⟨(PairJoin.isQuotientMap_mk' (X := X) (Y := Y)).surjective.range_eq ▸
    isCompact_range PairJoin.continuous_mk'⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MulAction G X] [MulAction G Y]

/-- **Joins of `G`-ENRs.** For a compact Lie group `G`, the join of two compact `G`-ENRs is a
`G`-ENR (compare tom Dieck, *Transformation Groups*, II (10.4), p. 169). -/
theorem IsGENR.pairJoin (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [CompactSpace X]
    [CompactSpace Y] (hX : IsGENR G X) (hY : IsGENR G Y) : IsGENR G (PairJoin X Y) := by
  classical
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hY.continuousSMul
  have := hX.isENR.metrizableSpace
  have := hY.isENR.metrizableSpace
  rcases isEmpty_or_nonempty Y with h | hYn
  · exact hX.of_homeomorph (PairJoin.emptyRight (X := X) (Y := Y)).symm fun g x ↦
      PairJoin.ext rfl (fun _ _ ↦ rfl) fun h _ ↦ (lt_irrefl _ h).elim
  rcases isEmpty_or_nonempty X with h | hXn
  · refine hY.of_homeomorph ((PairJoin.emptyRight (X := Y) (Y := X)).symm.trans (PairJoin.comm Y X))
      fun g y ↦ PairJoin.ext rfl (fun h' _ ↦ ?_) fun _ _ ↦ rfl
    exact h.elim (PairJoin.fst _ h')
  obtain ⟨a⟩ := hX.nonempty_coneCoordinates hG
  obtain ⟨b⟩ := hY.nonempty_coneCoordinates hG
  obtain ⟨x₀⟩ := id hXn
  obtain ⟨y₀⟩ := id hYn
  -- the neighbourhood
  let W : SubMulAction G (a.space × b.space) :=
    { carrier := {z | 0 < a.weight z.1 + b.weight z.2}
      smul_mem' := fun g z hz ↦ by
        change 0 < a.weight (g • z.1) + b.weight (g • z.2)
        rwa [a.weight_smul, b.weight_smul] }
  have hW : IsOpen (W : Set (a.space × b.space)) :=
    isOpen_lt continuous_const ((a.continuous_weight.comp continuous_fst).add
      (b.continuous_weight.comp continuous_snd))
  -- the map from the join
  let i₀ : PairJoin X Y → a.space × b.space := fun p ↦
    (a.cone (if h : 0 < p.wt then p.fst h else x₀) p.wt,
      b.cone (if h : p.wt < 1 then p.snd h else y₀) (unitInterval.symm p.wt))
  have hi₀ (x : X) (y : Y) (t : I) :
      i₀ (PairJoin.mk' x y t) = (a.cone x t, b.cone y (unitInterval.symm t)) := by
    refine Prod.ext ?_ ?_
    · change a.cone (if h : 0 < t then x else x₀) t = _
      by_cases h : 0 < t
      · rw [dite_eq_left h]
      · obtain rfl : t = 0 := le_antisymm (not_lt.1 h) unitInterval.nonneg'
        exact a.cone_zero _ _
    · change b.cone (if h : t < 1 then y else y₀) (unitInterval.symm t) = _
      by_cases h : t < 1
      · rw [dite_eq_left h]
      · obtain rfl : t = 1 := le_antisymm unitInterval.le_one' (not_lt.1 h)
        rw [unitInterval.symm_one]
        exact b.cone_zero _ _
  have hi₀c : Continuous i₀ := by
    refine PairJoin.isQuotientMap_mk'.continuous_iff.2 ?_
    have h1 : Continuous fun p : X × Y × I ↦
        (a.cone p.1 p.2.2, b.cone p.2.1 (unitInterval.symm p.2.2)) :=
      (a.continuous_cone.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
        (b.continuous_cone.comp ((continuous_fst.comp continuous_snd).prodMk
          (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_snd))))
    exact h1.congr fun p ↦ (hi₀ _ _ _).symm
  have hsum (p : PairJoin X Y) :
      a.weight (i₀ p).1 = p.wt ∧ b.weight (i₀ p).2 = 1 - p.wt :=
    ⟨a.weight_cone _ _, b.weight_cone _ _⟩
  -- the retraction
  have hnn (z : W) : 0 < a.weight z.1.1 + b.weight z.1.2 := z.2
  let w : W → I := fun z ↦ ⟨a.weight z.1.1 / (a.weight z.1.1 + b.weight z.1.2),
    div_nonneg (a.weight_nonneg _) (hnn z).le,
    div_le_one_of_le₀ (le_add_of_nonneg_right (b.weight_nonneg _)) (hnn z).le⟩
  have hw0 (z : W) (h : 0 < w z) : 0 < a.weight z.1.1 := by
    refine (a.weight_nonneg _).lt_of_ne fun h0 ↦ ?_
    have h1 : (0 : ℝ) < a.weight z.1.1 / (a.weight z.1.1 + b.weight z.1.2) := h
    rw [← h0, zero_div] at h1
    exact lt_irrefl _ h1
  have hw1 (z : W) (h : w z < 1) : 0 < b.weight z.1.2 := by
    refine (b.weight_nonneg _).lt_of_ne fun h0 ↦ ?_
    have h1 : a.weight z.1.1 / (a.weight z.1.1 + b.weight z.1.2) < (1 : ℝ) := h
    have h2 := hnn z
    rw [← h0, add_zero] at h1 h2
    rw [div_self h2.ne'] at h1
    exact lt_irrefl _ h1
  have ha := a.continuous_weight
  have hb := b.continuous_weight
  have hwc : Continuous w := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_) _
    exact (hnn z).ne'
  let p : W → PairJoin X Y := fun z ↦ ⟨w z, fun _ ↦ a.point z.1.1, fun _ ↦ b.point z.1.2⟩
  have hp : Continuous p := by
    refine PairJoin.continuous_of hwc ?_ ?_
    · exact a.continuousOn_point.comp_continuous (f := fun z : {z // 0 < w z} ↦ z.1.1.1)
        (by fun_prop) fun z ↦ hw0 z.1 z.2
    · exact b.continuousOn_point.comp_continuous (f := fun z : {z // w z < 1} ↦ z.1.1.2)
        (by fun_prop) fun z ↦ hw1 z.1 z.2
  have hi₀W (q : PairJoin X Y) : i₀ q ∈ W := by
    change 0 < a.weight (i₀ q).1 + b.weight (i₀ q).2
    rw [(hsum q).1, (hsum q).2]
    linarith
  have hpi (q : PairJoin X Y) : p ⟨i₀ q, hi₀W q⟩ = q := by
    refine PairJoin.ext (Subtype.ext ?_) (fun _ h ↦ ?_) fun _ h ↦ ?_
    · change a.weight (i₀ q).1 / (a.weight (i₀ q).1 + b.weight (i₀ q).2) = q.wt
      rw [(hsum q).1, (hsum q).2, add_sub_cancel, div_one]
    · change a.point (a.cone (if h : 0 < q.wt then q.fst h else x₀) q.wt) = _
      rw [a.point_cone _ _ h, dite_eq_left h]
    · change b.point (b.cone (if h : q.wt < 1 then q.snd h else y₀) (unitInterval.symm q.wt)) = _
      rw [b.point_cone _ _ (show (0 : ℝ) < 1 - q.wt from sub_pos.2 h), dite_eq_left h]
  refine ((a.isGENR.prod hG b.isGENR).of_isOpen hG W hW).of_retract
    (i := fun q ↦ (⟨i₀ q, hi₀W q⟩ : W)) (p := p) (hi₀c.subtype_mk _) hp hpi
    (fun g q ↦ ?_) fun g z ↦ ?_
  · obtain ⟨⟨x, y, t⟩, rfl⟩ := PairJoin.isQuotientMap_mk'.surjective q
    refine Subtype.ext ?_
    change i₀ (PairJoin.mk' (g • x) (g • y) t) = g • i₀ (PairJoin.mk' x y t)
    rw [hi₀, hi₀, a.cone_smul, b.cone_smul]
    rfl
  · refine PairJoin.ext (Subtype.ext ?_) (fun h h' ↦ ?_) fun h h' ↦ ?_
    · change a.weight (g • z.1.1) / (a.weight (g • z.1.1) + b.weight (g • z.1.2)) = _
      rw [a.weight_smul, b.weight_smul]
      rfl
    · exact a.point_smul g _ (hw0 z h')
    · exact b.point_smul g _ (hw1 z h')

end Join

end TopComb
