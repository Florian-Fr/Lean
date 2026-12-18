module

public import TopComb.Cech.NewmanEuclidean
public import TopComb.TransformationGroups.PrimeOrderKernel

@[expose] public section

/-!
# Newman's theorem on manifolds: Theorems III.9.4 and III.9.5

Bredon, *Introduction to Compact Transformation Groups*, Theorems III.9.4 and III.9.5
(pp. 156–157), for a connected Hausdorff space `M` with charts to `ℝⁿ`
(`ChartedSpace (EuclideanSpace ℝ (Fin n)) M`) and a nontrivial compact Lie group `G` acting
continuously and effectively. The top-degree facts are used only for connected open subsets of
`ℝⁿ` (`Cech/TopDegree.lean`), through a chart.

* `Cech.forall_smul_eq_of_forall_blowUpFun_mem`: **Newman's theorem in a chart.** If a connected
  invariant open set `V` lies in the source of a chart and the collapse onto a ball `B(c, r)` in
  `e(V)` maps every orbit in `V` into a member of a covering `𝒮` of `(ℝⁿ)⁺` carrying
  `Ȟⁿ((ℝⁿ)⁺, ∞; ℤ)`, then `G` acts trivially on `V`.
* `Cech.interior_fixedPoints_eq_empty`: **Theorem III.9.5**, `M^G` has empty interior, by a local
  argument at a boundary point of `int M^G` in place of the orientable double covering.
* `Cech.exists_finite_covering_not_forall_orbit_subset`: **Theorem III.9.4**, by the book's
  construction with two disks `D ⊆ int D'` in one chart, for every connected `M`.

For `n = 0` a connected `M` has at most one point, and no nontrivial group acts effectively on it
(`Cech.subsingleton_of_chartedSpace_zero`).
-/

noncomputable section

open Set Metric Topology MulAction
open scoped OnePoint Pointwise

namespace TopComb.Cech

universe u

section Saturation

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type u} [TopologicalSpace M]
  [MulAction G M]

/-- **Saturated open sets for compact groups**: for a continuous action of a compact group `G` and
an open set `U`, the set `{y | G y ⊆ U}` is open (Bredon, p. 157: "by compactness"). -/
theorem isOpen_setOf_forall_smul_mem_of_compactSpace [CompactSpace G] [ContinuousSMul G M]
    {U : Set M} (hU : IsOpen U) : IsOpen {y : M | ∀ g : G, g • y ∈ U} := by
  have hc : IsClosed {q : G × M | q.1 • q.2 ∈ U}ᶜ := (hU.preimage continuous_smul).isClosed_compl
  have h := isClosedMap_snd_of_compactSpace _ hc
  convert h.isOpen_compl using 1
  ext y
  simp

omit [TopologicalSpace G] in
/-- **A connected invariant open set from a connected open set** (Bredon, p. 157, proof of
Theorem III.9.4): if `V₀` is open and connected, contains `x₀` and all its transforms `g x₀`, and
every `G y`, `y ∈ V₀`, lies in `U`, then `V = ⋃_g (V₀ ∪ g V₀)` is open, connected, invariant,
and `V₀ ⊆ V ⊆ U`. -/
theorem exists_saturation [ContinuousConstSMul G M] {V₀ : Set M} (hV₀ : IsOpen V₀)
    (hV₀c : IsPreconnected V₀) {x₀ : M} (hx₀ : x₀ ∈ V₀) (hgx₀ : ∀ g : G, g • x₀ ∈ V₀)
    {U : Set M} (hU : ∀ y ∈ V₀, ∀ g : G, g • y ∈ U) :
    ∃ V : Set M, IsOpen V ∧ IsPreconnected V ∧ V₀ ⊆ V ∧ V ⊆ U ∧ ∀ g : G, ∀ y ∈ V, g • y ∈ V := by
  refine ⟨⋃ g : G, V₀ ∪ g • V₀, isOpen_iUnion fun g => hV₀.union (hV₀.smul g),
    isPreconnected_iUnion ⟨x₀, mem_iInter.2 fun _ => Or.inl hx₀⟩ fun g =>
      IsPreconnected.union (g • x₀) (hgx₀ g) (smul_mem_smul_set hx₀) hV₀c (hV₀c.image _
        (continuous_const_smul g).continuousOn),
    fun y hy => mem_iUnion.2 ⟨1, Or.inl hy⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨g, hy | ⟨z, hz, rfl⟩⟩ := mem_iUnion.1 hy
    · simpa using hU y hy 1
    · exact hU z hz g
  · intro h y hy
    obtain ⟨g, hy | ⟨z, hz, rfl⟩⟩ := mem_iUnion.1 hy
    · exact mem_iUnion.2 ⟨h, Or.inr (smul_mem_smul_set hy)⟩
    · exact mem_iUnion.2 ⟨h * g, Or.inr ⟨z, hz, mul_smul h g z⟩⟩

end Saturation

section Chart

variable {n : ℕ} {G : Type*} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
  (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {V : Set M} (hV : V ⊆ e.source)
  (hinv : ∀ g : G, ∀ y ∈ V, g • y ∈ V)

include hV in
/-- **Inverse chart on a chart image**: for `V` in the source of a partial homeomorphism `e`,
`e⁻¹` maps `e(V)` into `V`. -/
theorem symm_mem_of_mem_chartImage {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ e '' V) :
    e.symm w ∈ V := by
  obtain ⟨y, hy, rfl⟩ := hw
  rwa [e.left_inv (hV hy)]

include hV in
/-- **Chart images lie in the target**: for `V` in the source of a partial homeomorphism `e`,
`e(V)` lies in the target. -/
theorem mem_target_of_mem_chartImage {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ e '' V) :
    w ∈ e.target := by
  obtain ⟨y, hy, rfl⟩ := hw
  exact e.map_source (hV hy)

/-- **The action transported to a chart**: an invariant set `V` in the source of a chart
`e : M → ℝⁿ` gives an action of `G` on `e(V)`, `g • w = e(g e⁻¹(w))`. -/
@[reducible]
def chartMulAction : MulAction G (e '' V) where
  smul g w :=
    ⟨e (g • e.symm w), mem_image_of_mem _ (hinv g _ (symm_mem_of_mem_chartImage e hV w.2))⟩
  one_smul w := Subtype.ext (by
    change e ((1 : G) • e.symm w) = w
    rw [one_smul, e.right_inv (mem_target_of_mem_chartImage e hV w.2)])
  mul_smul g h w := Subtype.ext (by
    change e ((g * h) • e.symm w) = e (g • e.symm (e (h • e.symm w)))
    rw [e.left_inv (hV (hinv h _ (symm_mem_of_mem_chartImage e hV w.2))), mul_smul])

/-- **The transported action on points**: `g • w = e(g e⁻¹(w))`. -/
theorem chartMulAction_smul_coe (g : G) (w : e '' V) :
    letI := chartMulAction e hV hinv
    ((g • w : e '' V) : EuclideanSpace ℝ (Fin n)) = e (g • e.symm w) :=
  rfl

/-- **Continuity of the transported action**: the transported action is by homeomorphisms if
`G` acts on `M` by homeomorphisms. -/
theorem continuous_chartMulAction_smul [ContinuousConstSMul G M] (g : G) :
    letI := chartMulAction e hV hinv
    Continuous (g • · : e '' V → e '' V) := by
  let _ := chartMulAction e hV hinv
  refine Continuous.subtype_mk ?_ _
  refine e.continuousOn.comp_continuous ((continuous_const_smul g).comp
    (e.continuousOn_symm.comp_continuous continuous_subtype_val
      fun w => mem_target_of_mem_chartImage e hV w.2)) fun w => hV (hinv g _ ?_)
  exact symm_mem_of_mem_chartImage e hV w.2

end Chart

section Local

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

/-- **Newman's theorem in a chart** (Bredon, pp. 156–157, proofs of Theorems III.9.4 and
III.9.5). Let `n > 0`, `G` a compact Lie group acting continuously on a Hausdorff space `M`, and
`V` a connected invariant open set in the source of a chart `e : M → ℝⁿ` with `B(c, r) ⊆ e(V)`,
`r > 0`. Let `𝒮` be a covering of `(ℝⁿ)⁺` such that `Hⁿ(K(𝒮), K(𝒮|∞); ℤ) → Ȟⁿ((ℝⁿ)⁺, ∞; ℤ)` is
onto, and suppose that the collapse `y ↦ blowUpFun c r 1 (e y)` maps each orbit of a point of
`V` into a member of `𝒮`. Then `G` acts trivially on `V`. Otherwise, for the kernel `K` of the
action on `V`, some `b ∉ K` has `bᵖ ∈ K` (`exists_prime_pow_mem_of_isClosed`), and
`Cech.false_of_forall_orbit_subset_onePointCollapse` applies to `e(V)`. -/
theorem forall_smul_eq_of_forall_blowUpFun_mem (hn : 0 < n)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {V : Set M} (hVo : IsOpen V)
    (hVc : IsPreconnected V) (hV : V ⊆ e.source) (hinv : ∀ g : G, ∀ y ∈ V, g • y ∈ V)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hB : ball c r ⊆ e '' V)
    (𝒮 : Covering (OnePoint (EuclideanSpace ℝ (Fin n))))
    (h𝒮 : Function.Surjective (toCohomology .rel {∞} intCoeff.{0} n 𝒮).hom)
    (horb : ∀ y ∈ V, ∃ S ∈ 𝒮.sets, ∀ g : G, blowUpFun c r 1 (e (g • y)) ∈ S) :
    ∀ g : G, ∀ y ∈ V, g • y = y := by
  by_contra hne
  push Not at hne
  let K : Subgroup G := ⨅ y : V, stabilizer G (y : M)
  have hKc : IsClosed (K : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun y => isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have hmemK : ∀ g : G, g ∈ K ↔ ∀ y ∈ V, g • y = y := fun g => by
    simp only [K, Subgroup.mem_iInf, mem_stabilizer_iff, Subtype.forall]
  have hKt : K ≠ ⊤ := by
    obtain ⟨g, y, hy, hgy⟩ := hne
    exact fun h => hgy ((hmemK g).1 (h ▸ Subgroup.mem_top g) y hy)
  obtain ⟨b, hb, p, hp, hbp⟩ := exists_prime_pow_mem_of_isClosed hG hKc hKt
  let _ := chartMulAction e hV hinv
  refine false_of_forall_orbit_subset_onePointCollapse hn
    (e.isOpen_image_of_subset_source hVo hV) (hVc.image _ (e.continuousOn.mono hV)) hr hB 𝒮 h𝒮
    (continuous_chartMulAction_smul e hV hinv) hp (g := b) (fun w => Subtype.ext ?_) ?_ ?_
  · rw [chartMulAction_smul_coe, (hmemK _).1 hbp _ (symm_mem_of_mem_chartImage e hV w.2),
      e.right_inv (mem_target_of_mem_chartImage e hV w.2)]
  · obtain ⟨y, hy, hby⟩ : ∃ y ∈ V, b • y ≠ y := by
      by_contra h
      push Not at h
      exact hb ((hmemK b).2 h)
    refine ⟨⟨e y, mem_image_of_mem _ hy⟩, fun h => hby (e.injOn (hV (hinv b y hy)) (hV hy) ?_)⟩
    have := congrArg Subtype.val h
    rwa [chartMulAction_smul_coe, e.left_inv (hV hy)] at this
  · intro w
    obtain ⟨S, hS, hgS⟩ := horb _ (symm_mem_of_mem_chartImage e hV w.2)
    exact ⟨S, hS, fun k => hgS (b ^ k)⟩

end Local


section Fixed

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [T2Space M]
  [ContinuousSMul G M] in
/-- **Fixed transforms**: a point whose transform `g y` is fixed by `G` is fixed by `G`. -/
theorem mem_fixedPoints_of_smul_mem {g : G} {y : M} (h : g • y ∈ fixedPoints G M) :
    y ∈ fixedPoints G M := by
  have := h g⁻¹
  rw [inv_smul_smul] at this
  rwa [← this] at h

/-- **The collapse outside the ball**: the collapse onto `B(c, r)` sends the points outside
`B(c, r)` to `∞`. -/
theorem blowUpFun_eq_infty {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (h : x ∉ ball c r) :
    blowUpFun c r 1 x = ∞ := by
  have h' : r ≤ ‖x - c‖ := by simpa [mem_ball, dist_eq_norm] using h
  simp [blowUpFun, not_lt.2 h']

omit [T2Space M] in
variable (M) in
/-- **A connected `0`-manifold is a point** (at most one point): its charts are injective maps to
the one-point space `ℝ⁰`, so its points are open. -/
theorem subsingleton_of_chartedSpace_zero [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    [PreconnectedSpace M] : Subsingleton M := by
  have : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.2 fun x => by
    convert (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source using 1
    refine Subset.antisymm (singleton_subset_iff.2 (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x))
      fun y hy => ?_
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy
      (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x) (Subsingleton.elim _ _)
  exact ⟨fun x y => isPreconnected_univ.subsingleton (mem_univ x) (mem_univ y)⟩

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [T2Space M]
  [ContinuousSMul G M] in
variable (G M) in
/-- **No effective action on a point**: a nontrivial group has no effective action on a space
with at most one point. -/
theorem not_subsingleton_of_faithfulSMul [Nontrivial G] [FaithfulSMul G M] : ¬ Subsingleton M := by
  intro _
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun y => Subsingleton.elim _ _)

omit [CompactSpace G] in
/-- **Fixed point sets are closed**: the fixed point set `M^G` of an action by homeomorphisms on
a Hausdorff space is closed. -/
theorem isClosed_fixedPoints_of_continuousSMul : IsClosed (fixedPoints G M) := by
  have : fixedPoints G M = ⋂ g : G, {y | g • y = y} := by
    ext y
    simp [mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id

/-- **Theorem III.9.5** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.9.5, p. 157). If a nontrivial compact Lie group `G` acts effectively on a connected
Hausdorff `n`-manifold `M`, then `M^G` has empty interior. The proof is local: a boundary point
`x` of `int M^G` has a connected invariant open neighbourhood `V` in the chart at `x`, on which
`G` acts nontrivially; `V` meets `int M^G`, and a ball of fixed points in `V` contradicts Newman's
theorem in the chart (`Cech.forall_smul_eq_of_forall_blowUpFun_mem`): the orbits of the points
of the ball are points, and the other orbits avoid the ball. -/
theorem interior_fixedPoints_eq_empty (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [Nontrivial G] [FaithfulSMul G M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : interior (fixedPoints G M) = ∅ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (subsingleton_of_chartedSpace_zero M) (not_subsingleton_of_faithfulSMul G M)
  by_contra hO
  have hOne : (interior (fixedPoints G M)).Nonempty := nonempty_iff_ne_empty.2 hO
  have hFc := isClosed_fixedPoints_of_continuousSMul (G := G) (M := M)
  -- a boundary point `x` of `int M^G`
  obtain ⟨x, hxc, hxO⟩ : ∃ x ∈ closure (interior (fixedPoints G M)),
      x ∉ interior (fixedPoints G M) := by
    by_contra h
    push Not at h
    have hcl : IsClopen (interior (fixedPoints G M)) :=
      ⟨closure_subset_iff_isClosed.1 h, isOpen_interior⟩
    have hu := hcl.eq_univ hOne
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (FaithfulSMul.eq_of_smul_eq_smul fun y => by
      rw [one_smul]
      exact interior_subset (hu ▸ mem_univ y : y ∈ interior (fixedPoints G M)) g)
  have hxF : x ∈ fixedPoints G M :=
    closure_minimal interior_subset hFc hxc
  -- an invariant connected open neighbourhood `V` of `x` in the chart at `x`
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hN := isOpen_setOf_forall_smul_mem_of_compactSpace (G := G) e.open_source
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hN) (e x)
    ⟨e.map_source (mem_chart_source (EuclideanSpace ℝ (Fin _)) x), by
      rw [mem_preimage, e.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin _)) x)]
      exact fun g => (hxF g).symm ▸ mem_chart_source (EuclideanSpace ℝ (Fin _)) x⟩
  have hεt : ball (e x) ε ⊆ e.target := fun z hz => (hεT hz).1
  have hV₀ : e.source ∩ e ⁻¹' ball (e x) ε = e.symm '' ball (e x) ε :=
    (e.symm_image_eq_source_inter_preimage hεt).symm
  have hxV₀ : x ∈ e.source ∩ e ⁻¹' ball (e x) ε :=
    ⟨mem_chart_source (EuclideanSpace ℝ (Fin _)) x, mem_preimage.2 (mem_ball_self hε)⟩
  obtain ⟨V, hVo, hVc, hV₀V, hVs, hinv⟩ := exists_saturation (G := G)
    (e.isOpen_inter_preimage isOpen_ball)
    (hV₀ ▸ (convex_ball (e x) ε).isPreconnected.image _ (e.continuousOn_symm.mono hεt))
    hxV₀ (fun g => (hxF g).symm ▸ hxV₀) (U := e.source) fun y hy g => by
      have := (hεT hy.2).2 g
      rwa [e.left_inv hy.1] at this
  have hxV : x ∈ V := hV₀V hxV₀
  -- a ball of fixed points in `V`
  obtain ⟨z, hzV, hzO⟩ := mem_closure_iff.1 hxc V hVo hxV
  have hVOs : V ∩ interior (fixedPoints G M) ⊆ e.source := fun y hy => hVs hy.1
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1
    (e.isOpen_image_of_subset_source (hVo.inter isOpen_interior) hVOs) (e z)
    (mem_image_of_mem _ ⟨hzV, hzO⟩)
  obtain ⟨𝒮, -, h𝒮⟩ := exists_finite_surjective_toCohomology_onePoint_int
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have htriv := forall_smul_eq_of_forall_blowUpFun_mem hn hG e hVo hVc hVs hinv hr
    (hrB.trans (image_mono inter_subset_left)) 𝒮 h𝒮 fun y hy => by
      by_cases hyF : y ∈ fixedPoints G M
      · obtain ⟨S, hS, hyS⟩ := 𝒮.exists_mem (blowUpFun (e z) r 1 (e y))
        exact ⟨S, hS, fun g => by rwa [hyF g]⟩
      · obtain ⟨S, hS, hSinf⟩ := 𝒮.exists_mem ∞
        refine ⟨S, hS, fun g => ?_⟩
        rw [blowUpFun_eq_infty]
        · exact hSinf
        intro hgy
        obtain ⟨y', ⟨hy'V, hy'O⟩, hy'⟩ := hrB hgy
        have := e.injOn (hVs hy'V) (hVs (hinv g y hy)) hy'
        exact hyF (mem_fixedPoints_of_smul_mem (this ▸ interior_subset hy'O))
  exact hxO (interior_maximal (s := fixedPoints G M) (fun y hy g => htriv g y hy) hVo hxV)

end Fixed

section Covering

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]

/-- **Theorem III.9.4** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.9.4, p. 156). Let `M` be a connected Hausdorff `n`-manifold. There is a finite open
covering `U` of the one-point compactification `M⁺` such that there is no effective action of a
nontrivial compact Lie group on `M` with each orbit contained in some member of `U`. The members
are the intersections of the pullback of a covering of `(ℝⁿ)⁺` along the collapse
`M⁺ → (ℝⁿ)⁺` onto a ball `D = B(c, r)` in a chart with the sets
`B(c, r)`, `B(c, R) − {c}` and `M⁺ − B̄(c, r')` (in the chart, `r < r' < R`). For an action with
orbits in members, `G(D)` lies in `B(c, R)` and the orbit of the centre in `D`, so a connected
invariant open set `V` with `D ⊆ V ⊆ B(c, R)` exists; Newman's theorem in the chart makes `G`
act trivially on `V`, against Theorem III.9.5. -/
theorem exists_finite_covering_not_forall_orbit_subset [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set (OnePoint M)), (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = univ ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] [Nontrivial G],
        TopologicalGroup.IsFiniteDimRealLieGroup G →
        ∀ [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M],
          ¬ ∀ x : M, ∃ i, ((↑) : M → OnePoint M) '' orbit G x ⊆ U i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Unit, inferInstance, fun _ => univ, fun _ => isOpen_univ, iUnion_const _, ?_⟩
    intro G _ _ _ _ _ _ _ _ _
    exact not_subsingleton_of_faithfulSMul G M (subsingleton_of_chartedSpace_zero M)
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  set c := e x₀
  have hx₀ : x₀ ∈ e.source := mem_chart_source _ x₀
  obtain ⟨R₀, hR₀, hR₀t⟩ := Metric.isOpen_iff.1 e.open_target c (e.map_source hx₀)
  set R := R₀ / 2
  set r := R / 4
  set r' := R / 2
  have hR : 0 < R := half_pos hR₀
  have hr : 0 < r := by positivity
  have hrr' : r < r' := by simp only [r, r']; linarith
  have hr'R : r' < R := half_lt_self hR
  have hRt : closedBall c R ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hR₀)).trans hR₀t
  have hbt : ball c R ⊆ e.target := ball_subset_closedBall.trans hRt
  set WM := e.source ∩ e ⁻¹' ball c R
  have hWM : IsOpen WM := e.isOpen_inter_preimage isOpen_ball
  have hWimg : e '' WM = ball c R := by
    show e '' (e.source ∩ e ⁻¹' ball c R) = _
    rw [← e.symm_image_eq_source_inter_preimage hbt]
    exact e.toPartialEquiv.image_symm_image_of_subset_target hbt
  let h : WM ≃ₜ ball c R := e.homeomorphOfImageSubsetSource inter_subset_left hWimg
  have hrR : ball c r ⊆ ball c R := ball_subset_ball (by simp only [r]; linarith)
  let Φ : OnePoint M → OnePoint (EuclideanSpace ℝ (Fin n)) :=
    onePointCollapse (ball c R) c r ∘ h.onePointCongr ∘ onePointRestrict WM
  have hΦ : Continuous Φ := (continuous_onePointCollapse isOpen_ball hr hrR).comp
    (h.onePointCongr.continuous.comp (continuous_onePointRestrict hWM))
  have hΦy : ∀ y ∈ WM, Φ y = blowUpFun c r 1 (e y) := fun y hy => by
    simp only [Φ, Function.comp_apply, onePointRestrict_coe_of_mem hy]
    rfl
  obtain ⟨𝒮, h𝒮f, h𝒮⟩ := exists_finite_surjective_toCohomology_onePoint_int
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have : Finite 𝒮.sets := h𝒮f.to_subtype
  set K' := e.symm '' closedBall c r'
  have hK' : IsCompact K' := (isCompact_closedBall c r').image_of_continuousOn
    (e.continuousOn_symm.mono ((closedBall_subset_closedBall hr'R.le).trans hRt))
  have hx₀K' : x₀ ∈ K' := ⟨c, mem_closedBall_self (hr.trans hrr').le, e.left_inv hx₀⟩
  let Z : Fin 3 → Set (OnePoint M) := ![(↑) '' (e.source ∩ e ⁻¹' ball c r),
    (↑) '' (e.source ∩ e ⁻¹' (ball c R \ {c})), ((↑) '' K')ᶜ]
  refine ⟨𝒮.sets × Fin 3, inferInstance, fun j => Φ ⁻¹' j.1.1 ∩ Z j.2, ?_, ?_, ?_⟩
  · rintro ⟨S, i⟩
    refine ((𝒮.isOpen _ S.2).preimage hΦ).inter ?_
    fin_cases i
    · exact OnePoint.isOpen_image_coe.2 (e.isOpen_inter_preimage isOpen_ball)
    · exact OnePoint.isOpen_image_coe.2
        (e.isOpen_inter_preimage (isOpen_ball.sdiff isClosed_singleton))
    · exact OnePoint.isOpen_compl_image_coe.2 ⟨hK'.isClosed, hK'⟩
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨S, hS, hzS⟩ := 𝒮.exists_mem (Φ z)
    have hzZ : ∃ i, z ∈ Z i := by
      induction z using OnePoint.rec with
      | infty => exact ⟨2, OnePoint.infty_notMem_image_coe⟩
      | coe y =>
        by_cases hy : y ∈ K'
        · obtain ⟨w, hw, rfl⟩ := hy
          have hwt : w ∈ e.target := hRt (closedBall_subset_closedBall hr'R.le hw)
          have hws : e.symm w ∈ e.source := e.map_target hwt
          by_cases hwc : w = c
          · refine ⟨0, mem_image_of_mem _ ⟨hws, ?_⟩⟩
            rw [mem_preimage, e.right_inv hwt, hwc]
            exact mem_ball_self hr
          · refine ⟨1, mem_image_of_mem _ ⟨hws, ?_⟩⟩
            rw [mem_preimage, e.right_inv hwt]
            exact ⟨closedBall_subset_ball hr'R hw, hwc⟩
        · exact ⟨2, fun ⟨y', hy', hyy'⟩ => hy (OnePoint.coe_injective hyy' ▸ hy')⟩
    obtain ⟨i, hi⟩ := hzZ
    exact mem_iUnion.2 ⟨(⟨S, hS⟩, i), hzS, hi⟩
  · intro G _ _ _ _ hG _ _ _ horb
    -- the orbit of the centre `x₀` stays in `B(c, r)`
    have hcen : ∀ g : G, g • x₀ ∈ e.source ∩ e ⁻¹' ball c r := by
      obtain ⟨⟨S, i⟩, hj⟩ := horb x₀
      have hx : (x₀ : OnePoint M) ∈ Z i := (hj (mem_image_of_mem _ (mem_orbit_self x₀))).2
      fin_cases i
      · intro g
        obtain ⟨y, hy, hyg⟩ := (hj (mem_image_of_mem _ (mem_orbit x₀ g))).2
        exact OnePoint.coe_injective hyg ▸ hy
      · obtain ⟨y, hy, hyx⟩ := hx
        cases OnePoint.coe_injective hyx
        exact absurd rfl hy.2.2
      · exact absurd (mem_image_of_mem _ hx₀K') hx
    -- the orbits of the points of `D = B̄(c, r)` stay in the chart ball `B(c, R)`
    have hD : ∀ y ∈ e.source, e y ∈ closedBall c r → ∀ g : G, g • y ∈ WM := by
      intro y hys hyD g
      obtain ⟨⟨S, i⟩, hj⟩ := horb y
      have hgy := (hj (mem_image_of_mem _ (mem_orbit y g))).2
      have hyK' : y ∈ K' := ⟨e y, closedBall_subset_closedBall hrr'.le hyD, e.left_inv hys⟩
      fin_cases i
      · obtain ⟨y', hy', hyy'⟩ := hgy
        cases OnePoint.coe_injective hyy'
        exact ⟨hy'.1, hrR hy'.2⟩
      · obtain ⟨y', hy', hyy'⟩ := hgy
        cases OnePoint.coe_injective hyy'
        exact ⟨hy'.1, hy'.2.1⟩
      · exact absurd (mem_image_of_mem _ hyK') (hj (mem_image_of_mem _ (mem_orbit_self y))).2
    -- a connected invariant open set `V` with `D ⊆ V ⊆ B(c, R)`
    have hT := e.isOpen_inter_preimage_symm
      (isOpen_setOf_forall_smul_mem_of_compactSpace (G := G) hWM)
    have hDT : closedBall c r ⊆ e.target ∩ e.symm ⁻¹' {y | ∀ g : G, g • y ∈ WM} := fun w hw =>
      have hwt := hRt (closedBall_subset_closedBall (by linarith) hw)
      ⟨hwt, hD _ (e.map_target hwt) (by rw [e.right_inv hwt]; exact hw)⟩
    obtain ⟨δ, hδ, hδT⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hT hDT
    rw [thickening_closedBall hδ hr.le] at hδT
    have hst : ball c (δ + r) ⊆ e.target := fun w hw => (hδT hw).1
    have hV₀ : e.source ∩ e ⁻¹' ball c (δ + r) = e.symm '' ball c (δ + r) :=
      (e.symm_image_eq_source_inter_preimage hst).symm
    have hrs : ball c r ⊆ ball c (δ + r) := ball_subset_ball (by linarith)
    have hx₀V₀ : x₀ ∈ e.source ∩ e ⁻¹' ball c (δ + r) :=
      ⟨hx₀, mem_preimage.2 (mem_ball_self (by positivity))⟩
    obtain ⟨V, hVo, hVc, hV₀V, hVW, hinv⟩ := exists_saturation (G := G)
      (e.isOpen_inter_preimage isOpen_ball)
      (hV₀ ▸ (convex_ball c (δ + r)).isPreconnected.image _ (e.continuousOn_symm.mono hst))
      hx₀V₀ (fun g => ⟨(hcen g).1, hrs (hcen g).2⟩) (U := WM) fun y hy g => by
        have := (hδT hy.2).2 g
        rwa [e.left_inv hy.1] at this
    have hVs : V ⊆ e.source := hVW.trans inter_subset_left
    have hBV : ball c r ⊆ e '' V := fun w hw =>
      ⟨e.symm w, hV₀V ⟨e.map_target (hst (hrs hw)), by
        rw [mem_preimage, e.right_inv (hst (hrs hw))]
        exact hrs hw⟩, e.right_inv (hst (hrs hw))⟩
    -- `G` acts trivially on `V`, against Theorem III.9.5
    have htriv := forall_smul_eq_of_forall_blowUpFun_mem hn hG e hVo hVc hVs hinv hr hBV 𝒮 h𝒮
      fun y hy => by
        obtain ⟨⟨S, i⟩, hj⟩ := horb y
        refine ⟨S.1, S.2, fun g => ?_⟩
        have := (hj (mem_image_of_mem _ (mem_orbit y g))).1
        rwa [mem_preimage, hΦy _ (hVW (hinv g y hy))] at this
    have hint := interior_maximal (s := fixedPoints G M) (fun y hy g => htriv g y hy) hVo
      (hV₀V hx₀V₀)
    rw [interior_fixedPoints_eq_empty (n := n) hG] at hint
    exact hint

end Covering

end TopComb.Cech
