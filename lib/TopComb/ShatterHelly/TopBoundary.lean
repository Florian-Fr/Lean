module

public import TopComb.ShatterHelly.TopThin
public import TopComb.Manifold.WithBoundary
public import TauCeti.AlgebraicTopology.Singular.CompactSupport
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Thin manifolds with boundary

A Hausdorff manifold with boundary of dimension `d ≥ 1` in which every compact connected component
contains a boundary point is `d`-thin over every field. The proof pushes compact sets into the
interior: for every compact subset `C` of a manifold with boundary there is a self-map that is
homotopic to the identity and maps `C` into the complement of the boundary. Singular homology
classes have compact supports, so the homology of the manifold is a quotient of the homology of
its interior, which is a manifold without boundary and without compact components.

## Main results

* `TopComb.ShatterHelly.exists_push_of_isCompact`: the self-map.
* `TopComb.ShatterHelly.isThin_of_manifoldWithBoundary`: the thinness.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace Set
open TopComb unitInterval

universe u

namespace TopComb.ShatterHelly

section Push

variable {k : ℕ}

/-- The displacement of a point of the half-space, a bump function around the point `p`. -/
def pushBump (p : EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ) (v : EuclideanHalfSpace (k + 1)) : ℝ :=
  max 0 (r - dist v.1 p)

/-- The map of the half-space that moves points near `p` in the direction of the first
coordinate, away from the boundary hyperplane. -/
def pushHalfSpace (p : EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ) (s : I)
    (v : EuclideanHalfSpace (k + 1)) : EuclideanHalfSpace (k + 1) :=
  ⟨v.1 + (s.1 * pushBump p r v) • EuclideanSpace.single 0 (1 : ℝ), by
    have h1 := v.2
    have h2 : 0 ≤ pushBump p r v := le_max_left _ _
    have h3 := mul_nonneg s.2.1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    simp only [ite_true, mul_one]
    exact add_nonneg h1 h3⟩

theorem pushHalfSpace_zeroth (p : EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ) (s : I)
    (v : EuclideanHalfSpace (k + 1)) :
    (pushHalfSpace p r s v).1 0 = v.1 0 + s.1 * pushBump p r v := by
  simp [pushHalfSpace]

theorem continuous_pushBump (p : EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ) :
    Continuous (pushBump p r) :=
  continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))

theorem continuous_pushHalfSpace (p : EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ) :
    Continuous fun z : I × EuclideanHalfSpace (k + 1) => pushHalfSpace p r z.1 z.2 := by
  refine Continuous.subtype_mk ?_ _
  have h := continuous_pushBump p r
  exact (continuous_subtype_val.comp continuous_snd).add
    (((continuous_subtype_val.comp continuous_fst).mul (h.comp continuous_snd)).smul
      continuous_const)

theorem pushHalfSpace_eq_self {p : EuclideanSpace ℝ (Fin (k + 1))} {r : ℝ} {s : I}
    {v : EuclideanHalfSpace (k + 1)} (h : s.1 * pushBump p r v = 0) :
    pushHalfSpace p r s v = v := by
  apply Subtype.ext
  simp [pushHalfSpace, h]

theorem pushBump_eq_zero {p : EuclideanSpace ℝ (Fin (k + 1))} {r : ℝ}
    {v : EuclideanHalfSpace (k + 1)} (h : r ≤ dist v.1 p) : pushBump p r v = 0 :=
  max_eq_left (by linarith)

theorem dist_pushHalfSpace_le {p : EuclideanSpace ℝ (Fin (k + 1))} {r : ℝ} (s : I)
    {v : EuclideanHalfSpace (k + 1)} (h : dist v.1 p ≤ r) :
    dist (pushHalfSpace p r s v).1 p ≤ r := by
  have hb : pushBump p r v = r - dist v.1 p := max_eq_right (by linarith)
  have hb0 : 0 ≤ pushBump p r v := le_max_left _ _
  have h1 : dist (pushHalfSpace p r s v).1 v.1 ≤ pushBump p r v := by
    rw [dist_eq_norm, pushHalfSpace, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg s.2.1 hb0)]
    exact mul_le_of_le_one_left hb0 s.2.2
  have h2 := dist_triangle (pushHalfSpace p r s v).1 v.1 p
  linarith

variable {X : Type u} [TopologicalSpace X]

open Classical in
/-- The push of the half-space transported to a space by a chart. -/
def pushChart (c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 1)))
    (p : EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ) (s : I) (y : X) : X :=
  if y ∈ c.source then c.symm (pushHalfSpace p r s (c y)) else y

variable {c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 1))}
  {p : EuclideanSpace ℝ (Fin (k + 1))} {r : ℝ}

theorem pushHalfSpace_mem_target (hr : ∀ v : EuclideanHalfSpace (k + 1), dist v.1 p ≤ r →
    v ∈ c.target) (s : I) {v : EuclideanHalfSpace (k + 1)} (hv : v ∈ c.target) :
    pushHalfSpace p r s v ∈ c.target := by
  rcases le_or_gt (dist v.1 p) r with h | h
  · exact hr _ (dist_pushHalfSpace_le s h)
  · rwa [pushHalfSpace_eq_self (by rw [pushBump_eq_zero h.le, mul_zero])]

theorem pushChart_eq_self {s : I} {y : X} (h : y ∈ c.source → s.1 * pushBump p r (c y) = 0) :
    pushChart c p r s y = y := by
  unfold pushChart
  split_ifs with hy
  · rw [pushHalfSpace_eq_self (h hy), c.left_inv hy]
  · rfl

theorem continuous_pushChart [T2Space X] (hr : ∀ v : EuclideanHalfSpace (k + 1), dist v.1 p ≤ r →
    v ∈ c.target) : Continuous fun z : I × X => pushChart c p r z.1 z.2 := by
  let B : Set (EuclideanHalfSpace (k + 1)) := {v | dist v.1 p ≤ r}
  have hce : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) :=
    (isClosed_le continuous_const (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) => x 0)).isClosedEmbedding_subtypeVal
  have hB : IsCompact B := hce.isCompact_preimage (isCompact_closedBall p r)
  have hD : IsClosed (c.symm '' B) :=
    (hB.image_of_continuousOn (c.continuousOn_symm.mono hr)).isClosed
  rw [continuous_iff_continuousAt]
  rintro ⟨s, y⟩
  by_cases hy : y ∈ c.symm '' B
  · have hyc : y ∈ c.source := by
      obtain ⟨v, hv, rfl⟩ := hy
      exact c.map_target (hr v hv)
    have hO : IsOpen (univ ×ˢ c.source : Set (I × X)) := isOpen_univ.prod c.open_source
    have hc : ContinuousOn (fun z : I × X => c.symm (pushHalfSpace p r z.1 (c z.2)))
        (univ ×ˢ c.source) := by
      refine c.continuousOn_symm.comp ?_ fun z hz =>
        pushHalfSpace_mem_target hr z.1 (c.map_source hz.2)
      exact (continuous_pushHalfSpace p r).comp_continuousOn
        (continuousOn_fst.prodMk
          (c.continuousOn.comp continuousOn_snd (fun _ hz => (mem_prod.1 hz).2)))
    refine ((hc (s, y) ⟨mem_univ _, hyc⟩).continuousAt (hO.mem_nhds ⟨mem_univ _, hyc⟩)).congr ?_
    filter_upwards [hO.mem_nhds (show (s, y) ∈ univ ×ˢ c.source from ⟨mem_univ _, hyc⟩)] with z hz
    exact (ite_eq_left hz.2).symm
  · have hO : IsOpen (univ ×ˢ (c.symm '' B)ᶜ : Set (I × X)) := isOpen_univ.prod hD.isOpen_compl
    refine continuousAt_snd.congr ?_
    filter_upwards [hO.mem_nhds (show (s, y) ∈ univ ×ˢ (c.symm '' B)ᶜ from ⟨mem_univ _, hy⟩)]
      with z hz
    refine (pushChart_eq_self fun hzs => ?_).symm
    rw [pushBump_eq_zero, mul_zero]
    by_contra hlt
    exact hz.2 ⟨c z.2, (not_le.1 hlt).le, c.left_inv hzs⟩

/-- Near every point of a manifold with boundary there is a self-map homotopic to the identity
that moves the points near the given point off the boundary, and that moves no point onto the
boundary. -/
theorem exists_push_nhds [T2Space X] (hX : IsManifoldWithBoundaryOfDim X k) (x : X) :
    ∃ N ∈ nhds x, ∃ h : C(X, X), h.Homotopic (ContinuousMap.id X) ∧
      (∀ y, h y = y ∨ h y ∉ manifoldBoundary X k) ∧ ∀ y ∈ N, h y ∉ manifoldBoundary X k := by
  obtain ⟨c, hx⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 hX x
  obtain ⟨W, hW, hWt⟩ := isOpen_induced_iff.1 c.open_target
  have hxt : c x ∈ c.target := c.map_source hx
  have hxW : (c x).1 ∈ W := by rw [← hWt] at hxt; exact hxt
  obtain ⟨r, hr0, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hxW)
  have hr : ∀ v : EuclideanHalfSpace (k + 1), dist v.1 (c x).1 ≤ r → v ∈ c.target := by
    intro v hv
    rw [← hWt]
    exact hrW hv
  have hcont := continuous_pushChart hr
  let h : C(X, X) := ⟨fun y => pushChart c (c x).1 r 1 y,
    hcont.comp (continuous_const.prodMk continuous_id)⟩
  have key : ∀ y ∈ c.source, 0 < pushBump (c x).1 r (c y) → h y ∉ manifoldBoundary X k := by
    intro y hy hpos hb
    have hm := pushHalfSpace_mem_target hr 1 (c.map_source hy)
    have he : h y = c.symm (pushHalfSpace (c x).1 r 1 (c y)) := ite_eq_left hy
    rw [he, mem_manifoldBoundary_iff_of_chart hX c (c.map_target hm), c.right_inv hm,
      pushHalfSpace_zeroth] at hb
    have h0 := (c y).2
    simp only [Icc.coe_one, one_mul] at hb
    linarith
  refine ⟨c.source ∩ c ⁻¹' {v | dist v.1 (c x).1 < r}, ?_, h, ?_, ?_, ?_⟩
  · refine (c.isOpen_inter_preimage ?_).mem_nhds ⟨hx, by simpa using hr0⟩
    exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun z => pushChart c (c x).1 r z.1 z.2, hcont⟩, ?_, ?_⟩⟩
    · intro y
      exact pushChart_eq_self fun _ => by simp
    · intro y
      rfl
  · intro y
    by_cases hy : y ∈ c.source
    · rcases (le_max_left 0 (r - dist (c y).1 (c x).1)).eq_or_lt with h0 | h0
      · refine Or.inl (pushChart_eq_self fun _ => ?_)
        rw [show pushBump (c x).1 r (c y) = 0 from h0.symm, mul_zero]
      · exact Or.inr (key y hy h0)
    · exact Or.inl (ite_eq_right hy)
  · rintro y ⟨hy, hd⟩
    exact key y hy (lt_max_of_lt_right (sub_pos.2 hd))

/-- **Compact sets can be pushed off the boundary.** For every compact subset of a manifold with
boundary there is a self-map homotopic to the identity that maps the compact set to the complement
of the boundary. -/
theorem exists_push_of_isCompact [T2Space X] (hX : IsManifoldWithBoundaryOfDim X k) {C : Set X}
    (hC : IsCompact C) : ∃ h : C(X, X), h.Homotopic (ContinuousMap.id X) ∧
      (∀ y, h y = y ∨ h y ∉ manifoldBoundary X k) ∧ ∀ y ∈ C, h y ∉ manifoldBoundary X k := by
  refine hC.induction_on (p := fun C => ∃ h : C(X, X), h.Homotopic (ContinuousMap.id X) ∧
      (∀ y, h y = y ∨ h y ∉ manifoldBoundary X k) ∧ ∀ y ∈ C, h y ∉ manifoldBoundary X k)
    ?_ ?_ ?_ ?_
  · exact ⟨ContinuousMap.id X, .refl _, fun y => Or.inl rfl, by simp⟩
  · rintro s t hst ⟨h, h1, h2, h3⟩
    exact ⟨h, h1, h2, fun y hy => h3 y (hst hy)⟩
  · rintro s t ⟨f, f1, f2, f3⟩ ⟨g, g1, g2, g3⟩
    have hg : ∀ y, y ∉ manifoldBoundary X k → g y ∉ manifoldBoundary X k := by
      intro y hy
      rcases g2 y with h | h
      · rwa [h]
      · exact h
    refine ⟨g.comp f, ?_, fun y => ?_, ?_⟩
    · simpa using g1.comp f1
    · rcases f2 y with h | h
      · rw [ContinuousMap.comp_apply, h]
        exact g2 y
      · exact Or.inr (hg _ h)
    · rintro y (hy | hy)
      · exact hg _ (f3 y hy)
      · rcases f2 y with h | h
        · rw [ContinuousMap.comp_apply, h]
          exact g3 y hy
        · exact hg _ h
  · intro x _
    obtain ⟨N, hN, h⟩ := exists_push_nhds hX x
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩

end Push

section Interior

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- The open part of the half-space, as a chart with values in the Euclidean space. -/
def halfSpaceInteriorChart (k : ℕ) :
    OpenPartialHomeomorph (EuclideanHalfSpace (k + 1)) (EuclideanSpace ℝ (Fin (k + 1))) where
  toFun v := v.1
  invFun w := if h : 0 ≤ w 0 then ⟨w, h⟩ else 0
  source := {v | 0 < v.1 0}
  target := {w | 0 < w 0}
  map_source' v hv := hv
  map_target' w hw := by
    change 0 < (dite _ _ _ : EuclideanHalfSpace (k + 1)).1 0
    rw [dite_eq_left (le_of_lt hw)]
    exact hw
  left_inv' v _ := dite_eq_left v.2
  right_inv' w hw := by
    rw [dite_eq_left (le_of_lt hw)]
  open_source := isOpen_lt continuous_const (by
    exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) => x 0).comp
      continuous_subtype_val)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    refine (Topology.IsInducing.continuousOn_iff (g := (Subtype.val :
      EuclideanHalfSpace (k + 1) → EuclideanSpace ℝ (Fin (k + 1))))
      Topology.IsEmbedding.subtypeVal.isInducing).2 ?_
    refine continuousOn_id.congr fun w hw => ?_
    change (dite _ _ _ : EuclideanHalfSpace (k + 1)).1 = w
    rw [dite_eq_left (le_of_lt hw)]

/-- The complement of the boundary is a manifold without boundary. -/
@[instance_reducible]
def interiorChartedSpace (hX : IsManifoldWithBoundaryOfDim X k) :
    ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) ↥(manifoldBoundary X k)ᶜ :=
  have h : ∀ x : ↥(manifoldBoundary X k)ᶜ, ∃ c : OpenPartialHomeomorph ↥(manifoldBoundary X k)ᶜ
      (EuclideanSpace ℝ (Fin (k + 1))), x ∈ c.source := by
    intro x
    have : Nonempty ↥(manifoldBoundary X k)ᶜ := ⟨x⟩
    obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 hX x.1
    have ho : Topology.IsOpenEmbedding (Subtype.val : ↥(manifoldBoundary X k)ᶜ → X) :=
      (isClosed_manifoldBoundary hX).isOpen_compl.isOpenEmbedding_subtypeVal
    refine ⟨((ho.toOpenPartialHomeomorph _).trans c).trans (halfSpaceInteriorChart k), ?_⟩
    have h0 : 0 < (c x.1).1 0 := lt_of_le_of_ne (c x.1).2 fun h0 =>
      x.2 ((mem_manifoldBoundary_iff_of_chart hX c hc).2 h0.symm)
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨by simp, hc⟩, h0⟩
  { atlas := range fun x => (h x).choose
    chartAt := fun x => (h x).choose
    mem_chart_source := fun x => (h x).choose_spec
    chart_mem_atlas := fun x => mem_range_self x }

/-- The homology of a manifold with boundary of dimension `k + 1` vanishes in the degrees above
`k`, if every compact connected component contains a boundary point. -/
theorem isZero_homology_of_manifoldWithBoundary (K : Type u) [Field K] [T2Space X]
    (hX : IsManifoldWithBoundaryOfDim X k)
    (h : ∀ x : X, IsCompact (connectedComponent x) →
      (connectedComponent x ∩ manifoldBoundary X k).Nonempty) {q : ℕ} (hq : k + 1 ≤ q) :
    IsZero (fieldHomology K X q) := by
  let O : Set X := (manifoldBoundary X k)ᶜ
  have hO : IsOpen O := (isClosed_manifoldBoundary hX).isOpen_compl
  have : LocallyConnectedSpace X :=
    let := hX.chartedSpace
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (k + 1)) X
  have hOz : IsZero (fieldHomology K O q) := by
    let := interiorChartedSpace hX
    refine TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent
      (E := EuclideanSpace ℝ (Fin (k + 1))) (M := O) (ModuleCat.of K K) (by simp)
      (fun x hx => ?_) hq
    have he := isCompact_connectedComponent_of_opens hO x hx
    obtain ⟨b, hb, hb'⟩ := h x.1 (he ▸ hx.image continuous_subtype_val)
    rw [← he] at hb
    obtain ⟨b, -, rfl⟩ := hb
    exact b.2 hb'
  have hsub : Subsingleton (fieldHomology K O q) := ModuleCat.subsingleton_of_isZero hOz
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b => ?_⟩
  suffices H : ∀ a : fieldHomology K X q, a = 0 by rw [H a, H b]
  intro a
  obtain ⟨C, hC, y, rfl⟩ :=
    TauCeti.exists_isCompact_singularHomologyMap_subtypeVal_eq (ModuleCat.of K K) q a
  obtain ⟨g, g1, -, g3⟩ := exists_push_of_isCompact hX hC
  let F := (singularHomologyFunctor (ModuleCat.{u} K) q).obj (ModuleCat.of K K)
  let j : C(C, O) := ⟨fun z => ⟨g z.1, g3 z.1 z.2⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h1 : F.map (TopCat.ofHom g) = 𝟙 _ := by
    rw [← F.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom g) (g := TopCat.ofHom (ContinuousMap.id X)) g1.some (ModuleCat.of K K) q
  have h2 : F.map (TopCat.ofHom (ContinuousMap.subtypeVal C)) =
      F.map (TopCat.ofHom j) ≫ F.map (TopCat.ofHom (ContinuousMap.subtypeVal O)) := by
    rw [← F.map_comp, ← Category.comp_id (F.map _), ← h1, ← F.map_comp]
    rfl
  change F.map (TopCat.ofHom (ContinuousMap.subtypeVal C)) y = 0
  rw [h2]
  change F.map (TopCat.ofHom (ContinuousMap.subtypeVal O)) (F.map (TopCat.ofHom j) y) = 0
  rw [show F.map (TopCat.ofHom j) y = 0 from Subsingleton.elim (α := fieldHomology K O q) _ _,
    map_zero]

/-- **Manifolds with boundary.** A Hausdorff manifold with boundary of dimension `k + 1` in which
every compact connected component contains a boundary point is `(k + 1)`-thin over every field. -/
theorem isThin_of_manifoldWithBoundary (K : Type u) [Field K] [T2Space X]
    (hX : IsManifoldWithBoundaryOfDim X k)
    (h : ∀ x : X, IsCompact (connectedComponent x) →
      (connectedComponent x ∩ manifoldBoundary X k).Nonempty) : IsThin K (k + 1) X := by
  intro U q hq
  have : LocallyConnectedSpace X :=
    let := hX.chartedSpace
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (k + 1)) X
  refine isZero_homology_of_manifoldWithBoundary K (hX.subtype U.isOpen) (fun x hx => ?_) hq
  have he := isCompact_connectedComponent_of_opens U.isOpen x hx
  obtain ⟨b, hb, hb'⟩ := h x.1 (he ▸ hx.image continuous_subtype_val)
  rw [← he] at hb
  obtain ⟨b, hbC, rfl⟩ := hb
  refine ⟨b, hbC, ?_⟩
  rw [manifoldBoundary_subtype U.isOpen]
  exact hb'

end Interior

end TopComb.ShatterHelly
