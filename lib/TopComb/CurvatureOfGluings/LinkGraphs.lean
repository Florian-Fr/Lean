module

public import TopComb.CurvatureOfGluings.LinkCondition
public import TopComb.CurvatureOfGluings.ShortCircles

/-!
# Links of dimension one and short circles

Let `P` be a polyhedral space of curvature `κ` with cells of dimension at most two, in which every
point belongs to only finitely many cells. The links are finite graphs, and `P` has curvature at
most `κ` if and only if no link contains an isometric copy of a circle of length less than `2π`.

* `curvatureLE_angleSpace_of_isSphereLike`: a space that is glued from one-dimensional pieces of
  curvature `1` has curvature at most `1`.
* `isCATSpace_angleSpace_iff_forall_not_isometry_addCircle`: with the metric `min d π` such a
  compact space is a CAT(1) space if and only if it does not contain an isometric copy of a circle
  of length less than `2π`.
* `curvatureLE_iff_forall_not_isometry_addCircle`: **the link condition in dimension two**.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.3.
* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.LengthStructures TopComb.MetricCones
  TopComb.ConeCurvature TopComb.ModelSpaces TopComb.PolyhedralSpaces TopComb.MetricCoverings
open scoped ENNReal Topology

namespace TopComb.CurvatureOfGluings

universe u

/-! ### Discrete spaces -/

/-- If different points of `X` have a distance at least `π`, then `X` with the metric `min d π` is a
CAT(1) space. -/
theorem isCATSpace_angleSpace_of_discrete {X : Type*} [EMetricSpace X]
    (h : ∀ x y : X, edist x y < ENNReal.ofReal π → x = y) : IsCATSpace 1 (AngleSpace X) := by
  have h' (x y : AngleSpace X) (hxy : dist x y < π) : x = y :=
    h x y ((angDist_lt_iff le_rfl).1 hxy)
  refine ⟨⟨fun {x y} _ _ hd => ?_, fun {x y z m} _ _ _ hm hp => ?_⟩⟩
  · rw [sqrt_one, one_mul] at hd
    obtain rfl := h' x y hd
    exact ⟨fun _ => x, rfl, rfl, by simp⟩
  · rw [h' z m (dist_lt_pi_of_perimeter hm hp).2.2.2.2.2, dist_self]
    exact cevianDist_nonneg _ _ _ _ _

/-! ### Spaces glued from one-dimensional pieces -/

section OneDimensional

/-- A curve that does not increase distances and joins points at the largest possible distance is a
shortest path. -/
theorem isGeodesicSegment_of_dist_le {X : Type*} [MetricSpace X] {γ : ℝ → X} {x y : X}
    (h0 : γ 0 = x) (h1 : γ 1 = y)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ |s - t| * dist x y) :
    IsGeodesicSegment γ x y := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have key {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      dist (γ s) (γ t) = |s - t| * dist x y := by
    refine le_antisymm (h s hs t ht) ?_
    have h2 := h 0 m0 s hs
    have h3 := h t ht 1 m1
    have h4 := dist_triangle4 (γ 0) (γ s) (γ t) (γ 1)
    rw [zero_sub, abs_neg, abs_of_nonneg hs.1] at h2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h3
    rw [h0, h1] at h4
    rw [h0] at h2
    rw [h1] at h3
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    linarith
  refine ⟨h0, h1, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hst
  · exact key hs ht hst
  · rw [dist_comm, key ht hs hst, abs_sub_comm]

variable {Q : Type*} {T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas Q D A} {𝓡 : GluingPattern D} [EMetricSpace Q]

omit [EMetricSpace Q] in
/-- **Segments in cells**: let `f` be a map that is `1`-Lipschitz on the cells. If the distance of
two points of a cell is less than `π` and is preserved by `f`, then their images are joined by a
shortest path. -/
theorem exists_isGeodesicSegment_of_carries {Z : Type*} [MetricSpace Z] {f : Q → Z} {t : T}
    (K : ConeCharts 1 (X t)) (hD : IsPolyhedralSet (D t)) {a : A t}
    (hf : ∀ {p q : X t} {x y : Q}, C.Carries a p x → C.Carries a q y → dist (f x) (f y) ≤ dist p q)
    {p q : X t} {x z : Q} (hp : C.Carries a p x) (hq : C.Carries a q z) (hdπ : dist p q < π)
    (h4 : dist (f x) (f z) = dist p q) : ∃ γ : ℝ → Z, IsGeodesicSegment γ (f x) (f z) := by
  have hpq : √1 * dist p q < π := by rwa [sqrt_one, one_mul]
  by_cases hne : p = q
  · subst hne
    obtain rfl := hp.eq hq
    exact ⟨fun _ => f x, rfl, rfl, by simp⟩
  obtain ⟨w, hw⟩ := K.exists_exp_eq hne hpq
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : K.exp p (s * dist p q) w ∈ D t := by
    have hs' : 0 ≤ s * dist p q := mul_nonneg hs.1 dist_nonneg
    have hs1 : s * dist p q ≤ dist p q := mul_le_of_le_one_left dist_nonneg hs.2
    refine ConeCharts.mem_of_between K hD hp.mem hq.mem hpq ?_
    have e1 := K.dist_exp (p := p) hs' (by rw [sqrt_one, one_mul]; linarith) w
    have e2 := K.dist_exp_exp_same (p := p) (w := w) hs'
      (by rw [sqrt_one, one_mul]; linarith) dist_nonneg hpq.le
    rw [hw, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs1)] at e2
    rw [e1, e2]; ring
  classical
  let γ (s : ℝ) : Z := if hs : s ∈ Icc (0 : ℝ) 1 then f (C.chart a ⟨_, hmem s hs⟩) else f x
  have hγ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ s = f (C.chart a ⟨_, hmem s hs⟩) := dite_eq_left hs
  refine ⟨γ, isGeodesicSegment_of_dist_le ?_ ?_ fun s hs s' hs' => ?_⟩
  · rw [hγ (by simp)]
    have h5 : C.Carries a (K.exp p (0 * dist p q) w) x := by
      rwa [zero_mul, K.exp_zero]
    exact congrArg f ((CellAtlas.carries_chart _).eq h5)
  · rw [hγ (by simp)]
    have h5 : C.Carries a (K.exp p (1 * dist p q) w) z := by rwa [one_mul, hw]
    exact congrArg f ((CellAtlas.carries_chart _).eq h5)
  · rw [hγ hs, hγ hs', h4]
    refine (hf (CellAtlas.carries_chart _) (CellAtlas.carries_chart _)).trans ?_
    have hb {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : √1 * (s * dist p q) ≤ π := by
      rw [sqrt_one, one_mul]
      exact (mul_le_of_le_one_left dist_nonneg hs.2).trans hdπ.le
    refine (K.dist_exp_exp_same (mul_nonneg hs.1 dist_nonneg) (hb hs)
      (mul_nonneg hs'.1 dist_nonneg) (hb hs')).trans_le ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (dist_nonneg (x := p) (y := q))]

/-- If the distance of two points is less than `π` and is the length of a string, then the points
are joined by a shortest path. -/
private theorem exists_isGeodesicSegment_of_joined (hC : C.IsGlued) (K : ∀ t, ConeCharts 1 (X t))
    (hD : ∀ t, A t → IsPolyhedralSet (D t)) (n : ℕ) : ∀ (x y : Q) (L : ℝ), C.Joined n x y L →
      L < π → angDist x y = L → ∃ γ : ℝ → AngleSpace Q,
        IsGeodesicSegment γ (toAngleSpace x) (toAngleSpace y) := by
  induction n with
  | zero =>
    rintro x _ L ⟨rfl, -⟩ - -
    exact ⟨fun _ => toAngleSpace x, rfl, rfl, by simp⟩
  | succ n ih =>
    rintro x y L ⟨t, a, p, q, z, hp, hq, hj⟩ hL hxy
    have h0 := hj.nonneg
    have hle {u v : Q} {M : ℝ} {m : ℕ} (hj : C.Joined m u v M) : angDist u v ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff hj.nonneg]
      exact (ofReal_angDist_le _ _).trans (hC.edist_le hj)
    have h1 := hle (hp.joined hq le_rfl)
    have h2 := hle hj
    have h3 := angDist_triangle x z y
    have h4 : angDist x z = dist p q := by linarith
    obtain ⟨σ, hσ⟩ := ih z y (L - dist p q) hj (by linarith [dist_nonneg (x := p) (y := q)])
      (by linarith)
    obtain ⟨γ, hγ⟩ := exists_isGeodesicSegment_of_carries (f := toAngleSpace) (K t) (hD t a)
      (fun hp hq => hle (hp.joined hq le_rfl)) hp hq (by linarith) h4
    obtain ⟨τ, hτ, -⟩ := exists_isGeodesicSegment_through hγ hσ (by
      simp only [dist_toAngleSpace]
      linarith)
    exact ⟨τ, hτ⟩

/-- **Compactness**: a space that is glued from finitely many compact cells is compact. -/
theorem compactSpace_of_finite [Finite (Σ t, A t)] (hC : C.IsGlued)
    (hD : ∀ t, A t → IsCompact (D t)) : CompactSpace Q := by
  have h1 : (⋃ a : Σ t, A t, range (C.chart a.2)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨t, a, p, h, rfl⟩ := C.exists_eq_carries x
    exact ⟨⟨t, a⟩, _, rfl⟩
  rw [← isCompact_univ_iff, ← h1]
  refine isCompact_iUnion fun a => ?_
  have := isCompact_iff_compactSpace.1 (hD a.1 a.2)
  exact isCompact_range (hC.lipschitzWith_chart a.2).continuous

omit [EMetricSpace Q] in
/-- The links of a one-dimensional space are discrete: different directions have at least the
distance `π`. -/
theorem link_eq_of_edist_lt (K : ∀ t, ConeCharts 1 (X t)) (hK : ∀ t, (K t).IsOneDimensional) {x : Q}
    {ξ η : C.Link K x} (h : edist ξ η < ENNReal.ofReal π) : ξ = η := by
  obtain ⟨n, L, hj, hL⟩ := (C.isGlued_linkAtlas K x).exists_joined_of_lt h
  clear h
  induction n generalizing ξ L with
  | zero => exact hj.1
  | succ n ih =>
    obtain ⟨i, a, v, w, ζ, hv, hw, hj⟩ := hj
    have h0 := hj.nonneg
    have hvw : v = w := by
      by_contra hne
      linarith [(hK i.1 i.2 v w hne).1]
    subst hvw
    obtain rfl := hv.eq hw
    exact ih _ hj (by rwa [dist_self, sub_zero])

/-- **Curvature of graphs**: a space that is glued from one-dimensional pieces of curvature `1` has
curvature at most `1`. -/
theorem curvatureLE_angleSpace_of_isOneDimensional (hP : C.HasPattern 𝓡) (h𝓡 : 𝓡.IsPolyhedral)
    (hC : C.IsGlued) (K : ∀ t, ConeCharts 1 (X t)) (hK : ∀ t, (K t).IsOneDimensional) :
    CurvatureLE 1 (AngleSpace Q) := by
  have h := HasConeLinks.of_hasPattern hP h𝓡 K
  rw [curvatureLE_angleSpace_iff_finiteComponent]
  refine fun x => ⟨fun y => ?_⟩
  obtain ⟨ρ, hρ⟩ := h.exists_isConeRadius (y : Q)
  let _ := h.linkMetric (y : Q)
  have h1 : IsLocalIsometryAt (fun z : finiteComponent x => C.logMap K (y : Q) ρ (z : Q)) y :=
    IsLocalIsometryAt.comp (g := C.logMap K (y : Q) ρ) (hρ.isLocalIsometryAt_logMap hC)
      (isLocalIsometry_subtypeVal (isClopen_finiteComponent x).isOpen y)
  have : IsCATSpace 1 (AngleSpace (C.Link K (y : Q))) :=
    isCATSpace_angleSpace_of_discrete fun ξ η => link_eq_of_edist_lt K hK
  have h2 := isCATSpace_kCone 1 (C.Link K (y : Q))
  exact (exists_isCATOn_iff_of_isLocalIsometryAt h1).2
    ⟨univ, Filter.univ_mem, IsCATSpace.isCATOn univ⟩

/-- An isometric circle of length less than `2π` for the metric `min d π` is an isometric circle. -/
theorem isometry_toAngleSpace_comp_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    {f : AddCircle ℓ → Q} : Isometry (fun x => toAngleSpace (f x)) ↔ Isometry f := by
  have hd (x y : AddCircle ℓ) : dist x y < π := by
    rw [dist_eq_norm]
    have := AddCircle.norm_le_half_period ℓ (x := x - y) hℓ.ne'
    rw [abs_of_pos hℓ] at this
    linarith
  refine ⟨fun h x y => ?_, fun h => Isometry.of_dist_eq fun x y => ?_⟩
  · have h1 : angDist (f x) (f y) = dist x y := h.dist_eq x y
    rw [← ofReal_angDist_of_lt (h1.trans_lt (hd x y)), h1, edist_dist]
  · rw [dist_toAngleSpace, h.angDist_eq, angDist_eq_dist (hd x y).le]

end OneDimensional

/-- **Graphs and short circles**: let `Q` be glued from finitely many compact one-dimensional pieces
of curvature `1`. With the metric `min d π` it is a CAT(1) space if and only if it does not contain
an isometric copy of a circle of length less than `2π`. -/
theorem isCATSpace_angleSpace_iff_forall_not_isometry_addCircle {Q T : Type u} {X : T → Type u}
    [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)} {A : T → Type u} {C : CellAtlas Q D A}
    {𝓡 : GluingPattern D} [EMetricSpace Q] [Finite (Σ t, A t)] (hP : C.HasPattern 𝓡)
    (h𝓡 : 𝓡.IsPolyhedral) (hC : C.IsGlued) (hD : ∀ t ∈ 𝓡.types, IsCompact (D t))
    (K : ∀ t, ConeCharts.{u, u} 1 (X t)) (hK : ∀ t p, IsSphereLike 1 ((K t).Base p)) :
    IsCATSpace 1 (AngleSpace Q) ↔
      ∀ ℓ > 0, ℓ < 2 * π → ∀ f : AddCircle ℓ → Q, ¬ Isometry f := by
  have := curvatureLE_angleSpace_of_isOneDimensional hP h𝓡 hC K
    fun t => isOneDimensional_of_isSphereLike (hK t)
  have : CompactSpace Q := compactSpace_of_finite hC fun t a => hD t (hP.mem_types a)
  have : CompactSpace (AngleSpace Q) := by
    rw [← isCompact_univ_iff, ← (toAngleSpace (X := Q)).surjective.range_eq]
    exact isCompact_range lipschitzWith_toAngleSpace.continuous
  rw [isCATSpace_iff_forall_not_isometry_addCircle fun x y hxy => ?_]
  · refine forall_congr' fun ℓ => forall_congr' fun hℓ => ?_
    rw [sqrt_one, one_mul]
    exact forall_congr' fun hℓ' => forall_congr' fun f =>
      not_congr (isometry_toAngleSpace_comp_iff (Q := Q) hℓ hℓ' (f := f))
  · rw [sqrt_one, one_mul] at hxy
    have hxy : angDist (toAngleSpace.symm x) (toAngleSpace.symm y) < π := hxy
    have he := (angDist_lt_iff le_rfl).1 hxy
    obtain ⟨n, hn⟩ := hP.exists_joined_eq hC h𝓡 hD K hK (he.trans_le le_top).ne
    have h1 : angDist (toAngleSpace.symm x) (toAngleSpace.symm y) =
      (edist (toAngleSpace.symm x) (toAngleSpace.symm y)).toReal := angDist_of_le he.le
    exact exists_isGeodesicSegment_of_joined hC K (fun t a => h𝓡.shape t (hP.mem_types a)) n _ _ _
      hn (h1 ▸ hxy) h1

/-! ### Links in dimension two -/

section Links

variable {P T : Type u} {X : T → Type u} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {H : ∀ t, Set (X t × X t)} {A : T → Type u} {κ : ℝ} {C : CellAtlas P D A}

/-- A point in finitely many cells has a link with finitely many cells. -/
theorem finite_linkCell {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)]
    {D : ∀ t, Set (X t)} {A : T → Type*} {C : CellAtlas P D A} {x : P}
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) : Finite (Σ i, C.LinkCell x i) := by
  refine finite_univ_iff.1 (Set.Finite.of_injOn
    (f := fun a : Σ i, C.LinkCell x i => (⟨a.1.1, a.2.1⟩ : Σ t, A t))
    (t := {a | x ∈ range (C.chart a.2)})
    (fun a _ => CellAtlas.mem_range_chart_iff.2 ⟨_, a.2.2⟩) ?_ hx)
  rintro ⟨⟨s, p⟩, a, ha⟩ - ⟨⟨t, q⟩, b, hb⟩ - hab
  obtain ⟨rfl, hab⟩ := Sigma.mk.inj hab
  obtain rfl := eq_of_heq hab
  obtain rfl := ha.unique hb
  rfl

/-- The shapes of a link are compact. -/
theorem isCompact_linkShape (h : C.IsPolyhedral κ H) (K : ∀ t, ConeCharts κ (X t))
    (hK : ∀ t p, CompactSpace ((K t).Base p)) {x : P} (i : Σ t, X t) (a : C.LinkCell x i) :
    IsCompact (CellAtlas.linkShape D K i) := by
  have := hK i.1 i.2
  exact ((K i.1).isPolyhedralSet_directions
    (h.shape_eq i.1 ▸ isPolyhedralSet_polyhedron (h.finite i.1)) a.2.mem).isClosed.isCompact

/-- **Links and short circles**: the cone over the link of a point `x` of a polyhedral space of
curvature `κ` and of dimension at most two is a CAT(κ) space if and only if the link does not
contain an isometric copy of a circle of length less than `2π`. The point `x` belongs to only
finitely many cells. -/
theorem isCATSpace_kCone_link_iff (h : C.IsPolyhedral κ H) (K : ∀ t, ConeCharts.{u, u} κ (X t))
    (hK : ∀ t p, IsSphereLike 2 ((K t).Base p)) {x : P}
    (hx : {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    IsCATSpace κ (KCone κ (C.Link K x)) ↔
      ∀ ℓ > 0, ℓ < 2 * π → ∀ f : AddCircle ℓ → C.Link K x, ¬ Isometry f := by
  obtain ⟨𝓡, h𝓡, hL⟩ := h.exists_hasPattern_linkAtlas K hx
  have hC := C.isGlued_linkAtlas K x
  let _ : EMetricSpace (C.Link K x) := hL.emetricSpace hC
  have := finite_linkCell hx
  choose hc K' hK' using fun i : Σ t, X t => hK i.1 i.2
  rw [isCATSpace_kCone_iff]
  exact isCATSpace_angleSpace_iff_forall_not_isometry_addCircle hL h𝓡 hC
    (fun i hi => (h𝓡.shape i hi).isClosed.isCompact) K' hK'

/-- **The link condition in dimension two, curvature at most `κ`** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.2.14 for `κ = 0`): a polyhedral space of
curvature `κ` and of dimension at most two, in which every point belongs to only finitely many
cells, has curvature at most `κ` if and only if no link contains an isometric copy of a circle of
length less than `2π`. -/
theorem curvatureLE_iff_forall_not_isometry_addCircle [MetricSpace P] (h : C.IsPolyhedral κ H)
    (hC : C.IsGlued) (K : ∀ t, ConeCharts.{u, u} κ (X t))
    (hK : ∀ t p, IsSphereLike 2 ((K t).Base p))
    (hfin : ∀ x, {a : Σ t, A t | x ∈ range (C.chart a.2)}.Finite) :
    CurvatureLE κ P ↔
      ∀ (x : P), ∀ ℓ > 0, ℓ < 2 * π → ∀ f : AddCircle ℓ → C.Link K x, ¬ Isometry f :=
  ((HasConeLinks.of_finite h hfin K).curvatureLE_iff hC).trans
    (forall_congr' fun x => isCATSpace_kCone_link_iff h K hK (hfin x))

end Links

end TopComb.CurvatureOfGluings
