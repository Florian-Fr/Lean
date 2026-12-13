module

public import TopComb.FairDivision.Pseudomanifold
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Geometric triangulations of convex sets are weak pseudomanifolds

Let `T` be a finite geometric simplicial complex (Mathlib's `Geometry.SimplicialComplex`) in a
finite-dimensional real normed space whose space `S = |T|` is convex, and let `k` be the
dimension of the affine span of `S`. Then the faces of `T`, as an abstract complex, form a weak
`k`-pseudomanifold, and a ridge (a face with `k` vertices) lies in exactly one facet if and only if
it lies in a proper face of `S`. This extends the coordinate arguments of
`TopComb.FairDivision` (triangulations of the standard simplex) to arbitrary convex sets. The
results about `T` are in the namespace `TopComb.Polytope.Triangulation`.

* `affineSpan_eq_of_maximal`, `card_eq_of_maximal`: a maximal face spans the affine span of `S`,
  so it has `k + 1` vertices; hence `T` is pure of dimension `k` (`isPure`).
* `eq_of_same_side`: two facets on a ridge whose apexes lie on the positive side of one affine
  functional vanishing on the ridge coincide (a point just off the ridge towards one apex lies in
  both facets).
* `isWeakPseudomanifold`: every ridge lies in at most two facets.
* `isBoundaryRidge_iff`: a ridge lies in exactly one facet if and only if it lies in a proper
  exposed face of `S`.
* `restrict T F`: the faces of `T` contained in `F`; if `F` is an exposed face of `S`, its space
  is `F` (`space_restrict`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace TopComb.Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Affine functionals and exposed faces -/

/-- For a face `insert a ρ` of an affinely independent set there is an affine functional
vanishing on `ρ` and equal to one at `a`. -/
theorem exists_affine_apex [DecidableEq E] {ρ : Finset E} {a : E} (ha : a ∉ ρ)
    (hind : AffineIndependent ℝ ((↑) : ↥(insert a ρ) → E)) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ v ∈ ρ, g v = 0) ∧ g a = 1 := by
  classical
  have hind' : AffineIndependent ℝ (fun p : ((insert a ρ : Finset E) : Set E) => (p : E)) := hind
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hind'
  let b : AffineBasis t ℝ E := ⟨fun p => p, ht, by rw [Subtype.range_coe]; exact hspan⟩
  have hat : a ∈ t := hst (by simp)
  refine ⟨b.coord ⟨a, hat⟩, fun v hv => ?_, ?_⟩
  · have hvt : v ∈ t := hst (by simp [hv])
    have := b.coord_apply ⟨a, hat⟩ ⟨v, hvt⟩
    rw [ite_eq_right
      (fun h => ha (by have := congrArg Subtype.val h; simp at this; exact this ▸ hv))] at this
    exact this
  · have := b.coord_apply ⟨a, hat⟩ ⟨a, hat⟩
    rw [ite_eq_left rfl] at this
    exact this

/-- An affine functional vanishing on a set vanishes on its convex hull. -/
theorem affine_eq_zero_of_mem_convexHull {g : E →ᵃ[ℝ] ℝ} {s : Set E} (hg : ∀ v ∈ s, g v = 0)
    {x : E} (hx : x ∈ convexHull ℝ s) : g x = 0 := by
  have := AffineMap.eqOn_affineSpan (f := g) (g := 0) (fun v hv => by simpa using hg v hv)
    (convexHull_subset_affineSpan s hx)
  simpa using this

/-- If `x = ∑ w v • v` with positive weights summing to one lies in an exposed face `G` of a set
containing the points `v`, then all the points `v` lie in `G`. -/
theorem subset_of_mem_isExposed {S G : Set E} (hG : IsExposed ℝ S G) {s : Finset E}
    (hsS : (s : Set E) ⊆ S) {w : E → ℝ} (hw0 : ∀ v ∈ s, 0 < w v) (hw1 : ∑ v ∈ s, w v = 1)
    (hx : ∑ v ∈ s, w v • v ∈ G) : (s : Set E) ⊆ G := by
  obtain ⟨l, rfl⟩ := hG ⟨_, hx⟩
  intro v hv
  refine ⟨hsS hv, fun y hy => ?_⟩
  have hmax : ∀ u ∈ s, l u ≤ l (∑ v ∈ s, w v • v) := fun u hu => hx.2 u (hsS hu)
  -- the weighted average of the values `l u ≤ M` equals `M`, so each equals `M`
  set M := l (∑ v ∈ s, w v • v)
  have hsum : ∑ u ∈ s, w u * (M - l u) = 0 := by
    have hM : M = ∑ u ∈ s, w u * l u := by
      simp only [M, map_sum, map_smul, smul_eq_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hM, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
    mul_nonneg (hw0 u hu).le (sub_nonneg.mpr (hmax u hu))).mp hsum v (by simpa using hv)
  rcases mul_eq_zero.mp hz with h | h
  · exact absurd h (hw0 v (by simpa using hv)).ne'
  · have := hx.2 y hy
    linarith

/-! ### Triangulations of convex sets

The results about a triangulation `T` are in the namespace `TopComb.Polytope.Triangulation`. -/

namespace Triangulation

/-- The centroid of a nonempty finite set, with its weights. -/
theorem exists_centroid {s : Finset E} (hs : s.Nonempty) :
    ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧
      ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.mpr hk, by simp [hk.ne'], ?_⟩
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => (inv_pos.mpr hk).le) (by simp [hk.ne'])
    (fun v hv => subset_convexHull ℝ _ hv)

/-! ### Restriction of a complex to a set -/

/-- The subcomplex of the faces of `T` contained in `F`. -/
def restrict (T : Geometry.SimplicialComplex ℝ E) (F : Set E) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ T.faces ∧ (s : Set E) ⊆ F}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsF⟩
    exact ⟨T.nonempty_of_mem_faces hs, fun t hts ht =>
      ⟨T.down_closed hs hts ht, (Finset.coe_subset.mpr hts).trans hsF⟩⟩
  indep hs := T.indep hs.1
  inter_subset_convexHull hs ht := T.inter_subset_convexHull hs.1 ht.1

theorem mem_restrict {T : Geometry.SimplicialComplex ℝ E} {F : Set E} {s : Finset E} :
    s ∈ (restrict T F).faces ↔ s ∈ T.faces ∧ (s : Set E) ⊆ F := Iff.rfl

theorem finite_restrict {T : Geometry.SimplicialComplex ℝ E} (hfin : T.faces.Finite) (F : Set E) :
    (restrict T F).faces.Finite :=
  hfin.subset fun _ hs => hs.1

/-- The faces of `T` in an exposed face `F` of the convex set `|T|` triangulate `F`. -/
theorem space_restrict {T : Geometry.SimplicialComplex ℝ E} (hconv : Convex ℝ T.space)
    {F : Set E} (hF : IsExposed ℝ T.space F) : (restrict T F).space = F := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := (restrict T F).mem_space_iff.mp hx
    exact convexHull_min hs.2 (hF.convex hconv) hxs
  · intro x hxF
    obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hF.subset hxF)
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxs
    set s' := s.filter fun v => 0 < w v
    have hsum1 : ∑ v ∈ s', w v = 1 := by
      exact (Finset.sum_filter_of_ne (fun v hv h => lt_of_le_of_ne (hw0 v hv) (Ne.symm h))).trans
        hw1
    have hsumx : ∑ v ∈ s', w v • v = x := by
      exact (Finset.sum_filter_of_ne (fun v hv h => lt_of_le_of_ne (hw0 v hv)
        (fun h' => h (by rw [← h', zero_smul])))).trans hwx
    have hs'ne : s'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum1
      exact zero_ne_one hsum1
    have hs' : s' ∈ T.faces := T.down_closed hs (Finset.filter_subset _ _) hs'ne
    have hpos : ∀ v ∈ s', 0 < w v := fun v hv =>
      (Finset.mem_filter.mp hv).2
    have hsub : (s' : Set E) ⊆ F :=
      subset_of_mem_isExposed hF (T.subset_space hs') hpos hsum1 (hsumx ▸ hxF)
    refine (restrict T F).mem_space_iff.mpr ⟨s', ⟨hs', hsub⟩, ?_⟩
    rw [← hsumx]
    exact (convex_convexHull ℝ _).sum_mem (fun v hv => (hpos v hv).le) hsum1
      (fun v hv => subset_convexHull ℝ _ hv)

/-! ### Purity -/

variable [FiniteDimensional ℝ E] {T : Geometry.SimplicialComplex ℝ E}

/-- A face of `T` has at most `k + 1` vertices, `k` the dimension of the affine span of `|T|`. -/
theorem card_le {k : ℕ} (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k) {s : Finset E}
    (hs : s ∈ T.faces) : s.card ≤ k + 1 := by
  have h := (T.indep hs).card_le_finrank_succ
  rw [Fintype.card_coe] at h
  have hle : vectorSpan ℝ (range ((↑) : s → E)) ≤ vectorSpan ℝ T.space := by
    refine vectorSpan_mono ℝ ?_
    rintro _ ⟨v, rfl⟩
    exact T.subset_space hs v.2
  have := Submodule.finrank_mono hle
  omega

omit [FiniteDimensional ℝ E] in
/-- The vector span of a face with `m + 1` vertices has dimension `m`. -/
theorem finrank_vectorSpan_face {s : Finset E} (hs : s ∈ T.faces) {m : ℕ} (hm : s.card = m + 1) :
    Module.finrank ℝ (vectorSpan ℝ (s : Set E)) = m := by
  have h := (T.indep hs).finrank_vectorSpan (n := m) (by rw [Fintype.card_coe, hm])
  rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h

/-- A face with `k + 1` vertices spans the affine span of `|T|`. -/
theorem affineSpan_eq_of_card {k : ℕ} (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k)
    {s : Finset E} (hs : s ∈ T.faces) (hcard : s.card = k + 1) :
    affineSpan ℝ (s : Set E) = affineSpan ℝ T.space := by
  have hle : affineSpan ℝ (s : Set E) ≤ affineSpan ℝ T.space :=
    affineSpan_mono ℝ (T.subset_space hs)
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ?_ hle
  · rw [direction_affineSpan, direction_affineSpan]
    refine Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ (T.subset_space hs)) ?_
    rw [finrank_vectorSpan_face hs hcard, hk]
  · obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hs
    exact ⟨v, subset_affineSpan ℝ _ hv⟩

omit [FiniteDimensional ℝ E] in
/-- A maximal face of a finite triangulation of a convex set spans the affine span of the set:
near the centroid `x` of the face, `|T|` is covered by faces containing it, hence by the face
itself; and `|T|` is contained in the affine span of any of its neighbourhoods of `x`. -/
theorem affineSpan_eq_of_maximal (hfin : T.faces.Finite) (hconv : Convex ℝ T.space)
    {s : Finset E} (hs : s ∈ T.faces) (hmax : ∀ t ∈ T.faces, s ⊆ t → t = s) :
    affineSpan ℝ (s : Set E) = affineSpan ℝ T.space := by
  classical
  obtain ⟨w, hw0, hw1, hxs⟩ := exists_centroid (T.nonempty_of_mem_faces hs)
  set x := ∑ v ∈ s, w v • v
  have hxS : x ∈ T.space := T.convexHull_subset_space hs hxs
  obtain ⟨ε, hε, hball⟩ := TopComb.FairDivision.exists_ball_faces hfin x
  -- `|T|` is bounded
  have hbdd : Bornology.IsBounded T.space := by
    have : T.space = ⋃ t ∈ T.faces, convexHull ℝ (t : Set E) := rfl
    rw [this]
    exact (Bornology.isBounded_biUnion hfin).mpr fun t _ =>
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  obtain ⟨R, hR0, hR⟩ := hbdd.subset_closedBall_lt 0 x
  set lam0 : ℝ := ε / (2 * R) with hlam0def
  have hlampos : 0 < lam0 := div_pos hε (by positivity)
  set lam : ℝ := min lam0 1
  have hlam0 : 0 < lam := lt_min hlampos one_pos
  have hlam1 : lam ≤ 1 := min_le_right _ _
  have hle : affineSpan ℝ T.space ≤ affineSpan ℝ (s : Set E) := by
    refine affineSpan_le.mpr fun z hz => ?_
    set y := x + lam • (z - x)
    have hyS : y ∈ T.space := by
      have := hconv hxS hz (sub_nonneg.mpr hlam1) hlam0.le (by ring)
      convert this using 1
      simp only [y, smul_sub, sub_smul, one_smul]
      abel
    have hdist : dist y x < ε := by
      rw [dist_eq_norm, show y - x = lam • (z - x) by simp [y], norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam0, ← dist_eq_norm]
      have hzx : dist z x ≤ R := hR hz
      calc lam * dist z x ≤ lam0 * R := mul_le_mul (min_le_left _ _) hzx dist_nonneg hlampos.le
        _ = ε / 2 := by rw [hlam0def]; field_simp
        _ < ε := by linarith
    obtain ⟨t, ht, hxt, hyt⟩ := hball y hyS hdist
    have hst : s ⊆ t := TopComb.FairDivision.subset_of_pos_weights hs ht hw0 hw1 hxt
    rw [hmax t ht hst] at hyt
    have hxA : x ∈ affineSpan ℝ (s : Set E) := convexHull_subset_affineSpan _ hxs
    have hyA : y ∈ affineSpan ℝ (s : Set E) := convexHull_subset_affineSpan _ hyt
    have : z = AffineMap.lineMap x y lam⁻¹ := by
      rw [AffineMap.lineMap_apply_module']
      simp only [y, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
      abel
    rw [this]
    exact AffineMap.lineMap_mem _ hxA hyA
  exact le_antisymm (affineSpan_mono ℝ (T.subset_space hs)) hle

omit [FiniteDimensional ℝ E] in
/-- A maximal face has `k + 1` vertices. -/
theorem card_eq_of_maximal (hfin : T.faces.Finite) (hconv : Convex ℝ T.space) {k : ℕ}
    (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k) {s : Finset E} (hs : s ∈ T.faces)
    (hmax : ∀ t ∈ T.faces, s ⊆ t → t = s) : s.card = k + 1 := by
  have hspan := affineSpan_eq_of_maximal hfin hconv hs hmax
  have hpos : 0 < s.card := (T.nonempty_of_mem_faces hs).card_pos
  have h := finrank_vectorSpan_face hs (m := s.card - 1) (by omega)
  rw [← direction_affineSpan, hspan, direction_affineSpan, hk] at h
  omega

omit [FiniteDimensional ℝ E] in
/-- **Purity.** A finite triangulation of a convex set whose affine span has dimension `k` is
pure of dimension `k`. -/
theorem isPure (hfin : T.faces.Finite) (hconv : Convex ℝ T.space) {k : ℕ}
    (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k) :
    T.toPreAbstractSimplicialComplex.IsPure k := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun t ht => ?_
  change t ∈ T.faces at ht
  let C := {s ∈ T.faces | t ⊆ s}
  have hCfin : C.Finite := hfin.subset (Set.sep_subset _ _)
  obtain ⟨s, hsC, hmax⟩ := Finset.exists_max_image hCfin.toFinset Finset.card
    ⟨t, hCfin.mem_toFinset.mpr ⟨ht, subset_rfl⟩⟩
  obtain ⟨hs, hts⟩ := hCfin.mem_toFinset.mp hsC
  refine ⟨s, hs, hts, card_eq_of_maximal hfin hconv hk hs fun u hu hsu => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hsu
    (hmax u (hCfin.mem_toFinset.mpr ⟨hu, hts.trans hsu⟩))).symm

/-! ### Ridges -/

omit [FiniteDimensional ℝ E] in
/-- **Two facets on the same side of a ridge coincide.** Let `insert a ρ` and `insert a' ρ` be
faces of `T` with `a ∈ affineSpan (insert a' ρ)`, and let `g` be an affine functional vanishing on
`ρ` and positive at `a` and `a'`. Then `a = a'`: otherwise a point just off the centroid of `ρ`
towards `a` lies in both faces, but not in their intersection `ρ`. -/
theorem eq_of_same_side [DecidableEq E] {ρ : Finset E} (hρne : ρ.Nonempty) {a a' : E}
    (ha' : a' ∉ ρ) (hσ : insert a ρ ∈ T.faces) (hσ' : insert a' ρ ∈ T.faces)
    (hspan : a ∈ affineSpan ℝ ((insert a' ρ : Finset E) : Set E))
    (g : E →ᵃ[ℝ] ℝ) (hg : ∀ v ∈ ρ, g v = 0) (hga : 0 < g a) (hga' : 0 < g a') : a = a' := by
  classical
  by_contra hne
  -- barycentric coordinates of `a` with respect to `insert a' ρ`
  have hind := T.indep hσ'
  obtain ⟨β, hβ1, hβa⟩ : ∃ β : E → ℝ, ∑ v ∈ insert a' ρ, β v = 1 ∧
      ∑ v ∈ insert a' ρ, β v • v = a := by
    have h' : a ∈ affineSpan ℝ (range ((↑) : ↥(insert a' ρ) → E)) := by
      rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem]
    obtain ⟨w, hw1, hwa⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h'
    refine ⟨fun v => if hv : v ∈ insert a' ρ then w ⟨v, hv⟩ else 0, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort]; simpa using hw1
    · rw [hwa, Finset.affineCombination_eq_linear_combination _ _ _ hw1, ← Finset.sum_coe_sort]
      simp
  -- the coefficient of `a'` is `g a / g a' > 0`
  have hβa' : β a' * g a' = g a := by
    have h1 := congrArg g hβa
    have hlin : g (∑ v ∈ insert a' ρ, β v • v) = ∑ v ∈ insert a' ρ, β v * g v := by
      have := Finset.map_affineCombination (insert a' ρ) (fun v => v) β hβ1 g
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hβ1,
        Finset.affineCombination_eq_linear_combination _ _ _ hβ1] at this
      simpa using this
    rw [hlin, Finset.sum_insert ha', Finset.sum_eq_zero (fun v hv => by rw [hg v hv, mul_zero]),
      add_zero] at h1
    exact h1
  have hβpos : 0 < β a' := by
    by_contra h
    push Not at h
    have : β a' * g a' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hga'.le
    linarith
  -- the centroid of `ρ`
  obtain ⟨w, hw0, hw1, hxρ⟩ := exists_centroid hρne
  set x := ∑ v ∈ ρ, w v • v
  -- choose a small `δ > 0`
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ v ∈ ρ, 0 ≤ (1 - δ) * w v + δ * β v := by
    have hev : ∀ v ∈ ρ, ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < (1 - δ) * w v + δ * β v := by
      intro v hv
      have : Tendsto (fun δ : ℝ => (1 - δ) * w v + δ * β v) (𝓝 0) (𝓝 (w v)) := by
        have := (show Continuous fun δ : ℝ => (1 - δ) * w v + δ * β v by fun_prop).tendsto 0
        simpa using this
      exact this.eventually (lt_mem_nhds (hw0 v hv))
    have hall : ∀ᶠ δ in 𝓝 (0 : ℝ), (∀ v ∈ ρ, 0 < (1 - δ) * w v + δ * β v) ∧ δ < 1 :=
      ((Filter.eventually_all_finset ρ).mpr hev).and (gt_mem_nhds one_pos)
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ :=
      ((hall.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2, fun v hv => (h1 v hv).le⟩
  obtain ⟨hδ1, hδnn⟩ := hδ
  set y := (1 - δ) • x + δ • a
  -- `y` lies in `insert a ρ`
  have hy1 : y ∈ convexHull ℝ ((insert a ρ : Finset E) : Set E) :=
    (convex_convexHull ℝ _) (convexHull_mono (by simp [Set.subset_insert]) hxρ)
      (subset_convexHull ℝ _ (by simp)) (by linarith) hδ0.le (by ring)
  -- `y` lies in `insert a' ρ`
  have hy2 : y ∈ convexHull ℝ ((insert a' ρ : Finset E) : Set E) := by
    let u : E → ℝ := fun v => if v = a' then δ * β a' else (1 - δ) * w v + δ * β v
    have hu0 : ∀ v ∈ insert a' ρ, 0 ≤ u v := by
      intro v hv
      by_cases hva : v = a'
      · simp only [u, hva, ite_true]; positivity
      · simp only [u, hva, ite_false]
        exact hδnn v ((Finset.mem_insert.mp hv).resolve_left hva)
    have hw' : ∀ v ∈ ρ, u v = (1 - δ) * w v + δ * β v := fun v hv => by
      simp only [u, ite_eq_right (fun h : v = a' => ha' (h ▸ hv))]
    have hu1 : ∑ v ∈ insert a' ρ, u v = 1 := by
      rw [Finset.sum_insert ha', Finset.sum_congr rfl hw']
      simp only [u, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
      have := hβ1
      rw [Finset.sum_insert ha'] at this
      linear_combination δ * this
    have hux : ∑ v ∈ insert a' ρ, u v • v = y := by
      rw [Finset.sum_insert ha', Finset.sum_congr rfl fun v hv => by rw [hw' v hv]]
      have hya : y = (1 - δ) • x + δ • (β a' • a' + ∑ v ∈ ρ, β v • v) := by
        rw [← Finset.sum_insert ha' (f := fun v => β v • v), hβa]
      rw [hya]
      simp only [u, ite_true, add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, x,
        smul_add]
      abel
    rw [← hux]
    exact (convex_convexHull ℝ _).sum_mem hu0 hu1 (fun v hv => subset_convexHull ℝ _ hv)
  -- hence `y` lies in the hull of the intersection `ρ`, where `g` vanishes
  have hinter := T.inter_subset_convexHull hσ hσ' ⟨hy1, hy2⟩
  have hρeq : (insert a ρ ∩ insert a' ρ : Finset E) = ρ := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h1.symm.trans h2) hne
      · exact h2
      · exact h1
      · exact h1
    · intro h
      exact ⟨Or.inr h, Or.inr h⟩
  rw [← Finset.coe_inter, hρeq] at hinter
  have hgy := affine_eq_zero_of_mem_convexHull hg hinter
  have hgx : g x = 0 := affine_eq_zero_of_mem_convexHull hg hxρ
  have hyl : y = AffineMap.lineMap x a δ := by rw [AffineMap.lineMap_apply_module]
  rw [hyl, AffineMap.apply_lineMap, hgx, AffineMap.lineMap_apply_module] at hgy
  simp only [smul_eq_mul, mul_zero, zero_add] at hgy
  exact (mul_pos hδ0 hga).ne' hgy

/-- Two facets on a ridge `ρ` (faces with `k + 1` vertices containing `ρ`, `k` vertices) whose
apexes lie on the positive side of one affine functional vanishing on `ρ` coincide. -/
theorem eq_of_same_side_facets [DecidableEq E] {k : ℕ}
    (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k) {ρ σ σ' : Finset E} (hρ : ρ ∈ T.faces)
    (hρc : ρ.card = k) (hσ : σ ∈ T.faces ∧ ρ ⊆ σ ∧ σ.card = k + 1)
    (hσ' : σ' ∈ T.faces ∧ ρ ⊆ σ' ∧ σ'.card = k + 1) (g : E →ᵃ[ℝ] ℝ) (hg : ∀ v ∈ ρ, g v = 0)
    (h : ∃ a ∈ σ, a ∉ ρ ∧ 0 < g a) (h' : ∃ a ∈ σ', a ∉ ρ ∧ 0 < g a) : σ = σ' := by
  obtain ⟨b, hb, rfl⟩ := TopComb.FairDivision.exists_apex hσ.2.1 (by omega)
  obtain ⟨b', hb', rfl⟩ := TopComb.FairDivision.exists_apex hσ'.2.1 (by omega)
  obtain ⟨a, haσ, haρ, hga⟩ := h
  obtain ⟨a', haσ', haρ', hga'⟩ := h'
  obtain rfl : a = b := (Finset.mem_insert.mp haσ).resolve_right haρ
  obtain rfl : a' = b' := (Finset.mem_insert.mp haσ').resolve_right haρ'
  have hspan : a ∈ affineSpan ℝ ((insert a' ρ : Finset E) : Set E) := by
    rw [affineSpan_eq_of_card hk hσ'.1 hσ'.2.2]
    exact subset_affineSpan ℝ _ (T.subset_space hσ.1 (Finset.mem_insert_self a ρ))
  rw [eq_of_same_side (T.nonempty_of_mem_faces hρ) hb' hσ.1 hσ'.1 hspan g hg hga hga']

/-- The apex functional of a facet does not vanish at the apex of another facet on the same
ridge. -/
theorem apex_ne_zero [DecidableEq E] {k : ℕ} (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k)
    {ρ : Finset E} {a b : E} (hb : b ∈ T.space) (hσ : insert a ρ ∈ T.faces)
    (hcard : (insert a ρ).card = k + 1) (g : E →ᵃ[ℝ] ℝ) (hg : ∀ v ∈ ρ, g v = 0)
    (hgb : g b ≠ 0) : g a ≠ 0 := by
  intro h0
  have hz : ∀ v ∈ (insert a ρ : Finset E), g v = 0 := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact h0
    · exact hg v hv
  have := AffineMap.eqOn_affineSpan (f := g) (g := 0) (fun v hv => by simpa using hz v hv)
    (show b ∈ affineSpan ℝ ((insert a ρ : Finset E) : Set E) by
      rw [affineSpan_eq_of_card hk hσ hcard]; exact subset_affineSpan ℝ _ hb)
  exact hgb (by simpa using this)

/-- **At most two facets on a ridge.** -/
theorem encard_incidentFacets_le_two {k : ℕ} (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k)
    {ρ : Finset E} (hρ : T.toPreAbstractSimplicialComplex.IsRidge k ρ) :
    (T.toPreAbstractSimplicialComplex.incidentFacets k ρ).encard ≤ 2 := by
  classical
  set F := T.toPreAbstractSimplicialComplex.incidentFacets k ρ with hFdef
  obtain ⟨hρT, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  change ρ ∈ T.faces at hρT
  rcases F.eq_empty_or_nonempty with hF | ⟨τ, hτ⟩
  · simp [hF]
  obtain ⟨hτT, hρτ, hτcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hτ
  change τ ∈ T.faces at hτT
  obtain ⟨a₁, ha₁, rfl⟩ := TopComb.FairDivision.exists_apex hρτ (by omega)
  obtain ⟨φ, hφρ, hφa⟩ := exists_affine_apex ha₁ (T.indep hτT)
  let P := {σ | σ ∈ F ∧ ∃ a ∈ σ, a ∉ ρ ∧ 0 < φ a}
  let N := {σ | σ ∈ F ∧ ∃ a ∈ σ, a ∉ ρ ∧ 0 < (-φ) a}
  have hsub : F ⊆ P ∪ N := by
    intro σ hσ
    obtain ⟨hσT, hρσ, hσcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ
    change σ ∈ T.faces at hσT
    obtain ⟨a, ha, rfl⟩ := TopComb.FairDivision.exists_apex hρσ (by omega)
    have hφa0 : φ a ≠ 0 := apex_ne_zero hk (T.subset_space hτT (Finset.mem_insert_self a₁ ρ))
      hσT hσcard φ hφρ (by rw [hφa]; exact one_ne_zero)
    rcases lt_or_gt_of_ne hφa0 with hlt | hgt
    · exact Or.inr ⟨hσ, a, Finset.mem_insert_self a ρ, ha, by simpa using hlt⟩
    · exact Or.inl ⟨hσ, a, Finset.mem_insert_self a ρ, ha, hgt⟩
  have hP : P.encard ≤ 1 := Set.encard_le_one_iff.mpr (fun σ σ' hσ hσ' =>
    eq_of_same_side_facets hk hρT hρcard
      (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ.1)
      (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ'.1) φ hφρ hσ.2 hσ'.2)
  have hN : N.encard ≤ 1 := Set.encard_le_one_iff.mpr (fun σ σ' hσ hσ' =>
    eq_of_same_side_facets hk hρT hρcard
      (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ.1)
      (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ'.1) (-φ)
      (fun v hv => by simp [hφρ v hv]) hσ.2 hσ'.2)
  calc F.encard ≤ (P ∪ N).encard := Set.encard_le_encard hsub
    _ ≤ P.encard + N.encard := Set.encard_union_le P N
    _ ≤ 1 + 1 := add_le_add hP hN
    _ = 2 := by norm_num

/-- **Weak pseudomanifold.** A finite triangulation of a convex set whose affine span has
dimension `k` is a weak `k`-pseudomanifold. -/
theorem isWeakPseudomanifold (hfin : T.faces.Finite) (hconv : Convex ℝ T.space) {k : ℕ}
    (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k) :
    T.toPreAbstractSimplicialComplex.IsWeakPseudomanifold k :=
  PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
    ⟨isPure hfin hconv hk, fun _ hρ => encard_incidentFacets_le_two hk hρ⟩

omit [FiniteDimensional ℝ E] in
/-- The space of a finite complex with convex space is a polytope. -/
theorem isPolytope_space (hfin : T.faces.Finite) (hconv : Convex ℝ T.space) :
    Convex.IsPolytope T.space := by
  classical
  refine ⟨hfin.toFinset.biUnion id, Subset.antisymm ?_ ?_⟩
  · refine convexHull_min (fun v hv => ?_) hconv
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    exact T.subset_space (hfin.mem_toFinset.mp ht) hvt
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := T.mem_space_iff.mp hx
    refine convexHull_mono (fun v hv => ?_) hxt
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, hfin.mem_toFinset.mpr ht, hv⟩)

omit [FiniteDimensional ℝ E] in
/-- An affine functional vanishing on `ρ` and equal to one at `a` is nonnegative on the hull of
`insert a ρ`. -/
theorem apex_nonneg [DecidableEq E] {ρ : Finset E} {a : E} {g : E →ᵃ[ℝ] ℝ}
    (hg : ∀ v ∈ ρ, g v = 0) (hga : g a = 1) {y : E}
    (hy : y ∈ convexHull ℝ ((insert a ρ : Finset E) : Set E)) : 0 ≤ g y := by
  have hconv : Convex ℝ {z : E | 0 ≤ g z} := by
    intro u hu v hv s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    have : g (s • u + t • v) = s * g u + t * g v := by
      have := g.apply_lineMap u v t
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
        show (1 - t) = s by linarith] at this
      simpa using this
    rw [this]
    positivity
  refine convexHull_min (fun v hv => ?_) hconv hy
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv
  · simp [hga]
  · simp [hg v hv]

/-- **Boundary ridges lie in proper faces.** A ridge lying in exactly one facet lies in a proper
exposed face of `|T|`: otherwise its centroid is in the intrinsic interior of `|T|`, and points
just beyond the centroid, away from the apex of the facet, lie in a second facet. -/
theorem exists_isExposed_of_isBoundaryRidge (hfin : T.faces.Finite) (hconv : Convex ℝ T.space)
    {k : ℕ} (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k) {ρ : Finset E}
    (h : T.toPreAbstractSimplicialComplex.IsBoundaryRidge k ρ) :
    ∃ G, IsExposed ℝ T.space G ∧ G ≠ T.space ∧ (ρ : Set E) ⊆ G := by
  classical
  obtain ⟨hρ, hF⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp h
  obtain ⟨hρT, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  change ρ ∈ T.faces at hρT
  obtain ⟨τ, hFτ⟩ := Set.encard_eq_one.mp hF
  have hτF : τ ∈ T.toPreAbstractSimplicialComplex.incidentFacets k ρ :=
    hFτ ▸ Set.mem_singleton τ
  obtain ⟨hτT, hρτ, hτcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hτF
  change τ ∈ T.faces at hτT
  obtain ⟨a, ha, rfl⟩ := TopComb.FairDivision.exists_apex hρτ (by omega)
  obtain ⟨φ, hφρ, hφa⟩ := exists_affine_apex ha (T.indep hτT)
  obtain ⟨w, hw0, hw1, hxρ⟩ := exists_centroid (T.nonempty_of_mem_faces hρT)
  set x := ∑ v ∈ ρ, w v • v
  have hxS : x ∈ T.space := T.convexHull_subset_space hρT hxρ
  have hP := isPolytope_space hfin hconv
  -- the centroid of `ρ` is not in the intrinsic interior of `|T|`
  have hnot : x ∉ intrinsicInterior ℝ T.space := by
    intro hxi
    obtain ⟨-, hev⟩ := TauCeti.mem_intrinsicInterior_iff_eventually.mp hxi
    obtain ⟨ε, hε, hball⟩ := TopComb.FairDivision.exists_ball_faces hfin x
    let q : ℝ → E := fun t => (1 + t) • x + (-t) • a
    have hqc : Continuous q := by fun_prop
    have hq0 : q 0 = x := by simp [q]
    have hqA : ∀ t, q t ∈ affineSpan ℝ T.space := by
      intro t
      have : q t = AffineMap.lineMap x a (-t) := by
        rw [AffineMap.lineMap_apply_module, sub_neg_eq_add]
      rw [this]
      exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ hxS)
        (subset_affineSpan ℝ _ (T.subset_space hτT (Finset.mem_insert_self a ρ)))
    have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ T.space ∧ dist (q t) x < ε := by
      have ht : Tendsto q (𝓝 0) (𝓝 x) := hq0 ▸ hqc.tendsto 0
      exact (ht.eventually (hev.and (Metric.ball_mem_nhds x hε))).mono
        fun t ht' => ⟨ht'.1 (hqA t), ht'.2⟩
    obtain ⟨t, ⟨hqS, hqd⟩, ht0⟩ :=
      ((hev1.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    obtain ⟨t', ht', hxt', hqt'⟩ := hball (q t) hqS hqd
    have hρt' : ρ ⊆ t' := TopComb.FairDivision.subset_of_pos_weights hρT ht' hw0 hw1 hxt'
    obtain ⟨t'', ht'', ht't'', ht''c⟩ := (isPure hfin hconv hk).exists_coface ht'
    have hmem : t'' ∈ T.toPreAbstractSimplicialComplex.incidentFacets k ρ :=
      PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨ht'', hρt'.trans ht't'', ht''c⟩
    rw [hFτ, Set.mem_singleton_iff] at hmem
    have hqτ : q t ∈ convexHull ℝ ((insert a ρ : Finset E) : Set E) :=
      convexHull_mono (by rw [← hmem]; exact Finset.coe_subset.mpr ht't'') hqt'
    have hφx : φ x = 0 := affine_eq_zero_of_mem_convexHull hφρ hxρ
    have hφq : φ (q t) = -t := by
      have : q t = AffineMap.lineMap x a (-t) := by
        rw [AffineMap.lineMap_apply_module, sub_neg_eq_add]
      rw [this, AffineMap.apply_lineMap, hφx, hφa, AffineMap.lineMap_apply_module]
      simp
    have := apex_nonneg hφρ hφa hqτ
    linarith
  -- the minimal face of `|T|` containing the centroid is proper and contains `ρ`
  refine ⟨Convex.minimalFace T.space x, Convex.isFace_minimalFace hP hxS, fun heq => hnot ?_,
    subset_of_mem_isExposed (Convex.isFace_minimalFace hP hxS) (T.subset_space hρT) hw0 hw1
      (Convex.mem_minimalFace _ x)⟩
  have := Convex.mem_intrinsicInterior_minimalFace hP hxS
  rwa [heq] at this

/-- **Ridges in proper faces lie in at most one facet.** If a ridge lies in a proper exposed face
`G` of `|T|`, every facet on it lies on the side of `G`'s supporting hyperplane containing `|T|`
and off that hyperplane, so there is at most one. -/
theorem encard_incidentFacets_le_one {k : ℕ} (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k)
    {ρ : Finset E} (hρT : ρ ∈ T.faces) (hρcard : ρ.card = k) {G : Set E}
    (hG : IsExposed ℝ T.space G) (hGS : G ≠ T.space) (hρG : (ρ : Set E) ⊆ G) :
    (T.toPreAbstractSimplicialComplex.incidentFacets k ρ).encard ≤ 1 := by
  classical
  obtain ⟨v₀, hv₀⟩ := T.nonempty_of_mem_faces hρT
  obtain ⟨l, hl⟩ := hG ⟨v₀, hρG hv₀⟩
  have hv₀G : v₀ ∈ G := hρG hv₀
  rw [hl] at hv₀G
  let g : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (l v₀) - (l : E →ₗ[ℝ] ℝ).toAffineMap
  have hgapp : ∀ y, g y = l v₀ - l y := fun y => rfl
  have hgρ : ∀ v ∈ ρ, g v = 0 := by
    intro v hv
    have hvG := hρG hv
    rw [hl] at hvG
    rw [hgapp]
    linarith [hvG.2 v₀ hv₀G.1, hv₀G.2 v hvG.1]
  have hpos : ∀ σ, σ ∈ T.faces ∧ ρ ⊆ σ ∧ σ.card = k + 1 → ∃ a ∈ σ, a ∉ ρ ∧ 0 < g a := by
    rintro σ ⟨hσT, hρσ, hσcard⟩
    obtain ⟨a, ha, rfl⟩ := TopComb.FairDivision.exists_apex hρσ (by omega)
    refine ⟨a, Finset.mem_insert_self a ρ, ha, ?_⟩
    have haS : a ∈ T.space := T.subset_space hσT (Finset.mem_insert_self a ρ)
    have hnn : 0 ≤ g a := by rw [hgapp]; linarith [hv₀G.2 a haS]
    refine lt_of_le_of_ne hnn (fun h0 => hGS ?_)
    -- otherwise `l` is constant on `|T|`, and `G` is all of `|T|`
    have hz : ∀ v ∈ (insert a ρ : Finset E), g v = 0 := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact h0.symm
      · exact hgρ v hv
    refine Subset.antisymm hG.subset fun y hy => ?_
    have hgy := AffineMap.eqOn_affineSpan (f := g) (g := 0) (fun v hv => by simpa using hz v hv)
      (show y ∈ affineSpan ℝ ((insert a ρ : Finset E) : Set E) by
        rw [affineSpan_eq_of_card hk hσT hσcard]; exact subset_affineSpan ℝ _ hy)
    simp only [FunLike.coe_zero, Pi.zero_apply] at hgy
    rw [hgapp] at hgy
    rw [hl]
    exact ⟨hy, fun z hz => by linarith [hv₀G.2 z hz]⟩
  refine Set.encard_le_one_iff.mpr (fun σ σ' hσ hσ' => ?_)
  replace hσ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ
  replace hσ' := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ'
  exact eq_of_same_side_facets hk hρT hρcard hσ hσ' g hgρ (hpos σ hσ) (hpos σ' hσ')

/-- **Boundary ridges.** A ridge of a finite triangulation of a convex set lies in exactly one
facet if and only if it lies in a proper exposed face of the set. -/
theorem isBoundaryRidge_iff (hfin : T.faces.Finite) (hconv : Convex ℝ T.space) {k : ℕ}
    (hk : Module.finrank ℝ (vectorSpan ℝ T.space) = k) {ρ : Finset E} (hρT : ρ ∈ T.faces)
    (hρcard : ρ.card = k) :
    T.toPreAbstractSimplicialComplex.IsBoundaryRidge k ρ ↔
      ∃ G, IsExposed ℝ T.space G ∧ G ≠ T.space ∧ (ρ : Set E) ⊆ G := by
  refine ⟨exists_isExposed_of_isBoundaryRidge hfin hconv hk, fun ⟨G, hG, hGS, hρG⟩ => ?_⟩
  refine PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr
    ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρT, hρcard⟩, ?_⟩
  refine le_antisymm (encard_incidentFacets_le_one hk hρT hρcard hG hGS hρG) ?_
  obtain ⟨σ, hσ, hρσ, hσc⟩ := (isPure hfin hconv hk).exists_coface hρT
  exact Set.one_le_encard_iff_nonempty.mpr
    ⟨σ, PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨hσ, hρσ, hσc⟩⟩

end Triangulation

end TopComb.Polytope
