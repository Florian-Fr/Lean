module

public import TopComb.MW.GenPos.PushOneLocal
public import TopComb.MW.GenPos.Perimeter

@[expose] public section

/-!
# Setup for `PushOffStmt 1`: the polygon `U` inside a triangulation

`TopComb.MW.PushOne.exists_setup`: for a PL loop `γ : [0, 8] → Ξ` (injective on `[0, 8)`, closing up),
with `Ξ` compact in the open unit ball of a PL manifold `M`, there are
* a cube `C ⊆ ball 0 1` that is a neighbourhood of `Ξ`,
* a triangulation `K` of `M ∩ C`,
* breakpoints `0 = θ 0 < θ 1 < ⋯ < θ N = 8`, `N ≥ 4`,

such that `γ` is affine on each `[θ i, θ (i + 1)]`, every `γ (θ i)` is a vertex of `K`, and
consecutive ones span an edge of `K`.

The breakpoints are those of `γ` (`TopComb.MW.SectorPath.exists_breakpoints`), made vertices of `K` by
triangulating with these points and the segments between them as subcomplexes, together with all
parameters of vertices of `K` on `γ`. Between two consecutive breakpoints the open segment of `γ`
contains no vertex, so it lies in an edge of the subcomplex triangulating its segment
(`TopComb.MW.PushOne.pair_mem_faces`).
-/

noncomputable section

open Set Metric Module Filter Topology Geometry TopComb

namespace TopComb.MW

namespace PushOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine map on `ℝ` is the affine interpolation of its values at two points. -/
theorem affine_eq_lineMap (A : ℝ →ᴬ[ℝ] E) {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    A t = AffineMap.lineMap (A a) (A b) ((t - a) / (b - a)) := by
  have ht : t = AffineMap.lineMap a b ((t - a) / (b - a)) := by
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    field_simp [sub_ne_zero.2 hab.symm]
    ring
  conv_lhs => rw [ht]
  exact ContinuousAffineMap.apply_lineMap _ _ _ _

/-- **Edges of a triangulated segment.** If the segment `[a, b]` is triangulated by a subcomplex
of `K`, and `s < t` are consecutive among the parameters of the vertices of `K` on `[a, b]`, then
the two vertices span an edge of `K`. -/
theorem pair_mem_faces [DecidableEq E] {K : SimplicialComplex ℝ E} {a b : E} (hab : a ≠ b)
    (hY : (subcomplexIn K (segment ℝ a b)).space = segment ℝ a b) {T : Set ℝ}
    (hT : ∀ r ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b r ∈ K.vertices → r ∈ T) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t)
    (hcons : ∀ r ∈ T, ¬ (s < r ∧ r < t)) (hsK : AffineMap.lineMap a b s ∈ K.vertices)
    (htK : AffineMap.lineMap a b t ∈ K.vertices) :
    ({AffineMap.lineMap a b s, AffineMap.lineMap a b t} : Finset E) ∈ K.faces := by
  set φ : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) a b) with hφ
  have hφinj : Function.Injective φ := SpherePath.lineMap_injective hab
  set μ := (s + t) / 2 with hμdef
  have hsμ : s < μ := by rw [hμdef]; linarith
  have hμt : μ < t := by rw [hμdef]; linarith
  have hμ : μ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [ht.2]⟩
  have hφμ : φ μ ∈ (subcomplexIn K (segment ℝ a b)).space := by
    rw [hY, segment_eq_image_lineMap]; exact ⟨μ, hμ, rfl⟩
  obtain ⟨σ, ⟨hσK, hσY⟩, hμσ⟩ := SimplicialComplex.mem_space_iff.1 hφμ
  -- every vertex of `σ` is `φ r` with `r ∈ T ∩ [0, 1]`
  have hvert : ∀ v ∈ σ, ∃ r ∈ Icc (0 : ℝ) 1, r ∈ T ∧ v = φ r := by
    intro v hv
    have hvY : v ∈ segment ℝ a b := hσY (subset_convexHull ℝ _ hv)
    rw [segment_eq_image_lineMap] at hvY
    obtain ⟨r, hr, rfl⟩ := hvY
    exact ⟨r, hr, hT r hr (mem_vertices_of_mem_faces hσK hv), rfl⟩
  -- the parameters of the vertices bracket `[s, t]`
  have hlo : ∃ v ∈ σ, ∃ r, v = φ r ∧ r ≤ s := by
    by_contra hcon
    push Not at hcon
    have hsub : (σ : Set E) ⊆ φ '' Ici t := fun v hv => by
      obtain ⟨r, -, hrT, rfl⟩ := hvert v hv
      have hr := hcon _ hv r rfl
      refine ⟨r, ?_, rfl⟩
      by_contra h
      exact hcons r hrT ⟨hr, lt_of_not_ge h⟩
    have hconv : Convex ℝ (φ '' Ici t) := (convex_Ici t).affine_image (AffineMap.lineMap (k := ℝ) a b)
    obtain ⟨r, hr, hrμ⟩ := convexHull_min hsub hconv hμσ
    have := hφinj hrμ
    rw [mem_Ici] at hr
    linarith
  have hhi : ∃ v ∈ σ, ∃ r, v = φ r ∧ t ≤ r := by
    by_contra hcon
    push Not at hcon
    have hsub : (σ : Set E) ⊆ φ '' Iic s := fun v hv => by
      obtain ⟨r, -, hrT, rfl⟩ := hvert v hv
      have hr := hcon _ hv r rfl
      refine ⟨r, ?_, rfl⟩
      by_contra h
      exact hcons r hrT ⟨lt_of_not_ge h, hr⟩
    have hconv : Convex ℝ (φ '' Iic s) := (convex_Iic s).affine_image (AffineMap.lineMap (k := ℝ) a b)
    obtain ⟨r, hr, hrμ⟩ := convexHull_min hsub hconv hμσ
    have := hφinj hrμ
    rw [mem_Iic] at hr
    linarith
  obtain ⟨v₁, hv₁, r₁, rfl, hr₁⟩ := hlo
  obtain ⟨v₂, hv₂, r₂, rfl, hr₂⟩ := hhi
  -- so both vertices lie in `conv σ`, hence in `σ`
  have hseg : segment ℝ (φ r₁) (φ r₂) ⊆ convexHull ℝ (σ : Set E) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hv₁) (subset_convexHull ℝ _ hv₂)
  have hin : ∀ x, r₁ ≤ x → x ≤ r₂ → φ x ∈ convexHull ℝ (σ : Set E) := fun x h1 h2 => by
    apply hseg
    have hne : r₁ < r₂ := by linarith
    rw [segment_eq_image_lineMap]
    refine ⟨(x - r₁) / (r₂ - r₁), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    simp only [φ, AffineMap.lineMap_apply_module]
    have hne' : r₂ - r₁ ≠ 0 := by linarith
    match_scalars <;> field_simp <;> ring
  have h1 := (K.vertex_mem_convexHull_iff hsK hσK).1 (hin s hr₁ (by linarith))
  have h2 := (K.vertex_mem_convexHull_iff htK hσK).1 (hin t (by linarith) hr₂)
  refine K.down_closed hσK (fun x hx => ?_) (Finset.insert_nonempty _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  exacts [h1, h2]


section Setup

variable {s : ℕ}

theorem isCompactPolyhedron_closedBall {r : ℝ} (hr : 0 ≤ r) :
    IsCompactPolyhedron (closedBall (0 : Fin s → ℝ) r) := by
  have : closedBall (0 : Fin s → ℝ) r = Set.pi univ fun _ => Icc (-r) r := by
    ext x
    simp only [mem_closedBall_zero_iff, Set.mem_pi, mem_univ, true_implies, mem_Icc]
    rw [pi_norm_le_iff_of_nonneg hr]
    simp only [Real.norm_eq_abs, abs_le]
  rw [this]
  exact IsConvexCell.isCompactPolyhedron ⟨TauCeti.isConvexPolyhedron_pi_Icc _ _,
    isCompact_univ_pi fun _ => isCompact_Icc⟩

/-- A point triangulated by a subcomplex is a vertex. -/
theorem mem_vertices_of_singleton [DecidableEq (Fin s → ℝ)] {K : SimplicialComplex ℝ (Fin s → ℝ)}
    {y : Fin s → ℝ} (h : (subcomplexIn K {y}).space = {y}) : y ∈ K.vertices := by
  have hy' : y ∈ (subcomplexIn K {y}).space := by rw [h]; rfl
  obtain ⟨t, ⟨ht, htY⟩, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy'
  have hty : t = {y} := by
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht
    have hvy : v = y := htY (subset_convexHull ℝ _ hv)
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hvy ▸ hv, fun w hw => ?_⟩
    exact htY (subset_convexHull ℝ _ hw)
  rw [SimplicialComplex.mem_vertices]
  exact hty ▸ ht

theorem segment_subset_image {γ : ℝ → Fin s → ℝ} {a b : ℝ} (hab : a ≤ b) (A : ℝ →ᴬ[ℝ] (Fin s → ℝ))
    (hA : EqOn γ A (Icc a b)) : segment ℝ (γ a) (γ b) ⊆ γ '' Icc a b := by
  intro x hx
  rw [hA ⟨le_rfl, hab⟩, hA ⟨hab, le_rfl⟩, segment_eq_image_lineMap] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have hmem : AffineMap.lineMap a b r ∈ Icc a b := by
    rw [AffineMap.lineMap_apply_module]; simp only [smul_eq_mul]
    constructor <;> nlinarith [hr.1, hr.2]
  exact ⟨_, hmem, by rw [hA hmem, ContinuousAffineMap.apply_lineMap]⟩

/-- **The setup.** A PL loop `γ : [0, 8] → Ξ` gets a cube neighbourhood `C`, a triangulation `K`
of `M ∩ C`, and breakpoints `θ` at which it takes vertex values, affine in between, with
consecutive vertex values spanning edges. -/
theorem exists_setup {m : ℕ} {M Ξ : Set (Fin s → ℝ)} (hM : IsPLManifold m M) (hΞM : Ξ ⊆ M)
    (hΞball : Ξ ⊆ ball 0 1) (hΞc : IsCompact Ξ) {γ : ℝ → Fin s → ℝ}
    (hγ : TauCeti.IsPiecewiseAffineOn γ (Icc 0 8)) (hγinj : InjOn γ (Ico 0 8)) (hγ8 : γ 8 = γ 0)
    (hγΞ : MapsTo γ (Icc 0 8) Ξ) :
    ∃ (C : Set (Fin s → ℝ)) (K : SimplicialComplex ℝ (Fin s → ℝ)) (N : ℕ) (θ : ℕ → ℝ),
      C ⊆ ball 0 1 ∧ (∀ x ∈ Ξ, C ∈ 𝓝 x) ∧ Triangulates K (M ∩ C) ∧ 4 ≤ N ∧
      StrictMonoOn θ (Iic N) ∧ θ 0 = 0 ∧ θ N = 8 ∧
      (∀ i < N, ∀ t ∈ Icc (θ i) (θ (i + 1)),
        γ t = AffineMap.lineMap (γ (θ i)) (γ (θ (i + 1))) ((t - θ i) / (θ (i + 1) - θ i))) ∧
      (∀ i ≤ N, γ (θ i) ∈ K.vertices) ∧
      (∀ i < N, ({γ (θ i), γ (θ (i + 1))} : Finset (Fin s → ℝ)) ∈ K.faces) := by
  classical
  -- the cube
  obtain ⟨r', hr'1, hΞr'⟩ := exists_lt_subset_ball hΞc.isClosed hΞball
  set R := (max r' 0 + 1) / 2
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by have := max_lt hr'1 one_pos; simp only [R]; linarith
  have hr'R : r' < R := by have := le_max_left r' 0; have := max_lt hr'1 one_pos; simp only [R]; linarith
  set C := closedBall (0 : Fin s → ℝ) R
  have hCball : C ⊆ ball 0 1 := closedBall_subset_ball hR1
  have hCnhds : ∀ x ∈ Ξ, C ∈ 𝓝 x := fun x hx =>
    closedBall_mem_nhds_of_mem (ball_subset_ball hr'R.le (hΞr' hx))
  have hΞC : Ξ ⊆ C := fun x hx => mem_of_mem_nhds (hCnhds x hx)
  have hMC : IsCompactPolyhedron (M ∩ C) := hM.1.inter (isCompactPolyhedron_closedBall hR0)
  -- round 1: the breakpoints of `γ`
  obtain ⟨T₁, h0T₁, h8T₁, hT₁sub, hT₁ref⟩ := SectorPath.exists_breakpoints (by norm_num : (0 : ℝ) ≤ 8)
    hγ (F := fun _ : Unit => (univ : Set (Fin s → ℝ))) (fun _ => convex_univ) (fun _ => isClosed_univ)
    (fun t _ => mem_iUnion.2 ⟨(), trivial⟩)
  set T₁' : Finset ℝ := T₁ ∪ {2, 4, 6}
  have hT₁'sub : (T₁' : Set ℝ) ⊆ Icc 0 8 := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hT₁sub h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> constructor <;> norm_num
  have haff : ∀ T : Finset ℝ, T₁ ⊆ T → (T : Set ℝ) ⊆ Icc 0 8 → ∀ a b, SectorPath.Consec T a b →
      ∃ A : ℝ →ᴬ[ℝ] (Fin s → ℝ), EqOn γ A (Icc a b) := fun T h1 h2 a b h =>
    (hT₁ref T h1 h2 a b h).1
  -- the subpolyhedra: the points and the segments of `γ` at its breakpoints
  set Y : T₁' × T₁' → Set (Fin s → ℝ) := fun q =>
    if SectorPath.Consec T₁' q.1 q.2 then segment ℝ (γ q.1) (γ q.2) else {γ q.1}
  have hγC : ∀ t ∈ Icc (0 : ℝ) 8, γ t ∈ M ∩ C := fun t ht => ⟨hΞM (hγΞ ht), hΞC (hγΞ ht)⟩
  have hYpoly : ∀ q, IsCompactPolyhedron (Y q) := by
    intro q
    simp only [Y]
    split_ifs
    · have := isCompactPolyhedron_convexHull_finset ({γ q.1, γ q.2} : Finset (Fin s → ℝ))
      simpa [convexHull_pair] using this
    · have := isCompactPolyhedron_convexHull_finset ({γ q.1} : Finset (Fin s → ℝ))
      simpa using this
  have hYsub : ∀ q, Y q ⊆ M ∩ C := by
    intro q
    simp only [Y]
    split_ifs with h
    · obtain ⟨A, hA⟩ := haff T₁' Finset.subset_union_left hT₁'sub _ _ h
      refine (segment_subset_image h.2.2.1.le A hA).trans ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hγC t ⟨(hT₁'sub q.1.2).1.trans ht.1, ht.2.trans (hT₁'sub q.2.2).2⟩
    · rintro _ rfl; exact hγC _ (hT₁'sub q.1.2)
  -- the triangulation
  obtain ⟨K, hK, hKY, -⟩ := hMC.exists_triangulation (ι := T₁' × T₁') (M := Empty) hYpoly hYsub
    (F := ℝ) (f := Empty.elim) (fun e => e.elim)
  -- round 2: add the parameters of the vertices
  have hTv : {t ∈ Ico (0 : ℝ) 8 | γ t ∈ K.vertices}.Finite :=
    Set.Finite.of_finite_image ((finite_vertices hK.1).subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2))
      (hγinj.mono fun t ht => ht.1)
  set T : Finset ℝ := T₁' ∪ hTv.toFinset
  have hTsub : (T : Set ℝ) ⊆ Icc 0 8 := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hT₁'sub h
    · have := (Set.Finite.mem_toFinset hTv).1 h; exact ⟨this.1.1, this.1.2.le⟩
  have hT₁T : T₁ ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
  have hT₁'T : T₁' ⊆ T := Finset.subset_union_left
  have h0T : (0 : ℝ) ∈ T := hT₁T h0T₁
  have h8T : (8 : ℝ) ∈ T := hT₁T h8T₁
  have h5 : ({0, 2, 4, 6, 8} : Finset ℝ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h0T
    · exact hT₁'T (Finset.mem_union_right _ (by simp))
    · exact hT₁'T (Finset.mem_union_right _ (by simp))
    · exact hT₁'T (Finset.mem_union_right _ (by simp))
    · exact h8T
  have hcard : 5 ≤ T.card := by
    have := Finset.card_le_card h5
    rwa [show ({0, 2, 4, 6, 8} : Finset ℝ).card = 5 by norm_num] at this
  -- the enumeration
  set e := T.orderEmbOfFin rfl
  set θ : ℕ → ℝ := fun i => if h : i < T.card then e ⟨i, h⟩ else 8
  set N := T.card - 1
  have hθe : ∀ i (h : i < T.card), θ i = e ⟨i, h⟩ := fun i h => by simp only [θ, h, ↓reduceDIte]
  have hθT : ∀ i ≤ N, θ i ∈ T := fun i hi => by
    rw [hθe i (by omega)]; exact T.orderEmbOfFin_mem rfl _
  have hθmono : StrictMonoOn θ (Iic N) := by
    intro i hi j hj hij
    rw [hθe i (by simp at hi; omega), hθe j (by simp at hj; omega)]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)
  have hθ0 : θ 0 = 0 := by
    rw [hθe 0 (by omega)]
    have := Finset.orderEmbOfFin_zero (s := T) rfl (by omega)
    rw [this]
    exact le_antisymm (Finset.min'_le _ _ h0T) (Finset.le_min' _ _ _ fun y hy => (hTsub hy).1)
  have hθN : θ N = 8 := by
    rw [hθe N (by omega)]
    have := Finset.orderEmbOfFin_last (s := T) rfl (by omega)
    rw [this]
    exact le_antisymm (Finset.max'_le _ _ _ fun y hy => (hTsub hy).2) (Finset.le_max' _ _ h8T)
  have hcons : ∀ i < N, SectorPath.Consec T (θ i) (θ (i + 1)) := fun i hi => by
    rw [hθe i (by omega), hθe (i + 1) (by omega)]
    exact SectorPath.consec_orderEmbOfFin T (by omega)
  have hθI : ∀ i ≤ N, θ i ∈ Icc (0 : ℝ) 8 := fun i hi => hTsub (hθT i hi)
  -- affine between consecutive breakpoints
  have hlin : ∀ i < N, ∀ t ∈ Icc (θ i) (θ (i + 1)),
      γ t = AffineMap.lineMap (γ (θ i)) (γ (θ (i + 1))) ((t - θ i) / (θ (i + 1) - θ i)) := by
    intro i hi t ht
    obtain ⟨A, hA⟩ := haff T hT₁T hTsub _ _ (hcons i hi)
    have hlt := (hcons i hi).2.2.1
    rw [hA ht, hA ⟨le_rfl, hlt.le⟩, hA ⟨hlt.le, le_rfl⟩]
    exact affine_eq_lineMap A hlt.ne t
  -- vertices
  have hvert : ∀ t ∈ T, γ t ∈ K.vertices := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · have hY := (hKY (⟨t, h⟩, ⟨t, h⟩)).2
      have hnc : ¬ SectorPath.Consec T₁' t t := fun hc => lt_irrefl _ hc.2.2.1
      simp only [Y, hnc, ↓reduceIte] at hY
      exact mem_vertices_of_singleton hY
    · exact ((Set.Finite.mem_toFinset hTv).1 h).2
  refine ⟨C, K, N, θ, hCball, hCnhds, hK, by omega, hθmono, hθ0, hθN, hlin,
    fun i hi => hvert _ (hθT i hi), fun i hi => ?_⟩
  -- edges: the consecutive breakpoints of `T₁'` around `[θ i, θ (i + 1)]`
  obtain ⟨-, -, hlt, hc⟩ := hcons i hi
  have hθi := hθI i hi.le
  have hθi' := hθI (i + 1) (by omega)
  have hlo : (T₁'.filter (· ≤ θ i)).Nonempty := ⟨0, Finset.mem_filter.2
    ⟨Finset.subset_union_left h0T₁, hθi.1⟩⟩
  have hhi : (T₁'.filter (θ (i + 1) ≤ ·)).Nonempty := ⟨8, Finset.mem_filter.2
    ⟨Finset.subset_union_left h8T₁, hθi'.2⟩⟩
  set α := (T₁'.filter (· ≤ θ i)).max' hlo
  set β := (T₁'.filter (θ (i + 1) ≤ ·)).min' hhi
  have hα := Finset.mem_filter.1 (Finset.max'_mem _ hlo)
  have hβ := Finset.mem_filter.1 (Finset.min'_mem _ hhi)
  have hαβ : SectorPath.Consec T₁' α β := by
    refine ⟨hα.1, hβ.1, by linarith [hα.2, hβ.2], fun q hq ⟨h1, h2⟩ => ?_⟩
    by_cases hqi : q ≤ θ i
    · exact absurd (Finset.le_max' _ q (Finset.mem_filter.2 ⟨hq, hqi⟩)) (not_le.2 h1)
    by_cases hqi' : θ (i + 1) ≤ q
    · exact absurd (Finset.min'_le _ q (Finset.mem_filter.2 ⟨hq, hqi'⟩)) (not_le.2 h2)
    exact hc q (hT₁'T hq) ⟨lt_of_not_ge hqi, lt_of_not_ge hqi'⟩
  obtain ⟨A, hA⟩ := haff T₁' Finset.subset_union_left hT₁'sub _ _ hαβ
  have hαI := hT₁'sub hα.1
  have hβI := hT₁'sub hβ.1
  have hαβlt : α < β := hαβ.2.2.1
  have hα8 : α < 8 := lt_of_le_of_lt hα.2 (lt_of_lt_of_le hlt hθi'.2)
  -- `γ α ≠ γ β`
  have hne : γ α ≠ γ β := by
    intro h
    rcases lt_or_eq_of_le hβI.2 with hβ8 | hβ8
    · exact hαβlt.ne (hγinj ⟨hαI.1, hα8⟩ ⟨hαI.1.trans hαβlt.le, hβ8⟩ h)
    · have h' : γ α = γ 0 := h.trans ((congrArg γ hβ8).trans hγ8)
      have hα0 : α = 0 := hγinj ⟨hαI.1, hα8⟩ ⟨le_rfl, by norm_num⟩ h'
      have h6 : (6 : ℝ) ∈ T₁' := Finset.mem_union_right _ (by simp)
      have := hαβ.2.2.2 6 h6
      exact this ⟨by linarith, by linarith⟩
  -- the reparametrization of `[α, β]` by `[0, 1]`
  have hγlin : ∀ r ∈ Icc (0 : ℝ) 1, γ (α + r * (β - α)) = AffineMap.lineMap (γ α) (γ β) r := by
    intro r hr
    have hmem : α + r * (β - α) ∈ Icc α β := ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    rw [hA hmem, hA ⟨le_rfl, hαβlt.le⟩, hA ⟨hαβlt.le, le_rfl⟩, affine_eq_lineMap A hαβlt.ne]
    congr 1
    field_simp [sub_ne_zero.2 hαβlt.ne']
    ring
  have hseg := (hKY (⟨α, hα.1⟩, ⟨β, hβ.1⟩)).2
  simp only [Y, hαβ, ↓reduceIte] at hseg
  have hpar : ∀ t ∈ Icc α β, (t - α) / (β - α) ∈ Icc (0 : ℝ) 1 ∧
      α + (t - α) / (β - α) * (β - α) = t := fun t ht => by
    have hd : 0 < β - α := by linarith
    refine ⟨⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
    field_simp; ring
  have hiαβ : θ i ∈ Icc α β := ⟨hα.2, hlt.le.trans hβ.2⟩
  have hi'αβ : θ (i + 1) ∈ Icc α β := ⟨hα.2.trans hlt.le, hβ.2⟩
  have key := pair_mem_faces hne hseg (T := {r | α + r * (β - α) ∈ T})
    (fun r hr hv => by
      rw [← hγlin r hr] at hv
      show α + r * (β - α) ∈ T
      have hmem : α + r * (β - α) ∈ Icc (0 : ℝ) 8 :=
        ⟨by nlinarith [hαI.1, hr.1], by nlinarith [hβI.2, hr.2]⟩
      rcases lt_or_eq_of_le hmem.2 with h | h
      · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset hTv).2 ⟨⟨hmem.1, h⟩, hv⟩)
      · rw [h]; exact h8T)
    (hpar _ hiαβ).1 (hpar _ hi'αβ).1
    (div_lt_div_of_pos_right (by linarith) (by linarith))
    (fun r hr ⟨h1, h2⟩ => by
      have hd : 0 < β - α := by linarith
      refine hc _ hr ⟨?_, ?_⟩
      · have := (div_lt_iff₀ hd).1 h1; linarith
      · have := (lt_div_iff₀ hd).1 h2; linarith)
    (by rw [← hγlin _ (hpar _ hiαβ).1, (hpar _ hiαβ).2]; exact hvert _ (hθT i hi.le))
    (by rw [← hγlin _ (hpar _ hi'αβ).1, (hpar _ hi'αβ).2]; exact hvert _ (hθT _ (by omega)))
  rwa [← hγlin _ (hpar _ hiαβ).1, (hpar _ hiαβ).2, ← hγlin _ (hpar _ hi'αβ).1,
    (hpar _ hi'αβ).2] at key

end Setup

end PushOne

end TopComb.MW
