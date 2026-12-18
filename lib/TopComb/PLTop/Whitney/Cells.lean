module

public import TopComb.PLTop.Whitney.InjStatement
public import TopComb.PLTop.Whitney.Choices
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# The Whitney move for two embedded cells

`WhitneyMoveCells d` is the local Whitney move in the form the strong Whitney embedding theorem
uses (item 2 of track S3; with `d = 2p`, `q = p`, `p ≥ 3`): two PL embedded cells `F : I^p → ℝ^d`,
`G : I^q → ℝ^d` meeting in exactly two points `X ≠ Y`, transversally (both sheets affine near the
points, the linear parts spanning `ℝ^d`) and with opposite 2-intersection signs, and the cone from
some point `c` over the Whitney circle `F([u_X, u_Y]) ∪ G([v_X, v_Y])` inside an open set `N`. Then
`F` can be replaced by a continuous injection `F'` of the cube that misses `G(I^q)` and differs
from `F` only at points `u` with `F u` and `F' u` in a compact set `K ⊆ N`. Choosing `N` disjoint
from the rest of the image keeps the rest of the image off the changes; `F' = F` near the boundary
of the cube when `F` maps the boundary off `K` (for instance off `N`).

`whitneyMoveCells_of_whitneyConeInj`: the injective Whitney move `WhitneyConeInj d` implies it.
The support is a finite union of closed sup-norm balls inside `N` covering the cone, the sublevel
set `{h ≤ 0}` of the PL function `h z = min_i (‖z - c_i‖ - r)` (`exists_pl_sublevel_nbhd`).
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

section PLFun

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The minimum of finitely many PL functions is PL. -/
theorem isPL_finset_inf' {ι : Type*} {S : Set E} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, TauCeti.IsPiecewiseAffineOn (f i) S) :
    TauCeti.IsPiecewiseAffineOn (fun x => s.inf' hs (fun i => f i x)) S := by
  classical
  revert hf
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => intro hf; simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    intro hf
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    refine (h1.min h2).congr fun x _ => ?_
    rw [Finset.inf'_cons hs]

/-- The maximum of finitely many PL functions is PL. -/
theorem isPL_finset_sup' {ι : Type*} {S : Set E} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, TauCeti.IsPiecewiseAffineOn (f i) S) :
    TauCeti.IsPiecewiseAffineOn (fun x => s.sup' hs (fun i => f i x)) S := by
  classical
  revert hf
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => intro hf; simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    intro hf
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    refine (h1.max h2).congr fun x _ => ?_
    rw [Finset.sup'_cons hs]

end PLFun

/-- The sup-norm distance to a point is PL. -/
theorem isPL_norm_sub {d : ℕ} (c : Fin d → ℝ) (S : Set (Fin d → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun x : Fin d → ℝ => ‖x - c‖) S := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (TauCeti.isPiecewiseAffineOn_const 0 S).congr fun x _ => ?_
    simp [Subsingleton.elim (x - c) 0]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hcoord : ∀ j : Fin d, TauCeti.IsPiecewiseAffineOn (fun x : Fin d → ℝ => x j - c j) S :=
    fun j => ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).toContinuousAffineMap S).sub
      (TauCeti.isPiecewiseAffineOn_const (c j) S)).congr fun x _ => by simp
  refine (isPL_finset_sup' hne (fun j _ => (hcoord j).max (hcoord j).neg)).congr fun x _ => ?_
  have hle : ∀ j, |x j - c j| ≤
      Finset.univ.sup' hne (fun j => max (x j - c j) (-(x j - c j))) := fun j => by
    rw [abs_eq_max_neg]
    exact Finset.le_sup' (fun j => max (x j - c j) (-(x j - c j))) (Finset.mem_univ j)
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hle ⟨0, hd⟩))).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hle j
  · refine Finset.sup'_le _ _ fun j _ => ?_
    rw [← abs_eq_max_neg]
    have := norm_le_pi_norm (x - c) j
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this

/-- **PL sublevel neighbourhoods.** A compact set `C` inside an open set `N` of `ℝ^d` lies in
`{h < 0}` for a PL function `h` whose sublevel set `{h ≤ 0}` is compact and inside `N` (a finite
union of closed sup-norm balls). -/
theorem exists_pl_sublevel_nbhd {d : ℕ} {C N : Set (Fin d → ℝ)} (hC : IsCompact C)
    (hN : IsOpen N) (hCN : C ⊆ N) :
    ∃ h : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn h univ ∧ C ⊆ {z | h z < 0} ∧
      {z | h z ≤ 0} ⊆ N ∧ IsCompact {z | h z ≤ 0} := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 1, TauCeti.isPiecewiseAffineOn_const 1 _, empty_subset _, ?_, ?_⟩
    · intro z hz
      exact absurd (show (1 : ℝ) ≤ 0 from hz) (by norm_num)
    · convert isCompact_empty using 1
      ext z
      simp
  obtain ⟨δ, hδ, hδN⟩ := exists_thick hC hN hCN
  obtain ⟨t, htC, htf, hcov⟩ := finite_cover_balls_of_compact hC (half_pos hδ)
  have htne : htf.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, htf.mem_toFinset.2 hy⟩
  set h : (Fin d → ℝ) → ℝ := fun z => htf.toFinset.inf' htne (fun x => ‖z - x‖ - δ / 2)
    with hdef
  have hPL : TauCeti.IsPiecewiseAffineOn h univ :=
    isPL_finset_inf' htne fun x _ =>
      (isPL_norm_sub x univ).sub (TauCeti.isPiecewiseAffineOn_const (δ / 2) univ)
  have hcont : Continuous h := continuousOn_univ.1 hPL.continuousOn
  refine ⟨h, hPL, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
    show h z < 0
    rw [hdef]
    refine (Finset.inf'_lt_iff htne).2 ⟨y, htf.mem_toFinset.2 hy, ?_⟩
    rw [mem_ball, dist_eq_norm] at hzy
    linarith
  · obtain ⟨y, hy, hzy⟩ := (Finset.inf'_le_iff htne).1 (show h z ≤ 0 from hz)
    refine hδN z y (htC (htf.mem_toFinset.1 hy)) ?_
    rw [dist_eq_norm]
    linarith
  · refine (htf.isCompact_biUnion fun y _ => isCompact_closedBall y (δ / 2)).of_isClosed_subset
      (isClosed_le hcont continuous_const) fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := (Finset.inf'_le_iff htne).1 (show h z ≤ 0 from hz)
    refine mem_iUnion₂.2 ⟨y, htf.mem_toFinset.1 hy, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    linarith

/-- **The Whitney move for two embedded cells** (statement; item 2 of track S3).

Let `p + q = d`, `p + 3 ≤ d`, `q + 3 ≤ d`, `F : I^p → ℝ^d` and `G : I^q → ℝ^d` PL and injective,
meeting exactly in `X = F u_X = G v_X ≠ Y = F u_Y = G v_Y` (interior points of the cubes), both
affine near these points, transverse, with opposite 2-intersection signs, and let the cone from
`c` over the Whitney circle `F([u_X, u_Y]) ∪ G([v_X, v_Y])` lie in an open set `N`. Then there are
a compact `K ⊆ N` and a map `F'`, continuous and injective on `I^p`, missing `G(I^q)`, with
`F' u = F u` whenever `F u ∉ K`, and `F' u ∈ K` whenever `F' u ≠ F u`. -/
def WhitneyMoveCells (d : ℕ) : Prop :=
  ∀ (p q : ℕ), p + 3 ≤ d → p + q = d → q + 3 ≤ d →
  ∀ (F : (Fin p → ℝ) → Fin d → ℝ) (G : (Fin q → ℝ) → Fin d → ℝ),
    TauCeti.IsPiecewiseAffineOn F (unitCube p) → InjOn F (unitCube p) →
    TauCeti.IsPiecewiseAffineOn G (unitCube q) → InjOn G (unitCube q) →
  ∀ (X Y : Fin d → ℝ), X ≠ Y →
  ∀ (uX uY : Fin p → ℝ) (vX vY : Fin q → ℝ),
    uX ∈ interior (unitCube p) → uY ∈ interior (unitCube p) →
    vX ∈ interior (unitCube q) → vY ∈ interior (unitCube q) →
    F uX = X → F uY = Y → G vX = X → G vY = Y →
  -- the cells meet only in `X` and `Y`
  (∀ u ∈ unitCube p, ∀ v ∈ unitCube q, F u = G v → F u = X ∨ F u = Y) →
  -- transverse affine sheets at `X` and `Y`, with opposite 2-intersection signs
  ∀ (AFX AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ) (AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ),
    (∀ᶠ u in 𝓝 uX, F u = AFX u) → (∀ᶠ u in 𝓝 uY, F u = AFY u) →
    (∀ᶠ v in 𝓝 vX, G v = AGX v) → (∀ᶠ v in 𝓝 vY, G v = AGY v) →
    LinearMap.range AFX.linear ⊔ LinearMap.range AGX.linear = ⊤ →
    LinearMap.range AFY.linear ⊔ LinearMap.range AGY.linear = ⊤ →
    sign₂ AFX.linear AGX.linear = -sign₂ AFY.linear AGY.linear →
  -- the cone over the Whitney circle, inside an open set `N`
  ∀ (c : Fin d → ℝ) (N : Set (Fin d → ℝ)), IsOpen N →
    coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ N →
  ∃ (F' : (Fin p → ℝ) → Fin d → ℝ) (K : Set (Fin d → ℝ)), IsCompact K ∧ K ⊆ N ∧
    ContinuousOn F' (unitCube p) ∧ InjOn F' (unitCube p) ∧
    (∀ u ∈ unitCube p, F u ∉ K → F' u = F u) ∧
    (∀ u ∈ unitCube p, F' u ≠ F u → F' u ∈ K) ∧
    (∀ u ∈ unitCube p, ∀ v ∈ unitCube q, F' u ≠ G v)

theorem isCompact_segment_image {n d : ℕ} {f : (Fin n → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (unitCube n)) {a b : Fin n → ℝ} (ha : a ∈ unitCube n)
    (hb : b ∈ unitCube n) : IsCompact (f '' segment ℝ a b) := by
  have hseg : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  exact hseg.image_of_continuousOn (hf.mono ((convex_unitCube n).segment_subset ha hb))

/-- **The Whitney move for two embedded cells from the injective Whitney move.** -/
theorem whitneyMoveCells_of_whitneyConeInj {d : ℕ} (hW : WhitneyConeInj d) :
    WhitneyMoveCells d := by
  intro p q hp hpq hq F G hF hFi hG hGi X Y hXY uX uY vX vY huX huY hvX hvY hFX hFY hGX hGY
    hmeet AFX AFY AGX AGY hAFX hAFY hAGX hAGY htX htY hsign c N hN hcone
  have hΛ : IsCompact (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) :=
    (isCompact_segment_image hF.continuousOn (interior_subset huX) (interior_subset huY)).union
      (isCompact_segment_image hG.continuousOn (interior_subset hvX) (interior_subset hvY))
  obtain ⟨h, hhPL, hCh, hhN, hKc⟩ := exists_pl_sublevel_nbhd (isCompact_coneOver c hΛ) hN hcone
  have hhc : Continuous h := continuousOn_univ.1 hhPL.continuousOn
  obtain ⟨F', hF'c, hF'inj, hF'0, hF'h, hF'G⟩ := hW p q hp hpq hq h hhPL F G hF hFi hG
    (hGi.mono fun v hv => hv.1) X Y hXY uX uY vX vY huX huY hvX hvY hFX hFY hGX hGY
    (fun u hu _ v hv _ e => hmeet u hu v hv e) AFX AFY AGX AGY hAFX hAFY hAGX hAGY htX htY
    hsign c hCh
  -- `X` and `Y` lie in `{h < 0}`
  have hXh : h X < 0 := hCh (subset_coneOver c _
    (.inl ⟨uX, left_mem_segment ℝ uX uY, hFX⟩))
  have hYh : h Y < 0 := hCh (subset_coneOver c _
    (.inl ⟨uY, right_mem_segment ℝ uX uY, hFY⟩))
  classical
  refine ⟨fun u => if h (F u) ≤ 0 then F' u else F u, {z | h z ≤ 0}, hKc, hhN, ?_, ?_, ?_, ?_,
    ?_⟩
  · -- continuity: `F'` on `{h ∘ F ≤ 0}`, `F` on `{h ∘ F ≥ 0}`, equal on `{h ∘ F = 0}`
    have hhF : ContinuousOn (fun u => h (F u)) (unitCube p) :=
      hhc.comp_continuousOn hF.continuousOn
    have hAc : IsClosed (unitCube p ∩ (fun u => h (F u)) ⁻¹' Iic 0) :=
      hhF.preimage_isClosed_of_isClosed (isCompact_unitCube p).isClosed isClosed_Iic
    have hBc : IsClosed (unitCube p ∩ (fun u => h (F u)) ⁻¹' Ici 0) :=
      hhF.preimage_isClosed_of_isClosed (isCompact_unitCube p).isClosed isClosed_Ici
    have h1 : ContinuousOn (fun u => if h (F u) ≤ 0 then F' u else F u)
        (unitCube p ∩ (fun u => h (F u)) ⁻¹' Iic 0) :=
      hF'c.congr fun u hu => by simp only [show h (F u) ≤ 0 from hu.2, ↓reduceIte]
    have h2 : ContinuousOn (fun u => if h (F u) ≤ 0 then F' u else F u)
        (unitCube p ∩ (fun u => h (F u)) ⁻¹' Ici 0) := by
      refine (hF.continuousOn.mono inter_subset_left).congr fun u hu => ?_
      by_cases h0 : h (F u) ≤ 0
      · simp only [h0, ↓reduceIte]
        exact hF'0 u hu.1 (le_antisymm h0 hu.2)
      · simp only [h0, ↓reduceIte]
    refine (h1.union_of_isClosed h2 hAc hBc).mono fun u hu => ?_
    rcases le_total (h (F u)) 0 with h0 | h0
    · exact .inl ⟨hu, h0⟩
    · exact .inr ⟨hu, h0⟩
  · -- injectivity
    intro u hu u' hu' e
    simp only at e
    by_cases h1 : h (F u) ≤ 0 <;> by_cases h2 : h (F u') ≤ 0
    · simp only [h1, h2, ↓reduceIte] at e
      exact hF'inj ⟨hu, h1⟩ ⟨hu', h2⟩ e
    · simp only [h1, h2, ↓reduceIte] at e
      exact absurd (e ▸ hF'h u hu h1) h2
    · simp only [h1, h2, ↓reduceIte] at e
      exact absurd (e.symm ▸ hF'h u' hu' h2) h1
    · simp only [h1, h2, ↓reduceIte] at e
      exact hFi hu hu' e
  · intro u _ hK
    simp only [show ¬ h (F u) ≤ 0 from hK, ↓reduceIte]
  · intro u hu hne
    by_cases h1 : h (F u) ≤ 0
    · simp only [h1, ↓reduceIte]
      exact hF'h u hu h1
    · simp only [h1, ↓reduceIte] at hne
      exact absurd rfl hne
  · intro u hu v hv e
    by_cases h1 : h (F u) ≤ 0
    · simp only [h1, ↓reduceIte] at e
      by_cases h2 : h (G v) ≤ 0
      · exact hF'G u hu h1 v hv h2 e
      · exact h2 (e ▸ hF'h u hu h1)
    · simp only [h1, ↓reduceIte] at e
      rcases hmeet u hu v hv e with hx | hx
      · exact h1 (hx ▸ hXh.le)
      · exact h1 (hx ▸ hYh.le)

end TopComb
