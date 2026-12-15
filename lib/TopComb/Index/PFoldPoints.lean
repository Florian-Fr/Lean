module

public import TopComb.Prime.DeletedProductIndex
public import TopComb.Index.PFoldDeletedJoin
public import TopComb.Index.SarkariaInequality
public import TopComb.Index.JoinRealization
public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# `p`-fold points from the `ℤ/p`-index of a deleted join

A point of a `p`-fold deleted join is recorded by its coordinates `z i v` (vertex `v` in copy
`i ∈ ℤ/p`); the copy `i` has weight `tᵢ = ∑_v z i v` and, when `tᵢ > 0`, the normalized point
`xᵢ = tᵢ⁻¹ z i`. For a map `f`, the entry `(tᵢ, tᵢ f(xᵢ)) ∈ ℝ^{d+1}` (`PFoldPoints.testCoord`, `0`
in place of `tᵢ f(xᵢ)` when `tᵢ = 0`) is continuous, as `f` is bounded on a compact set containing
the `xᵢ`. If the index is at least `(d + 1)(p - 1)`, Theorem 6.3.3 of J. Matoušek, *Using the
Borsuk–Ulam Theorem* (for `ℝ^{d+1}`), applied to the entry of one copy, gives a point at which all
`p` entries agree: all `tᵢ = 1/p` and all `f(xᵢ)` are equal (`PFoldPoints.exists_testCoord_eq`).
This is the argument of Theorem 6.7.1 of the book (there through the map `f^{*p}` into
`(ℝ^d)^{*p}_Δ`).

* `PFoldPoints.exists_disjoint_eq_of_le_gIndex`: **Theorem 6.7.1** for a finite simplicial
  complex `K` and `K^{*p}_{Δ(2)} = deletedJoinTwo (ℤ/p) K`: if
  `ind_{ℤ/p} K^{*p}_{Δ(2)} ≥ (d + 1)(p - 1)`, every map `‖K‖ → ℝ^d` identifies `p` points with
  pairwise disjoint supports;
* `PFoldPoints.deletedJoinSubP`: for a complex `K` on the vertex set `Fin (N + 1)` (`Cx N`), the
  invariant subcomplex `K^{*p}_{Δ(2)}` of `(σ^N)^{*p}_{Δ(2)}`, and
  `PFoldPoints.exists_disjoint_eq_of_le_gIndex_polyhedron`, the same conclusion from the index of
  its polyhedron, for maps continuous on `K.space`.
-/

noncomputable section

open Finset AbstractSimplicialComplex Topology Filter

namespace TopComb.PFoldPoints

/-! ### The test entries -/

section Generic

variable {d : ℕ} {V : Type*} [Fintype V]

/-- The weight `∑_v w v` of a copy. -/
def wt (w : V → ℝ) : ℝ := ∑ v, w v

/-- The entry `(t, t f(t⁻¹ w))` of a copy with coordinates `w` and weight `t` (with `0` in place
of `t f(⋯)` when `t = 0`). -/
def testCoord (f : (V → ℝ) → Fin d → ℝ) (w : V → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (wt w) (if 0 < wt w then wt w • f ((wt w)⁻¹ • w) else 0))

theorem continuous_testCoord {Y : Type*} [TopologicalSpace Y] {w : Y → V → ℝ}
    (hw : Continuous w) (hnn : ∀ y v, 0 ≤ w y v) {S : Set (V → ℝ)} (hS : IsCompact S)
    (hSw : ∀ y, 0 < wt (w y) → (wt (w y))⁻¹ • w y ∈ S) {f : (V → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f S) : Continuous fun y => testCoord f (w y) := by
  have hwt : Continuous fun y => wt (w y) :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).comp hw
  have hg : Continuous fun y =>
      (if 0 < wt (w y) then wt (w y) • f ((wt (w y))⁻¹ • w y) else 0 : Fin d → ℝ) := by
    obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf
    set M := max M₀ 0
    have hM : ∀ u ∈ S, ‖f u‖ ≤ M := fun u hu => (hM₀ u hu).trans (le_max_left _ _)
    refine continuous_iff_continuousAt.mpr fun y₀ => ?_
    rcases (show 0 ≤ wt (w y₀) from sum_nonneg fun v _ => hnn y₀ v).lt_or_eq with hpos | hzero
    · have hev : ∀ᶠ y in 𝓝 y₀, 0 < wt (w y) :=
        (isOpen_lt continuous_const hwt).mem_nhds hpos
      have hu : ContinuousAt (fun y => (wt (w y))⁻¹ • w y) y₀ :=
        (hwt.continuousAt.inv₀ hpos.ne').smul hw.continuousAt
      have hfu : ContinuousAt (fun y => f ((wt (w y))⁻¹ • w y)) y₀ :=
        (hf _ (hSw y₀ hpos)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hu.tendsto, hev.mono fun y hy => hSw y hy⟩)
      exact (hwt.continuousAt.smul hfu).congr (hev.mono fun y hy => by simp [hy])
    · have hval : (if 0 < wt (w y₀) then wt (w y₀) • f ((wt (w y₀))⁻¹ • w y₀) else 0 :
          Fin d → ℝ) = 0 := by simp [← hzero]
      rw [ContinuousAt, hval]
      refine squeeze_zero_norm (a := fun y => wt (w y) * M) (fun y => ?_) ?_
      · split_ifs with h
        · rw [norm_smul, Real.norm_of_nonneg h.le]
          exact mul_le_mul_of_nonneg_left (hM _ (hSw y h)) h.le
        · rw [norm_zero]
          exact mul_nonneg (sum_nonneg fun v _ => hnn y v) (le_max_right _ _)
      · simpa [← hzero] using (hwt.tendsto y₀).mul_const M
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp
    (f := fun y => (Fin.cons (wt (w y))
      (if 0 < wt (w y) then wt (w y) • f ((wt (w y))⁻¹ • w y) else 0) : Fin (d + 1) → ℝ)) ?_
  refine continuous_pi fun k => Fin.cases ?_ (fun k => ?_) k
  · simpa using hwt
  · simp only [Fin.cons_succ]
    exact (continuous_apply k).comp hg

theorem wt_eq_of_testCoord_eq {f : (V → ℝ) → Fin d → ℝ} {w w' : V → ℝ}
    (h : testCoord f w = testCoord f w') : wt w = wt w' := by
  simpa [testCoord] using congrFun (congrArg WithLp.ofLp h) 0

theorem eq_of_testCoord_eq {f : (V → ℝ) → Fin d → ℝ} {w w' : V → ℝ}
    (h : testCoord f w = testCoord f w') (hpos : 0 < wt w) :
    f ((wt w)⁻¹ • w) = f ((wt w')⁻¹ • w') := by
  have hw := wt_eq_of_testCoord_eq h
  have hpos' : 0 < wt w' := hw ▸ hpos
  funext k
  have hk := congrFun (congrArg WithLp.ofLp h) k.succ
  simp only [testCoord, Fin.cons_succ, hpos, hpos', ↓reduceIte, Pi.smul_apply,
    smul_eq_mul] at hk
  exact mul_left_cancel₀ hpos.ne' (hk.trans (congrArg (· * f ((wt w')⁻¹ • w') k) hw.symm))

variable {p : ℕ} [Fact p.Prime]

/-- **Agreeing test entries from the index** (the argument of Theorem 6.7.1 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*, through Theorem 6.3.3 for `ℝ^{d+1}`): let `X` be a `ℤ/p`-space
with `ind_{ℤ/p} X ≥ (d + 1)(p - 1)` and continuous equivariant join coordinates `z`. Then at some
point all `p` copies have positive weight and their normalized points have the same image under
`f`. -/
theorem exists_testCoord_eq {X : Type*} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod p)) X] [ContinuousConstSMul (Multiplicative (ZMod p)) X]
    (h : (((d + 1) * (p - 1) : ℕ) : WithBot ℕ∞) ≤ GIndex.gIndex (Multiplicative (ZMod p)) X)
    (z : X → Multiplicative (ZMod p) → V → ℝ) (hz : ∀ i, Continuous fun x => z x i)
    (hnn : ∀ x i v, 0 ≤ z x i v) (hsum : ∀ x, ∑ i, wt (z x i) = 1)
    (hsmul : ∀ k x i, z (k • x) i = z x (k⁻¹ * i))
    {S : Set (V → ℝ)} (hS : IsCompact S)
    (hSz : ∀ x i, 0 < wt (z x i) → (wt (z x i))⁻¹ • z x i ∈ S)
    {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f S) :
    ∃ x, ∀ i, 0 < wt (z x i) ∧ f ((wt (z x i))⁻¹ • z x i) = f ((wt (z x 1))⁻¹ • z x 1) := by
  let F : C(X, EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨fun x => testCoord f (z x 1),
      continuous_testCoord (hz 1) (fun x v => hnn x 1 v) hS (fun x => hSz x 1) hf⟩
  obtain ⟨x, hx⟩ := CyclicIndex.exists_forall_smul_eq h F
  have hall (i : Multiplicative (ZMod p)) : testCoord f (z x i) = testCoord f (z x 1) := by
    have := hx i⁻¹
    simpa [F, hsmul] using this
  have hw (i) : wt (z x i) = wt (z x 1) := wt_eq_of_testCoord_eq (hall i)
  have hpos : 0 < wt (z x 1) := by
    have h1 : ∑ i, wt (z x i) = ∑ _i : Multiplicative (ZMod p), wt (z x 1) :=
      sum_congr rfl fun i _ => hw i
    rw [hsum, sum_const, card_univ, nsmul_eq_mul] at h1
    rcases (show 0 ≤ wt (z x 1) from sum_nonneg fun v _ => hnn x 1 v).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h1
      exact absurd h1 one_ne_zero
  exact ⟨x, fun i => ⟨(hw i).symm ▸ hpos, eq_of_testCoord_eq (hall i) ((hw i).symm ▸ hpos)⟩⟩

end Generic

/-! ### Theorem 6.7.1 -/

section Complex

open PFoldDeletedJoin

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

variable {p d : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
  (K : AbstractSimplicialComplex V)

/-- The coordinates `z i v` of a point of `K^{*p}_{Δ(2)}`. -/
def coords (x : (deletedJoinTwo (Multiplicative (ZMod p)) K).Realization)
    (i : Multiplicative (ZMod p)) (v : V) : ℝ :=
  x.1 ⟨v, i⟩

theorem coords_sum (x : (deletedJoinTwo (Multiplicative (ZMod p)) K).Realization) :
    ∑ i, wt (coords K x i) = 1 := by
  have h := SimplicialJoin.sum_coords _ x
  rw [Fintype.sum_sigma, sum_comm] at h
  exact h

omit [Fact p.Prime] [Fintype V] in
/-- The slice of the support in copy `i` is the support of the coordinates of copy `i`. -/
theorem mem_slice_support {x : (deletedJoinTwo (Multiplicative (ZMod p)) K).Realization}
    {i : Multiplicative (ZMod p)} {v : V} :
    v ∈ slice x.1.support i ↔ coords K x i v ≠ 0 := by
  rw [mem_slice, Finsupp.mem_support_iff]
  rfl

/-- The normalized point `tᵢ⁻¹ z i` of copy `i`, as a point of `‖K‖`. -/
def slicePoint (x : (deletedJoinTwo (Multiplicative (ZMod p)) K).Realization)
    (i : Multiplicative (ZMod p)) (h : 0 < wt (coords K x i)) : K.Realization :=
  ⟨Finsupp.equivFunOnFinite.symm ((wt (coords K x i))⁻¹ • coords K x i), by
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    refine ⟨fun v => ?_, ?_, ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr h.le) (Realization.nonneg _ x _)
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.smul_apply, smul_eq_mul,
        ← mul_sum]
      exact inv_mul_cancel₀ h.ne'
    · have hsupp : (Finsupp.equivFunOnFinite.symm
          ((wt (coords K x i))⁻¹ • coords K x i)).support = slice x.1.support i := by
        ext v
        rw [Finsupp.mem_support_iff, mem_slice_support]
        simp [h.ne']
      rw [hsupp]
      have hface := (deletedJoinTwo _ K).support_mem x
      refine hface.2.2 i ?_
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have : wt (coords K x i) = 0 := sum_eq_zero fun v _ => by
        by_contra hv
        have := (mem_slice_support K).mpr hv
        rw [hne] at this
        exact absurd this (notMem_empty v)
      exact h.ne' this⟩

omit [Fact p.Prime] in
theorem slicePoint_coe (x : (deletedJoinTwo (Multiplicative (ZMod p)) K).Realization)
    (i : Multiplicative (ZMod p)) (h : 0 < wt (coords K x i)) :
    ((slicePoint K x i h).1 : V → ℝ) = (wt (coords K x i))⁻¹ • coords K x i :=
  funext fun _ => rfl

omit [Fact p.Prime] in
theorem support_slicePoint (x : (deletedJoinTwo (Multiplicative (ZMod p)) K).Realization)
    (i : Multiplicative (ZMod p)) (h : 0 < wt (coords K x i)) :
    (slicePoint K x i h).1.support = slice x.1.support i := by
  ext v
  rw [Finsupp.mem_support_iff, mem_slice_support]
  change (wt (coords K x i))⁻¹ * coords K x i v ≠ 0 ↔ _
  simp [h.ne']

omit [Fintype V] in
/-- Distinct slices of a face of a deleted join are disjoint. -/
theorem disjoint_slice {ι : Type*} {s : Finset (Σ _ : V, ι)}
    (hs : Set.InjOn Sigma.fst (s : Set (Σ _ : V, ι))) {i j : ι} (hij : i ≠ j) :
    Disjoint (slice s i) (slice s j) := by
  refine disjoint_left.mpr fun v hi hj => hij ?_
  have := hs (mem_coe.mpr (mem_slice.mp hi)) (mem_coe.mpr (mem_slice.mp hj)) rfl
  exact (Sigma.mk.inj_iff.mp this).2.eq

variable [Finite V] in
/-- **`p`-fold points from the index of the deleted join.** Theorem 6.7.1 of J. Matoušek, *Using
the Borsuk–Ulam Theorem* (index and `p`-fold points): let `p` be a prime and `K` a finite
simplicial complex with `ind_{ℤ/p} K^{*p}_{Δ(2)} ≥ (d + 1)(p - 1)`. Then for every map
`f : ‖K‖ → ℝ^d` there are points `x₁, …, x_p ∈ ‖K‖` (indexed by `ℤ/p`) with pairwise disjoint
supports and `f(x₁) = ⋯ = f(x_p)`. -/
theorem exists_disjoint_eq_of_le_gIndex
    (h : (((d + 1) * (p - 1) : ℕ) : WithBot ℕ∞) ≤
      GIndex.gIndex (Multiplicative (ZMod p))
        (deletedJoinTwo (Multiplicative (ZMod p)) K).Realization)
    (f : C(K.Realization, EuclideanSpace ℝ (Fin d))) :
    ∃ x : Multiplicative (ZMod p) → K.Realization,
      (∀ i j, i ≠ j → Disjoint (x i).1.support (x j).1.support) ∧ ∀ i j, f (x i) = f (x j) := by
  classical
  have hfin : K.faces.Finite := Set.toFinite _
  let e := K.realizationHomeomorphRange hfin
  let S : Set (V → ℝ) := Set.range fun y : K.Realization => (y.1 : V → ℝ)
  have hS : IsCompact S := isCompact_range (continuous_realization_coe K)
  let f' : (V → ℝ) → Fin d → ℝ := fun w =>
    if hw : w ∈ S then (f (e.symm ⟨w, hw⟩)).ofLp else 0
  have hf' : ContinuousOn f' S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((PiLp.continuous_ofLp 2 _).comp (f.continuous.comp e.symm.continuous)).congr
      fun w => ?_
    simp [f', Set.domRestrict]
  have he (y : K.Realization) (hy : (y.1 : V → ℝ) ∈ S) : e.symm ⟨y.1, hy⟩ = y := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (coe_realizationHomeomorphRange_apply K hfin y).symm
  have hf'y (y : K.Realization) : f' y.1 = (f y).ofLp := by
    have hy : (y.1 : V → ℝ) ∈ S := ⟨y, rfl⟩
    simp only [f', hy, ↓reduceDIte, he y hy]
  obtain ⟨x, hx⟩ := exists_testCoord_eq h (coords K)
    (fun i => continuous_pi fun v => (continuous_apply _).comp (continuous_realization_coe _))
    (fun x i v => Realization.nonneg _ x _) (coords_sum K)
    (fun k x i => funext fun v => SimplicialJoin.realization_smul_apply _ k x _) hS
    (fun x i hi => ⟨slicePoint K x i hi, slicePoint_coe K x i hi⟩) hf'
  refine ⟨fun i => slicePoint K x i (hx i).1, fun i j hij => ?_, fun i j => ?_⟩
  · rw [support_slicePoint, support_slicePoint]
    exact disjoint_slice ((deletedJoinTwo _ K).support_mem x).2.1 hij
  · apply (WithLp.ofLp_injective 2)
    rw [← hf'y, ← hf'y, slicePoint_coe, slicePoint_coe, (hx i).2, (hx j).2]

end Complex

/-! ### Complexes on `[n]` -/

section Cx

open PFoldDeletedJoin Sarkaria

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

variable {N : ℕ} {G : Type*} [Group G]

/-- The slices of `g • s` are the slices of `s`, moved by `g`. -/
theorem slice_map_smul (g : G) (s : Finset (Σ _ : Fin (N + 1), G)) (i : G) :
    slice (s.map ⟨(g • ·), MulAction.injective g⟩) i = slice s (g⁻¹ * i) := by
  ext v
  rw [mem_slice, mem_slice, Finset.mem_map]
  constructor
  · rintro ⟨⟨u, j⟩, hu, h⟩
    simp only [Function.Embedding.coeFn_mk, Sigma.smul_mk, Sigma.mk.injEq, smul_eq_mul] at h
    obtain ⟨rfl, h⟩ := h
    rw [← eq_of_heq h, inv_mul_cancel_left]
    exact hu
  · intro h
    exact ⟨_, h, by simp [Sigma.smul_mk]⟩

variable (G) in
/-- `K^{*p}_{Δ(2)} ⊆ (σ^N)^{*p}_{Δ(2)}` for a complex `K` on the vertex set `Fin (N + 1)` (copies
labelled by `G`): the faces of `(σ^N)^{*p}_{Δ(2)}` whose nonempty slices are faces of `K`. -/
def deletedJoinSubP (K : Cx N) : PreAbstractSimplicialComplex (Σ _ : Fin (N + 1), G) where
  faces := {s | s ∈ deletedJoinTwo G (⊤ : AbstractSimplicialComplex (Fin (N + 1))) ∧
    ∀ i, (slice s i).Nonempty → slice s i ∈ K.faces}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1.1, fun _ hts ht =>
    ⟨((deletedJoinTwo G _).isRelLowerSet_faces hs.1).2 hts ht, fun i hi =>
      K.down_closed _ (hs.2 i (hi.mono (slice_mono hts i))) _ (slice_mono hts i) hi⟩⟩

omit [Group G] in
theorem mem_deletedJoinSubP {K : Cx N} {s : Finset (Σ _ : Fin (N + 1), G)} :
    s ∈ deletedJoinSubP G K ↔ s ∈ deletedJoinTwo G (⊤ : AbstractSimplicialComplex (Fin (N + 1))) ∧
      ∀ i, (slice s i).Nonempty → slice s i ∈ K.faces := Iff.rfl

/-- `K^{*p}_{Δ(2)}` is an invariant subcomplex. -/
instance (K : Cx N) :
    IsInvariant G (deletedJoinSubP G K : Set (Finset (Σ _ : Fin (N + 1), G))) where
  smul_mem g s hs := by
    have hs' : s ∈ deletedJoinSubP G K := hs
    change _ ∈ deletedJoinSubP G K
    refine ⟨IsSimplicialAction.smul_mem g hs'.1, fun i hi => ?_⟩
    rw [slice_map_smul] at hi ⊢
    exact hs'.2 _ hi

omit [Group G] in
theorem deletedJoinSubP_le (K : Cx N) : deletedJoinSubP G K ≤
    (deletedJoinTwo G
      (⊤ : AbstractSimplicialComplex (Fin (N + 1)))).toPreAbstractSimplicialComplex :=
  fun _ hs => hs.1

instance [DecidableEq G] (L₀ : AbstractSimplicialComplex (Σ _ : Fin (N + 1), G))
    [L₀.IsSimplicialAction G]
    (L : PreAbstractSimplicialComplex (Σ _ : Fin (N + 1), G))
    [IsInvariant G (L : Set (Finset (Σ _ : Fin (N + 1), G)))] :
    ContinuousConstSMul G (polyhedron G L₀ L) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

variable {p d : ℕ} [Fact p.Prime]

/-- **`p`-fold points from the index of a deleted join in a simplex.** Theorem 6.7.1 for a complex
`K` on the vertex set `Fin (N + 1)` and the polyhedron of `K^{*p}_{Δ(2)} ⊆ (σ^N)^{*p}_{Δ(2)}`: if
its `ℤ/p`-index is at least `(d + 1)(p - 1)`, then for every map `f` continuous on `K.space`
there are `p` points of `K.space` with pairwise disjoint supports and the same image. -/
theorem exists_disjoint_eq_of_le_gIndex_polyhedron (K : Cx N)
    (h : (((d + 1) * (p - 1) : ℕ) : WithBot ℕ∞) ≤
      GIndex.gIndex (Multiplicative (ZMod p)) (polyhedron (Multiplicative (ZMod p))
        (deletedJoinTwo (Multiplicative (ZMod p)) (⊤ : AbstractSimplicialComplex (Fin (N + 1))))
        (deletedJoinSubP (Multiplicative (ZMod p)) K)))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ x : Multiplicative (ZMod p) → Fin (N + 1) → ℝ, (∀ i, x i ∈ K.space) ∧
      (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧ ∀ i j, f (x i) = f (x j) := by
  set L₀ := deletedJoinTwo (Multiplicative (ZMod p)) (⊤ : AbstractSimplicialComplex (Fin (N + 1)))
  let z : polyhedron (Multiplicative (ZMod p)) L₀ (deletedJoinSubP (Multiplicative (ZMod p)) K) →
      Multiplicative (ZMod p) → Fin (N + 1) → ℝ := fun x i v => x.1.1 ⟨v, i⟩
  have hsupp (x : polyhedron (Multiplicative (ZMod p)) L₀ (deletedJoinSubP _ K)) (i) :
      supp (z x i) = slice x.1.1.support i := by
    ext v
    rw [mem_supp, mem_slice, Finsupp.mem_support_iff]
  have hzS (x : polyhedron (Multiplicative (ZMod p)) L₀ (deletedJoinSubP _ K)) (i)
      (hi : 0 < wt (z x i)) : (wt (z x i))⁻¹ • z x i ∈ K.space := by
    have hs : supp ((wt (z x i))⁻¹ • z x i) = slice x.1.1.support i := by
      rw [← hsupp]
      ext v
      simp [mem_supp, hi.ne']
    refine ⟨fun v => mul_nonneg (inv_nonneg.mpr hi.le) (Realization.nonneg _ x.1 _), ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact inv_mul_cancel₀ hi.ne'
    · rw [hs]
      refine x.2.2 i ?_
      rw [← hs]
      obtain ⟨v, hv⟩ : ∃ v, z x i v ≠ 0 := by
        by_contra! h0
        exact hi.ne' (sum_eq_zero fun v _ => h0 v)
      exact ⟨v, mem_supp.mpr (by simp [hi.ne', hv])⟩
  have hcompact : IsCompact K.space :=
    (isCompact_Simplex N).of_isClosed_subset K.isClosed_space fun x hx => ⟨hx.1, hx.2.1⟩
  obtain ⟨x, hx⟩ := exists_testCoord_eq h z
    (fun i => continuous_pi fun v => ((continuous_apply _).comp
      (continuous_realization_coe _)).comp continuous_subtype_val)
    (fun x i v => Realization.nonneg _ x.1 _)
    (fun x => by
      have h := SimplicialJoin.sum_coords _ x.1
      rw [Fintype.sum_sigma, sum_comm] at h
      exact h)
    (fun k x i => funext fun v => SimplicialJoin.realization_smul_apply _ k x.1 _) hcompact
    hzS hf
  refine ⟨fun i => (wt (z x i))⁻¹ • z x i, fun i => hzS x i (hx i).1, fun i j hij => ?_,
    fun i j => (hx i).2.trans (hx j).2.symm⟩
  have hs (i) : supp ((wt (z x i))⁻¹ • z x i) = slice x.1.1.support i := by
    rw [← hsupp]
    ext v
    simp [mem_supp, (hx i).1.ne']
  rw [hs, hs]
  exact disjoint_slice (L₀.support_mem x.1).2.1 hij

end Cx

end TopComb.PFoldPoints
