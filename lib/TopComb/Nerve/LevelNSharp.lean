module

public import TopComb.Nerve.LevelN

/-!
# Homotopy groups through a level of the nerve, in the full range

Let `W : ι → Set Y` be an open cover of a topological space by nonempty sets whose nonempty
intersections of at most `m` members are contractible. This file shows that `π_k(Y, y)` is in
bijection with `π_k` of the realization of the nerve `|N(W)|` for every `k ≤ m − 1`, a group
isomorphism for `k ≥ 1`. This is the range of the nerve theorems of Björner and Nagórko for
covers that are good up to level `m`; `TopComb.Nerve.LevelN` proves it for `2 ^ k + 1 ≤ m`.

* `TopComb.Nerve.exists_cube_partition_sharp`: partitions of a cube with at most `card M + 1`
  nonzero members at a point (the hat functions of the Freudenthal–Kuhn triangulation);
* `TopComb.Nerve.exists_lift_cube_sharp`: maps from a cube lift to Hatcher's homotopy colimit with
  barycentric supports of at most `card M + 1` vertices, equal to a base point on a closed set;
* `TopComb.Nerve.nonempty_equiv_homotopyGroup_nerve_sharp`,
  `TopComb.Nerve.nonempty_mulEquiv_homotopyGroup_nerve_sharp`: the comparison for
  `card N + 1 ≤ m`.

## Method

Let `Δ_m` be the part of Hatcher's homotopy colimit `ΔY` whose barycentric supports have at most
`m` vertices. Both projections `Δ_m → Y` and `Δ_m → |N(W)|` are surjective on `π_k` for
`k ≤ m − 1`: the first by the lifts above, the second because `Δ_m` is homotopy equivalent to the
`(m − 1)`-skeleton of `|N(W)|` (`TopComb.Nerve.exists_homotopyEquiv_stage`). They identify the same
classes. If the projections to `Y` are homotopic, so are those to `|N(W)|`
(`TopComb.Nerve.homotopicRel_stageCoord`). Conversely, a homotopy in `|N(W)|` can be pushed into the
`m`-skeleton, and the map `Y ← Δ_m ≃ |N(W)|^{(m − 1)}` extends over the `m`-skeleton: on the
boundary of an `m`-simplex `σ` it is homotopic to the constant map at a point of `⋂_{i ∈ σ} W i`.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap unitInterval Topology.Homotopy

universe u

namespace TopComb.Nerve

/-! ### 1. Hat functions of the Freudenthal–Kuhn triangulation -/

section Hat

variable {M : Type*} [Fintype M]

/-- The coordinates `R x_m − v_m` of a point relative to a grid vertex, with an extra coordinate
`0` at `none`. -/
def hatCoord (R : ℝ) (v : M → ℕ) (x : M → ℝ) : Option M → ℝ
  | none => 0
  | some m => R * x m - v m

/-- The hat function of the grid vertex `v` of the Freudenthal–Kuhn triangulation of
`(1 / R) ℤ^M`: one minus the spread of the coordinates `0` and `R x_m − v_m`, cut off at zero. -/
def hat (R : ℝ) (v : M → ℕ) (x : M → ℝ) : ℝ :=
  max 0 ((Finset.univ : Finset (Option M × Option M)).inf' Finset.univ_nonempty
    fun p ↦ 1 - (hatCoord R v x p.1 - hatCoord R v x p.2))

theorem hat_nonneg (R : ℝ) (v : M → ℕ) (x : M → ℝ) : 0 ≤ hat R v x := le_max_left _ _

theorem hat_ne_zero_iff {R : ℝ} {v : M → ℕ} {x : M → ℝ} :
    hat R v x ≠ 0 ↔ ∀ a b, hatCoord R v x a - hatCoord R v x b < 1 := by
  rw [hat]
  constructor
  · intro h a b
    have h0 : 0 < (Finset.univ : Finset (Option M × Option M)).inf' Finset.univ_nonempty
        fun p ↦ 1 - (hatCoord R v x p.1 - hatCoord R v x p.2) := by
      by_contra hc
      exact h (max_eq_left (not_lt.1 hc))
    have := (Finset.lt_inf'_iff _).1 h0 (a, b) (Finset.mem_univ _)
    linarith
  · intro h
    have h0 : 0 < (Finset.univ : Finset (Option M × Option M)).inf' Finset.univ_nonempty
        fun p ↦ 1 - (hatCoord R v x p.1 - hatCoord R v x p.2) :=
      (Finset.lt_inf'_iff _).2 fun p _ ↦ by linarith [h p.1 p.2]
    exact (lt_max_of_lt_right h0).ne'

theorem continuous_hat (R : ℝ) (v : M → ℕ) : Continuous (hat (M := M) R v) := by
  have hc : ∀ a : Option M, Continuous fun x : M → ℝ ↦ hatCoord R v x a := by
    intro a
    cases a with
    | none => exact continuous_const
    | some m => exact (continuous_const.mul (continuous_apply m)).sub continuous_const
  exact continuous_const.max (Continuous.finset_inf'_apply _ fun p _ ↦
    continuous_const.sub ((hc p.1).sub (hc p.2)))

variable {R : ℝ} {x : M → ℝ}

private theorem hat_coord_lt {v : M → ℕ} (h : hat R v x ≠ 0) (m : M) :
    R * x m - v m < 1 := by
  simpa [hatCoord] using hat_ne_zero_iff.1 h (some m) none

private theorem hat_coord_gt {v : M → ℕ} (h : hat R v x ≠ 0) (m : M) :
    -1 < R * x m - v m := by
  have := hat_ne_zero_iff.1 h none (some m)
  simp only [hatCoord] at this
  linarith

private theorem hat_coord_sub {v : M → ℕ} (h : hat R v x ≠ 0) (m m' : M) :
    (R * x m - v m) - (R * x m' - v m') < 1 := by
  simpa [hatCoord] using hat_ne_zero_iff.1 h (some m) (some m')

/-- The coordinates where a grid vertex lies above the point. -/
def hatSet [DecidableEq M] (R : ℝ) (v : M → ℕ) (x : M → ℝ) : Finset M :=
  Finset.univ.filter fun m ↦ R * x m - v m < 0

private theorem nat_eq_of_abs_lt {a b : ℕ} (h1 : (a : ℝ) < b + 1) (h2 : (b : ℝ) < a + 1) :
    a = b := by
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

theorem eq_of_hatSet_eq [DecidableEq M] {v w : M → ℕ} (hv : hat R v x ≠ 0) (hw : hat R w x ≠ 0)
    (h : hatSet R v x = hatSet R w x) : v = w := by
  funext m
  have hm : (R * x m - v m < 0) ↔ (R * x m - w m < 0) := by
    have := congrArg (m ∈ ·) h
    simpa [hatSet] using this
  have a1 := hat_coord_lt hv m
  have a2 := hat_coord_gt hv m
  have b1 := hat_coord_lt hw m
  have b2 := hat_coord_gt hw m
  by_cases hneg : R * x m - v m < 0
  · have := hm.1 hneg
    exact nat_eq_of_abs_lt (by linarith) (by linarith)
  · have := mt hm.2 hneg
    exact nat_eq_of_abs_lt (by linarith) (by linarith)

theorem hatSet_total [DecidableEq M] {v w : M → ℕ} (hv : hat R v x ≠ 0) (hw : hat R w x ≠ 0) :
    hatSet R v x ⊆ hatSet R w x ∨ hatSet R w x ⊆ hatSet R v x := by
  by_contra hc
  simp only [not_or, Finset.not_subset] at hc
  obtain ⟨⟨m, hmv, hmw⟩, ⟨m', hm'w, hm'v⟩⟩ := hc
  simp only [hatSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmv hmw hm'w hm'v
  have h1 : (w m : ℝ) + 1 ≤ v m := by
    have : (w m : ℝ) < v m := by linarith
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
  have h2 : (v m' : ℝ) + 1 ≤ w m' := by
    have : (v m' : ℝ) < w m' := by linarith
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
  have := hat_coord_sub hv m' m
  have := hat_coord_sub hw m m'
  linarith

/-- **At most `card M + 1` hat functions are nonzero at a point.** -/
theorem card_filter_hat_ne_zero_le {V : Type*} (s : Finset V) (f : V → M → ℕ)
    (hf : Function.Injective f) :
    (s.filter fun v ↦ hat R (f v) x ≠ 0).card ≤ Fintype.card M + 1 := by
  classical
  calc _ ≤ (Finset.range (Fintype.card M + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun v ↦ (hatSet R (f v) x).card) (fun v _ ↦ ?_)
          fun v hv w hw hvw ↦ ?_
        · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _))
        · have hv' := (Finset.mem_filter.1 hv).2
          have hw' := (Finset.mem_filter.1 hw).2
          refine hf (eq_of_hatSet_eq hv' hw' ?_)
          rcases hatSet_total hv' hw' with h | h
          · exact Finset.eq_of_subset_of_card_le h hvw.ge
          · exact (Finset.eq_of_subset_of_card_le h hvw.le).symm
    _ = Fintype.card M + 1 := Finset.card_range _

end Hat

/-! ### 2. Partitions of a cube of order `card M + 1` -/

section Cube

/-- **Cube partitions of order `card M + 1`.** For an open cover `O` of the cube `M → I`, there is
a finite family of continuous nonnegative functions with positive sum, each with closed support
inside a member of the cover, such that at most `card M + 1` of them are nonzero at any point. The
functions are the hat functions of the Freudenthal–Kuhn triangulation of the grid
`(1 / R) ℤ^M`. -/
theorem exists_cube_partition_sharp {M : Type*} [Fintype M] [DecidableEq M] {κ : Type*}
    (O : κ → Set (M → I))
    (hO : ∀ i, IsOpen (O i)) (hcov : ∀ x, ∃ i, x ∈ O i) :
    ∃ R : ℕ, ∃ idx : (M → Fin (R + 1)) → κ, ∃ raw : (M → Fin (R + 1)) → (M → I) → ℝ,
      (∀ v, Continuous (raw v)) ∧ (∀ v z, 0 ≤ raw v z) ∧ (∀ v, tsupport (raw v) ⊆ O (idx v)) ∧
      (∀ z, 0 < ∑ v, raw v z) ∧
      ∀ z, (Finset.univ.filter fun v ↦ raw v z ≠ 0).card ≤ Fintype.card M + 1 := by
  classical
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hO
    fun x _ ↦ Set.mem_iUnion.2 (hcov x)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set R : ℕ := n + 1 with hR
  have hRpos : (0 : ℝ) < R := by rw [hR]; positivity
  have hRδ : 1 / (R : ℝ) < δ := by rw [hR]; push_cast; exact hn
  let c : (M → Fin (R + 1)) → (M → I) := fun v m ↦
    ⟨((v m : ℕ) : ℝ) / R, div_nonneg (Nat.cast_nonneg _) hRpos.le,
      (div_le_one hRpos).2 (by exact_mod_cast Nat.lt_succ_iff.1 (v m).2)⟩
  let idx : (M → Fin (R + 1)) → κ := fun v ↦ (hleb (c v) (Set.mem_univ _)).choose
  let f : (M → Fin (R + 1)) → M → ℕ := fun v m ↦ (v m : ℕ)
  have hf : Function.Injective f := fun v w h ↦ funext fun m ↦ Fin.ext (congrFun h m)
  let raw : (M → Fin (R + 1)) → (M → I) → ℝ := fun v x ↦ hat (R : ℝ) (f v) fun m ↦ (x m : ℝ)
  refine ⟨R, idx, raw, fun v ↦ ?_, fun v z ↦ hat_nonneg _ _ _, fun v ↦ ?_, fun z ↦ ?_,
    fun z ↦ card_filter_hat_ne_zero_le _ f hf⟩
  · exact (continuous_hat _ _).comp (continuous_pi fun m ↦
      continuous_subtype_val.comp (continuous_apply m))
  · refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball hRδ).trans (hleb (c v) (Set.mem_univ _)).choose_spec)
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall]
    refine (dist_pi_lt_iff (by positivity)).2 (fun m ↦ ?_) |>.le
    have h1 := hat_coord_lt hx m
    have h2 := hat_coord_gt hx m
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(x m : ℝ) - ((v m : ℕ) : ℝ) / R| < 1 / R
    have key : (x m : ℝ) - ((v m : ℕ) : ℝ) / R = (R * (x m : ℝ) - ((v m : ℕ) : ℝ)) / R := by
      field_simp
    rw [key, abs_div, abs_of_pos hRpos, div_lt_div_iff_of_pos_right hRpos, abs_lt]
    exact ⟨h2, h1⟩
  · -- the grid point below `z` has a positive hat at `z`
    let v : M → Fin (R + 1) := fun m ↦
      ⟨min ⌊R * (z m : ℝ)⌋₊ R, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hbd : ∀ m, 0 ≤ R * (z m : ℝ) - ((v m : ℕ) : ℝ) ∧
        R * (z m : ℝ) - ((v m : ℕ) : ℝ) < 1 := by
      intro m
      have ht0 : 0 ≤ R * (z m : ℝ) := mul_nonneg hRpos.le (z m).2.1
      have ht1 : R * (z m : ℝ) ≤ R := by nlinarith [(z m).2.2]
      have hle : ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ) ≤ R * (z m : ℝ) :=
        (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht0)
      have hlt : R * (z m : ℝ) < ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ) + 1 := by
        rcases le_total ⌊R * (z m : ℝ)⌋₊ R with h | h
        · rw [min_eq_left h]
          exact Nat.lt_floor_add_one _
        · rw [min_eq_right h]
          linarith
      exact ⟨by change 0 ≤ R * (z m : ℝ) - ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ); linarith,
        by change R * (z m : ℝ) - ((min ⌊R * (z m : ℝ)⌋₊ R : ℕ) : ℝ) < 1; linarith⟩
    have hne : raw v z ≠ 0 := by
      refine hat_ne_zero_iff.2 fun a b ↦ ?_
      have hA : ∀ a, 0 ≤ hatCoord (R : ℝ) (f v) (fun m ↦ (z m : ℝ)) a ∧
          hatCoord (R : ℝ) (f v) (fun m ↦ (z m : ℝ)) a < 1 := by
        intro a
        cases a with
        | none => exact ⟨le_rfl, one_pos⟩
        | some m => exact hbd m
      linarith [(hA a).2, (hA b).1]
    have hpos : 0 < raw v z := lt_of_le_of_ne (hat_nonneg _ _ _) hne.symm
    exact hpos.trans_le (Finset.single_le_sum (f := fun w ↦ raw w z)
      (fun w _ ↦ hat_nonneg _ _ _) (Finset.mem_univ v))

end Cube

/-! ### 3. Lifting cubes relative to a closed set -/

section CubeLift

variable {Y : Type*} [TopologicalSpace Y] {ι : Type*} {W : ι → Set Y} {hW : ∀ i, (W i).Nonempty}

/-- **Lifting cubes, sharp form.** A map from a cube to `Y` lifts to Hatcher's homotopy colimit of
an open cover with barycentric supports of at most `card M + 1` vertices. On a closed set that the
map sends to a point `y ∈ W i₀`, the lift has the single coordinate `i₀`. -/
theorem exists_lift_cube_sharp (hWo : ∀ i, IsOpen (W i)) (hcov : ∀ y, ∃ i, y ∈ W i)
    {M : Type*} [Fintype M] [DecidableEq M] (γ : C(M → I, Y)) {B : Set (M → I)}
    (hB : IsClosed B) {i₀ : ι} {y : Y} (hy : y ∈ W i₀) (hγB : ∀ z ∈ B, γ z = y) :
    ∃ F : C(M → I, NerveHomotopyColimit W hW), (∀ z, (F z).point = γ z) ∧
      (∀ z, (F z).coord.1.support.card ≤ Fintype.card M + 1) ∧
      ∀ z ∈ B, (F z).coord.1 = Finsupp.single i₀ 1 := by
  classical
  let O : Option ι → Set (M → I) := fun o ↦ o.elim (γ ⁻¹' W i₀) fun i ↦ γ ⁻¹' W i \ B
  have hO : ∀ o, IsOpen (O o) := fun o ↦ by
    cases o with
    | none => exact (hWo i₀).preimage γ.continuous
    | some i => exact ((hWo i).preimage γ.continuous).sdiff hB
  have hOcov : ∀ z, ∃ o, z ∈ O o := fun z ↦ by
    by_cases hz : z ∈ B
    · exact ⟨none, show γ z ∈ W i₀ by rw [hγB z hz]; exact hy⟩
    · obtain ⟨i, hi⟩ := hcov (γ z)
      exact ⟨some i, hi, hz⟩
  obtain ⟨R, idx, raw, hcont, h0, hsub, hpos, hcard⟩ := exists_cube_partition_sharp O hO hOcov
  let idx' : (M → Fin (R + 1)) → ι := fun v ↦ (idx v).elim i₀ id
  have hsub' : ∀ v, tsupport (raw v) ⊆ γ ⁻¹' W (idx' v) := by
    intro v
    refine (hsub v).trans fun z hz ↦ ?_
    change γ z ∈ W ((idx v).elim i₀ id)
    cases h : idx v with
    | none => rw [h] at hz; exact hz
    | some i => rw [h] at hz; exact hz.1
  obtain ⟨F, hFp, hFcard, hFsingle⟩ := exists_lift (hW := hW) hWo γ.continuous idx' raw hcont h0
    hsub' hpos
  refine ⟨F, hFp, fun z ↦ (hFcard z).trans (hcard z), fun z hz ↦ hFsingle z i₀ fun v hv ↦ ?_⟩
  have hzt : z ∈ O (idx v) := hsub v (subset_tsupport _ hv)
  change (idx v).elim i₀ id = i₀
  cases h : idx v with
  | none => rfl
  | some i =>
    rw [h] at hzt
    exact absurd hz hzt.2

end CubeLift

/-! ### 4. Extending over the `m`-cells of the nerve -/

section Extend

variable {Y : Type u} [TopologicalSpace Y] {ι : Type u} (W : ι → Set Y) (hW : ∀ i, (W i).Nonempty)

/-- **Extension over the `m`-cells.** Let `e` be a homotopy equivalence from the part of the
homotopy colimit with at most `m` support vertices to the points of `|N(W)|` with at most `m`
support vertices, compatible with the projection to `|N(W)|`. Then the map
`projSpace ∘ e⁻¹` extends continuously to the points of `|N(W)|` with at most `m + 1` support
vertices: on the boundary of a face `σ` with `m + 1` vertices it is homotopic to the constant map
at a point of `⋂_{i ∈ σ} W i`. -/
theorem exists_extend_stageProj_inv {m : ℕ}
    (e : Stage W hW m ≃ₕ {t : (nerve W hW).Realization | t.1.support.card ≤ m})
    (he : ∀ z, (e.toFun z : (nerve W hW).Realization) = z.1.coord) :
    ∃ g : C({t : (nerve W hW).Realization | t.1.support.card ≤ m + 1}, Y),
      ∀ t (ht : t.1.support.card ≤ m),
        g ⟨t, ht.trans m.le_succ⟩ = stageProj W hW m (e.invFun ⟨t, ht⟩) := by
  classical
  let : LinearOrder ι :=
    let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
    linearOrderOfSTO WellOrderingRel
  let : CWComplex (Set.univ : Set (nerve W hW).Realization) := realizationCWComplex _
  have hsk : ∀ (k : ℕ) (x : (nerve W hW).Realization),
      x ∈ (RelCWComplex.skeletonLT (Set.univ : Set (nerve W hW).Realization) k :
        Set (nerve W hW).Realization) ↔ x.1.support.card ≤ k := by
    intro k x
    rw [skeletonLT_realizationCWComplex]
    simp only [Set.mem_ofPred_eq, Nat.cast_le]
  let f : C({t : (nerve W hW).Realization | t.1.support.card ≤ m}, Y) :=
    (stageProj W hW m).comp e.invFun
  let G : C(Unit × (RelCWComplex.skeletonLT (Set.univ : Set (nerve W hW).Realization) m :
      Set (nerve W hW).Realization), Y) :=
    f.comp ⟨fun p ↦ ⟨p.2.1, (hsk m _).1 p.2.2⟩,
      (continuous_subtype_val.comp continuous_snd).subtype_mk _⟩
  -- the boundary map of each `m`-cell is null-homotopic
  have hnull : ∀ j : RelCWComplex.cell (Set.univ : Set (nerve W hW).Realization) m,
      ∃ Kj : C(Metric.closedBall (0 : Fin m → ℝ) 1, Y),
        ∀ (y : Metric.closedBall (0 : Fin m → ℝ) 1) (hy : (y : Fin m → ℝ) ∈ Metric.sphere 0 1),
          Kj y = G ((), ⟨RelCWComplex.map m j y,
            RelCWComplex.cellFrontier_subset_skeletonLT m j ⟨y, hy, rfl⟩⟩) := by
    intro j
    have hmapc : Continuous fun y : Metric.sphere (0 : Fin m → ℝ) 1 ↦
        RelCWComplex.map (C := (Set.univ : Set (nerve W hW).Realization)) m j y :=
      (RelCWComplex.continuousOn m j).comp_continuous continuous_subtype_val
        fun y ↦ Metric.sphere_subset_closedBall y.2
    have hfr : ∀ y : Metric.sphere (0 : Fin m → ℝ) 1,
        RelCWComplex.map (C := (Set.univ : Set (nerve W hW).Realization)) m j y ∈
          (RelCWComplex.skeletonLT (Set.univ : Set (nerve W hW).Realization) m :
            Set (nerve W hW).Realization) :=
      fun y ↦ RelCWComplex.cellFrontier_subset_skeletonLT m j ⟨y, y.2, rfl⟩
    let gj : C(Metric.sphere (0 : Fin m → ℝ) 1, Y) :=
      ⟨fun y ↦ G ((), ⟨_, hfr y⟩), G.continuous.comp
        (continuous_const.prodMk (hmapc.subtype_mk _))⟩
    -- the face of the cell, and a point of the intersection of its sets
    let c := realizationCellEquiv (nerve W hW) m j
    obtain ⟨-, xσ, hxσ⟩ := mem_nerve_iff.1 c.1.2
    have hsupp : ∀ y : Metric.sphere (0 : Fin m → ℝ) 1,
        (RelCWComplex.map (C := (Set.univ : Set (nerve W hW).Realization)) m j y).1.support ⊆
          c.1.1 := by
      intro y
      have key : ∀ c' : RealizationCell (nerve W hW) m,
          (RelCWComplex.map (C := (Set.univ : Set (nerve W hW).Realization)) m
            ((realizationCellEquiv (nerve W hW) m).symm c') y).1.support ⊆ c'.1.1 := by
        intro c'
        have h : RelCWComplex.map (C := (Set.univ : Set (nerve W hW).Realization)) m
            ((realizationCellEquiv (nerve W hW) m).symm c') y ∈
              RelCWComplex.closedCell m ((realizationCellEquiv (nerve W hW) m).symm c') :=
          ⟨y, Metric.sphere_subset_closedBall y.2, rfl⟩
        rw [closedCell_realizationCellEquiv_symm] at h
        exact h
      have := key c
      rwa [Equiv.symm_apply_apply] at this
    have hmem : ∀ y : Metric.sphere (0 : Fin m → ℝ) 1, ∀ i ∈
        (RelCWComplex.map (C := (Set.univ : Set (nerve W hW).Realization)) m j y).1.support,
        xσ ∈ W i := fun y i hi ↦ Set.mem_iInter₂.1 hxσ i (hsupp y hi)
    let s0 : Metric.sphere (0 : Fin m → ℝ) 1 → NerveHomotopyColimit W hW := fun y ↦
      ⟨xσ, RelCWComplex.map (C := (Set.univ : Set (nerve W hW).Realization)) m j y, hmem y⟩
    have hs0 : Continuous s0 := by
      refine continuous_nerveHomotopyColimit continuous_const (fun i ↦ ?_) fun _ ↦
        ⟨c.1.1, Filter.Eventually.of_forall fun y ↦ ⟨hsupp y, fun i hi ↦
          Set.mem_iInter₂.1 hxσ i hi⟩⟩
      exact (continuous_apply i).comp ((continuous_realization_coe _).comp hmapc)
    let s : C(Metric.sphere (0 : Fin m → ℝ) 1, Stage W hW m) :=
      ⟨fun y ↦ ⟨s0 y, (hsk m _).1 (hfr y)⟩, hs0.subtype_mk _⟩
    have hes : e.toFun.comp s = ⟨fun y ↦ ⟨_, (hsk m _).1 (hfr y)⟩,
        (hmapc.subtype_mk _)⟩ := by
      exact ContinuousMap.ext fun y ↦ Subtype.ext (he (s y))
    have hgj : gj = ((stageProj W hW m).comp (e.invFun.comp e.toFun)).comp s := by
      ext y
      change f ⟨_, _⟩ = stageProj W hW m (e.invFun ((e.toFun.comp s) y))
      rw [hes]
      rfl
    have hnull : gj.Nullhomotopic := by
      have h1 := ((ContinuousMap.Homotopic.refl (stageProj W hW m)).comp e.left_inv).comp
        (ContinuousMap.Homotopic.refl s)
      have h2 : ((stageProj W hW m).comp (ContinuousMap.id _)).comp s =
          ContinuousMap.const _ xσ := by
        ext y
        rfl
      rw [h2, ← hgj] at h1
      exact ⟨xσ, h1⟩
    obtain ⟨Kj, hKj⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall gj).1 hnull
    exact ⟨Kj, fun y hy ↦ (congrArg Kj (Subtype.ext rfl)).trans (hKj ⟨y, hy⟩)⟩
  choose Kj hKj using hnull
  obtain ⟨F, hF, -⟩ := TauCeti.exists_continuousMap_prod_skeletonLT_succ G
    (fun j ↦ (Kj j).comp ⟨Prod.snd, continuous_snd⟩) fun j _ y hy ↦ hKj j y hy
  refine ⟨F.comp ⟨fun t ↦ ((), ⟨t.1, (hsk (m + 1) _).2 t.2⟩),
    continuous_const.prodMk ((continuous_subtype_val).subtype_mk _)⟩, fun t ht ↦ ?_⟩
  exact hF () t ((hsk m _).2 ht)

end Extend

/-! ### 5. Two surjections with the same fibres -/

section Fibres

variable {S A B : Type*}

/-- Two surjections out of one set that identify the same elements induce a bijection between
their targets. -/
def equivOfSurjective {P : S → A} {Q : S → B} (hP : Function.Surjective P)
    (hQ : Function.Surjective Q) (h : ∀ a b, P a = P b ↔ Q a = Q b) : A ≃ B where
  toFun x := Q (Function.surjInv hP x)
  invFun y := P (Function.surjInv hQ y)
  left_inv x := by
    change P (Function.surjInv hQ (Q (Function.surjInv hP x))) = x
    rw [(h _ _).2 (Function.surjInv_eq hQ _), Function.surjInv_eq hP]
  right_inv y := by
    change Q (Function.surjInv hP (P (Function.surjInv hQ y))) = y
    rw [(h _ _).1 (Function.surjInv_eq hP _), Function.surjInv_eq hQ]

theorem equivOfSurjective_apply {P : S → A} {Q : S → B} (hP : Function.Surjective P)
    (hQ : Function.Surjective Q) (h : ∀ a b, P a = P b ↔ Q a = Q b) (s : S) :
    equivOfSurjective hP hQ h (P s) = Q s :=
  (h _ _).1 (Function.surjInv_eq hP _)

/-- For monoid homomorphisms, the bijection of `equivOfSurjective` is multiplicative. -/
def mulEquivOfSurjective [Monoid S] [Monoid A] [Monoid B] {P : S →* A} {Q : S →* B}
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (h : ∀ a b, P a = P b ↔ Q a = Q b) : A ≃* B where
  toEquiv := equivOfSurjective hP hQ h
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := hP x
    obtain ⟨b, rfl⟩ := hP y
    change equivOfSurjective hP hQ h (P a * P b) =
      equivOfSurjective hP hQ h (P a) * equivOfSurjective hP hQ h (P b)
    rw [← map_mul, equivOfSurjective_apply, equivOfSurjective_apply, equivOfSurjective_apply,
      map_mul]

/-- Whether two classes have the same image under `HomotopyGroup.map` depends only on the
underlying continuous map, not on the presentation of the target base point. -/
theorem map_eq_map_iff_of_eq {N X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {x : X}
    {f₁ f₂ : C(X, Z)} (hf : f₁ = f₂) {z₁ z₂ : Z} (h₁ : f₁ x = z₁) (h₂ : f₂ x = z₂)
    (a b : HomotopyGroup N X x) :
    HomotopyGroup.map f₁ h₁ a = HomotopyGroup.map f₁ h₁ b ↔
      HomotopyGroup.map f₂ h₂ a = HomotopyGroup.map f₂ h₂ b := by
  subst hf h₁ h₂
  rfl

end Fibres

/-! ### 6. Homotopy groups of a space read off a level of the nerve -/

section OneSpace

variable {Y : Type u} [TopologicalSpace Y] {ι : Type u} (W : ι → Set Y) (hW : ∀ i, (W i).Nonempty)

/-- The projection to the space of the part of the homotopy colimit with at most `m` support
vertices is surjective on `π_N` when `card N + 1 ≤ m`. -/
theorem surjective_homotopyGroupMap_stageProj_sharp (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ W i) (N : Type*) [Fintype N] [DecidableEq N] {m : ℕ}
    (hm : Fintype.card N + 1 ≤ m) {y : Y} {i₀ : ι} (hy : y ∈ W i₀) :
    Function.Surjective (HomotopyGroup.map (N := N) (stageProj W hW m)
      (x := ⟨basePoint W hW hy, basePoint_card W hW hy ((Nat.le_add_left 1 _).trans hm)⟩)
      (stageProj_apply W hW _)) := by
  have hm1 : 1 ≤ m := (Nat.le_add_left 1 _).trans hm
  intro c
  induction c using Quotient.inductionOn with | h γ => ?_
  obtain ⟨F, hFp, hFcard, hFB⟩ := exists_lift_cube_sharp (hW := hW) hWo hcov γ.1
    Cube.isClosed_boundary hy fun z hz ↦ GenLoop.boundary γ z hz
  let L : Ω^ N (Stage W hW m) ⟨basePoint W hW hy, basePoint_card W hW hy hm1⟩ :=
    ⟨⟨fun z ↦ ⟨F z, (hFcard z).trans hm⟩, F.continuous.subtype_mk _⟩, fun z hz ↦
      Subtype.ext (NerveHomotopyColimit.ext ((hFp z).trans (GenLoop.boundary γ z hz))
        (Subtype.ext (hFB z hz)))⟩
  refine ⟨⟦L⟧, ?_⟩
  rw [HomotopyGroup.map_mk]
  congr 1
  exact GenLoop.ext _ _ fun z ↦ by
    rw [GenLoop.map_apply]
    exact hFp z

/-- The projection to the realization of the nerve of the part of the homotopy colimit with at
most `m` support vertices is surjective on `π_N` when `card N + 1 ≤ m` and all nonempty
intersections of at most `m` members are contractible. -/
theorem surjective_homotopyGroupMap_stageCoord_sharp
    (N : Type*) [Fintype N] {m : ℕ} (hm : Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i)) (z : Stage W hW m) :
    Function.Surjective
      (HomotopyGroup.map (N := N) (stageCoord W hW m) (stageCoord_apply W hW z)) := by
  let : LinearOrder ι :=
    let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
    linearOrderOfSTO WellOrderingRel
  let : CWComplex (Set.univ : Set (nerve W hW).Realization) := realizationCWComplex _
  obtain ⟨e, he⟩ := exists_homotopyEquiv_stage W hW m hgood le_rfl
  let A : Set (nerve W hW).Realization := {t | t.1.support.card ≤ m}
  have hA : (RelCWComplex.skeletonLT (Set.univ : Set (nerve W hW).Realization)
      ((m - 1 : ℕ) + 1) : Set (nerve W hW).Realization) = A := by
    rw [skeletonLT_realizationCWComplex]
    ext t
    have hm1 : m - 1 + 1 = m := by omega
    simp only [Set.mem_ofPred_eq, A]
    rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, hm1, Nat.cast_le]
  have hsurj : Function.Surjective (HomotopyGroup.map (N := N) (x := e.toFun z)
      (ContinuousMap.inclusion (Set.subset_univ A)) rfl) :=
    TauCeti.surjective_homotopyGroupMap_skeletonLT (N := N) (n := m - 1)
      (by rw [Nat.card_eq_fintype_card]; omega) hA (Set.subset_univ A) (e.toFun z)
  have hhom := HomotopyGroup.map_bijective_of_homotopyEquiv (N := N) e z
  have hhomeo := HomotopyGroup.map_bijective_of_homotopyEquiv (N := N)
    (Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv ⟨(e.toFun z : _), trivial⟩
  have hcomp : ((Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv.toFun.comp
      (ContinuousMap.inclusion (Set.subset_univ A))).comp e.toFun = stageCoord W hW m :=
    ContinuousMap.ext fun z' ↦ he z'
  have := (hhomeo.2.comp hsurj).comp hhom.2
  have heq : HomotopyGroup.map (N := N) (stageCoord W hW m) (he z).symm =
      (HomotopyGroup.map (Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv.toFun
        rfl ∘ HomotopyGroup.map (ContinuousMap.inclusion (Set.subset_univ A)) rfl) ∘
        HomotopyGroup.map e.toFun (x := z) rfl := by
    funext c
    simp only [Function.comp_apply, HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr hcomp.symm _ _ c
  have key : ∀ (y' : (nerve W hW).Realization) (hy' : stageCoord W hW m z = y'),
      Function.Surjective (HomotopyGroup.map (N := N) (stageCoord W hW m) hy') →
        Function.Surjective (HomotopyGroup.map (N := N) (stageCoord W hW m)
          (stageCoord_apply W hW z)) := by
    intro y' hy' h
    subst hy'
    exact h
  exact key _ (he z).symm (by rw [heq]; exact this)

/-- **The top degree.** If two classes of `π_N` of the part of the homotopy colimit with at most
`m` support vertices have the same image in `|N(W)|`, they have the same image in `Y`, when
`card N + 1 ≤ m` and all nonempty intersections of at most `m` members are contractible. -/
theorem map_stageProj_eq_of_map_stageCoord_eq
    (N : Type*) [Fintype N] {m : ℕ} (hm : Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i)) (z : Stage W hW m) (a b : HomotopyGroup N _ z)
    (h : HomotopyGroup.map (stageCoord W hW m) (stageCoord_apply W hW z) a =
      HomotopyGroup.map (stageCoord W hW m) (stageCoord_apply W hW z) b) :
    HomotopyGroup.map (stageProj W hW m) (stageProj_apply W hW z) a =
      HomotopyGroup.map (stageProj W hW m) (stageProj_apply W hW z) b := by
  let : LinearOrder ι :=
    let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
    linearOrderOfSTO WellOrderingRel
  let : CWComplex (Set.univ : Set (nerve W hW).Realization) := realizationCWComplex _
  obtain ⟨e, he⟩ := exists_homotopyEquiv_stage W hW m hgood le_rfl
  obtain ⟨g, hg⟩ := exists_extend_stageProj_inv W hW e he
  let A : Set (nerve W hW).Realization := {t | t.1.support.card ≤ m}
  let B : Set (nerve W hW).Realization := {t | t.1.support.card ≤ m + 1}
  have hAB : A ⊆ B := fun t ht ↦ Nat.le_succ_of_le ht
  have hB : (RelCWComplex.skeletonLT (Set.univ : Set (nerve W hW).Realization)
      ((m : ℕ) + 1) : Set (nerve W hW).Realization) = B := by
    rw [skeletonLT_realizationCWComplex]
    ext t
    simp only [Set.mem_ofPred_eq, B]
    rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.cast_le]
  let φ : C(Stage W hW m, B) := (ContinuousMap.inclusion hAB).comp e.toFun
  let hom : C((Set.univ : Set (nerve W hW).Realization), (nerve W hW).Realization) :=
    (Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv.toFun
  let incB : C(B, (Set.univ : Set (nerve W hW).Realization)) :=
    ContinuousMap.inclusion (Set.subset_univ B)
  have hcomp : hom.comp (incB.comp φ) = stageCoord W hW m :=
    ContinuousMap.ext fun z' ↦ he z'
  have hinjB : Function.Injective (HomotopyGroup.map (N := N) (x := φ z) incB rfl) :=
    TauCeti.injective_homotopyGroupMap_skeletonLT (N := N) (n := m)
      (by rw [Nat.card_eq_fintype_card]; omega) hB (Set.subset_univ B) (φ z)
  have hinjH : Function.Injective (HomotopyGroup.map (N := N) (x := incB (φ z)) hom rfl) :=
    (HomotopyGroup.map_bijective_of_homotopyEquiv (N := N)
      (Homeomorph.Set.univ (nerve W hW).Realization).toHomotopyEquiv (incB (φ z))).1
  have h1 : HomotopyGroup.map (N := N) φ rfl a = HomotopyGroup.map (N := N) φ rfl b := by
    refine hinjB (hinjH ?_)
    simp only [HomotopyGroup.map_comp_apply]
    exact (map_eq_map_iff_of_eq hcomp _ (stageCoord_apply W hW z) a b).2 h
  have hgφ : g.comp φ = (stageProj W hW m).comp (e.invFun.comp e.toFun) :=
    ContinuousMap.ext fun z' ↦ hg (e.toFun z').1 (e.toFun z').2
  have h2 : HomotopyGroup.map (N := N) ((stageProj W hW m).comp (e.invFun.comp e.toFun)) rfl a =
      HomotopyGroup.map (N := N) ((stageProj W hW m).comp (e.invFun.comp e.toFun)) rfl b := by
    have := congrArg (HomotopyGroup.map (N := N) g rfl) h1
    simp only [HomotopyGroup.map_comp_apply] at this
    exact (map_eq_map_iff_of_eq hgφ _ rfl a b).1 this
  obtain ⟨H⟩ := (ContinuousMap.Homotopic.refl (stageProj W hW m)).comp e.left_inv.symm
  have h3 := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := N) H z
  rw [h3] at h2
  have h4 := (TauCeti.homotopyGroupEquivOfPath _).injective h2
  exact (map_eq_map_iff_of_eq (by ext; rfl) rfl (stageProj_apply W hW z) a b).1 h4

/-- Classes of `π_N` of the part of the homotopy colimit with at most `m` support vertices have
the same image in `Y` exactly when they have the same image in `|N(W)|`. -/
theorem map_stageProj_eq_iff_map_stageCoord_eq (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ W i) (N : Type*) [Fintype N] [DecidableEq N] {m : ℕ}
    (hm : Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i)) {y : Y} {i₀ : ι} (hy : y ∈ W i₀)
    (a b : HomotopyGroup N (Stage W hW m)
      ⟨basePoint W hW hy, basePoint_card W hW hy ((Nat.le_add_left 1 _).trans hm)⟩) :
    HomotopyGroup.map (stageProj W hW m) (stageProj_apply W hW _) a =
        HomotopyGroup.map (stageProj W hW m) (stageProj_apply W hW _) b ↔
      HomotopyGroup.map (stageCoord W hW m) (stageCoord_apply W hW _) a =
        HomotopyGroup.map (stageCoord W hW m) (stageCoord_apply W hW _) b := by
  have hm1 : 1 ≤ m := (Nat.le_add_left 1 _).trans hm
  refine ⟨fun h ↦ ?_, map_stageProj_eq_of_map_stageCoord_eq W hW N hm hgood _ a b⟩
  induction a using Quotient.inductionOn with | h α => ?_
  induction b using Quotient.inductionOn with | h β => ?_
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at h ⊢
  have H' : GenLoop.Homotopic (GenLoop.map (stageProj W hW m) (stageProj_apply W hW _) α)
      (GenLoop.map (stageProj W hW m) (stageProj_apply W hW _) β) := Quotient.exact h
  obtain ⟨H⟩ := H'
  rw [GenLoop.coe_map, GenLoop.coe_map] at H
  refine Quotient.sound ?_
  change GenLoop.Homotopic (GenLoop.map (stageCoord W hW m) (stageCoord_apply W hW _) α)
    (GenLoop.map (stageCoord W hW m) (stageCoord_apply W hW _) β)
  unfold GenLoop.Homotopic
  rw [GenLoop.coe_map, GenLoop.coe_map]
  exact homotopicRel_stageCoord hWo hcov hy hm1 α β H

/-- **Homotopy groups of a space and of the nerve of a cover, full range.** Let `W` be an open
cover of `Y` by nonempty sets whose nonempty intersections of at most `m` members are
contractible, and let `card N + 1 ≤ m`. Then `π_N(Y, y)` is in bijection with `π_N` of the
realization of the nerve at the vertex of any member containing `y`. -/
theorem nonempty_equiv_homotopyGroup_nerve_sharp (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ W i) (N : Type*) [Fintype N] [DecidableEq N] {m : ℕ}
    (hm : Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i))
    {y : Y} {i₀ : ι} (hy : y ∈ W i₀) :
    Nonempty (HomotopyGroup N Y y ≃
      HomotopyGroup N (nerve W hW).Realization (nerveVertex W hW (singleton_mem_nerve W hW hy))) :=
  ⟨equivOfSurjective (surjective_homotopyGroupMap_stageProj_sharp W hW hWo hcov N hm hy)
    (surjective_homotopyGroupMap_stageCoord_sharp W hW N hm hgood _)
    (map_stageProj_eq_iff_map_stageCoord_eq W hW hWo hcov N hm hgood hy)⟩

/-- In positive dimensions, the bijection of `nonempty_equiv_homotopyGroup_nerve_sharp` can be
chosen to be a group isomorphism. -/
theorem nonempty_mulEquiv_homotopyGroup_nerve_sharp (hWo : ∀ i, IsOpen (W i))
    (hcov : ∀ y, ∃ i, y ∈ W i) (N : Type*) [Fintype N] [DecidableEq N] [Nonempty N] {m : ℕ}
    (hm : Fintype.card N + 1 ≤ m)
    (hgood : ∀ τ : Finset ι, τ.Nonempty → τ.card ≤ m → (⋂ i ∈ τ, W i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, W i))
    {y : Y} {i₀ : ι} (hy : y ∈ W i₀) :
    Nonempty (HomotopyGroup N Y y ≃*
      HomotopyGroup N (nerve W hW).Realization (nerveVertex W hW (singleton_mem_nerve W hW hy))) :=
  ⟨mulEquivOfSurjective (P := HomotopyGroup.mapHom _ _) (Q := HomotopyGroup.mapHom _ _)
    (surjective_homotopyGroupMap_stageProj_sharp W hW hWo hcov N hm hy)
    (surjective_homotopyGroupMap_stageCoord_sharp W hW N hm hgood _)
    (map_stageProj_eq_iff_map_stageCoord_eq W hW hWo hcov N hm hgood hy)⟩

end OneSpace

end TopComb.Nerve
