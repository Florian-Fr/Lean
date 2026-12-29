module

public import TopComb.Cuttings.LineDecompositions

@[expose] public section

/-!
# A local criterion for trapezoids

A generalized trapezoid `Δ` belongs to the vertical decomposition of a finite set `S` of lines as
soon as its lower and upper sides lie on lines of `S`, each vertical side contains a vertex of the
arrangement on one of these two lines, and no line of `S` meets the interior of `Δ`. So membership
depends only on the lines that touch or meet `Δ`. This is the condition (C2) for the sampling
theorem.

## Main results

* `IsTrapezoidOf.mem_lineDecomposition`: **the criterion**.
* `IsTrapezoidOf.exists_side`: a line that touches a trapezoid passes through a point of the lower
  or the upper side.
* `IsTrapezoidOf.mem_extremePoints_iff`: **the vertices** of a trapezoid are the end points of the
  lower and the upper side.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 157–158.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

/-- Two different lines cross: close to a common point there are abscissas at which the first line
lies above the second one. -/
theorem exists_lt_of_lineHeight_eq {ℓ ℓ' : ℝ × ℝ} (hne : ℓ ≠ ℓ') {x : ℝ}
    (h : lineHeight ℓ x = lineHeight ℓ' x) {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∃ z ∈ U, lineHeight ℓ z < lineHeight ℓ' z := by
  have h1 := fst_ne_of_lineHeight_eq hne h
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 hU
  have h3 : ∀ t : ℝ, |t| < ε → x + t ∈ U := fun t ht => h2 (by
    rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left])
  simp only [lineHeight] at h ⊢
  rcases lt_or_gt_of_ne h1 with h4 | h4
  · refine ⟨x + ε / 2, h3 _ (by rw [abs_of_pos (by linarith)]; linarith), ?_⟩
    nlinarith [mul_lt_mul_of_pos_right h4 (half_pos hε)]
  · refine ⟨x + -(ε / 2), h3 _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), ?_⟩
    nlinarith [mul_lt_mul_of_pos_right h4 (half_pos hε)]

variable {ι : Type*} {l : ι → ℝ × ℝ} {S : Finset ι} {Δ : Set (ℝ × ℝ)} {L R : Option ℝ}
  {g h : Option ι} {p : ℝ × ℝ}

/-- The interval between the vertical sides is open. -/
theorem between_mem_nhds {x : ℝ} (hx : x ∈ ChainSystem.between L R) :
    ChainSystem.between L R ∈ 𝓝 x := by
  have h1 : ∀ᶠ z in 𝓝 x, ∀ c ∈ L, c < z := by
    cases L with
    | none => simp
    | some c => simpa using eventually_gt_nhds (hx.1 c rfl)
  have h2 : ∀ᶠ z in 𝓝 x, ∀ c ∈ R, z < c := by
    cases R with
    | none => simp
    | some c => simpa using eventually_lt_nhds (hx.2 c rfl)
  filter_upwards [h1, h2] with z hz hz' using ⟨hz, hz'⟩

namespace IsTrapezoidOf

variable (T : IsTrapezoidOf l S Δ L R g h)
include T

theorem interior_eq : interior Δ = openTrapezoid L R (g.map l) (h.map l) := by
  rw [T.eq_trapezoid, interior_trapezoid T.nonempty]

theorem mem_iff : p ∈ Δ ↔ (∀ c ∈ L, c ≤ p.1) ∧ (∀ c ∈ R, p.1 ≤ c) ∧
    (∀ i ∈ g, lineHeight (l i) p.1 ≤ p.2) ∧ ∀ i ∈ h, p.2 ≤ lineHeight (l i) p.1 := by
  rw [T.eq_trapezoid, mem_trapezoid]
  simp only [Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

theorem mem_interior_iff : p ∈ interior Δ ↔ p.1 ∈ ChainSystem.between L R ∧
    (∀ i ∈ g, lineHeight (l i) p.1 < p.2) ∧ ∀ i ∈ h, p.2 < lineHeight (l i) p.1 := by
  rw [T.interior_eq, mem_openTrapezoid]
  simp only [Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ChainSystem.between, mem_ofPred_eq, and_assoc]

/-- There is an abscissa between the vertical sides. -/
theorem exists_mem_between : ∃ x, x ∈ ChainSystem.between L R := by
  obtain ⟨p, hp⟩ := T.nonempty
  rw [← T.interior_eq] at hp
  exact ⟨p.1, (T.mem_interior_iff.1 hp).1⟩

/-- An abscissa of a point lies between the vertical sides or on one of them. -/
theorem fst_mem (hp : p ∈ Δ) : p.1 ∈ ChainSystem.between L R ∨ p.1 ∈ L ∨ p.1 ∈ R := by
  obtain ⟨h1, h2, -⟩ := T.mem_iff.1 hp
  by_contra! h3
  exact h3.1 ⟨fun c hc => (h1 c hc).lt_of_ne fun h => h3.2.1 (h ▸ hc),
    fun c hc => (h2 c hc).lt_of_ne fun h => h3.2.2 (h.symm ▸ hc)⟩

theorem fst_mem_closure (hp : p ∈ Δ) : p.1 ∈ closure (ChainSystem.between L R) := by
  obtain ⟨x₀, hx₀⟩ := T.exists_mem_between
  rcases T.fst_mem hp with h | h
  exacts [subset_closure h, mem_closure_between hx₀ h]

/-- Up to the vertical sides the lower line does not lie above the upper line. -/
theorem le_of_mem_closure {x : ℝ} (hx : x ∈ closure (ChainSystem.between L R)) :
    ∀ i ∈ g, ∀ j ∈ h, lineHeight (l i) x ≤ lineHeight (l j) x := fun i hi j hj =>
  closure_minimal (s := ChainSystem.between L R)
    (t := {x | lineHeight (l i) x ≤ lineHeight (l j) x}) (fun x hx => (T.lt i hi j hj x hx).le)
    (isClosed_le (continuous_lineHeight _) (continuous_lineHeight _)) hx

/-- The points of the lower and the upper side belong to the trapezoid. -/
theorem side_mem {i : ι} (hi : i ∈ g ∨ i ∈ h) {x : ℝ}
    (hx : x ∈ ChainSystem.between L R ∨ x ∈ L ∨ x ∈ R) : (x, lineHeight (l i) x) ∈ Δ := by
  obtain ⟨x₀, hx₀⟩ := T.exists_mem_between
  have h1 : x ∈ closure (ChainSystem.between L R) := by
    rcases hx with hx | hx
    exacts [subset_closure hx, mem_closure_between hx₀ hx]
  have h2 : (∀ c ∈ L, c ≤ x) ∧ ∀ c ∈ R, x ≤ c := by
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · exact closure_minimal (s := ChainSystem.between L R) (t := Ici c)
        (fun x hx => (hx.1 c hc).le) isClosed_Ici h1
    · exact closure_minimal (s := ChainSystem.between L R) (t := Iic c)
        (fun x hx => (hx.2 c hc).le) isClosed_Iic h1
  refine T.mem_iff.2 ⟨h2.1, h2.2, fun j hj => ?_, fun j hj => ?_⟩
  · rcases hi with hi | hi
    · rw [Option.mem_unique hi hj]
    · exact T.le_of_mem_closure h1 j hj i hi
  · rcases hi with hi | hi
    · exact T.le_of_mem_closure h1 i hi j hj
    · rw [Option.mem_unique hi hj]

/-- **A line that touches the trapezoid** in a point `p` without meeting its interior meets the
lower or the upper side in `p`. -/
theorem exists_side {ℓ : ℝ × ℝ} (hℓ : ∀ q ∈ interior Δ, lineHeight ℓ q.1 ≠ q.2) (hp : p ∈ Δ)
    (hpℓ : lineHeight ℓ p.1 = p.2) : ∃ i, (i ∈ g ∨ i ∈ h) ∧ lineHeight (l i) p.1 = p.2 := by
  by_contra! h1
  obtain ⟨-, -, h2, h3⟩ := T.mem_iff.1 hp
  have h4 : ∀ᶠ x in 𝓝 p.1, (∀ i ∈ g, lineHeight (l i) x < lineHeight ℓ x) ∧
      ∀ i ∈ h, lineHeight ℓ x < lineHeight (l i) x := by
    refine Filter.Eventually.and ?_ ?_
    · cases g with
      | none => simp
      | some i =>
        have h5 : lineHeight (l i) p.1 < lineHeight ℓ p.1 := by
          rw [hpℓ]
          exact (h2 i rfl).lt_of_ne (h1 i (.inl rfl))
        filter_upwards [(continuous_lineHeight (l i)).continuousAt.eventually_lt
          (continuous_lineHeight ℓ).continuousAt h5] with x hx
        simpa using hx
    · cases h with
      | none => simp
      | some i =>
        have h5 : lineHeight ℓ p.1 < lineHeight (l i) p.1 := by
          rw [hpℓ]
          exact (h3 i rfl).lt_of_ne (h1 i (.inr rfl)).symm
        filter_upwards [(continuous_lineHeight ℓ).continuousAt.eventually_lt
          (continuous_lineHeight (l i)).continuousAt h5] with x hx
        simpa using hx
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 (T.fst_mem_closure hp) _ h4
  exact hℓ (x, lineHeight ℓ x) (T.mem_interior_iff.2 ⟨hx', hx.1, hx.2⟩) rfl

/-- A line that touches the trapezoid between the vertical sides is the line of the lower or the
upper side. -/
theorem eq_of_mem_between {ℓ : ℝ × ℝ} (hℓ : ∀ q ∈ interior Δ, lineHeight ℓ q.1 ≠ q.2) {x : ℝ}
    (hx : x ∈ ChainSystem.between L R) {i : ι} (hi : i ∈ g ∨ i ∈ h)
    (hxℓ : lineHeight ℓ x = lineHeight (l i) x) : ℓ = l i := by
  by_contra hne
  have hU := between_mem_nhds hx
  rcases hi with hi | hi
  · have h1 : ∀ᶠ z in 𝓝 x, ∀ j ∈ h, lineHeight ℓ z < lineHeight (l j) z := by
      cases h with
      | none => simp
      | some j =>
        have h5 : lineHeight ℓ x < lineHeight (l j) x := hxℓ ▸ T.lt i hi j rfl x hx
        filter_upwards [(continuous_lineHeight ℓ).continuousAt.eventually_lt
          (continuous_lineHeight (l j)).continuousAt h5] with z hz
        simpa using hz
    obtain ⟨z, ⟨hz, hz'⟩, h2⟩ := exists_lt_of_lineHeight_eq (Ne.symm hne) hxℓ.symm
      (Filter.inter_mem hU h1)
    refine hℓ (z, lineHeight ℓ z) (T.mem_interior_iff.2 ⟨hz, fun j hj => ?_, hz'⟩) rfl
    rwa [Option.mem_unique hj hi]
  · have h1 : ∀ᶠ z in 𝓝 x, ∀ j ∈ g, lineHeight (l j) z < lineHeight ℓ z := by
      cases g with
      | none => simp
      | some j =>
        have h5 : lineHeight (l j) x < lineHeight ℓ x := hxℓ ▸ T.lt j rfl i hi x hx
        filter_upwards [(continuous_lineHeight (l j)).continuousAt.eventually_lt
          (continuous_lineHeight ℓ).continuousAt h5] with z hz
        simpa using hz
    obtain ⟨z, ⟨hz, hz'⟩, h2⟩ := exists_lt_of_lineHeight_eq hne hxℓ (Filter.inter_mem hU h1)
    refine hℓ (z, lineHeight ℓ z) (T.mem_interior_iff.2 ⟨hz, hz', fun j hj => ?_⟩) rfl
    rwa [Option.mem_unique hj hi]

/-- The lines of `S` do not meet the interior of the trapezoid. -/
theorem lineHeight_ne {i : ι} (hi : i ∈ S) : ∀ q ∈ interior Δ, lineHeight (l i) q.1 ≠ q.2 := by
  rw [T.interior_eq]
  exact T.notMem_interior i hi

theorem mem_of_side {i : ι} (hi : i ∈ g ∨ i ∈ h) : i ∈ S := hi.elim (T.mem_lower i) (T.mem_upper i)

/-- **A local criterion**: a trapezoid with the properties in `IsTrapezoidOf` belongs to the
vertical decomposition of the lines. -/
theorem mem_lineDecomposition : Δ ∈ lineDecomposition l S := by
  obtain ⟨p₀, hp₀⟩ := T.nonempty
  have hcl : closure (openTrapezoid L R (g.map l) (h.map l)) = Δ := by
    rw [closure_openTrapezoid T.nonempty, ← T.eq_trapezoid]
  have hd : Disjoint (openTrapezoid L R (g.map l) (h.map l))
      (skeleton (lineUnion l S) (lineVertices l S)) := by
    rw [disjoint_left]
    intro p hp hK
    rcases mem_skeleton.1 hK with ⟨i, hi, h1⟩ | ⟨v, ⟨i, hi, j, hj, hij, hiv, hjv⟩, h1, h2⟩
    · exact T.notMem_interior i hi p hp h1
    have hpint := hp
    rw [← T.interior_eq] at hpint
    obtain ⟨h3, h4, h5⟩ := T.mem_interior_iff.1 hpint
    rw [h1] at h3 h4 h5
    -- the vertex lies outside of the open trapezoid
    have hv : ¬ (v ∈ interior Δ) := fun h => T.lineHeight_ne hi v h hiv
    rw [T.mem_interior_iff] at hv
    -- it does not lie on one of the sides
    have hside : ∀ m, (m ∈ g ∨ m ∈ h) → lineHeight (l m) v.1 ≠ v.2 := fun m hm h6 =>
      hij ((T.eq_of_mem_between (T.lineHeight_ne hi) h3 hm (hiv.trans h6.symm)).trans
        (T.eq_of_mem_between (T.lineHeight_ne hj) h3 hm (hjv.trans h6.symm)).symm)
    refine hv ⟨h3, fun m hm => ?_, fun m hm => ?_⟩
    · by_contra! h6
      exact h2 _ (.inl ⟨h6.lt_of_ne (hside m (.inl hm)).symm, h4 m hm⟩)
        ⟨m, T.mem_lower m hm, rfl⟩
    · by_contra! h6
      exact h2 _ (.inr ⟨h5 m hm, h6.lt_of_ne (hside m (.inr hm))⟩) ⟨m, T.mem_upper m hm, rfl⟩
  refine ⟨p₀, disjoint_left.1 hd hp₀, ?_⟩
  rw [connectedComponentIn_compl_eq isOpen_openTrapezoid convex_openTrapezoid.isPreconnected hd ?_
    hp₀, hcl]
  intro q hq hqK
  rw [hcl] at hq
  rw [← T.interior_eq]
  obtain ⟨-, -, h1, h2⟩ := T.mem_iff.1 hq
  rcases T.fst_mem hq with h3 | h3
  · refine T.mem_interior_iff.2 ⟨h3, fun i hi => ?_, fun i hi => ?_⟩
    · exact (h1 i hi).lt_of_ne fun h4 => hqK (mem_skeleton.2 (.inl ⟨i, T.mem_lower i hi, h4⟩))
    · exact (h2 i hi).lt_of_ne fun h4 =>
        hqK (mem_skeleton.2 (.inl ⟨i, T.mem_upper i hi, h4.symm⟩))
  · obtain ⟨i, hi, j, hj, hij, h4⟩ := T.exists_vertex q.1 h3
    have hv : (q.1, lineHeight (l i) q.1) ∈ lineVertices l S :=
      ⟨i, T.mem_of_side hi, j, hj, hij, rfl, h4.symm⟩
    refine (hqK (mem_skeleton.2 (.inr ⟨(q.1, lineHeight (l i) q.1), hv, rfl, ?_⟩))).elim
    rintro y hy ⟨m, hm, hmy⟩
    have h5 := T.side_mem hi (.inr h3)
    obtain ⟨h6, h7, h8, h9⟩ := T.mem_iff.1 h5
    have hylt : (∀ a ∈ g, lineHeight (l a) q.1 < y) ∧ ∀ a ∈ h, y < lineHeight (l a) q.1 := by
      rcases hy with hy | hy
      · exact ⟨fun a ha => (h8 a ha).trans_lt hy.1, fun a ha => hy.2.trans_le (h2 a ha)⟩
      · exact ⟨fun a ha => (h1 a ha).trans_lt hy.1, fun a ha => hy.2.trans_le (h9 a ha)⟩
    have hyΔ : (q.1, y) ∈ Δ :=
      T.mem_iff.2 ⟨h6, h7, fun a ha => (hylt.1 a ha).le, fun a ha => (hylt.2 a ha).le⟩
    obtain ⟨a, ha, h10⟩ := T.exists_side (T.lineHeight_ne hm) hyΔ hmy
    exact ha.elim (fun ha => (hylt.1 a ha).ne h10) fun ha => (hylt.2 a ha).ne' h10

/-! ### Vertices of a trapezoid -/

/-- **The vertices of a trapezoid** are the points of the lower and the upper side on the vertical
sides. -/
theorem mem_extremePoints_iff : p ∈ Δ.extremePoints ℝ ↔ (p.1 ∈ L ∨ p.1 ∈ R) ∧
    ∃ i, (i ∈ g ∨ i ∈ h) ∧ lineHeight (l i) p.1 = p.2 := by
  have hconv : Convex ℝ Δ := by
    rw [T.eq_trapezoid, ← closure_openTrapezoid T.nonempty]
    exact convex_openTrapezoid.closure
  constructor
  · intro hp
    -- a point with a small segment around it is not a vertex
    have key : ∀ v : ℝ × ℝ, v ≠ 0 → ¬ ∃ ε > 0, ∀ t : ℝ, |t| < ε → p + t • v ∈ Δ := by
      rintro v hv ⟨ε, hε, h1⟩
      have h2 := h1 (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      have h3 := h1 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      have h4 := (mem_extremePoints.1 hp).2 _ h2 _ h3 ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
        by norm_num, by module⟩
      have h5 : (ε / 2) • v = 0 := by simpa using h4.1
      exact (smul_ne_zero (half_pos hε).ne' hv) h5
    have hpΔ := hp.1
    obtain ⟨h1, h2, h3, h4⟩ := T.mem_iff.1 hpΔ
    -- a line through the point that stays in the trapezoid
    have hline : ∀ ℓ : ℝ × ℝ, lineHeight ℓ p.1 = p.2 →
        ¬ ∀ᶠ x in 𝓝 p.1, (x, lineHeight ℓ x) ∈ Δ := by
      intro ℓ hℓ h5
      obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
      refine key (1, ℓ.1) (fun h => one_ne_zero (congrArg Prod.fst h)) ⟨ε, hε, fun t ht => ?_⟩
      have h7 := h6 (y := p.1 + t) (by rwa [Real.dist_eq, add_sub_cancel_left])
      convert h7 using 1
      refine Prod.ext (by simp) ?_
      simp only [lineHeight] at hℓ
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, lineHeight, ← hℓ]
      ring
    have hends : p.1 ∈ L ∨ p.1 ∈ R := by
      refine (T.fst_mem hpΔ).resolve_left fun h5 => ?_
      by_cases h6 : ∃ i, (i ∈ g ∨ i ∈ h) ∧ lineHeight (l i) p.1 = p.2
      · obtain ⟨i, hi, h7⟩ := h6
        refine hline (l i) h7 ?_
        filter_upwards [between_mem_nhds h5] with x hx using T.side_mem hi (.inl hx)
      · push Not at h6
        have h7 : p ∈ interior Δ := T.mem_interior_iff.2 ⟨h5,
          fun i hi => (h3 i hi).lt_of_ne (h6 i (.inl hi)),
          fun i hi => (h4 i hi).lt_of_ne (h6 i (.inr hi)).symm⟩
        refine hline (0, p.2) (by simp [lineHeight]) ?_
        have h8 : Continuous fun x : ℝ => (x, lineHeight (0, p.2) x) :=
          continuous_id.prodMk (continuous_lineHeight _)
        refine h8.continuousAt.eventually (p := fun q => q ∈ Δ) ?_
        have h9 : (p.1, lineHeight (0, p.2) p.1) = p := by simp [lineHeight]
        change Δ ∈ 𝓝 (p.1, lineHeight (0, p.2) p.1)
        rw [h9]
        exact mem_interior_iff_mem_nhds.1 h7
    refine ⟨hends, ?_⟩
    by_contra! h6
    -- a vertical segment around the point
    have h7 : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ Δ := by
      have h8 : ∀ᶠ y in 𝓝 p.2, ∀ i ∈ g, lineHeight (l i) p.1 < y := by
        cases g with
        | none => simp
        | some i =>
          filter_upwards [Ioi_mem_nhds ((h3 i rfl).lt_of_ne (h6 i (.inl rfl)))] with y hy
          simpa using hy
      have h9 : ∀ᶠ y in 𝓝 p.2, ∀ i ∈ h, y < lineHeight (l i) p.1 := by
        cases h with
        | none => simp
        | some i =>
          filter_upwards [Iio_mem_nhds ((h4 i rfl).lt_of_ne (h6 i (.inr rfl)).symm)] with y hy
          simpa using hy
      filter_upwards [h8, h9] with y hy hy'
      exact T.mem_iff.2 ⟨h1, h2, fun i hi => (hy i hi).le, fun i hi => (hy' i hi).le⟩
    obtain ⟨ε, hε, h10⟩ := Metric.eventually_nhds_iff.1 h7
    refine key (0, 1) (fun h => one_ne_zero (congrArg Prod.snd h)) ⟨ε, hε, fun t ht => ?_⟩
    have h11 := h10 (y := p.2 + t) (by rwa [Real.dist_eq, add_sub_cancel_left])
    convert h11 using 1
    exact Prod.ext (by simp) (by simp)
  · rintro ⟨hc, i, hi, hp⟩
    have hpΔ : p ∈ Δ := by
      have h1 := T.side_mem hi (.inr hc)
      rwa [hp] at h1
    have hne : (interior Δ).Nonempty := by
      rw [T.interior_eq]
      exact T.nonempty
    refine mem_extremePoints_of_two_lines (g := planeForm 1 0 (-p.1))
      (g' := planeForm (l i).1 (-1) (l i).2) (by simp) hconv hne ?_ ?_ ?_ hpΔ ?_ ?_
    · intro q hq h1
      have h2 := (T.mem_interior_iff.1 hq).1
      have h3 : q.1 = p.1 := by
        simp only [planeForm_apply] at h1
        linarith
      rcases hc with hc | hc
      · exact (h2.1 _ hc).ne' h3
      · exact (h2.2 _ hc).ne h3
    · intro q hq h1
      refine T.lineHeight_ne (T.mem_of_side hi) q hq ?_
      simp only [planeForm_apply] at h1
      simp only [lineHeight]
      linarith
    · intro h1
      have h2 : (p.1, p.2 + 1) ∈ {x : ℝ × ℝ | planeForm (l i).1 (-1) (l i).2 x = 0} := by
        rw [← h1]
        simp
      simp only [lineHeight] at hp
      simp only [mem_ofPred_eq, planeForm_apply] at h2
      linarith
    · simp
    · simp only [lineHeight] at hp
      simp only [planeForm_apply]
      linarith

end IsTrapezoidOf

/-- **The regions of the vertical decomposition** are exactly the trapezoids that satisfy the local
conditions. -/
theorem mem_lineDecomposition_iff :
    Δ ∈ lineDecomposition l S ↔ ∃ L R g h, IsTrapezoidOf l S Δ L R g h :=
  ⟨exists_eq_trapezoid_of_mem_lineDecomposition, fun ⟨_, _, _, _, T⟩ => T.mem_lineDecomposition⟩

end TopComb.Cuttings
