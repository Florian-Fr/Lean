module

public import TopComb.HyperplaneSections.Basic
public import TopComb.Planar.FiveColorPlane
public import TopComb.Polytope.Pebbles
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Upper bounds for the number of vertices of a hyperplane section

* `TopComb.HyperplaneSections.exists_adj_gt`, `TopComb.HyperplaneSections.exists_adj_lt_level`: a
  vertex in a hyperplane has a neighbor in every open side that contains a point of the polytope.
* `TopComb.HyperplaneSections.connected_induce_gt`: the vertices of a polytope in an open halfspace
  induce a connected subgraph of the graph.
* `TopComb.HyperplaneSections.cutNumber_le_mul`: in a graph with `n` vertices a cut number is at
  most `⌊n / 2⌋ ⌈n / 2⌉`.
* `TopComb.HyperplaneSections.ncard_extremePoints_section_le`: **a section of a polytope with `n`
  vertices has at most `⌊n / 2⌋ ⌈n / 2⌉` vertices**.
* `TopComb.HyperplaneSections.ncard_extremePoints_section_le_of_three`: **a section of a polytope of
  dimension three with `n` vertices has at most `2 (n - 2)` vertices**.
* `TopComb.HyperplaneSections.exists_section_disjoint_extremePoints`: for every section there is a
  parallel or equal hyperplane that contains no vertex and has a section with at least as many
  vertices.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 2.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.HyperplaneSections

/-! ### Bounds for graphs -/

section Graph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ} {c : ℝ}

/-- The vertices below, above and on the level `c`. -/
theorem ncard_lt_add_ncard_gt_add_ncard_eq (f : V → ℝ) (c : ℝ) :
    {v | f v < c}.ncard + {v | c < f v}.ncard + {v | f v = c}.ncard = Nat.card V := by
  rw [← ncard_univ, ← ncard_union_eq _ (toFinite _) (toFinite _),
    ← ncard_union_eq _ (toFinite _) (toFinite _)]
  · congr 1
    ext v
    rcases lt_trichotomy (f v) c with h | h | h <;> simp [h]
  · rw [disjoint_left]
    rintro v (h | h) h'
    · exact (h : f v < c).ne h'
    · exact (h : c < f v).ne' h'
  · rw [disjoint_left]
    intro v h h'
    have h1 : f v < c := h
    have h2 : c < f v := h'
    exact lt_asymm h1 h2

omit [Finite V] in
/-- The cut number of a complete graph. -/
theorem cutNumber_top (f : V → ℝ) (c : ℝ) : cutNumber (⊤ : SimpleGraph V) f c =
    {v | f v < c}.ncard * {v | c < f v}.ncard + {v | f v = c}.ncard := by
  rw [cutNumber, add_comm, ← ncard_prod]
  congr 2
  ext p
  simp only [mem_ofPred_eq, SimpleGraph.top_adj, mem_prod, and_iff_right_iff_imp]
  exact fun h h' => (h.1.trans h.2).ne (by rw [h'])

theorem cutNumber_mono {H : SimpleGraph V} (h : G ≤ H) (f : V → ℝ) (c : ℝ) :
    cutNumber G f c ≤ cutNumber H f c := by
  refine Nat.add_le_add_left (ncard_le_ncard ?_ (toFinite _)) _
  exact fun p hp => ⟨h hp.1, hp.2⟩

private theorem mul_add_le {a b i : ℕ} (h : 0 < a + b) :
    a * b + i ≤ (a + b + i) / 2 * ((a + b + i + 1) / 2) := by
  have key (x y : ℕ) : x * y ≤ (x + y) / 2 * ((x + y + 1) / 2) := by
    rcases Nat.even_or_odd' (x + y) with ⟨k, hk | hk⟩
    · rw [hk, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
      zify at hk ⊢
      nlinarith [sq_nonneg ((x : ℤ) - y)]
    · rw [hk, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      rcases (by omega : x ≤ k ∨ y ≤ k) with h | h <;> zify at hk h ⊢
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℤ) ≤ k + 1 - x)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℤ) ≤ k + 1 - y)]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    refine le_trans ?_ ((key (a + i) 1).trans_eq ?_)
    · omega
    · congr 2 <;> omega
  · refine le_trans ?_ ((key (a + i) b).trans_eq ?_)
    · nlinarith
    · congr 2 <;> omega

/-- In a graph with `n` vertices a cut number is at most `⌊n / 2⌋ ⌈n / 2⌉` if not all vertices have
the given value. -/
theorem cutNumber_le_mul (G : SimpleGraph V) (h : ∃ v, f v ≠ c) :
    cutNumber G f c ≤ Nat.card V / 2 * ((Nat.card V + 1) / 2) := by
  refine (cutNumber_mono le_top f c).trans ?_
  rw [cutNumber_top, ← ncard_lt_add_ncard_gt_add_ncard_eq f c]
  refine mul_add_le ?_
  obtain ⟨v, hv⟩ := h
  rcases hv.lt_or_gt with h | h
  · exact Nat.add_pos_left ((ncard_pos (toFinite _)).2 ⟨v, h⟩) _
  · exact Nat.add_pos_right _ ((ncard_pos (toFinite _)).2 ⟨v, h⟩)

/-- Edges of a graph whose cut separates it into two connected parts: if the vertices below `c` and
those above `c` induce connected graphs and every vertex on the level has neighbors on both sides,
then these edges, together with the edges that cross the level, are bounded by all edges. -/
theorem cutNumber_add_card_le (h1 : (G.induce {v | f v < c}).Connected)
    (h2 : (G.induce {v | c < f v}).Connected)
    (h3 : ∀ v, f v = c → (∃ w, G.Adj v w ∧ f w < c) ∧ ∃ w, G.Adj v w ∧ c < f w) :
    cutNumber G f c + Nat.card V ≤ G.edgeSet.ncard + 2 := by
  classical
  have := Fintype.ofFinite V
  -- the types of the edges
  let τ (v : V) : SignType := SignType.sign (f v - c)
  have hneg (v : V) : τ v = -1 ↔ f v < c := by simp [τ, sign_eq_neg_one_iff]
  have hpos (v : V) : τ v = 1 ↔ c < f v := by simp [τ, sign_eq_one_iff]
  have hzero (v : V) : τ v = 0 ↔ f v = c := by simp [τ, sub_eq_zero]
  let E (t : Sym2 SignType) : Set (Sym2 V) := {e ∈ G.edgeSet | e.map τ = t}
  have hdis {t t' : Sym2 SignType} (h : t ≠ t') : Disjoint (E t) (E t') := by
    rw [disjoint_left]
    exact fun e h1 h2 => h (h1.2.symm.trans h2.2)
  have hsum : (E s(-1, -1)).ncard + (E s(1, 1)).ncard + (E s(-1, 1)).ncard + (E s(0, -1)).ncard +
      (E s(0, 1)).ncard ≤ G.edgeSet.ncard := by
    rw [← ncard_union_eq (hdis (by decide)), ← ncard_union_eq, ← ncard_union_eq,
      ← ncard_union_eq]
    · refine ncard_le_ncard ?_ (toFinite _)
      rintro e ((((h | h) | h) | h) | h) <;> exact h.1
    all_goals
      simp only [disjoint_union_left]
      repeat' constructor
      all_goals exact hdis (by decide)
  -- the edges of one of the two sides
  have hside {s : SignType} {A : Set V} (hA : ∀ v, v ∈ A ↔ τ v = s)
      (hc : (G.induce A).Connected) : A.ncard ≤ (E s(s, s)).ncard + 1 := by
    refine (Nat.card_coe_set_eq A ▸ hc.card_vert_le_card_edgeSet_add_one).trans ?_
    rw [Nat.card_coe_set_eq]
    refine Nat.add_le_add_right ?_ 1
    refine ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
      (Sym2.map.injective Subtype.val_injective).injOn (toFinite _)
    intro e
    induction e with
    | _ u v =>
      intro h
      exact ⟨h, by simp [(hA _).1 u.2, (hA _).1 v.2]⟩
  -- the edges at the vertices on the level
  have hlevel {s : SignType} (hs : s ≠ 0) (h : ∀ v, f v = c → ∃ w, G.Adj v w ∧ τ w = s) :
      {v | f v = c}.ncard ≤ (E s(0, s)).ncard := by
    choose! a ha using h
    refine ncard_le_ncard_of_injOn (fun v => s(v, a v)) (fun v hv => ⟨(ha v hv).1, ?_⟩) ?_
      (toFinite _)
    · simp [(hzero v).2 hv, (ha v hv).2]
    · intro v hv w hw hvw
      rcases Sym2.eq_iff.1 hvw with h | h
      · exact h.1
      · have h1 := (hzero v).2 hv
        rw [h.1, (ha w hw).2] at h1
        exact absurd h1 hs
  have hcross : {p : V × V | G.Adj p.1 p.2 ∧ f p.1 < c ∧ c < f p.2}.ncard ≤
      (E s(-1, 1)).ncard := by
    refine ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) (fun p hp => ⟨hp.1, ?_⟩) ?_ (toFinite _)
    · simp [(hneg _).2 hp.2.1, (hpos _).2 hp.2.2]
    · intro p hp q hq h
      rcases Sym2.eq_iff.1 h with h | h
      · exact Prod.ext h.1 h.2
      · have h1 := hp.2.1
        rw [h.1] at h1
        exact absurd h1 hq.2.2.not_gt
  have e1 := hside (fun v => (hneg v).symm) h1
  have e2 := hside (fun v => (hpos v).symm) h2
  have e3 := hlevel (s := -1) (by decide) fun v hv =>
    (h3 v hv).1.imp fun w hw => ⟨hw.1, (hneg w).2 hw.2⟩
  have e4 := hlevel (s := 1) (by decide) fun v hv =>
    (h3 v hv).2.imp fun w hw => ⟨hw.1, (hpos w).2 hw.2⟩
  have e5 := ncard_lt_add_ncard_gt_add_ncard_eq f c
  rw [cutNumber]
  omega

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {l : E →ₗ[ℝ] ℝ} {c : ℝ}

/-! ### The two sides of a hyperplane -/

/-- The vertices with a value larger than `c` induce a connected subgraph of the graph. -/
theorem connected_induce_gt (hP : IsPolytope P) (h : ∃ x ∈ P, c < l x) :
    ((graph P).induce {v : P.extremePoints ℝ | c < l v}).Connected := by
  obtain ⟨x, hx, hxc⟩ := h
  obtain ⟨m, hm, hmax⟩ := exists_vertex_max hP ⟨x, hx⟩ l.toContinuousLinearMap
  have hmc : c < l m := hxc.trans_le (hmax x hx)
  have : Nonempty {v : P.extremePoints ℝ | c < l v} := ⟨⟨⟨m, hm⟩, hmc⟩⟩
  -- all these vertices are joined with the given maximal vertex
  have key (v : P.extremePoints ℝ) (hv : c < l v) :
      ((graph P).induce {v : P.extremePoints ℝ | c < l v}).Reachable ⟨v, hv⟩ ⟨⟨m, hm⟩, hmc⟩ := by
    obtain ⟨w, hw, -, hwm, -, hr⟩ := exists_reachable_max hP (isFace_self P) l
      (A := {v : P.extremePoints ℝ | c < l v}) v v.2.1 hv fun u _ hu => lt_trans hv hu
    refine hr.trans ?_
    let F : Set E := {x ∈ P | ∀ y ∈ P, l y ≤ l x}
    have hF : IsFace P F := fun _ => ⟨l.toContinuousLinearMap, rfl⟩
    exact reachable_of_isFace hP hF (fun u hu => hmc.trans_le (hu.2 m hm.1))
      (show (w : E) ∈ F from ⟨w.2.1, hwm⟩) (show m ∈ F from ⟨hm.1, hmax⟩)
  exact ⟨fun u v => (key u u.2).trans (key v v.2).symm⟩

/-- The vertices with a value smaller than `c` induce a connected subgraph of the graph. -/
theorem connected_induce_lt (hP : IsPolytope P) (h : ∃ x ∈ P, l x < c) :
    ((graph P).induce {v : P.extremePoints ℝ | l v < c}).Connected := by
  have h1 := connected_induce_gt (l := -l) (c := -c) hP (by simpa using h)
  have h2 : {v : P.extremePoints ℝ | -c < (-l) v} = {v : P.extremePoints ℝ | l v < c} := by
    ext v
    simp
  rwa [h2] at h1

/-- **Neighbors above a hyperplane** (arXiv:2412.12419, Proposition 4.1). A vertex in a hyperplane
has a neighbor in the open side `{x | c < l x}` if this side contains a point of the polytope. -/
theorem exists_adj_gt (hP : IsPolytope P) (h : ∃ x ∈ P, c < l x) {v : P.extremePoints ℝ}
    (hv : l v = c) : ∃ w, (graph P).Adj v w ∧ c < l w := by
  subst hv
  obtain ⟨x, hx, hxc⟩ := h
  obtain ⟨w, hw, hlt⟩ := exists_adj_lt hP v.2 l hx hxc
  exact ⟨⟨w, hw.1⟩, graph_adj_iff_mem_neighbors.2 hw, hlt⟩

/-- **Neighbors below a hyperplane** (arXiv:2412.12419, Proposition 4.1). -/
theorem exists_adj_lt_level (hP : IsPolytope P) (h : ∃ x ∈ P, l x < c) {v : P.extremePoints ℝ}
    (hv : l v = c) : ∃ w, (graph P).Adj v w ∧ l w < c := by
  have h1 := exists_adj_gt (l := -l) (c := -c) (v := v) hP
    (by simpa only [LinearMap.neg_apply, neg_lt_neg_iff] using h) (by simp [hv])
  simpa only [LinearMap.neg_apply, neg_lt_neg_iff] using h1

omit [FiniteDimensional ℝ E] in
/-- A polytope that is not contained in a hyperplane has a vertex outside of it. -/
theorem exists_vertex_ne (hP : IsPolytope P) (h : ∃ x ∈ P, l x ≠ c) :
    ∃ v : P.extremePoints ℝ, l v ≠ c := by
  by_contra! hcon
  obtain ⟨x, hx, hxc⟩ := h
  rw [hP.convexHull_extremePoints] at hx
  exact hxc (convexHull_min (fun v hv => hcon ⟨v, hv⟩) (convex_hyperplane l.isLinear c) hx)

/-- A full-dimensional set is not contained in a hyperplane. -/
theorem exists_mem_apply_ne (hd : affineDim P = Module.finrank ℝ E) (hl : l ≠ 0) (c : ℝ) :
    ∃ x ∈ P, l x ≠ c := by
  by_contra! hcon
  apply hl
  have h1 : vectorSpan ℝ P = ⊤ := Submodule.eq_top_of_finrank_eq hd
  have h2 : vectorSpan ℝ P ≤ LinearMap.ker l := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hcon x hx, hcon y hy]
  rw [h1, top_le_iff] at h2
  exact LinearMap.ker_eq_top.1 h2

/-! ### Moving a hyperplane away from the vertices -/

/-- The cut number for a level slightly above `c`: the vertices on the level `c` are replaced by the
edges from these vertices to the vertices above. -/
theorem cutNumber_eq_of_gap {V : Type*} [Finite V] (G : SimpleGraph V) {f : V → ℝ} {c c' : ℝ}
    (hc : c < c') (h : ∀ v, f v ≤ c ∨ c' < f v) : cutNumber G f c' =
      {p : V × V | G.Adj p.1 p.2 ∧ f p.1 < c ∧ c < f p.2}.ncard +
        {p : V × V | G.Adj p.1 p.2 ∧ f p.1 = c ∧ c < f p.2}.ncard := by
  have h1 : {v | f v = c'} = ∅ := by
    ext v
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rcases h v with h | h
    · exact (h.trans_lt hc).ne
    · exact h.ne'
  rw [cutNumber, h1, ncard_empty, zero_add, ← ncard_union_eq _ (toFinite _) (toFinite _)]
  · congr 1
    ext p
    have h2 : f p.1 < c' ↔ f p.1 ≤ c := ⟨fun h' => (h _).resolve_right h'.not_gt, hc.trans_le'⟩
    have h3 : c' < f p.2 ↔ c < f p.2 := ⟨hc.trans, fun h' => (h _).resolve_left h'.not_ge⟩
    simp only [mem_ofPred_eq, mem_union, h2, h3, le_iff_lt_or_eq]
    tauto
  · rw [disjoint_left]
    exact fun p h1 h2 => h1.2.1.ne h2.2.1

/-- A level slightly above `c`. -/
theorem exists_gap {V : Type*} [Finite V] (f : V → ℝ) (c : ℝ) :
    ∃ c', c < c' ∧ ∀ v, f v ≤ c ∨ c' < f v := by
  have h : ∀ᶠ c' in nhdsWithin c (Ioi c), ∀ v, f v ≤ c ∨ c' < f v := by
    rw [Filter.eventually_all]
    intro v
    rcases le_or_gt (f v) c with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · filter_upwards [Ioo_mem_nhdsGT h] with c' hc'
      exact Or.inr hc'.2
  obtain ⟨c', h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨c', h2, h1⟩

/-- If every vertex on the level has a neighbor above, then the cut number for a level slightly
above is at least as large. -/
theorem cutNumber_le_of_gap {V : Type*} [Finite V] (G : SimpleGraph V) {f : V → ℝ} {c c' : ℝ}
    (hc : c < c') (h : ∀ v, f v ≤ c ∨ c' < f v)
    (h' : ∀ v, f v = c → ∃ w, G.Adj v w ∧ c < f w) : cutNumber G f c ≤ cutNumber G f c' := by
  rw [cutNumber_eq_of_gap G hc h, cutNumber, add_comm]
  refine Nat.add_le_add_left ?_ _
  choose! a ha using h'
  exact ncard_le_ncard_of_injOn (fun v => (v, a v)) (fun v hv => ⟨(ha v hv).1, hv, (ha v hv).2⟩)
    (fun v _ w _ hvw => (Prod.ext_iff.1 hvw).1) (toFinite _)

/-- **Sections without vertices of the polytope** (arXiv:2412.12419, Lemma 2.1). For every nonempty
section of a polytope by a hyperplane that does not contain it there is a parallel or equal
hyperplane that contains no vertex and has a section with at least as many vertices. -/
theorem exists_section_disjoint_extremePoints (hP : IsPolytope P) (h : ∃ x ∈ P, l x ≠ c)
    (hne : {x ∈ P | l x = c}.Nonempty) :
    ∃ c', {x ∈ P | l x = c'}.Nonempty ∧ (∀ v ∈ P.extremePoints ℝ, l v ≠ c') ∧
      ({x ∈ P | l x = c}.extremePoints ℝ).ncard ≤ ({x ∈ P | l x = c'}.extremePoints ℝ).ncard := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  -- it suffices to consider the case of a point above the level
  have key (l : E →ₗ[ℝ] ℝ) (c : ℝ) (h : ∃ x ∈ P, c < l x) :
      ∃ c', (∀ v ∈ P.extremePoints ℝ, l v ≠ c') ∧
        cutNumber (graph P) (fun v => l v) c ≤ cutNumber (graph P) (fun v => l v) c' := by
    obtain ⟨c', hc, hgap⟩ := exists_gap (fun v : P.extremePoints ℝ => l v) c
    refine ⟨c', fun v hv => ?_, cutNumber_le_of_gap _ hc hgap fun v hv => exists_adj_gt hP h hv⟩
    rcases hgap ⟨v, hv⟩ with h | h
    · exact (h.trans_lt hc).ne
    · exact h.ne'
  simp only [ncard_extremePoints_section hP]
  rw [nonempty_section_iff hP] at hne
  obtain ⟨x, hx, hxc⟩ := h
  rcases hxc.lt_or_gt with h | h
  · obtain ⟨c', h1, h2⟩ := key (-l) (-c) ⟨x, hx, by simpa using h⟩
    have h3 (d : ℝ) : cutNumber (graph P) (fun v => (-l) v) (-d) =
        cutNumber (graph P) (fun v => l v) d := cutNumber_neg _ _ _
    rw [h3, ← neg_neg c', h3] at h2
    refine ⟨-c', (nonempty_section_iff hP _ _).2 (hne.trans_le h2), fun v hv hvc => ?_, h2⟩
    exact h1 v hv (by simp [hvc])
  · obtain ⟨c', h1, h2⟩ := key l c ⟨x, hx, h⟩
    exact ⟨c', (nonempty_section_iff hP _ _).2 (hne.trans_le h2), h1, h2⟩

/-! ### The upper bounds -/

/-- **The upper bound for all polytopes** (arXiv:2412.12419, Theorem 2.4): a section of a polytope
with `n` vertices by a hyperplane that does not contain it has at most `⌊n / 2⌋ ⌈n / 2⌉` vertices.
The hyperplane may contain vertices of the polytope. -/
theorem ncard_extremePoints_section_le (hP : IsPolytope P) (h : ∃ x ∈ P, l x ≠ c) :
    ({x ∈ P | l x = c}.extremePoints ℝ).ncard ≤
      (P.extremePoints ℝ).ncard / 2 * (((P.extremePoints ℝ).ncard + 1) / 2) := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  rw [ncard_extremePoints_section hP, ← Nat.card_coe_set_eq]
  exact cutNumber_le_mul _ (exists_vertex_ne hP h)

/-- **The upper bound in dimension three** (arXiv:2412.12419, Theorem 2.4): a section of a polytope
of dimension three with `n` vertices by a plane that does not contain it has at most `2 (n - 2)`
vertices. The plane may contain vertices of the polytope. -/
theorem ncard_extremePoints_section_le_of_three (hP : IsPolytope P) (hd : affineDim P = 3)
    (h : ∃ x ∈ P, l x ≠ c) :
    ({x ∈ P | l x = c}.extremePoints ℝ).ncard ≤ 2 * ((P.extremePoints ℝ).ncard - 2) := by
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hn := TopComb.Polytope.affineDim_lt_ncard_extremePoints hP
    (nonempty_iff_ne_empty.2 (by rintro rfl; simp at hd))
  have hE := (isPlanarGraph_graph hP hd).ncard_edgeSet_add_six_le
    (by rw [Nat.card_coe_set_eq]; omega)
  have hsum := ncard_lt_add_ncard_gt_add_ncard_eq (fun v : P.extremePoints ℝ => l v) c
  rw [Nat.card_coe_set_eq] at hE hsum
  rw [ncard_extremePoints_section hP]
  by_cases h1 : ∃ x ∈ P, l x < c
  · by_cases h2 : ∃ x ∈ P, c < l x
    · have := cutNumber_add_card_le (connected_induce_lt hP h1) (connected_induce_gt hP h2)
        fun v hv => ⟨exists_adj_lt_level hP h1 hv, exists_adj_gt hP h2 hv⟩
      rw [Nat.card_coe_set_eq] at this
      omega
    · push Not at h2
      have h3 : {p : P.extremePoints ℝ × P.extremePoints ℝ |
          (graph P).Adj p.1 p.2 ∧ l p.1 < c ∧ c < l p.2} = ∅ := by
        ext p
        simpa using fun _ _ => h2 p.2 p.2.2.1
      obtain ⟨v, hv⟩ := exists_vertex_ne hP h
      have h4 : 0 < {v : P.extremePoints ℝ | l v < c}.ncard :=
        (ncard_pos (toFinite _)).2 ⟨v, lt_of_le_of_ne (h2 v v.2.1) hv⟩
      rw [cutNumber, h3, ncard_empty]
      omega
  · push Not at h1
    have h3 : {p : P.extremePoints ℝ × P.extremePoints ℝ |
        (graph P).Adj p.1 p.2 ∧ l p.1 < c ∧ c < l p.2} = ∅ := by
      ext p
      simpa using fun _ h => absurd h (h1 p.1 p.1.2.1).not_gt
    obtain ⟨v, hv⟩ := exists_vertex_ne hP h
    have h4 : 0 < {v : P.extremePoints ℝ | c < l v}.ncard :=
      (ncard_pos (toFinite _)).2 ⟨v, lt_of_le_of_ne (h1 v v.2.1) (Ne.symm hv)⟩
    rw [cutNumber, h3, ncard_empty]
    omega

end TopComb.HyperplaneSections
