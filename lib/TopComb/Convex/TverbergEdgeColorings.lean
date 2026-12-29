module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TopComb.Convex.DivisiblePoints

/-!
# Edge colorings of regular graphs and Tverberg partitions

To an edge `uv` of a finite graph `G` with vertex set `V` belongs the point `e_u + e_v` of `ℝ^V`.

* `TopComb.edgeVectors G`: the set of these points.
* `TopComb.exists_isDivisiblePoint_edgeVectors_iff`: if `G` is `r`-regular, then this set has `r`
  disjoint subsets whose convex hulls have a common point if and only if the edges of some connected
  component of `G` can be colored with `r` colors such that edges with a common end have different
  colors.
* `TopComb.exists_isDivisiblePoint_edgeVectors_iff_colorable`: **a connected `r`-regular graph has
  an edge coloring with `r` colors if and only if the points of its edges have a Tverberg partition
  into `r` parts**.

If the edges of a component `C` are colored, then every vertex of `C` belongs to exactly one edge of
each color, and the centers of gravity of the color classes agree. Conversely, let `x` be a common
point of the convex hulls of `r` disjoint sets of edges. Every vertex `v` with `x_v > 0` belongs to
an edge of each of the sets, and the other end of this edge has the same property. As `v` has degree
`r`, all edges at `v` occur, each in a different set.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 8.3.
* G. Kalai, *Combinatorics with a geometric flavor: some examples*, in: Visions in Mathematics
  Towards 2000 (GAFA, special volume), part II, Birkhäuser, Basel, 2001, 742–792.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

open scoped Classical in
/-- The point `e_u + e_v` of `ℝ^V` that belongs to the pair `uv`. -/
def edgeVector (e : Sym2 V) : V → ℝ := fun v => if v ∈ e then 1 else 0

omit [Fintype V] in
theorem edgeVector_injective : Function.Injective (edgeVector (V := V)) := fun e e' h => by
  classical
  refine Sym2.ext fun v => ?_
  have h1 := congrFun h v
  simp only [edgeVector] at h1
  split_ifs at h1 with h2 h3 h3
  all_goals simp_all

open scoped Classical in
/-- The set of the points `e_u + e_v ∈ ℝ^V` for the edges `uv` of the finite graph `G`. -/
def edgeVectors (G : SimpleGraph V) : Finset (V → ℝ) := G.edgeFinset.image edgeVector

theorem mem_edgeVectors {y : V → ℝ} : y ∈ edgeVectors G ↔ ∃ e ∈ G.edgeSet, edgeVector e = y := by
  classical
  simp [edgeVectors]

/-- From a Tverberg partition of the edges to an edge coloring of a component. -/
theorem IsDivisiblePoint.exists_edgeColoring [DecidableRel G.Adj] (hr : 1 ≤ r)
    (hG : G.IsRegularOfDegree r) {x : V → ℝ} (h : IsDivisiblePoint r (edgeVectors G) x) :
    ∃ (C : G.ConnectedComponent) (c : Sym2 V → Fin r), ∀ v ∈ C.supp, ∀ w w', G.Adj v w →
      G.Adj v w' → w ≠ w' → c s(v, w) ≠ c s(v, w') := by
  classical
  obtain ⟨A, hA, hdisj, hx⟩ := h
  have hev : ∀ (e : Sym2 V) (v : V), 0 ≤ edgeVector e v := fun e v => by
    simp only [edgeVector]
    split_ifs <;> simp
  -- a vertex in the support of `x` lies on an edge of every part, with both ends in the support
  have key : ∀ v, 0 < x v → ∀ k, ∃ w, G.Adj v w ∧ edgeVector s(v, w) ∈ A k ∧ 0 < x w := by
    intro v hv k
    obtain ⟨c, hc0, -, hcx⟩ := Finset.mem_convexHull'.1 (hx k)
    have hsum : ∀ u, x u = ∑ y ∈ A k, c y * y u := fun u => by
      rw [← hcx, Finset.sum_apply]
      rfl
    have hnn : ∀ y ∈ A k, ∀ u, 0 ≤ c y * y u := fun y hy u => by
      obtain ⟨e, -, rfl⟩ := mem_edgeVectors.1 (hA k hy)
      exact mul_nonneg (hc0 _ hy) (hev e u)
    obtain ⟨y, hy, hyv⟩ : ∃ y ∈ A k, 0 < c y * y v := by
      by_contra! h
      exact absurd (hsum v ▸ sum_nonpos h) (not_le.2 hv)
    obtain ⟨e, he, rfl⟩ := mem_edgeVectors.1 (hA k hy)
    have hve : v ∈ e := by
      by_contra hve
      simp [edgeVector, hve] at hyv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    refine ⟨w, he, hy, ?_⟩
    rw [hsum w]
    refine lt_of_lt_of_le ?_ (single_le_sum (fun y hy => hnn y hy w) hy)
    simpa [edgeVector] using hyv
  obtain ⟨v₀, hv₀⟩ : ∃ v, 0 < x v := by
    obtain ⟨c, hc0, hc1, hcx⟩ := Finset.mem_convexHull'.1 (hx ⟨0, hr⟩)
    obtain ⟨y, hy, hcy⟩ : ∃ y ∈ A ⟨0, hr⟩, 0 < c y := by
      by_contra! h
      have := sum_nonpos h
      rw [hc1] at this
      linarith
    obtain ⟨e, -, rfl⟩ := mem_edgeVectors.1 (hA _ hy)
    induction e using Sym2.ind with
    | _ u w =>
    refine ⟨u, ?_⟩
    rw [← hcx, Finset.sum_apply]
    refine lt_of_lt_of_le ?_ (single_le_sum (fun y hy => ?_) hy)
    · simpa [edgeVector] using hcy
    · obtain ⟨e, -, rfl⟩ := mem_edgeVectors.1 (hA _ hy)
      exact mul_nonneg (hc0 _ hy) (hev e u)
  choose! f hf hfA hfx using key
  have hpart : ∀ {y : V → ℝ} {k l : Fin r}, y ∈ A k → y ∈ A l → k = l := fun {y k l} hk hl => by
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj k l hne) hk hl
  -- every neighbor of such a vertex occurs
  have hsurj : ∀ v, 0 < x v → ∀ w, G.Adj v w → ∃ k, f v k = w := by
    intro v hv w hw
    have hinj : Function.Injective (f v) := fun k l hkl =>
      hpart (hfA v hv k) (hkl ▸ hfA v hv l)
    have h1 : univ.image (f v) = G.neighborFinset v := by
      refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨k, -, rfl⟩ := mem_image.1 hw
        exact (G.mem_neighborFinset v _).2 (hf v hv k)
      · rw [card_image_of_injective _ hinj, G.card_neighborFinset_eq_degree, hG v, card_univ,
          Fintype.card_fin]
    obtain ⟨k, -, hk⟩ := mem_image.1 (h1 ▸ (G.mem_neighborFinset v w).2 hw)
    exact ⟨k, hk⟩
  let c : Sym2 V → Fin r := fun e =>
    if h : ∃ k, edgeVector e ∈ A k then h.choose else ⟨0, hr⟩
  have hc : ∀ {e : Sym2 V} {k}, edgeVector e ∈ A k → c e = k := fun {e k} hk => by
    have h : ∃ k, edgeVector e ∈ A k := ⟨k, hk⟩
    simp only [c, dite_eq_left h]
    exact hpart h.choose_spec hk
  have hreach : ∀ v, G.Reachable v₀ v → 0 < x v := by
    rintro v ⟨p⟩
    induction p with
    | nil => exact hv₀
    | cons hadj p ih =>
      obtain ⟨k, rfl⟩ := hsurj _ hv₀ _ hadj
      exact ih (hfx _ hv₀ k)
  refine ⟨G.connectedComponentMk v₀, c, fun v hv w w' hw hw' hne => ?_⟩
  have hxv : 0 < x v := hreach v (SimpleGraph.ConnectedComponent.exact hv).symm
  obtain ⟨k, rfl⟩ := hsurj v hxv w hw
  obtain ⟨l, rfl⟩ := hsurj v hxv w' hw'
  rw [hc (hfA v hxv k), hc (hfA v hxv l)]
  rintro rfl
  exact hne rfl

/-- From an edge coloring of a component to a Tverberg partition of the edges. -/
theorem exists_isDivisiblePoint_of_edgeColoring [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree r) (C : G.ConnectedComponent) (c : Sym2 V → Fin r)
    (hc : ∀ v ∈ C.supp, ∀ w w', G.Adj v w → G.Adj v w' → w ≠ w' → c s(v, w) ≠ c s(v, w')) :
    ∃ x, IsDivisiblePoint r (edgeVectors G) x := by
  classical
  -- the edges of the component with color `k`
  let F : Fin r → Finset (Sym2 V) := fun k => {e ∈ G.edgeFinset | (∃ v ∈ e, v ∈ C.supp) ∧ c e = k}
  have hsupp : ∀ {v w}, G.Adj v w → (v ∈ C.supp ↔ w ∈ C.supp) := fun {v w} h => by
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]
  -- every vertex of the component belongs to exactly one of them
  have hone : ∀ k v, ∑ e ∈ F k, edgeVector e v = if v ∈ C.supp then 1 else 0 := by
    intro k v
    split_ifs with hv
    · have h1 : (G.neighborFinset v).image (fun w => c s(v, w)) = univ := by
        refine eq_of_subset_of_card_le (subset_univ _) ?_
        rw [card_image_of_injOn fun w hw w' hw' h => ?_, G.card_neighborFinset_eq_degree, hG v,
          card_univ, Fintype.card_fin]
        by_contra hne
        exact hc v hv w w' (by simpa using hw) (by simpa using hw') hne h
      obtain ⟨w, hw, hwk⟩ := mem_image.1 (h1 ▸ mem_univ k)
      rw [G.mem_neighborFinset] at hw
      rw [sum_eq_single s(v, w)]
      · simp [edgeVector]
      · intro e he hne
        simp only [F, mem_filter, SimpleGraph.mem_edgeFinset] at he
        simp only [edgeVector, ite_eq_right_iff, one_ne_zero, imp_false]
        intro hve
        obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.1 hve
        refine hc v hv w' w he.1 hw (fun h => hne (h ▸ rfl)) (he.2.2.trans hwk.symm)
      · intro h
        exact (h (mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 hw,
          ⟨v, Sym2.mem_mk_left v w, hv⟩, hwk⟩)).elim
    · refine sum_eq_zero fun e he => ?_
      simp only [F, mem_filter, SimpleGraph.mem_edgeFinset] at he
      simp only [edgeVector, ite_eq_right_iff, one_ne_zero, imp_false]
      intro hve
      obtain ⟨hadj, ⟨u, hu, huC⟩, -⟩ := he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact hv huC
      · exact hv ((hsupp hadj).2 huC)
  -- the color classes have the same size
  have htwo : ∀ k, 2 * (#(F k) : ℝ) = #{v | v ∈ C.supp} := by
    intro k
    have h1 : ∑ v, ∑ e ∈ F k, edgeVector e v = #{v | v ∈ C.supp} := by
      rw [sum_congr rfl fun v _ => hone k v]
      simp
    rw [← h1, sum_comm, sum_congr rfl fun e he => ?_, sum_const, nsmul_eq_mul, mul_comm]
    simp only [F, mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u w =>
    have hne : u ≠ w := G.ne_of_adj he.1
    have h2 : ({v | v ∈ s(u, w)} : Finset V) = {u, w} := by
      ext v
      simp
    simp only [edgeVector, sum_boole, h2, card_pair hne]
    norm_num
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have hpos : (0 : ℝ) < #{v | v ∈ C.supp} := by
    exact_mod_cast card_pos.2 ⟨v₀, mem_filter.2 ⟨mem_univ _, hv₀⟩⟩
  refine ⟨fun v => (if v ∈ C.supp then 1 else 0) * (2 / #{v | v ∈ C.supp}),
    fun k => (F k).image edgeVector, fun k y hy => ?_,
    fun k l hkl => ?_, fun k => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hy
    exact mem_edgeVectors.2 ⟨e, SimpleGraph.mem_edgeFinset.1 (mem_filter.1 he).1, rfl⟩
  · refine (disjoint_image edgeVector_injective).2 (Finset.disjoint_left.2 fun e he he' => hkl ?_)
    exact (mem_filter.1 he).2.2.symm.trans (mem_filter.1 he').2.2
  · have hk : (0 : ℝ) < #(F k) := by
      have := htwo k
      linarith
    have h1 : (fun v => (if v ∈ C.supp then 1 else 0) * (2 / (#{v | v ∈ C.supp} : ℝ))) =
        ∑ e ∈ F k, (#(F k) : ℝ)⁻¹ • edgeVector e := by
      funext v
      rw [← smul_sum, Pi.smul_apply, Finset.sum_apply, hone, smul_eq_mul, ← htwo k, mul_comm]
      congr 1
      field_simp
    rw [h1]
    refine (convex_convexHull ℝ _).sum_mem (fun e _ => inv_nonneg.2 hk.le) ?_ fun e he =>
      subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ he))
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']

/-- **Edge colorings and Tverberg partitions.** Let `G` be a finite `r`-regular graph, `r ≥ 1`. The
points `e_u + e_v` of the edges `uv` have a Tverberg partition into `r` parts if and only if the
edges of some connected component of `G` can be colored with `r` colors such that edges with a
common end have different colors. -/
theorem exists_isDivisiblePoint_edgeVectors_iff [DecidableRel G.Adj] (hr : 1 ≤ r)
    (hG : G.IsRegularOfDegree r) : (∃ x, IsDivisiblePoint r (edgeVectors G) x) ↔
      ∃ (C : G.ConnectedComponent) (c : Sym2 V → Fin r), ∀ v ∈ C.supp, ∀ w w', G.Adj v w →
        G.Adj v w' → w ≠ w' → c s(v, w) ≠ c s(v, w') :=
  ⟨fun ⟨_, h⟩ => h.exists_edgeColoring hr hG,
    fun ⟨C, c, hc⟩ => exists_isDivisiblePoint_of_edgeColoring hG C c hc⟩

omit [Fintype V] in
/-- Colorings of the vertices of the line graph, as functions on the pairs of vertices. -/
theorem colorable_lineGraph_iff (hr : 1 ≤ r) : G.lineGraph.Colorable r ↔
    ∃ c : Sym2 V → Fin r, ∀ v w w', G.Adj v w → G.Adj v w' → w ≠ w' →
      c s(v, w) ≠ c s(v, w') := by
  classical
  constructor
  · rintro ⟨C⟩
    refine ⟨fun e => if h : e ∈ G.edgeSet then C ⟨e, h⟩ else ⟨0, hr⟩, fun v w w' hw hw' hne => ?_⟩
    have h1 : s(v, w) ∈ G.edgeSet := hw
    have h2 : s(v, w') ∈ G.edgeSet := hw'
    beta_reduce
    rw [dite_eq_left h1, dite_eq_left h2]
    refine C.valid ⟨fun h => hne ?_, v, Sym2.mem_mk_left v w, Sym2.mem_mk_left v w'⟩
    exact Sym2.congr_right.1 (congrArg Subtype.val h)
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun e => c e) fun {e e'} h => ?_⟩
    obtain ⟨e, he⟩ := e
    obtain ⟨e', he'⟩ := e'
    obtain ⟨hne, v, hv, hv'⟩ := h
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.1 hv'
    exact hc v w w' he he' fun h => hne (by subst h; rfl)

/-- **Edge colorings and Tverberg partitions of connected graphs.** The edges of a connected finite
`r`-regular graph `G`, `r ≥ 1`, can be colored with `r` colors such that edges with a common end
have different colors if and only if the points `e_u + e_v ∈ ℝ^V` of the edges `uv` have a Tverberg
partition into `r` parts. Edge colorings are colorings of the vertices of the line graph. -/
theorem exists_isDivisiblePoint_edgeVectors_iff_colorable [DecidableRel G.Adj] (hr : 1 ≤ r)
    (hG : G.IsRegularOfDegree r) (hconn : G.Connected) :
    (∃ x, IsDivisiblePoint r (edgeVectors G) x) ↔ G.lineGraph.Colorable r := by
  rw [exists_isDivisiblePoint_edgeVectors_iff hr hG, colorable_lineGraph_iff hr]
  constructor
  · rintro ⟨C, c, hc⟩
    refine ⟨c, fun v => hc v ?_⟩
    obtain ⟨u, hu⟩ := C.nonempty_supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    rw [← hu]
    exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected v u)
  · rintro ⟨c, hc⟩
    obtain ⟨v⟩ := hconn.nonempty
    exact ⟨G.connectedComponentMk v, c, fun v _ => hc v⟩

end TopComb
