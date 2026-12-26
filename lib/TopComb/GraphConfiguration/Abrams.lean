module

public import TopComb.GraphConfiguration.Discretized
public import TopComb.GraphConfiguration.StratifyingPoset

/-!
# Abrams's theorem on configuration spaces of graphs

Let the edge `e` of a finite graph `Γ` be divided into `l e` equal parts. If `l e ≥ n + 1` for every
edge, then the inclusion of the discretized configuration space of `n` points into the
configuration space of `n` points on `|Γ|` is a homotopy equivalence.

The proof uses the cover of the configuration space by the stars of the patterns. For every pattern
the star and its intersection with the discretized configuration space are contractible: the resting
points are moved to their vertices; then the other points are moved along straight lines to given
positions, all at the same time in the star, and one after the other, beginning with the last point
on every edge, in the discretized configuration space.

## Main results

* `TopComb.Multigraph.exists_homotopyEquiv_discretized_sparse`: for `l e ≥ 2`, the inclusion of the
  discretized configuration space into the space of the configurations with less than `l e` points
  on every open edge `e` is a homotopy equivalence.
* `TopComb.Multigraph.exists_homotopyEquiv_discretized`: **Abrams's theorem** for `l e ≥ n + 1`.
* `TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_pattern`: **a finite model.** The space of
  `n` ordered points on a finite graph is homotopy equivalent to the order complex of the poset of
  patterns.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
* J. H. Kim, K. H. Ko, H. W. Park, *Graph braid groups and right-angled Artin groups*,
  arXiv:0805.0082.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti.AbstractSimplicialComplex TopComb.InverseBundle
open scoped ContinuousMap

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

theorem endDist_affine (l : ℕ) (b : Bool) (w s t : ℝ) :
    endDist l b ((1 - w) * s + w * t) = (1 - w) * endDist l b s + w * endDist l b t := by
  cases b <;> (simp only [endDist]; ring)

/-- Points that are moved one after the other stay in disjoint cells. -/
theorem ceil_lt_floor_of_sequential {a a' b b' w w' : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hw' : w' ∈ Icc (0 : ℝ) 1) (ha : ⌈a⌉ < ⌊a'⌋) (hb : ⌈b⌉ < ⌊b'⌋) (h : (⌊a'⌋ : ℝ) ≤ b')
    (h' : w = 0 ∨ w' = 1) :
    ⌈(1 - w) * a + w * b⌉ < ⌊(1 - w') * a' + w' * b'⌋ := by
  rcases h' with rfl | rfl
  · rw [sub_zero, one_mul, zero_mul, add_zero]
    refine ha.trans_le (Int.le_floor.2 ?_)
    nlinarith [Int.floor_le a', hw'.1, hw'.2]
  · rw [sub_self, zero_mul, zero_add, one_mul]
    have h1 : ⌈(1 - w) * a + w * b⌉ ≤ max ⌈a⌉ ⌈b⌉ := by
      refine Int.ceil_le.2 ?_
      have h2 : a ≤ (max ⌈a⌉ ⌈b⌉ : ℤ) :=
        (Int.le_ceil a).trans (by exact_mod_cast le_max_left _ _)
      have h3 : b ≤ (max ⌈a⌉ ⌈b⌉ : ℤ) :=
        (Int.le_ceil b).trans (by exact_mod_cast le_max_right _ _)
      nlinarith [hw.1, hw.2]
    exact h1.trans_lt (max_lt (ha.trans_le (Int.le_floor.2 h)) hb)

namespace Pattern

variable {n : ℕ}

/-- The number of the points on the same edge behind a given point. -/
def right (p : Γ.Pattern n) (i : Fin n) : ℕ := {j | p.lt i j}.ncard

/-- The number of the points on an edge. -/
def edgeCount (p : Γ.Pattern n) (e : E) : ℕ := {i | (p.place i).edge? = some e}.ncard

theorem ne_of_lt (p : Γ.Pattern n) {i j : Fin n} (h : p.lt i j) : i ≠ j := fun h' =>
  p.irrefl i (h' ▸ h)

theorem edge?_of_lt (p : Γ.Pattern n) {i j : Fin n} {e : E} (h : p.lt i j)
    (hi : (p.place i).edge? = some e) : (p.place j).edge? = some e := by
  obtain ⟨e', h1, h2⟩ := p.exists_edge i j h
  exact h2.trans (h1.symm.trans hi)

theorem edge?_of_lt' (p : Γ.Pattern n) {i j : Fin n} {e : E} (h : p.lt i j)
    (hj : (p.place j).edge? = some e) : (p.place i).edge? = some e := by
  obtain ⟨e', h1, h2⟩ := p.exists_edge i j h
  exact h1.trans (h2.symm.trans hj)

theorem right_lt_right (p : Γ.Pattern n) {i j : Fin n} (h : p.lt i j) : p.right j < p.right i :=
  ncard_lt_ncard (ssubset_iff_of_subset (fun _ hk => p.trans i j _ h hk) |>.2
    ⟨j, h, p.irrefl j⟩) (toFinite _)

theorem right_lt_edgeCount (p : Γ.Pattern n) {i : Fin n} {e : E}
    (h : (p.place i).edge? = some e) : p.right i < p.edgeCount e :=
  ncard_lt_ncard (ssubset_iff_of_subset (fun _ hk => p.edge?_of_lt hk h) |>.2
    ⟨i, h, p.irrefl i⟩) (toFinite _)

theorem right_lt (p : Γ.Pattern n) (i : Fin n) : p.right i < n := by
  have h : p.right i < (univ : Set (Fin n)).ncard :=
    ncard_lt_ncard (ssubset_iff_of_subset (subset_univ _) |>.2 ⟨i, mem_univ i, p.irrefl i⟩)
      (toFinite _)
  simpa [ncard_univ] using h

/-- The position to which a point is moved: the middle of the first or last cell for a moving point,
and the last free vertices of the subdivision for the points in the middle of an edge. -/
def target (l : E → ℕ) (p : Γ.Pattern n) (i : Fin n) : ℝ :=
  match p.place i with
  | .rest _ => 0
  | .move e false => 1 / 2 / l e
  | .move e true => 1 - 1 / 2 / l e
  | .mid e => ((l e : ℤ) - 1 - p.right i : ℤ) / l e

section Target

variable {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p : Γ.Pattern n}
include hl

theorem mul_target_of_mid {i : Fin n} {e : E} (h : p.place i = .mid e) :
    l e * p.target l i = ((l e : ℤ) - 1 - p.right i : ℤ) := by
  have h0 : (l e : ℝ) ≠ 0 := by
    have := hl e
    positivity
  rw [target, h]
  exact mul_div_cancel₀ _ h0

theorem mul_target_of_move {i : Fin n} {e : E} {b : Bool} (h : p.place i = .move e b) :
    endDist (l e) b (p.target l i) = 1 / 2 := by
  have h0 : (l e : ℝ) ≠ 0 := by
    have := hl e
    positivity
  rw [target, h]
  cases b
  · exact mul_div_cancel₀ _ h0
  · simp only [endDist, sub_sub_cancel]
    exact mul_div_cancel₀ _ h0

variable (hp : ∀ e, p.edgeCount e < l e)
include hp

/-- The target is close to an end only for points that move at this end. -/
theorem place_of_endDist_target_lt {i : Fin n} {e : E} (he : (p.place i).edge? = some e) {b : Bool}
    (h : endDist (l e) b (p.target l i) < 1) : p.place i = .move e b := by
  have h2 : (2 : ℝ) ≤ l e := by exact_mod_cast hl e
  cases h' : p.place i with
  | rest v => rw [h'] at he; cases he
  | move e' c =>
    rw [h'] at he
    cases he
    have h1 := mul_target_of_move hl h'
    have h3 := endDist_add_endDist_not (l e) c (p.target l i)
    obtain rfl | rfl : b = c ∨ b = !c := by cases b <;> cases c <;> simp
    · rfl
    · linarith
  | mid e' =>
    have h5 := p.right_lt_edgeCount he
    rw [h'] at he
    cases he
    have h1 := mul_target_of_mid hl h'
    have h4 := hp e
    have h6 : (p.right i : ℝ) + 2 ≤ l e := by exact_mod_cast (by omega : p.right i + 2 ≤ l e)
    push_cast at h1
    cases b <;>
      (simp only [endDist, mul_sub, h1] at h; linarith [Nat.cast_nonneg (α := ℝ) (p.right i)])

theorem target_mem {i : Fin n} {e : E} (he : (p.place i).edge? = some e) :
    p.target l i ∈ Ioo (0 : ℝ) 1 := by
  have h2 : (2 : ℝ) ≤ l e := by exact_mod_cast hl e
  have key : ∀ b, 0 < endDist (l e) b (p.target l i) := fun b => by
    by_cases h : endDist (l e) b (p.target l i) < 1
    · rw [mul_target_of_move hl (place_of_endDist_target_lt hl hp he h)]
      norm_num
    · linarith
  have h0 := key false
  have h1 := key true
  simp only [endDist] at h0 h1
  have h3 : (0 : ℝ) < l e := by linarith
  exact ⟨(mul_pos_iff_of_pos_left h3).1 h0, sub_pos.1 ((mul_pos_iff_of_pos_left h3).1 h1)⟩

/-- The targets lie in disjoint cells. -/
theorem ceil_target_lt_floor {i j : Fin n} {e : E} (he : (p.place i).edge? = some e)
    (h : p.lt i j) : ⌈l e * p.target l i⌉ < ⌊l e * p.target l j⌋ := by
  have he' := p.edge?_of_lt h he
  have hij := p.ne_of_lt h
  have hr := p.right_lt_right h
  have hc := p.right_lt_edgeCount he
  have hpe := hp e
  have hfloor : ∀ z : ℤ, ⌊(z : ℝ)⌋ = z := Int.floor_intCast
  have hceil : ∀ z : ℤ, ⌈(z : ℝ)⌉ = z := Int.ceil_intCast
  cases hi : p.place i with
  | rest v => rw [hi] at he; cases he
  | move e₁ b =>
    rw [hi] at he
    cases he
    cases b
    · have h1 : (l e : ℝ) * p.target l i = 1 / 2 := mul_target_of_move hl hi
      have h2 : ⌈(l e : ℝ) * p.target l i⌉ = 1 := by
        rw [h1, Int.ceil_eq_iff]
        norm_num
      rw [h2]
      cases hj : p.place j with
      | rest v => rw [hj] at he'; cases he'
      | move e₂ c =>
        rw [hj] at he'
        cases he'
        cases c
        · exact absurd (p.occ_inj i j _ (by rw [hi]; rfl) (by rw [hj]; rfl)) hij
        · have h3 : (l e : ℝ) * (1 - p.target l j) = 1 / 2 := mul_target_of_move hl hj
          have h4 : (l e : ℝ) * p.target l j = l e - 1 / 2 := by linarith
          have h5 : (3 : ℝ) ≤ l e := by exact_mod_cast (by omega : 3 ≤ l e)
          rw [h4, ← Int.add_one_le_iff, Int.le_floor]
          push_cast
          linarith
      | mid e₂ =>
        rw [hj] at he'
        cases he'
        rw [mul_target_of_mid hl hj, hfloor]
        omega
    · exact absurd h (p.asymm (p.last i j e hi he' hij.symm))
  | mid e₁ =>
    rw [hi] at he
    cases he
    rw [mul_target_of_mid hl hi, hceil]
    cases hj : p.place j with
    | rest v => rw [hj] at he'; cases he'
    | move e₂ c =>
      rw [hj] at he'
      cases he'
      cases c
      · exact absurd h (p.asymm (p.first j i e hj (by rw [hi]; rfl) hij))
      · have h3 : (l e : ℝ) * (1 - p.target l j) = 1 / 2 := mul_target_of_move hl hj
        have h4 : (l e : ℝ) * p.target l j = l e - 1 / 2 := by linarith
        have h5 : ((l e : ℤ) - 1 : ℤ) ≤ ⌊(l e : ℝ) * p.target l j⌋ := by
          rw [h4, Int.le_floor]
          push_cast
          linarith
        omega
    | mid e₂ =>
      rw [hj] at he'
      cases he'
      rw [mul_target_of_mid hl hj, hfloor]
      omega

end Target

/-- A configuration with all resting points at their vertices has exactly the points on the open
edge `e` whose place is on this edge. -/
theorem mem_openEdge_iff {l : E → ℕ} {p : Γ.Pattern n} {z : Fin n → Γ.Realization}
    (h1 : ∀ i v, p.place i = .rest v → z i = vertex v) (h2 : ∀ i, z i ∈ Γ.region l (p.place i))
    {i : Fin n} {e : E} : z i ∈ Γ.openEdge e ↔ (p.place i).edge? = some e := by
  refine ⟨fun h => ?_, fun h => mem_openEdge_of_mem_region h (h2 i)⟩
  rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e', he⟩
  · rw [h1 i v hv] at h
    exact absurd h (vertex_notMem_openEdge v e)
  · rw [he, openEdge_disjoint h (mem_openEdge_of_mem_region he (h2 i))]

/-- A criterion for configurations with all resting points at their vertices. -/
theorem mem_discretized_inter_star {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p : Γ.Pattern n}
    {z : Fin n → Γ.Realization} (h1 : ∀ i v, p.place i = .rest v → z i = vertex v)
    (h2 : ∀ i, z i ∈ Γ.region l (p.place i))
    (h3 : ∀ i j e, (p.place i).edge? = some e → p.lt i j →
      ⌈l e * coord e (z i)⌉ < ⌊l e * coord e (z j)⌋)
    (h4 : ∀ i j, i ≠ j → ∀ v, ¬(vertexDist l v (z i) < 1 ∧ vertexDist l v (z j) < 1)) :
    z ∈ Γ.discretized l n ∩ p.star l := by
  have hl1 : ∀ e, 1 ≤ l e := fun e => one_le_two.trans (hl e)
  refine ⟨fun i j hij => (disjoint_closedCell_iff hl1).2 ⟨h4 i j hij, fun e hi hj => ?_⟩, h2,
    fun i v hv j hj => ?_, fun i j e he hij => ?_⟩
  · have hi' := (mem_openEdge_iff h1 h2).1 hi
    have hj' := (mem_openEdge_iff h1 h2).1 hj
    exact (p.total i j e hi' hj' hij).imp (h3 i j e hi') (h3 j i e hj')
  · have h5 := vertexDist_lt_of_occ hv (h2 i)
    exact h5.trans_le (not_lt.1 fun h6 => h4 i j (Ne.symm hj) v ⟨h5, h6⟩)
  · have h5 := h3 i j e he hij
    by_contra! h6
    have h7 : (l e : ℝ) * coord e (z j) ≤ l e * coord e (z i) :=
      mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
    have h8 := Int.floor_le_floor h7
    have h9 := Int.floor_le_ceil ((l e : ℝ) * coord e (z i))
    omega

/-- The configuration of the targets. -/
def centre (l : E → ℕ) (p : Γ.Pattern n) (i : Fin n) : Γ.Realization :=
  match p.place i with
  | .rest v => vertex v
  | .move e _ => Γ.char e (p.target l i)
  | .mid e => Γ.char e (p.target l i)

theorem centre_of_edge {l : E → ℕ} {p : Γ.Pattern n} {i : Fin n} {e : E}
    (h : (p.place i).edge? = some e) : p.centre l i = Γ.char e (p.target l i) := by
  unfold centre
  cases h' : p.place i with
  | rest v => rw [h'] at h; cases h
  | move e b => rw [h'] at h; cases h; rfl
  | mid e => rw [h'] at h; cases h; rfl

/-- If there is room for the points on all edges, then the star of a pattern contains a
configuration in the discretized configuration space. -/
theorem centre_mem {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p : Γ.Pattern n}
    (hp : ∀ e, p.edgeCount e < l e) : p.centre l ∈ Γ.discretized l n ∩ p.star l := by
  have h1 : ∀ i v, p.place i = .rest v → p.centre l i = vertex v := fun i v h => by
    rw [centre, h]
  have hc : ∀ {i e}, (p.place i).edge? = some e → coord e (p.centre l i) = p.target l i :=
    fun he => by rw [centre_of_edge he, coord_char (target_mem hl hp he)]
  have hm : ∀ {i e}, (p.place i).edge? = some e → p.centre l i ∈ Γ.openEdge e := fun he => by
    rw [centre_of_edge he]
    exact char_mem_openEdge (target_mem hl hp he)
  have hocc : ∀ i v, vertexDist l v (p.centre l i) < 1 → (p.place i).occ Γ = some v := by
    intro i v h
    rcases p.rest_or_edge i with ⟨u, hu⟩ | ⟨e, he⟩
    · rw [h1 i u hu] at h
      by_cases huv : u = v
      · rw [hu, huv]; rfl
      · exact absurd h (vertexDist_vertex_of_ne l huv).not_lt
    · obtain ⟨b, rfl, hb⟩ := (vertexDist_lt_iff (hm he) le_rfl).1 h
      rw [hc he] at hb
      rw [place_of_endDist_target_lt hl hp he hb]
      rfl
  refine mem_discretized_inter_star hl h1 (fun i => ?_) (fun i j e he hij => ?_)
    fun i j hij v h => hij (p.occ_inj i j v (hocc i v h.1) (hocc j v h.2))
  · cases h : p.place i with
    | rest v =>
      rw [h1 i v h]
      change vertexDist l v (vertex v) < 1
      rw [vertexDist_self]
      exact one_pos
    | move e b =>
      have he : (p.place i).edge? = some e := by rw [h]; rfl
      refine ⟨hm he, ?_⟩
      rw [hc he, mul_target_of_move hl h]
      norm_num
    | mid e => exact hm (by rw [h]; rfl)
  · rw [hc he, hc (p.edge?_of_lt hij he)]
    exact ceil_target_lt_floor hl hp he hij

section Slide

variable {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p : Γ.Pattern n} (hp : ∀ e, p.edgeCount e < l e)
  {x : Fin n → Γ.Realization} (hx : ∀ i, x i ∈ Γ.region l (p.place i)) {w : Fin n → ℝ}
  (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
include hl hp hx hw

theorem slide_param_mem {i : Fin n} {e : E} (he : (p.place i).edge? = some e) :
    (1 - w i) * coord e (x i) + w i * p.target l i ∈ Ioo (0 : ℝ) 1 :=
  (convex_Ioo (0 : ℝ) 1) (coord_mem (mem_openEdge_of_mem_region he (hx i))) (target_mem hl hp he)
    (sub_nonneg.2 (hw i).2) (hw i).1 (by ring)

theorem coord_slide {i : Fin n} {e : E} (he : (p.place i).edge? = some e) :
    coord e (p.slide (p.target l) w x i) = (1 - w i) * coord e (x i) + w i * p.target l i := by
  rw [slide_of_edge he, coord_char (slide_param_mem hl hp hx hw he)]

theorem slide_mem_openEdge {i : Fin n} {e : E} (he : (p.place i).edge? = some e) :
    p.slide (p.target l) w x i ∈ Γ.openEdge e := by
  rw [slide_of_edge he]
  exact char_mem_openEdge (slide_param_mem hl hp hx hw he)

theorem slide_mem_region (i : Fin n) :
    p.slide (p.target l) w x i ∈ Γ.region l (p.place i) := by
  cases h : p.place i with
  | rest v =>
    rw [slide_of_rest h]
    change vertexDist l v (vertex v) < 1
    rw [vertexDist_self]
    exact one_pos
  | move e b =>
    have he : (p.place i).edge? = some e := by rw [h]; rfl
    refine ⟨slide_mem_openEdge hl hp hx hw he, ?_⟩
    have h1 := hx i
    rw [h] at h1
    rw [coord_slide hl hp hx hw he, endDist_affine, mul_target_of_move hl h]
    rcases (hw i).1.eq_or_lt with h2 | h2
    · rw [← h2]
      linarith [h1.2]
    · nlinarith [h1.2, (hw i).1, (hw i).2]
  | mid e => exact slide_mem_openEdge hl hp hx hw (by rw [h]; rfl)

/-- A point does not come close to other vertices. -/
theorem vertexDist_of_slide (h1 : ∀ i v, p.place i = .rest v → x i = vertex v) {i : Fin n} {v : V}
    (h : vertexDist l v (p.slide (p.target l) w x i) < 1) : vertexDist l v (x i) < 1 := by
  rcases p.rest_or_edge i with ⟨u, hu⟩ | ⟨e, he⟩
  · rwa [slide_of_rest hu, ← h1 i u hu] at h
  · obtain ⟨b, rfl, hb⟩ := (vertexDist_lt_iff (slide_mem_openEdge hl hp hx hw he) le_rfl).1 h
    refine (vertexDist_lt_iff (mem_openEdge_of_mem_region he (hx i)) le_rfl).2 ⟨b, rfl, ?_⟩
    by_contra! h2
    rw [coord_slide hl hp hx hw he, endDist_affine] at hb
    have h3 : endDist (l e) b (p.target l i) < 1 := by
      by_contra! h3
      nlinarith [(hw i).1, (hw i).2]
    have h4 := hx i
    rw [place_of_endDist_target_lt hl hp he h3] at h4
    exact h2.not_gt h4.2

end Slide

/-- The motion to the targets one after the other preserves the discretized configuration space. -/
theorem slide_mem_discretized {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p : Γ.Pattern n}
    (hp : ∀ e, p.edgeCount e < l e) {x : Fin n → Γ.Realization}
    (hx : x ∈ Γ.discretized l n ∩ p.star l) (h1 : ∀ i v, p.place i = .rest v → x i = vertex v)
    {w : Fin n → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) (hw' : ∀ i j, p.lt i j → w i = 0 ∨ w j = 1) :
    p.slide (p.target l) w x ∈ Γ.discretized l n ∩ p.star l := by
  have hl1 : ∀ e, 1 ≤ l e := fun e => one_le_two.trans (hl e)
  have h2 := hx.2.1
  refine mem_discretized_inter_star hl (fun i v h => slide_of_rest h _ _ _)
    (slide_mem_region hl hp h2 hw) (fun i j e he hij => ?_) fun i j hij v h =>
      ((disjoint_closedCell_iff hl1).1 (hx.1 i j hij)).1 v
        ⟨vertexDist_of_slide hl hp h2 hw h1 h.1, vertexDist_of_slide hl hp h2 hw h1 h.2⟩
  have he' := p.edge?_of_lt hij he
  have hxi := mem_openEdge_of_mem_region he (h2 i)
  have hxj := mem_openEdge_of_mem_region he' (h2 j)
  have hl0 : (0 : ℝ) < l e := by exact_mod_cast hl1 e
  have hlt := mul_lt_mul_of_pos_left (hx.2.2.2 i j e he hij) hl0
  have h3 : ⌈l e * coord e (x i)⌉ < ⌊l e * coord e (x j)⌋ := by
    refine (((disjoint_closedCell_iff hl1).1 (hx.1 i j (p.ne_of_lt hij))).2 e hxi hxj).resolve_right
      fun h => ?_
    have h4 := Int.floor_le_floor hlt.le
    have h5 := Int.floor_le_ceil (l e * coord e (x j))
    omega
  -- The cell of a point does not lie to the right of its target.
  have h4 : (⌊l e * coord e (x j)⌋ : ℝ) ≤ l e * p.target l j := by
    have hcj := (coord_mem hxj).2
    cases h : p.place j with
    | rest v => rw [h] at he'; cases he'
    | move e' b =>
      have h5 := h2 j
      rw [h] at he' h5
      cases he'
      have h6 := mul_target_of_move hl h
      have h7 := Int.floor_le ((l e : ℝ) * coord e (x j))
      cases b
      · have h8 : ⌊(l e : ℝ) * coord e (x j)⌋ ≤ 0 :=
          Int.lt_add_one_iff.1 (Int.floor_lt.2 (by simpa [endDist] using h5.2))
        have h9 : (⌊(l e : ℝ) * coord e (x j)⌋ : ℝ) ≤ 0 := by exact_mod_cast h8
        simp only [endDist] at h6
        linarith
      · have h8 : ⌊(l e : ℝ) * coord e (x j)⌋ ≤ (l e : ℤ) - 1 := by
          refine Int.le_sub_one_iff.2 (Int.floor_lt.2 ?_)
          push_cast
          nlinarith
        have h9 : (⌊(l e : ℝ) * coord e (x j)⌋ : ℝ) ≤ l e - 1 := by exact_mod_cast h8
        simp only [endDist] at h6
        linarith
    | mid e' =>
      have h5 : {k | x k ∈ Γ.openEdge e ∧ coord e (x j) < coord e (x k)} = {k | p.lt j k} := by
        ext k
        constructor
        · rintro ⟨hk, hjk⟩
          have hk' := (mem_openEdge_iff h1 h2).1 hk
          refine (p.total j k e he' hk' ?_).resolve_right fun h6 =>
            lt_asymm hjk (hx.2.2.2 k j e hk' h6)
          rintro rfl
          exact lt_irrefl _ hjk
        · exact fun hk => ⟨mem_openEdge_of_mem_region (p.edge?_of_lt hk he') (h2 k),
            hx.2.2.2 j k e he' hk⟩
      have h6 := ncard_right_add_le hl1 hx.1 hxj
      rw [h5] at h6
      rw [h] at he'
      cases he'
      rw [mul_target_of_mid hl h]
      have h7 := Int.floor_le_ceil ((l e : ℝ) * coord e (x j))
      have h8 : ⌊(l e : ℝ) * coord e (x j)⌋ < l e := Int.floor_lt.2 (by push_cast; nlinarith)
      rcases h6 with h6 | h6
      · have h9 : ({k | p.lt j k}.ncard : ℤ) = p.right j := rfl
        exact_mod_cast (by omega : ⌊(l e : ℝ) * coord e (x j)⌋ ≤ (l e : ℤ) - 1 - p.right j)
      · have h9 : p.right j = 0 := by rw [right, h6, ncard_empty]
        exact_mod_cast (by omega : ⌊(l e : ℝ) * coord e (x j)⌋ ≤ (l e : ℤ) - 1 - p.right j)
  rw [coord_slide hl hp h2 hw he, coord_slide hl hp h2 hw he']
  have key := ceil_lt_floor_of_sequential (hw i) (hw j) h3 (ceil_target_lt_floor hl hp he hij) h4
    (hw' i j hij)
  rw [show (l e : ℝ) * ((1 - w i) * coord e (x i) + w i * p.target l i) =
      (1 - w i) * (l e * coord e (x i)) + w i * (l e * p.target l i) by ring,
    show (l e : ℝ) * ((1 - w j) * coord e (x j) + w j * p.target l j) =
      (1 - w j) * (l e * coord e (x j)) + w j * (l e * p.target l j) by ring]
  exact key

/-- The motion to the targets with constant speed preserves the star and the set of sparse
configurations. -/
theorem slide_mem_sparse {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p : Γ.Pattern n}
    (hp : ∀ e, p.edgeCount e < l e) {x : Fin n → Γ.Realization}
    (hx : x ∈ Γ.sparse l n ∩ p.star l) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    p.slide (p.target l) (fun _ => s) x ∈ Γ.sparse l n ∩ p.star l := by
  have h2 := hx.2.1
  have hl1 : ∀ e, 1 ≤ l e := fun e => one_le_two.trans (hl e)
  have hw : ∀ _ : Fin n, s ∈ Icc (0 : ℝ) 1 := fun _ => hs
  set z := p.slide (p.target l) (fun _ => s) x with hz
  have h3 : ∀ i v, p.place i = .rest v → z i = vertex v := fun i v h => slide_of_rest h _ _ _
  have h4 := slide_mem_region hl hp h2 hw
  have hz1 : z ∈ p.star l := by
    refine ⟨h4, fun i v hv j hj => ?_, fun i j e he hij => ?_⟩
    · have hocc : (p.place j).occ Γ ≠ some v := fun h => hj (p.occ_inj j i v h hv)
      cases h : p.place i with
      | rest u =>
        rw [h] at hv
        cases hv
        rw [h3 i v h, vertexDist_self]
        refine vertexDist_pos hl1 fun h' => ?_
        rcases p.rest_or_edge j with ⟨u, hu⟩ | ⟨e, he⟩
        · rw [h3 j u hu] at h'
          exact hocc (by rw [hu, vertex_injective h']; rfl)
        · have h5 := mem_openEdge_of_mem_region he (h4 j)
          change z j ∈ _ at h5
          rw [h'] at h5
          exact vertex_notMem_openEdge v e h5
      | mid e => rw [h] at hv; cases hv
      | move e b =>
        have he : (p.place i).edge? = some e := by rw [h]; rfl
        have h5 := h4 i
        rw [h] at h5
        have h6 := h2 i
        rw [h] at h6
        have h7 := hx.2.2.1 i v hv j hj
        rw [h] at hv
        cases hv
        rw [vertexDist_eq_endDist hl h6.1 h6.2] at h7
        change vertexDist l _ (z i) < _
        rw [vertexDist_eq_endDist hl h5.1 h5.2]
        by_contra! h8
        have h9 := h8.trans_lt h5.2
        rcases p.rest_or_edge j with ⟨u, hu⟩ | ⟨e', he'⟩
        · rw [h3 j u hu] at h9
          refine h9.ne (vertexDist_vertex_of_ne l fun h' => hocc ?_)
          rw [hu, h']
          rfl
        · have hj' := mem_openEdge_of_mem_region he' (h4 j)
          obtain ⟨c, hc, hc'⟩ := (vertexDist_lt_iff hj' le_rfl).1 h9
          rw [← hc, vertexDist_eq_endDist hl hj' hc'] at h8
          have h10 : 1 ≤ endDist (l e') c (p.target l j) := not_lt.1 fun h' => hocc (by
            rw [place_of_endDist_target_lt hl hp he' h', ← hc]
            rfl)
          have h11 : endDist (l e) b (coord e (x i)) < endDist (l e') c (coord e' (x j)) := by
            rw [← hc] at h7
            exact h7.trans_le (vertexDist_ends_le (mem_openEdge_of_mem_region he' (h2 j)) c)
          rw [coord_slide hl hp h2 hw he, coord_slide hl hp h2 hw he', endDist_affine,
            endDist_affine,
            mul_target_of_move hl h] at h8
          rcases hs.1.eq_or_lt with rfl | hs0
          · linarith
          · nlinarith [hs.2]
    · have he' := p.edge?_of_lt hij he
      rw [hz, coord_slide hl hp h2 hw he, coord_slide hl hp h2 hw he']
      have h5 := hx.2.2.2 i j e he hij
      have h6 : p.target l i < p.target l j := by
        have h7 := ceil_target_lt_floor hl hp he hij
        by_contra! h8
        have h9 := Int.floor_le_floor
          (mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) (l e)))
        have h10 := Int.floor_le_ceil ((l e : ℝ) * p.target l i)
        omega
      rcases hs.1.eq_or_lt with rfl | hs0
      · linarith
      · nlinarith [hs.2]
  refine ⟨⟨injective_of_mem_star hz1, fun e => ?_⟩, hz1⟩
  simp only [mem_openEdge_iff h3 h4]
  exact hp e

end Pattern

/-! ### The motion of the resting points -/

theorem closedCell_pull_subset {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {v : V} {x : Γ.Realization}
    (hx : vertexDist l v x < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    closedCell l (pull l v s x) ⊆ closedCell l x := by
  have hl1 : ∀ e, 1 ≤ l e := fun e => one_le_two.trans (hl e)
  rcases pull_cases hl hx hs with ⟨h, -⟩ | ⟨e, b, rfl, h, h', -⟩
  · rw [h, closedCell_vertex, singleton_subset_iff]
    exact (vertex_mem_closedCell_iff hl1).2 hx
  · have key : ∀ {y : Γ.Realization}, y ∈ Γ.region l (.move e b) →
        closedCell l y = Γ.char e '' Icc (bif b then ((l e : ℝ) - 1) / l e else 0 / l e)
          (bif b then (l e : ℝ) / l e else 1 / l e) := by
      rintro y ⟨hy, hy'⟩
      have hl0 : (0 : ℝ) < l e := by exact_mod_cast hl1 e
      have hc := coord_mem hy
      conv_lhs => rw [← char_coord hy, closedCell_char l e hc]
      cases b
      · have h1 : ⌊(l e : ℝ) * coord e y⌋ = 0 :=
          Int.floor_eq_zero_iff.2 ⟨(mul_pos hl0 hc.1).le, hy'⟩
        have h2 : ⌈(l e : ℝ) * coord e y⌉ = 1 := by
          rw [Int.ceil_eq_iff]
          simpa [endDist] using ⟨mul_pos hl0 hc.1, le_of_lt hy'⟩
        simp [h1, h2]
      · simp only [endDist] at hy'
        have h1 : ⌊(l e : ℝ) * coord e y⌋ = (l e : ℤ) - 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> nlinarith [hc.2]
        have h2 : ⌈(l e : ℝ) * coord e y⌉ = (l e : ℤ) := by
          rw [Int.ceil_eq_iff]
          push_cast
          constructor <;> nlinarith [hc.2]
        simp [h1, h2]
    rw [key h, key h']

namespace Pattern

variable {n : ℕ} {l : E → ℕ} {p : Γ.Pattern n} {x : Fin n → Γ.Realization}

theorem pullRest_mem_discretized (hl : ∀ e, 2 ≤ l e) (hx : x ∈ Γ.discretized l n ∩ p.star l)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : p.pullRest l s x ∈ Γ.discretized l n ∩ p.star l := by
  refine ⟨fun i j hij => ?_, pullRest_mem_star hl hx.2 hs⟩
  have key : ∀ i, closedCell l (p.pullRest l s x i) ⊆ closedCell l (x i) := fun i => by
    rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
    · rw [pullRest_of_rest hv]
      exact closedCell_pull_subset hl (vertexDist_lt_of_occ (by rw [hv]; rfl) (hx.2.1 i)) hs
    · rw [pullRest_of_edge he]
  exact (hx.1 i j hij).mono (key i) (key j)

theorem pullRest_mem_sparse (hl : ∀ e, 2 ≤ l e) (hx : x ∈ Γ.sparse l n ∩ p.star l)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : p.pullRest l s x ∈ Γ.sparse l n ∩ p.star l := by
  have h1 := pullRest_mem_star hl hx.2 hs
  refine ⟨⟨injective_of_mem_star h1, fun e => (ncard_le_ncard (fun i hi => ?_)).trans_lt
    (hx.1.2 e)⟩, h1⟩
  rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e', he⟩
  · rw [mem_ofPred_eq, pullRest_of_rest hv] at hi
    exact mem_openEdge_of_pull hl (vertexDist_lt_of_occ (by rw [hv]; rfl) (hx.2.1 i)) hs hi
  · rwa [mem_ofPred_eq, pullRest_of_edge he] at hi

/-- If the star of a pattern contains a sparse configuration, then there is room for the points on
all edges. -/
theorem edgeCount_lt (hl : ∀ e, 2 ≤ l e) (hx : x ∈ Γ.sparse l n ∩ p.star l) (e : E) :
    p.edgeCount e < l e := by
  have h1 := pullRest_mem_sparse hl hx ⟨zero_le_one, le_rfl⟩
  have h2 : ∀ i v, p.place i = .rest v → p.pullRest l 1 x i = vertex v := fun i v hv => by
    rw [pullRest_of_rest hv]
    exact pull_one hl (vertexDist_lt_of_occ (by rw [hv]; rfl) (hx.2.1 i))
  have h3 := h1.1.2 e
  simp only [mem_openEdge_iff h2 h1.2.1] at h3
  exact h3

variable [Finite V] [Finite E]

/-- The star of a pattern meets the discretized configuration space in a contractible set, or not
at all. -/
theorem contractibleSpace_discretized_inter_star (hl : ∀ e, 2 ≤ l e)
    (hp : ∀ e, p.edgeCount e < l e) : ContractibleSpace ↥(Γ.discretized l n ∩ p.star l) := by
  let w : ℝ → Fin n → ℝ := fun s i => max 0 (min 1 (n * s - p.right i))
  have hr : ∀ i, (p.right i : ℝ) + 1 ≤ n := fun i => by exact_mod_cast p.right_lt i
  refine contractibleSpace_of_slide hl inter_subset_right ⟨_, centre_mem hl hp⟩
    (fun x hx s hs => pullRest_mem_discretized hl hx hs) (p.target l) w ?_ (fun i => ?_)
    (fun i => ?_) fun x hx h1 s hs => slide_mem_discretized hl hp hx h1 (fun i => ?_)
      fun i j hij => ?_
  · fun_prop
  · simp only [w, mul_zero, zero_sub]
    exact max_eq_left ((min_le_right _ _).trans (neg_nonpos.2 (Nat.cast_nonneg _)))
  · simp only [w, mul_one]
    rw [min_eq_left (by linarith [hr i]), max_eq_right zero_le_one]
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · have h2 : (p.right j : ℝ) + 1 ≤ p.right i := by exact_mod_cast p.right_lt_right hij
    simp only [w]
    rcases le_or_gt (n * s) (p.right i) with h | h
    · exact Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
    · exact Or.inr (by rw [min_eq_left (by linarith), max_eq_right zero_le_one])

/-- The star of a pattern meets the set of sparse configurations in a contractible set, or not at
all. -/
theorem contractibleSpace_sparse_inter_star (hl : ∀ e, 2 ≤ l e)
    (hp : ∀ e, p.edgeCount e < l e) : ContractibleSpace ↥(Γ.sparse l n ∩ p.star l) :=
  contractibleSpace_of_slide hl inter_subset_right
    ⟨_, inter_subset_inter_left _ (discretized_subset_sparse hl n) (centre_mem hl hp)⟩
    (fun x hx s hs => pullRest_mem_sparse hl hx hs) (p.target l) (fun s _ => s) (by fun_prop)
    (fun _ => rfl) (fun _ => rfl) fun x hx _ s hs => slide_mem_sparse hl hp hx hs

end Pattern

/-! ### Abrams's theorem -/

variable [Finite V] [Finite E]

/-- **The discretized configuration space and sparse configurations.** Let the edge `e` of a finite
graph be divided into `l e ≥ 2` parts. The inclusion of the discretized configuration space of `n`
points into the space of the configurations of `n` different points with less than `l e` points on
every open edge `e` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_discretized_sparse (Γ : Multigraph V E) {l : E → ℕ}
    (hl : ∀ e, 2 ≤ l e) (n : ℕ) :
    ∃ e : Γ.discretized l n ≃ₕ Γ.sparse l n, e.toFun =
      ⟨inclusion (discretized_subset_sparse hl n), continuous_inclusion _⟩ := by
  refine StratifyingPoset.exists_homotopyEquiv_inclusion (discretized_subset_sparse hl n)
    (W := fun p : Γ.Pattern n => p.star l) (Pattern.isOpen_star hl) (Pattern.star_anti l)
    (fun p q x _ hp hq => Pattern.exists_le_le_mem_star hl hp hq)
    (fun x hx => mem_iUnion.2 (Pattern.exists_mem_star hl hx.1)) (fun p => ?_) (fun p => ?_)
    fun p => ?_
  · rintro ⟨x, hx⟩
    exact ⟨_, Pattern.centre_mem hl (Pattern.edgeCount_lt hl hx)⟩
  · rintro ⟨x, hx⟩
    exact Pattern.contractibleSpace_discretized_inter_star hl (Pattern.edgeCount_lt hl
      (inter_subset_inter_left _ (discretized_subset_sparse hl n) hx))
  · rintro ⟨x, hx⟩
    exact Pattern.contractibleSpace_sparse_inter_star hl (Pattern.edgeCount_lt hl hx)

/-! ### The configuration space -/

variable (Γ) in
/-- **The discretized configuration space** of `n` points, as a subset of the configuration
space. -/
def discretizedConfiguration (l : E → ℕ) (n : ℕ) : Set (OrderedConfiguration Γ.Realization n) :=
  {x | ∀ i j, i ≠ j → Disjoint (closedCell l (x.point i)) (closedCell l (x.point j))}

omit [Finite V] [Finite E] in
/-- The discretized configuration space is invariant under the symmetric group. -/
theorem smul_mem_discretizedConfiguration_iff {l : E → ℕ} {n : ℕ} (σ : Equiv.Perm (Fin n))
    {x : OrderedConfiguration Γ.Realization n} :
    σ • x ∈ Γ.discretizedConfiguration l n ↔ x ∈ Γ.discretizedConfiguration l n := by
  refine ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
  · simpa only [OrderedConfiguration.point_smul_apply] using
      h (σ i) (σ j) (σ.injective.ne hij)
  · simpa only [OrderedConfiguration.point_smul] using h _ _ (σ.symm.injective.ne hij)

omit [Finite V] [Finite E] in
theorem continuous_configuration_val (n : ℕ) :
    Continuous fun x : OrderedConfiguration Γ.Realization n => x.point :=
  continuous_pi fun i => OrderedConfiguration.continuous_point i

/-- **Abrams's theorem** (A. Abrams, *Configuration spaces and braid groups of graphs*, 2000). Let
every edge `e` of a finite graph be divided into `l e ≥ n + 1` parts. Then the inclusion of the
discretized configuration space into the space of `n` ordered points on the graph is a homotopy
equivalence. Loops and multiple edges are allowed; after the subdivision there are none, if
`n ≥ 2`. -/
theorem exists_homotopyEquiv_discretized (Γ : Multigraph V E) {n : ℕ} {l : E → ℕ}
    (hl : ∀ e, n < l e) :
    ∃ e : Γ.discretizedConfiguration l n ≃ₕ OrderedConfiguration Γ.Realization n,
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : Γ.discretizedConfiguration l 0 = univ := eq_univ_of_forall fun x i => i.elim0
    exact ⟨((Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)).toHomotopyEquiv, rfl⟩
  have hl2 : ∀ e, 2 ≤ l e := fun e => (Nat.succ_le_succ hn).trans (hl e)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_discretized_sparse Γ hl2 n
  let g : Γ.discretizedConfiguration l n ≃ₜ Γ.discretized l n :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, injective_of_mem_discretized
        (fun e => one_le_two.trans (hl2 e)) x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_configuration_val n).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let g' : Γ.sparse l n ≃ₜ OrderedConfiguration Γ.Realization n :=
    Homeomorph.setCongr (sparse_eq_of_lt hl)
  refine ⟨(g.toHomotopyEquiv.trans e).trans g'.toHomotopyEquiv, ContinuousMap.ext fun x => ?_⟩
  change g' (e.toFun (g x)) = x.1
  rw [he]
  rfl

/-- **A finite model for the configuration space of a graph.** For every finite graph and every `n`,
the space of `n` ordered points on the graph is homotopy equivalent to the order complex of the
finite poset of patterns, the face poset of the cube complex of J. Świątkowski. -/
theorem nonempty_homotopyEquiv_orderComplex_pattern (Γ : Multigraph V E) (n : ℕ) :
    Nonempty (OrderedConfiguration Γ.Realization n ≃ₕ
      (orderComplex (Γ.Pattern n)).Realization) := by
  let l : E → ℕ := fun _ => n + 2
  have hl : ∀ e, 2 ≤ l e := fun _ => Nat.le_add_left _ _
  have hroom : ∀ (p : Γ.Pattern n) e, p.edgeCount e < l e := fun p e =>
    ((ncard_le_ncard (subset_univ _)).trans (by simp [ncard_univ])).trans_lt
      (Nat.lt_add_of_pos_right zero_lt_two)
  have hm : TopologicalSpace.MetrizableSpace (OrderedConfiguration Γ.Realization n) :=
    (Topology.IsEmbedding.subtypeVal (p := (Function.Injective : (Fin n → Γ.Realization) →
      Prop))).metrizableSpace
  refine StratifyingPoset.nonempty_homotopyEquiv_orderComplex (Y := OrderedConfiguration
    Γ.Realization n) (U := fun p : Γ.Pattern n => Subtype.val ⁻¹' p.star l)
    (fun p => (Pattern.isOpen_star hl p).preimage continuous_subtype_val)
    (fun p q h x hx => Pattern.star_anti l h hx)
    (fun p q x hp hq => Pattern.exists_le_le_mem_star hl hp hq)
    (eq_univ_of_forall fun x => mem_iUnion.2 (Pattern.exists_mem_star hl x.2)) fun p => ?_
  have h := Pattern.contractibleSpace_sparse_inter_star hl (hroom p)
  let g : (Subtype.val ⁻¹' p.star l : Set (OrderedConfiguration Γ.Realization n)) ≃ₜ
      ↥(Γ.sparse l n ∩ p.star l) :=
    { toFun := fun x => ⟨x.1.1, (sparse_eq_of_lt (l := l) (n := n) fun _ =>
        Nat.lt_add_of_pos_right zero_lt_two).ge x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_configuration_val n).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact g.contractibleSpace

end TopComb.Multigraph
