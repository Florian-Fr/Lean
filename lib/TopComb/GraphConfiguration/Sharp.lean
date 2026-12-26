module

public import TopComb.GraphConfiguration.Abrams
public import TopComb.GraphConfiguration.Expansion

/-!
# Abrams's theorem with the bounds `n - 1` and `n + 1`

Let the edge `e` of a finite graph be divided into `l e ≥ 2` parts, where `l e ≥ n - 1` for all
edges and `l e ≥ n + 1` for the loops. Then the inclusion of the discretized configuration space of
`n` points into the configuration space is a homotopy equivalence. Abrams
proved this for `l e ≥ n + 1`, and conjectured the bound `n - 1`, which was proved by Prue and
Scrimshaw. The proof uses no discrete Morse theory.

By `TopComb.Multigraph.exists_homotopyEquiv_discretized_sparse` it remains to deform the
configuration space into the space of the configurations with less than `l e` points on every open
edge `e`. If too many points lie on an open edge, which is not a loop, they are spread by an affine
map until one of them reaches an end of the edge. At most one point is not on the edge, and the
motion is chosen such that no point on the edge reaches its position.

## Main results

* `TopComb.Multigraph.exists_homotopyEquiv_sparse`: the inclusion of the sparse configurations into
  all configurations is a homotopy equivalence.
* `TopComb.Multigraph.exists_homotopyEquiv_discretized_of_le`: **Abrams's theorem** under the
  conditions `l e ≥ max 2 (n - 1)` for all edges, and `l e ≥ n + 1` for the loops.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
* J. H. Kim, K. H. Ko, H. W. Park, *Graph braid groups and right-angled Artin groups*,
  arXiv:0805.0082.
* P. Prue, T. Scrimshaw, *Abrams's stable equivalence for graph braid groups*, arXiv:0909.5511.
-/

@[expose] public section

noncomputable section

open Set Topology TopComb.InverseBundle
open scoped ContinuousMap

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

/-! ### The parameter of an edge on the whole graph -/

/-- For an edge `e` that is not a loop, a function on the realization that is the parameter on the
edge `e`. It is `0` only at the first end, and `1` only at the second end. -/
def param (e : E) (x : Γ.Realization) : ℝ :=
  vertexDist (fun _ => 1) (Γ.ends e false) x /
    (vertexDist (fun _ => 1) (Γ.ends e false) x + vertexDist (fun _ => 1) (Γ.ends e true) x)

section Param

variable {e : E} (he : Γ.ends e false ≠ Γ.ends e true)

theorem vertexDist_eq_zero_iff {v : V} {x : Γ.Realization} :
    vertexDist (fun _ => 1) v x = 0 ↔ x = vertex v := by
  refine ⟨fun h => ?_, fun h => by rw [h, vertexDist_self]⟩
  by_contra h'
  exact (vertexDist_pos (fun _ => le_rfl) h').ne' h

include he

theorem param_denom_pos (x : Γ.Realization) : 0 < vertexDist (fun _ => 1) (Γ.ends e false) x +
    vertexDist (fun _ => 1) (Γ.ends e true) x := by
  by_cases h : x = vertex (Γ.ends e false)
  · refine add_pos_of_nonneg_of_pos (vertexDist_nonneg (fun _ => le_rfl) _ _)
      (vertexDist_pos (fun _ => le_rfl) ?_)
    rw [h]
    exact fun h' => he (vertex_injective h')
  · exact add_pos_of_pos_of_nonneg (vertexDist_pos (fun _ => le_rfl) h)
      (vertexDist_nonneg (fun _ => le_rfl) _ _)

theorem continuous_param : Continuous (param e : Γ.Realization → ℝ) :=
  (continuous_vertexDist (fun _ => le_rfl) _).div ((continuous_vertexDist (fun _ => le_rfl) _).add
    (continuous_vertexDist (fun _ => le_rfl) _)) fun x => (param_denom_pos he x).ne'

omit he in
theorem param_mem (x : Γ.Realization) : param e x ∈ Icc (0 : ℝ) 1 :=
  Spread.ratio_mem (vertexDist_nonneg (fun _ => le_rfl) _ _)
    (vertexDist_nonneg (fun _ => le_rfl) _ _)

theorem param_char {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : param e (Γ.char e t) = t := by
  rw [param, vertexDist_char (fun _ => le_rfl) _ _ ht, vertexDist_char (fun _ => le_rfl) _ _ ht]
  simp only [edgeDist, he, he.symm, ite_true, ite_false, Nat.cast_one, one_mul]
  rw [min_eq_right ht.2, min_eq_left ht.2, min_eq_right (by linarith [ht.1] : 1 - t ≤ 1),
    min_eq_right (by linarith [ht.1] : 1 - t ≤ 1), add_sub_cancel, div_one]

theorem param_eq_zero_iff {x : Γ.Realization} : param e x = 0 ↔ x = vertex (Γ.ends e false) := by
  rw [param, div_eq_zero_iff, or_iff_left (param_denom_pos he x).ne', vertexDist_eq_zero_iff]

theorem param_eq_one_iff {x : Γ.Realization} : param e x = 1 ↔ x = vertex (Γ.ends e true) := by
  rw [param, div_eq_one_iff_eq (param_denom_pos he x).ne', left_eq_add, vertexDist_eq_zero_iff]

end Param

/-! ### Closed edges -/

/-- The closed edge `e`. -/
def closedEdge (e : E) : Set Γ.Realization := Γ.char e '' Icc 0 1

theorem openEdge_subset_closedEdge (e : E) : Γ.openEdge e ⊆ closedEdge e :=
  image_mono Ioo_subset_Icc_self

theorem eq_vertex_of_mem_closedEdge {e : E} {x : Γ.Realization} (h : x ∈ closedEdge e)
    (h' : x ∉ Γ.openEdge e) : x = vertex (Γ.ends e false) ∨ x = vertex (Γ.ends e true) := by
  obtain ⟨t, ht, rfl⟩ := h
  rcases ht.1.eq_or_lt with rfl | h0
  · exact Or.inl (char_zero e)
  rcases ht.2.eq_or_lt with rfl | h1
  · exact Or.inr (char_one e)
  · exact absurd (char_mem_openEdge ⟨h0, h1⟩) h'

theorem mem_openEdge_of_mem_closedEdge {e e' : E} {x : Γ.Realization} (h : x ∈ closedEdge e)
    (h' : x ∈ Γ.openEdge e') : e = e' := by
  by_cases h1 : x ∈ Γ.openEdge e
  · exact openEdge_disjoint h1 h'
  · rcases eq_vertex_of_mem_closedEdge h h1 with rfl | rfl <;>
      exact absurd h' (vertex_notMem_openEdge _ _)

theorem char_param {e : E} (he : Γ.ends e false ≠ Γ.ends e true) {x : Γ.Realization}
    (h : x ∈ closedEdge e) : Γ.char e (param e x) = x := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [param_char he ht]

/-! ### Spreading the points on an edge -/

section Spread

variable {n : ℕ}

theorem nonempty_index {J : Finset (Fin n)} {i : Fin n} (h : i ∈ J) : J.Nonempty := ⟨i, h⟩

/-- The first parameter of the points with index in `J`. -/
def lowest (e : E) (J : Finset (Fin n)) (hJ : J.Nonempty) (x : Fin n → Γ.Realization) : ℝ :=
  J.inf' hJ fun i => param e (x i)

/-- The last parameter of the points with index in `J`. -/
def highest (e : E) (J : Finset (Fin n)) (hJ : J.Nonempty) (x : Fin n → Γ.Realization) : ℝ :=
  J.sup' hJ fun i => param e (x i)

open Classical in
/-- The parameter that controls the motion: the position of the point that is not in `J`. -/
def control (e : E) (J : Finset (Fin n)) (x : Fin n → Γ.Realization) : ℝ :=
  if h : ∃ k, k ∉ J then param e (x h.choose) else 1 / 2

open Classical in
/-- The points with index in `J` are spread on the edge `e`. -/
def spread (e : E) (J : Finset (Fin n)) (s : ℝ) (x : Fin n → Γ.Realization) (i : Fin n) :
    Γ.Realization :=
  if h : i ∈ J then Γ.char e (Spread.pos s (lowest e J (nonempty_index h) x)
    (highest e J (nonempty_index h) x)
    (control e J x) (param e (x i))) else x i

/-- The configurations with the points in `J` on the closed edge `e`, and the other points not on
the open edge. -/
def onEdge (e : E) (J : Finset (Fin n)) : Set (Fin n → Γ.Realization) :=
  {x | (∀ i ∈ J, x i ∈ closedEdge e) ∧ ∀ i ∉ J, x i ∉ Γ.openEdge e}

variable {e : E} (he : Γ.ends e false ≠ Γ.ends e true) {J : Finset (Fin n)} (hJ : 2 ≤ J.card)
  (hn : n ≤ J.card + 1) {x : Fin n → Γ.Realization}

omit he in
include hn in
theorem control_eq {k : Fin n} (hk : k ∉ J) : control e J x = param e (x k) := by
  have h : ∃ k, k ∉ J := ⟨k, hk⟩
  rw [control, dite_eq_left h]
  have h1 : (Jᶜ).card ≤ 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
  rw [Finset.card_le_one.1 h1 h.choose (Finset.mem_compl.2 h.choose_spec) k (Finset.mem_compl.2 hk)]

theorem control_mem (J : Finset (Fin n)) (x : Fin n → Γ.Realization) :
    control e J x ∈ Icc (0 : ℝ) 1 := by
  unfold control
  split_ifs
  exacts [param_mem _, by norm_num]

theorem lowest_mem (hJ' : J.Nonempty) (x : Fin n → Γ.Realization) :
    lowest e J hJ' x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨i, -, h⟩ := J.exists_mem_eq_inf' hJ' fun i => param e (x i)
  rw [lowest, h]
  exact param_mem _

theorem highest_mem (hJ' : J.Nonempty) (x : Fin n → Γ.Realization) :
    highest e J hJ' x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨i, -, h⟩ := J.exists_mem_eq_sup' hJ' fun i => param e (x i)
  rw [highest, h]
  exact param_mem _

theorem param_mem_lowest_highest {i : Fin n} (hi : i ∈ J) :
    param e (x i) ∈
      Icc (lowest e J (nonempty_index hi) x) (highest e J (nonempty_index hi) x) :=
  ⟨J.inf'_le _ hi, J.le_sup' (fun i => param e (x i)) hi⟩

variable (hx : Function.Injective x) (hx' : x ∈ onEdge e J)

include he hx hx' in
theorem param_injOn {i j : Fin n} (hi : i ∈ J) (hj : j ∈ J) (h : param e (x i) = param e (x j)) :
    i = j := by
  refine hx ?_
  rw [← char_param he (hx'.1 i hi), h, char_param he (hx'.1 j hj)]

include he hJ hx hx' in
theorem lowest_lt_highest (hJ' : J.Nonempty) : lowest e J hJ' x < highest e J hJ' x := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hJ
  have h1 := param_mem_lowest_highest (e := e) (x := x) hi
  have h2 := param_mem_lowest_highest (e := e) (x := x) hj
  rcases lt_or_gt_of_ne fun h => hij (param_injOn he hx hx' hi hj h) with h | h
  exacts [h1.1.trans_lt (h.trans_le h2.2), h2.1.trans_lt (h.trans_le h1.2)]

omit hx' in
include he hn hx in
/-- The parameters of the motion lie in the domain of continuity. -/
theorem params_mem (hJ' : J.Nonempty) :
    (lowest e J hJ' x, highest e J hJ' x, control e J x) ∈ Spread.params := by
  refine ⟨(lowest_mem hJ' x).1, (highest_mem hJ' x).2, control_mem J x, fun h => ?_, fun h => ?_⟩
  · refine (lowest_mem hJ' x).1.lt_of_ne fun h' => ?_
    obtain ⟨i, hi, h1⟩ := J.exists_mem_eq_inf' hJ' fun i => param e (x i)
    rw [lowest, h1] at h'
    dsimp only at h
    by_cases h2 : ∃ k, k ∉ J
    · obtain ⟨k, hk⟩ := h2
      rw [control_eq hn hk, param_eq_zero_iff he] at h
      rw [eq_comm, param_eq_zero_iff he] at h'
      exact hk (hx (h.trans h'.symm) ▸ hi)
    · rw [control, dite_eq_right h2] at h
      norm_num at h
  · refine (highest_mem hJ' x).2.lt_of_ne fun h' => ?_
    obtain ⟨i, hi, h1⟩ := J.exists_mem_eq_sup' hJ' fun i => param e (x i)
    dsimp only at h h'
    rw [highest, h1] at h'
    by_cases h2 : ∃ k, k ∉ J
    · obtain ⟨k, hk⟩ := h2
      rw [control_eq hn hk, param_eq_one_iff he] at h
      rw [param_eq_one_iff he] at h'
      exact hk (hx (h.trans h'.symm) ▸ hi)
    · rw [control, dite_eq_right h2] at h
      norm_num at h

include he hJ hx hx' in
theorem spread_zero : spread e J 0 x = x := by
  funext i
  unfold spread
  split_ifs with h
  · rw [Spread.pos_zero (lowest_lt_highest he hJ hx hx' _) (lowest_mem _ _).1 (highest_mem _ _).2,
      char_param he (hx'.1 i h)]
  · rfl

include he hJ hx hx' in
/-- Nothing is moved if a point of `J` is at an end of the edge. -/
theorem spread_eq_self (s : ℝ) {j : Fin n} (hj : j ∈ J) (hj' : x j ∉ Γ.openEdge e) :
    spread e J s x = x := by
  funext i
  unfold spread
  split_ifs with h
  · rw [Spread.pos_of_ends (lowest_lt_highest he hJ hx hx' _) ?_ (lowest_mem _ _).1
      (highest_mem _ _).2, char_param he (hx'.1 i h)]
    have h1 := param_mem_lowest_highest (e := e) (x := x) hj
    rcases eq_vertex_of_mem_closedEdge (hx'.1 j hj) hj' with h2 | h2
    · rw [(param_eq_zero_iff he).2 h2] at h1
      exact Or.inl (le_antisymm h1.1 (lowest_mem _ _).1)
    · rw [(param_eq_one_iff he).2 h2] at h1
      exact Or.inr (le_antisymm (highest_mem _ _).2 h1.2)
  · rfl

/-- All points of `J` lie on the open edge, or one of them is at an end. -/
theorem forall_or_exists (e : E) (J : Finset (Fin n)) (x : Fin n → Γ.Realization) :
    (∀ i ∈ J, x i ∈ Γ.openEdge e) ∨ ∃ j ∈ J, x j ∉ Γ.openEdge e := by
  by_contra! h
  obtain ⟨⟨i, hi, hi'⟩, h2⟩ := h
  exact hi' (h2 i hi)

theorem lowest_pos (h : ∀ i ∈ J, x i ∈ Γ.openEdge e) (hJ' : J.Nonempty)
    (he : Γ.ends e false ≠ Γ.ends e true) : 0 < lowest e J hJ' x := by
  obtain ⟨i, hi, h1⟩ := J.exists_mem_eq_inf' hJ' fun i => param e (x i)
  rw [lowest, h1]
  refine (param_mem _).1.lt_of_ne fun h2 => ?_
  have h3 := h i hi
  rw [(param_eq_zero_iff he).1 h2.symm] at h3
  exact vertex_notMem_openEdge _ _ h3

theorem highest_lt_one (h : ∀ i ∈ J, x i ∈ Γ.openEdge e) (hJ' : J.Nonempty)
    (he : Γ.ends e false ≠ Γ.ends e true) : highest e J hJ' x < 1 := by
  obtain ⟨i, hi, h1⟩ := J.exists_mem_eq_sup' hJ' fun i => param e (x i)
  rw [highest, h1]
  refine (param_mem _).2.lt_of_ne fun h2 => ?_
  have h3 := h i hi
  rw [(param_eq_one_iff he).1 h2] at h3
  exact vertex_notMem_openEdge _ _ h3

include he hJ hx hx' in
theorem pos_mem_Icc {s : ℝ} (hs : 0 ≤ s) {i : Fin n} (hi : i ∈ J) :
    Spread.pos s (lowest e J (nonempty_index hi) x) (highest e J (nonempty_index hi) x)
      (control e J x) (param e (x i)) ∈
      Icc (0 : ℝ) 1 :=
  Spread.pos_mem (lowest_mem _ _).1 (highest_mem _ _).2 (control_mem J x) hs
    (lowest_lt_highest he hJ hx hx' _) (param_mem_lowest_highest hi)

include he hJ hx hx' in
theorem spread_mem_closedEdge {s : ℝ} (hs : 0 ≤ s) {i : Fin n} (hi : i ∈ J) :
    spread e J s x i ∈ closedEdge e := by
  rw [spread, dite_eq_left hi]
  exact mem_image_of_mem _ (pos_mem_Icc he hJ hx hx' hs hi)

include he hJ hn hx hx' in
/-- **The points remain different.** -/
theorem injective_spread {s : ℝ} (hs : 0 ≤ s) : Function.Injective (spread e J s x) := by
  rcases forall_or_exists e J x with h | ⟨j, hj, hj'⟩
  swap
  · rwa [spread_eq_self he hJ hx hx' s hj hj']
  have key : ∀ i ∈ J, ∀ j ∉ J, spread e J s x i ≠ x j := by
    intro i hi j hj h1
    have h2 := (lowest_mem (nonempty_index hi) x (e := e)).1
    have h3 := (highest_mem (nonempty_index hi) x (e := e)).2
    have h4 := lowest_lt_highest he hJ hx hx' (nonempty_index hi)
    have h5 := param_mem_lowest_highest (e := e) (x := x) hi
    have h6 := spread_mem_closedEdge he hJ hx hx' hs hi
    rw [h1] at h6
    have h7 := pos_mem_Icc he hJ hx hx' hs hi
    have h8 := congrArg (param e) h1
    rw [spread, dite_eq_left hi, param_char he h7] at h8
    rcases eq_vertex_of_mem_closedEdge h6 (hx'.2 j hj) with h9 | h9
    · have h10 := (param_eq_zero_iff he).2 h9
      rw [h10] at h8
      refine Spread.ne_zero_of_pos_eq_zero h2 h3 (control_mem J x) hs h4
        (lowest_pos h _ he) h5 h8 ?_
      rw [control_eq hn hj, h10]
    · have h10 := (param_eq_one_iff he).2 h9
      rw [h10] at h8
      refine Spread.ne_one_of_pos_eq_one h2 h3 (control_mem J x) hs h4
        (highest_lt_one h _ he) h5 h8 ?_
      rw [control_eq hn hj, h10]
  have hout : ∀ {i}, i ∉ J → spread e J s x i = x i := fun hi => by rw [spread, dite_eq_right hi]
  intro i j hij
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
  · have h1 := congrArg (param e) hij
    rw [spread, spread, dite_eq_left hi, dite_eq_left hj,
      param_char he (pos_mem_Icc he hJ hx hx' hs hi),
      param_char he (pos_mem_Icc he hJ hx hx' hs hj)] at h1
    exact param_injOn he hx hx' hi hj ((Spread.strictMono_pos (lowest_mem _ _).1
      (highest_mem _ _).2 (control_mem J x) hs (lowest_lt_highest he hJ hx hx' _)).injective h1)
  · rw [hout hj] at hij
    exact absurd hij (key i hi j hj)
  · rw [hout hi] at hij
    exact absurd hij.symm (key j hj i hi)
  · rw [hout hi, hout hj] at hij
    exact hx hij

include he hJ hx hx' in
/-- No point enters an open edge. -/
theorem spread_mem_openEdge {s : ℝ} (hs : 0 ≤ s) {i : Fin n} {e' : E}
    (h : spread e J s x i ∈ Γ.openEdge e') : x i ∈ Γ.openEdge e' := by
  rcases forall_or_exists e J x with h1 | ⟨j, hj, hj'⟩
  swap
  · rwa [spread_eq_self he hJ hx hx' s hj hj'] at h
  by_cases hi : i ∈ J
  · have h2 := spread_mem_closedEdge he hJ hx hx' hs hi
    rw [← mem_openEdge_of_mem_closedEdge h2 h]
    exact h1 i hi
  · rwa [spread, dite_eq_right hi] at h

include he hJ hx hx' in
/-- After one unit of time a point is at an end of the edge. -/
theorem exists_spread_one_notMem : ∃ j ∈ J, spread e J 1 x j ∉ Γ.openEdge e := by
  rcases forall_or_exists e J x with h1 | ⟨j, hj, hj'⟩
  swap
  · exact ⟨j, hj, by rwa [spread_eq_self he hJ hx hx' 1 hj hj']⟩
  have hJ' : J.Nonempty := Finset.card_pos.1 (by omega)
  have hab := lowest_lt_highest he hJ hx hx' hJ'
  rcases Spread.newLeft_one_or (lowest_mem hJ' x).1 (highest_mem hJ' x).2 (control_mem (e := e) J x)
    (lowest_pos h1 hJ' he) (highest_lt_one h1 hJ' he) with h | h
  · obtain ⟨i, hi, h2⟩ := J.exists_mem_eq_inf' hJ' fun i => param e (x i)
    refine ⟨i, hi, ?_⟩
    have h3 : param e (x i) = lowest e J (nonempty_index hi) x := h2.symm
    rw [spread, dite_eq_left hi, h3, Spread.pos_left, h, char_zero]
    exact vertex_notMem_openEdge _ _
  · obtain ⟨i, hi, h2⟩ := J.exists_mem_eq_sup' hJ' fun i => param e (x i)
    refine ⟨i, hi, ?_⟩
    have h3 : param e (x i) = highest e J (nonempty_index hi) x := h2.symm
    rw [spread, dite_eq_left hi, h3, Spread.pos_right hab, h, char_one]
    exact vertex_notMem_openEdge _ _

include he hJ hn in
/-- The motion is continuous. -/
theorem continuousOn_spread : ContinuousOn
    (fun p : ℝ × (Fin n → Γ.Realization) => spread e J p.1 p.2)
    (univ ×ˢ ({x | Function.Injective x} ∩ onEdge e J)) := by
  have hp : ∀ i, Continuous fun p : ℝ × (Fin n → Γ.Realization) => param e (p.2 i) := fun i =>
    (continuous_param he).comp ((continuous_apply i).comp continuous_snd)
  refine continuousOn_pi.2 fun i => ?_
  by_cases hi : i ∈ J
  · simp only [spread, dite_eq_left hi]
    refine (continuous_char e).comp_continuousOn (Spread.continuousOn_pos continuousOn_fst
      ?_ ?_ ?_ (hp i).continuousOn (fun p h => lowest_lt_highest he hJ h.2.1 h.2.2 _)
      fun p h => params_mem he hn h.2.1 _)
    · exact (Continuous.finset_inf'_apply _ fun j _ => hp j).continuousOn
    · exact (Continuous.finset_sup'_apply _ fun j _ => hp j).continuousOn
    · unfold control
      split_ifs
      exacts [(hp _).continuousOn, continuousOn_const]
  · simp only [spread, dite_eq_right hi]
    exact ((continuous_apply i).comp continuous_snd).continuousOn

end Spread

/-! ### The deformation of the whole space -/

/-- Continuity on a set covered by finitely many closed sets. -/
theorem continuousOn_of_finite_cover {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] {f : X → Y} {B : Set X} {K : ι → Set X} (hK : ∀ i, IsClosed (K i))
    (hB : B ⊆ ⋃ i, K i) (hf : ∀ i, ContinuousOn f (B ∩ K i)) : ContinuousOn f B := by
  intro x hx
  have h : ∀ i, ContinuousWithinAt f (B ∩ K i) x := fun i => by
    by_cases h1 : x ∈ K i
    · exact hf i x ⟨hx, h1⟩
    · refine continuousWithinAt_of_notMem_closure fun h2 => h1 ?_
      exact (hK i).closure_subset (closure_mono inter_subset_right h2)
  have h2 : ContinuousWithinAt f (⋃ i, B ∩ K i) x := by
    rw [ContinuousWithinAt, nhdsWithin_iUnion]
    exact Filter.tendsto_iSup.2 h
  refine h2.mono fun y hy => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hB hy)
  exact mem_iUnion.2 ⟨i, hy, hi⟩

theorem isClosed_closedEdge (e : E) :
    IsClosed (closedEdge e : Set Γ.Realization) :=
  (isCompact_Icc.image (continuous_char e)).isClosed

theorem isClosed_onEdge {n : ℕ} (e : E) (J : Finset (Fin n)) :
    IsClosed (onEdge e J : Set (Fin n → Γ.Realization)) := by
  have h : (onEdge e J : Set (Fin n → Γ.Realization)) =
      (⋂ i ∈ J, (fun x => x i) ⁻¹' closedEdge e) ∩ ⋂ i ∉ J, (fun x => x i) ⁻¹' (Γ.openEdge e)ᶜ := by
    ext x
    simp [onEdge]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
    (isClosed_closedEdge (Γ := Γ) e).preimage (continuous_apply i)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isOpen_openEdge e).isClosed_compl.preimage (continuous_apply i))

variable (Γ) in
/-- The data for one step: the pairs of an edge `e` that is not a loop, and a set of `l e` indices,
where `n - 1 ≤ l e`. -/
structure Crowd (l : E → ℕ) (n : ℕ) where
  /-- The edge. -/
  edge : E
  /-- The indices of the points on the edge. -/
  index : Finset (Fin n)
  card_index : index.card = l edge
  two_le : 2 ≤ l edge
  le_add_one : n ≤ l edge + 1
  not_loop : Γ.ends edge false ≠ Γ.ends edge true

namespace Crowd

variable {l : E → ℕ} {n : ℕ} {x : Fin n → Γ.Realization}

instance [Finite E] : Finite (Γ.Crowd l n) := by
  refine Finite.of_injective (fun c => (c.edge, c.index)) fun c d h => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  cases c
  cases d
  dsimp only at h1 h2
  subst h1 h2
  rfl

/-- The points with the given indices lie on the open edge. -/
def Meets (c : Γ.Crowd l n) (x : Fin n → Γ.Realization) : Prop :=
  ∀ i ∈ c.index, x i ∈ Γ.openEdge c.edge

/-- Two crowds of a configuration agree, if the points of one of them are on the closed edge. -/
theorem eq_of_meets {c d : Γ.Crowd l n} (hc : c.Meets x) (hd : x ∈ onEdge d.edge d.index) :
    c = d := by
  have h1 : (c.index ∩ d.index).Nonempty := by
    rw [← Finset.card_pos]
    have h2 := Finset.card_union_add_card_inter c.index d.index
    have h3 := (c.index ∪ d.index).card_le_univ
    rw [Fintype.card_fin] at h3
    have := c.card_index
    have := c.two_le
    have := c.le_add_one
    have := d.card_index
    have := d.two_le
    have := d.le_add_one
    omega
  obtain ⟨i, hi⟩ := h1
  rw [Finset.mem_inter] at hi
  have h2 : d.edge = c.edge := mem_openEdge_of_mem_closedEdge (hd.1 i hi.2) (hc i hi.1)
  have h3 : c.index ⊆ d.index := fun j hj => by
    by_contra hj'
    exact hd.2 j hj' (h2 ▸ hc j hj)
  have h4 : c.index = d.index :=
    Finset.eq_of_subset_of_card_le h3 (by rw [c.card_index, d.card_index, h2])
  cases c
  cases d
  dsimp only at h2 h4
  subst h2 h4
  rfl

theorem isOpen_meets (c : Γ.Crowd l n) : IsOpen {x | c.Meets x} := by
  have h : {x | c.Meets x} = ⋂ i ∈ c.index, (fun x => x i) ⁻¹' Γ.openEdge c.edge := by
    ext x
    simp [Meets]
  rw [h]
  exact isOpen_biInter_finset fun i _ => (isOpen_openEdge _).preimage (continuous_apply i)

end Crowd

/-- The larger bound for the number of the points on the edges. -/
def IsStep (Γ : Multigraph V E) (n : ℕ) (l l' : E → ℕ) : Prop :=
  ∀ e, 2 ≤ l e ∧ (l' e = l e ∨
    l' e = l e + 1 ∧ n ≤ l e + 1 ∧ Γ.ends e false ≠ Γ.ends e true)

section Deform

variable {n : ℕ} {l l' : E → ℕ} {x : Fin n → Γ.Realization}

theorem Crowd.mem_onEdge (h : IsStep Γ n l l') (hx : x ∈ Γ.sparse l' n) {c : Γ.Crowd l n}
    (hc : c.Meets x) : x ∈ onEdge c.edge c.index := by
  refine ⟨fun i hi => openEdge_subset_closedEdge _ (hc i hi), fun i hi hi' => ?_⟩
  have h1 := hx.2 c.edge
  have h2 : ((insert i c.index : Finset (Fin n)) : Set (Fin n)).ncard ≤
      {i | x i ∈ Γ.openEdge c.edge}.ncard := by
    refine ncard_le_ncard (fun j hj => ?_)
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [hi', hc j hj]
  rw [ncard_coe_finset, Finset.card_insert_of_notMem hi, c.card_index] at h2
  have := h c.edge
  omega

open Classical in
/-- If an edge is crowded, then its points are spread. -/
def deform (l : E → ℕ) (s : ℝ) (x : Fin n → Γ.Realization) : Fin n → Γ.Realization :=
  if h : ∃ c : Γ.Crowd l n, c.Meets x then spread h.choose.edge h.choose.index s x else x

theorem deform_of_not (h : ¬∃ c : Γ.Crowd l n, c.Meets x) (s : ℝ) : deform l s x = x :=
  dite_eq_right h

theorem deform_eq_spread (hx : Function.Injective x) {c : Γ.Crowd l n}
    (hc : x ∈ onEdge c.edge c.index) (s : ℝ) : deform l s x = spread c.edge c.index s x := by
  by_cases h : ∃ c : Γ.Crowd l n, c.Meets x
  · rw [deform, dite_eq_left h, Crowd.eq_of_meets h.choose_spec hc]
  · rw [deform_of_not h]
    have h1 : ¬c.Meets x := fun h' => h ⟨c, h'⟩
    unfold Crowd.Meets at h1
    push Not at h1
    obtain ⟨j, hj, hj'⟩ := h1
    exact (spread_eq_self c.not_loop (c.card_index ▸ c.two_le) hx hc s hj hj').symm

theorem deform_mem_openEdge (h : IsStep Γ n l l') (hx : x ∈ Γ.sparse l' n) {s : ℝ} (hs : 0 ≤ s)
    {i : Fin n} {e : E} (h' : deform l s x i ∈ Γ.openEdge e) : x i ∈ Γ.openEdge e := by
  by_cases h1 : ∃ c : Γ.Crowd l n, c.Meets x
  · obtain ⟨c, hc⟩ := h1
    have h2 := c.mem_onEdge h hx hc
    rw [deform_eq_spread hx.1 h2] at h'
    exact spread_mem_openEdge c.not_loop (c.card_index ▸ c.two_le) hx.1 h2 hs h'
  · rwa [deform_of_not h1] at h'

theorem deform_injective (h : IsStep Γ n l l') (hx : x ∈ Γ.sparse l' n) {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (deform l s x) := by
  by_cases h1 : ∃ c : Γ.Crowd l n, c.Meets x
  · obtain ⟨c, hc⟩ := h1
    have h2 := c.mem_onEdge h hx hc
    rw [deform_eq_spread hx.1 h2]
    exact injective_spread c.not_loop (c.card_index ▸ c.two_le) (c.card_index ▸ c.le_add_one)
      hx.1 h2 hs
  · rw [deform_of_not h1]
    exact hx.1

theorem deform_mem (h : IsStep Γ n l l') (hx : x ∈ Γ.sparse l' n) {s : ℝ} (hs : 0 ≤ s)
    {m : E → ℕ} (hm : x ∈ Γ.sparse m n) : deform l s x ∈ Γ.sparse m n :=
  ⟨deform_injective h hx hs, fun e => (ncard_le_ncard fun _ hi =>
    deform_mem_openEdge h hx hs hi).trans_lt (hm.2 e)⟩

theorem deform_one_mem (h : IsStep Γ n l l') (hx : x ∈ Γ.sparse l' n) :
    deform l 1 x ∈ Γ.sparse l n := by
  refine ⟨deform_injective h hx zero_le_one, fun e => ?_⟩
  by_cases h1 : ∃ c : Γ.Crowd l n, c.Meets x
  · obtain ⟨c, hc⟩ := h1
    have h2 := c.mem_onEdge h hx hc
    have hJ : 2 ≤ c.index.card := c.card_index ▸ c.two_le
    by_cases he : e = c.edge
    · subst he
      obtain ⟨j, hj, hj'⟩ := exists_spread_one_notMem c.not_loop hJ hx.1 h2
      rw [← deform_eq_spread hx.1 h2] at hj'
      rw [← c.card_index, ← ncard_coe_finset]
      refine ncard_lt_ncard ⟨fun i hi => ?_, fun h3 => hj' (h3 hj)⟩
      by_contra hi'
      exact h2.2 i hi' (deform_mem_openEdge h hx zero_le_one hi)
    · have h3 : {i | deform l 1 x i ∈ Γ.openEdge e} ⊆ ((c.indexᶜ : Finset (Fin n)) : Set _) := by
        intro i hi
        rw [Finset.mem_coe, Finset.mem_compl]
        exact fun hi' => he (openEdge_disjoint (deform_mem_openEdge h hx zero_le_one hi) (hc i hi'))
      have h4 := ncard_le_ncard h3
      rw [ncard_coe_finset, Finset.card_compl, Fintype.card_fin, c.card_index] at h4
      have := c.le_add_one
      have := (h e).1
      omega
  · rw [deform_of_not h1]
    have h2 := hx.2 e
    rcases h e with ⟨h3, h4 | ⟨h4, h5, h6⟩⟩
    · rwa [h4] at h2
    · refine lt_of_le_of_ne (by omega) fun h7 => h1 ?_
      classical
      refine ⟨⟨e, {i | x i ∈ Γ.openEdge e}, ?_, h3, h5, h6⟩, fun i hi => by simpa using hi⟩
      rw [← h7, ← ncard_coe_finset]
      simp

theorem continuousOn_deform [Finite E] (h : IsStep Γ n l l') :
    ContinuousOn (fun p : ℝ × (Fin n → Γ.Realization) => deform l p.1 p.2)
      (Icc 0 1 ×ˢ Γ.sparse l' n) := by
  let K : Option (Γ.Crowd l n) → Set (ℝ × (Fin n → Γ.Realization)) := fun c =>
    Prod.snd ⁻¹' c.elim (⋂ c : Γ.Crowd l n, {x | c.Meets x}ᶜ) fun c => onEdge c.edge c.index
  refine continuousOn_of_finite_cover (K := K) (fun c => ?_) (fun p hp => ?_) fun c => ?_
  · cases c with
    | none => exact (isClosed_iInter fun c => c.isOpen_meets.isClosed_compl).preimage continuous_snd
    | some c => exact (isClosed_onEdge _ _).preimage continuous_snd
  · by_cases h1 : ∃ c : Γ.Crowd l n, c.Meets p.2
    · obtain ⟨c, hc⟩ := h1
      exact mem_iUnion.2 ⟨some c, c.mem_onEdge h hp.2 hc⟩
    · exact mem_iUnion.2 ⟨none, mem_iInter.2 fun c hc => h1 ⟨c, hc⟩⟩
  · cases c with
    | none =>
      refine continuous_snd.continuousOn.congr fun p hp => deform_of_not ?_ _
      rintro ⟨c, hc⟩
      exact mem_iInter.1 hp.2 c hc
    | some c =>
      refine ((continuousOn_spread c.not_loop (c.card_index ▸ c.two_le)
        (c.card_index ▸ c.le_add_one)).mono ?_).congr fun p hp => deform_eq_spread hp.1.2.1 hp.2 _
      exact fun p hp => ⟨mem_univ _, hp.1.2.1, hp.2⟩

/-- One step: the bound for the edges that are not loops is decreased by one. -/
theorem exists_homotopyEquiv_sparse_step [Finite E] (h : IsStep Γ n l l') :
    ∃ (hs : Γ.sparse l n ⊆ Γ.sparse l' n) (e : Γ.sparse l n ≃ₕ Γ.sparse l' n),
      e.toFun = ⟨inclusion hs, continuous_inclusion hs⟩ := by
  have hs : Γ.sparse l n ⊆ Γ.sparse l' n := fun x hx => ⟨hx.1, fun e => (hx.2 e).trans_le (by
    have := h e
    omega)⟩
  refine ⟨hs, exists_homotopyEquiv_of_deformation hs (deform l) (continuousOn_deform h)
    (fun x hx => ?_) (fun s hs x hx => deform_mem h hx hs.1 hx)
    (fun s hs' x hx => deform_mem h (hs hx) hs'.1 hx) fun x hx => deform_one_mem h hx⟩
  by_cases h1 : ∃ c : Γ.Crowd l n, c.Meets x
  · obtain ⟨c, hc⟩ := h1
    have h2 := c.mem_onEdge h hx hc
    rw [deform_eq_spread hx.1 h2]
    exact spread_zero c.not_loop (c.card_index ▸ c.two_le) hx.1 h2
  · exact deform_of_not h1 _

end Deform

theorem isStep_max {l : E → ℕ} {n : ℕ} (h2 : ∀ e, 2 ≤ l e) (hl : ∀ e, n - 1 ≤ l e)
    (hloop : ∀ e, Γ.ends e false = Γ.ends e true → n + 1 ≤ l e) :
    IsStep Γ n l (fun e => max (l e) n) ∧
      IsStep Γ n (fun e => max (l e) n) fun e => max (l e) (n + 1) := by
  refine ⟨fun e => ⟨h2 e, ?_⟩, fun e => ⟨(h2 e).trans (le_max_left _ _), ?_⟩⟩ <;> dsimp only
  · by_cases h : Γ.ends e false = Γ.ends e true
    · have := hloop e h
      exact Or.inl (max_eq_left (by omega))
    · have := hl e
      rcases le_or_gt n (l e) with h3 | h3
      · exact Or.inl (max_eq_left h3)
      · exact Or.inr ⟨by omega, by omega, h⟩
  · by_cases h : Γ.ends e false = Γ.ends e true
    · have := hloop e h
      left
      omega
    · rcases le_or_gt (n + 1) (l e) with h3 | h3
      · left
        omega
      · right
        exact ⟨by omega, by omega, h⟩

/-- **Sparse configurations.** Let `l e ≥ max 2 (n - 1)` for all edges, and `l e ≥ n + 1` for the
loops. The inclusion of the configurations of `n` points with less than `l e` points on every open
edge `e` into the space of all configurations is a homotopy equivalence. -/
theorem exists_homotopyEquiv_sparse [Finite E] {l : E → ℕ} {n : ℕ} (h2 : ∀ e, 2 ≤ l e)
    (hl : ∀ e, n - 1 ≤ l e) (hloop : ∀ e, Γ.ends e false = Γ.ends e true → n + 1 ≤ l e) :
    ∃ e : Γ.sparse l n ≃ₕ {x : Fin n → Γ.Realization | Function.Injective x},
      ∀ x, (e x : Fin n → Γ.Realization) = x := by
  have hs := isStep_max h2 hl hloop
  obtain ⟨hs₁, e₁, h₁⟩ := exists_homotopyEquiv_sparse_step hs.1
  obtain ⟨hs₂, e₂, h₂⟩ := exists_homotopyEquiv_sparse_step hs.2
  have h3 : Γ.sparse (fun e => max (l e) (n + 1)) n = {x | Function.Injective x} :=
    sparse_eq_of_lt fun e => (Nat.lt_succ_self n).trans_le (le_max_right _ _)
  refine ⟨(e₁.trans e₂).trans (Homeomorph.setCongr h3).toHomotopyEquiv, fun x => ?_⟩
  have h4 : (e₂ (e₁ x) : Fin n → Γ.Realization) = x := by
    rw [show e₂ (e₁ x) = e₂.toFun (e₁.toFun x) from rfl, h₁, h₂]
    rfl
  exact h4

/-- **Abrams's theorem with the bounds `n - 1` and `n + 1`** (P. Prue, T. Scrimshaw, *Abrams's
stable equivalence for graph braid groups*, 2014, arXiv:0909.5511, Theorem 3.2). Let the edge `e`
of a finite graph be divided into `l e ≥ 2` parts, where `l e ≥ n - 1` for all edges and
`l e ≥ n + 1` for the loops. Then the inclusion of the discretized configuration space into the
space of `n` ordered points on the graph is a homotopy equivalence. For `n ≥ 3` the first condition
follows from the other ones. -/
theorem exists_homotopyEquiv_discretized_of_le [Finite V] [Finite E] (Γ : Multigraph V E) {n : ℕ}
    {l : E → ℕ} (h2 : ∀ e, 2 ≤ l e) (hl : ∀ e, n - 1 ≤ l e)
    (hloop : ∀ e, Γ.ends e false = Γ.ends e true → n + 1 ≤ l e) :
    ∃ e : Γ.discretizedConfiguration l n ≃ₕ OrderedConfiguration Γ.Realization n,
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_discretized_sparse Γ h2 n
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_sparse (Γ := Γ) (n := n) h2 hl hloop
  let g : Γ.discretizedConfiguration l n ≃ₜ Γ.discretized l n :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, injective_of_mem_discretized
        (fun e => one_le_two.trans (h2 e)) x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_configuration_val n).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let g' : {x : Fin n → Γ.Realization | Function.Injective x} ≃ₜ
    OrderedConfiguration Γ.Realization n := Homeomorph.refl _
  refine ⟨((g.toHomotopyEquiv.trans e).trans e').trans g'.toHomotopyEquiv,
    ContinuousMap.ext fun x => Subtype.ext ?_⟩
  change (e' (e.toFun (g x)) : Fin n → Γ.Realization) = x.1.1
  rw [he', he]
  rfl

end TopComb.Multigraph
