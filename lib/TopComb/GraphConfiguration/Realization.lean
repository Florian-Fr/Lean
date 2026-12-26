module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.UnitInterval

/-!
# Finite graphs as one-dimensional complexes

A graph with vertex set `V` and edge set `E`, in which loops and multiple edges are allowed, is
given by the two ends of every edge (`TopComb.Multigraph V E`). The order of the two ends serves
to parametrize the edge by `[0, 1]`. The *realization* of the graph is the quotient of the disjoint
union of `V` and `E × [0, 1]` in which the ends of the edges are identified with vertices.

## Main definitions

* `TopComb.Multigraph`, `TopComb.Multigraph.Realization`: graphs and their realizations. A point is
  a vertex, or a point of an open edge with a parameter in `(0, 1)`.
* `TopComb.Multigraph.char e : ℝ → Γ.Realization`: the characteristic map of the edge `e`, which is
  constant on `(-∞, 0]` and on `[1, ∞)`. The realization has the final topology for these maps.
* `TopComb.Multigraph.openEdge`, `TopComb.Multigraph.coord`: the open edge and its parameter.
* `TopComb.Multigraph.vertexDist l v`: if the edge `e` has length `l e ≥ 1`, this is the smaller
  one of `1` and of the distance to the vertex `v`.

## Main results

* The realization of a finite graph is a compact metrizable space.
* `TopComb.Multigraph.continuousOn_coord`: the parameter is continuous on an open edge.
* `TopComb.Multigraph.tendsto_nhds_vertex`: the sets on which the distance to `v` is small form a
  basis of neighbourhoods of `v`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Filter

namespace TopComb

universe u v

/-- **A graph** with vertex set `V` and edge set `E`; loops and multiple edges are allowed. The edge
`e` has the ends `ends e false` and `ends e true`. -/
structure Multigraph (V : Type u) (E : Type v) where
  /-- The two ends of an edge. -/
  ends : E → Bool → V

namespace Multigraph

variable {V : Type u} {E : Type v}

/-- The degree of a vertex; a loop is counted twice. -/
def degree (Γ : Multigraph V E) (v : V) : ℕ := Nat.card {h : E × Bool // Γ.ends h.1 h.2 = v}

/-- The points of the realization of a graph: the vertices, and the points of the open edges. -/
inductive Realization (Γ : Multigraph V E) : Type (max u v)
  /-- A vertex. -/
  | vertex (v : V) : Realization Γ
  /-- The point of an open edge with a given parameter. -/
  | edge (e : E) (t : Ioo (0 : ℝ) 1) : Realization Γ

export Realization (vertex edge)

variable {Γ : Multigraph V E}

variable (Γ) in
/-- The characteristic map of an edge, extended to `ℝ` by constant maps. -/
def char (e : E) (t : ℝ) : Γ.Realization :=
  if h : t ∈ Ioo (0 : ℝ) 1 then edge e ⟨t, h⟩ else vertex (Γ.ends e (decide (1 ≤ t)))

theorem char_of_mem {e : E} {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : Γ.char e t = edge e ⟨t, h⟩ :=
  dite_eq_left h

theorem char_of_notMem {e : E} {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) :
    Γ.char e t = vertex (Γ.ends e (decide (1 ≤ t))) := dite_eq_right h

theorem char_of_nonpos {e : E} {t : ℝ} (h : t ≤ 0) : Γ.char e t = vertex (Γ.ends e false) := by
  rw [char, dite_eq_right fun h' => h.not_gt h'.1, decide_eq_false (by linarith)]

theorem char_of_one_le {e : E} {t : ℝ} (h : 1 ≤ t) : Γ.char e t = vertex (Γ.ends e true) := by
  rw [char, dite_eq_right fun h' => h.not_gt h'.2, decide_eq_true h]

@[simp] theorem char_zero (e : E) : Γ.char e 0 = vertex (Γ.ends e false) := char_of_nonpos le_rfl

@[simp] theorem char_one (e : E) : Γ.char e 1 = vertex (Γ.ends e true) := char_of_one_le le_rfl

theorem edge_eq_char (e : E) (t : Ioo (0 : ℝ) 1) : (edge e t : Γ.Realization) = Γ.char e t :=
  (char_of_mem t.2).symm

/-- Every point is a vertex or lies in an open edge. -/
theorem eq_vertex_or_eq_char (x : Γ.Realization) :
    (∃ v, x = vertex v) ∨ ∃ e, ∃ t ∈ Ioo (0 : ℝ) 1, x = Γ.char e t := by
  cases x with
  | vertex v => exact Or.inl ⟨v, rfl⟩
  | edge e t => exact Or.inr ⟨e, t, t.2, edge_eq_char e t⟩

theorem char_eq_char_iff {e e' : E} {t t' : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) (h' : t' ∈ Ioo (0 : ℝ) 1) :
    Γ.char e t = Γ.char e' t' ↔ e = e' ∧ t = t' := by
  simp [char_of_mem h, char_of_mem h']

theorem char_ne_vertex {e : E} {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) (v : V) :
    Γ.char e t ≠ vertex v := by
  simp [char_of_mem h]

theorem vertex_injective : Function.Injective (vertex : V → Γ.Realization) := fun _ _ h => by
  simpa using h

/-! ### Topology -/

/-- The final topology for the characteristic maps of the edges. -/
instance : TopologicalSpace Γ.Realization :=
  ⨆ e, TopologicalSpace.coinduced (Γ.char e) inferInstance

theorem isOpen_iff {s : Set Γ.Realization} : IsOpen s ↔ ∀ e, IsOpen (Γ.char e ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem continuous_iff_char {X : Type*} [TopologicalSpace X] {f : Γ.Realization → X} :
    Continuous f ↔ ∀ e, Continuous fun t => f (Γ.char e t) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun e => continuous_coinduced_dom

theorem continuous_char (e : E) : Continuous (Γ.char e) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun e => TopologicalSpace.coinduced (Γ.char e) _) e)

theorem char_max_min (e : E) (t : ℝ) : Γ.char e (max 0 (min 1 t)) = Γ.char e t := by
  rcases le_total t 0 with h | h
  · rw [char_of_nonpos h, max_eq_left ((min_le_right _ _).trans h), char_zero]
  rcases le_total 1 t with h' | h'
  · rw [char_of_one_le h', min_eq_left h', max_eq_right zero_le_one, char_one]
  · rw [min_eq_right h', max_eq_right h]

/-- A function on the realization is continuous if its composition with every characteristic map is
continuous on `[0, 1]`. -/
theorem continuous_of_continuousOn {X : Type*} [TopologicalSpace X] {f : Γ.Realization → X}
    {g : E → ℝ → X} (hg : ∀ e, ContinuousOn (g e) (Icc 0 1))
    (hf : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, f (Γ.char e t) = g e t) : Continuous f := by
  refine continuous_iff_char.2 fun e => ?_
  have h : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h1 : (fun t => f (Γ.char e t)) = fun t => g e (max 0 (min 1 t)) := by
    funext t
    rw [← char_max_min, hf e _ (h t)]
  rw [h1]
  exact (hg e).comp_continuous (by fun_prop) h

variable (Γ) in
/-- The open edge `e`. -/
def openEdge (e : E) : Set Γ.Realization := Γ.char e '' Ioo 0 1

theorem char_mem_openEdge {e : E} {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : Γ.char e t ∈ Γ.openEdge e :=
  mem_image_of_mem _ h

theorem vertex_notMem_openEdge (v : V) (e : E) : (vertex v : Γ.Realization) ∉ Γ.openEdge e := by
  rintro ⟨t, ht, h⟩
  exact char_ne_vertex ht v h

theorem openEdge_disjoint {e e' : E} {x : Γ.Realization} (h : x ∈ Γ.openEdge e)
    (h' : x ∈ Γ.openEdge e') : e = e' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', h⟩ := h'
  exact ((char_eq_char_iff ht' ht).1 h).1.symm

theorem isOpen_openEdge (e : E) : IsOpen (Γ.openEdge e) := by
  classical
  refine isOpen_iff.2 fun e' => ?_
  by_cases h : e' = e
  · subst h
    convert (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)) using 1
    ext t
    refine ⟨?_, fun ht => mem_image_of_mem _ ht⟩
    rintro ⟨t', ht', h⟩
    by_contra h1
    rw [char_of_notMem h1] at h
    exact char_ne_vertex ht' _ h
  · convert isOpen_empty using 1
    refine eq_empty_of_forall_notMem fun t => ?_
    rintro ⟨t', ht', h'⟩
    by_cases h1 : t ∈ Ioo (0 : ℝ) 1
    · exact h ((char_eq_char_iff ht' h1).1 h').1.symm
    · rw [char_of_notMem h1] at h'
      exact char_ne_vertex ht' _ h'

open Classical in
/-- The parameter of a point of the open edge `e`; the value is `0` at the other points. -/
def coord (e : E) : Γ.Realization → ℝ
  | vertex _ => 0
  | edge e' t => if e' = e then t else 0

@[simp] theorem coord_char {e : E} {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : coord e (Γ.char e t) = t := by
  simp [char_of_mem h, coord]

@[simp] theorem coord_vertex (e : E) (v : V) : coord e (vertex v : Γ.Realization) = 0 := rfl

theorem coord_char_of_ne {e e' : E} (h : e' ≠ e) (t : ℝ) : coord e (Γ.char e' t) = 0 := by
  unfold char
  split_ifs <;> simp [coord, h]

theorem coord_mem {e : E} {x : Γ.Realization} (h : x ∈ Γ.openEdge e) :
    coord e x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨t, ht, rfl⟩ := h
  rwa [coord_char ht]

theorem char_coord {e : E} {x : Γ.Realization} (h : x ∈ Γ.openEdge e) :
    Γ.char e (coord e x) = x := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [coord_char ht]

/-- Functions of the parameter that vanish at both ends extend by zero. -/
theorem continuous_mul_coord (e : E) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun x : Γ.Realization => coord e x * (1 - coord e x) * g (coord e x) := by
  classical
  refine continuous_of_continuousOn (g := fun e' t => if e' = e then t * (1 - t) * g t else 0)
    (fun e' => ?_) fun e' t ht => ?_
  · split_ifs
    exacts [Continuous.continuousOn (by fun_prop), continuousOn_const]
  · by_cases h : e' = e
    · subst h
      rw [ite_eq_left rfl]
      rcases ht.1.eq_or_lt with rfl | h0
      · simp
      rcases ht.2.eq_or_lt with rfl | h1
      · simp
      rw [coord_char ⟨h0, h1⟩]
    · simp [coord_char_of_ne h, h]

/-- The parameter is continuous on the open edge. -/
theorem continuousOn_coord (e : E) : ContinuousOn (coord e) (Γ.openEdge e) := by
  have h1 : Continuous fun x : Γ.Realization => coord e x * (1 - coord e x) * coord e x :=
    continuous_mul_coord e continuous_id
  have h2 : Continuous fun x : Γ.Realization => coord e x * (1 - coord e x) * 1 :=
    continuous_mul_coord e continuous_const
  have h3 : ∀ x ∈ Γ.openEdge e, coord e x * (1 - coord e x) ≠ 0 := fun x hx =>
    mul_ne_zero (coord_mem hx).1.ne' (sub_pos.2 (coord_mem hx).2).ne'
  refine (h1.continuousOn.div h2.continuousOn fun x hx => by simpa using h3 x hx).congr
    fun x hx => ?_
  change coord e x = coord e x * (1 - coord e x) * coord e x / (coord e x * (1 - coord e x) * 1)
  rw [mul_one, mul_div_cancel_left₀ _ (h3 x hx)]

/-! ### The distance to a vertex -/

open Classical in
/-- The distance to `v` of the point with parameter `t` of the edge `e`, cut off at `1`, if the edge
has length `l`. -/
def edgeDist (Γ : Multigraph V E) (l : E → ℕ) (v : V) (e : E) (t : ℝ) : ℝ :=
  min (if Γ.ends e false = v then min 1 (l e * t) else 1)
    (if Γ.ends e true = v then min 1 (l e * (1 - t)) else 1)

open Classical in
/-- **The distance to the vertex `v`**, cut off at `1`, if the edge `e` has length `l e ≥ 1`. -/
def vertexDist (l : E → ℕ) (v : V) : Γ.Realization → ℝ
  | vertex u => if u = v then 0 else 1
  | edge e t => Γ.edgeDist l v e t

theorem continuous_edgeDist (l : E → ℕ) (v : V) (e : E) : Continuous (Γ.edgeDist l v e) := by
  unfold edgeDist
  split_ifs <;> fun_prop

theorem edgeDist_le_one (l : E → ℕ) (v : V) (e : E) (t : ℝ) : Γ.edgeDist l v e t ≤ 1 := by
  refine (min_le_left _ _).trans ?_
  split_ifs
  exacts [min_le_left _ _, le_rfl]

/-- The distance is smaller than `r ≤ 1` exactly if the point is close to one of the ends. -/
theorem edgeDist_lt_iff {l : E → ℕ} {v : V} {e : E} {t r : ℝ} (hr : r ≤ 1) :
    Γ.edgeDist l v e t < r ↔
      (Γ.ends e false = v ∧ l e * t < r) ∨ (Γ.ends e true = v ∧ l e * (1 - t) < r) := by
  unfold edgeDist
  rw [min_lt_iff]
  refine or_congr ?_ ?_ <;>
  · split_ifs with h
    · simp [h, hr.not_gt]
    · simp [h, hr]

theorem vertexDist_char {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) (v : V) (e : E) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : vertexDist l v (Γ.char e t) = Γ.edgeDist l v e t := by
  have h1 : (1 : ℝ) ≤ l e := by exact_mod_cast hl e
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero]
    simp only [vertexDist, edgeDist]
    split_ifs <;> simp [h1]
  rcases ht.2.eq_or_lt with rfl | h2
  · rw [char_one]
    simp only [vertexDist, edgeDist]
    split_ifs <;> simp [h1]
  · rw [char_of_mem ⟨h0, h2⟩]
    rfl

@[simp] theorem vertexDist_self (l : E → ℕ) (v : V) :
    vertexDist l v (vertex v : Γ.Realization) = 0 := by simp [vertexDist]

theorem vertexDist_vertex_of_ne (l : E → ℕ) {u v : V} (h : u ≠ v) :
    vertexDist l v (vertex u : Γ.Realization) = 1 := by simp [vertexDist, h]

theorem continuous_vertexDist {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) (v : V) :
    Continuous (vertexDist l v : Γ.Realization → ℝ) :=
  continuous_of_continuousOn (fun e => (continuous_edgeDist l v e).continuousOn)
    fun e _ ht => vertexDist_char hl v e ht

theorem vertexDist_le_one (l : E → ℕ) (v : V) (x : Γ.Realization) : vertexDist l v x ≤ 1 := by
  cases x with
  | vertex u =>
    by_cases h : u = v
    · rw [h, vertexDist_self]
      exact zero_le_one
    · exact (vertexDist_vertex_of_ne l h).le
  | edge e t => exact edgeDist_le_one l v e t

theorem vertexDist_pos {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) {v : V} {x : Γ.Realization}
    (h : x ≠ vertex v) : 0 < vertexDist l v x := by
  cases x with
  | vertex u => rw [vertexDist_vertex_of_ne l fun h' => h (congrArg vertex h')]; exact one_pos
  | edge e t =>
    have h1 : (0 : ℝ) < l e := by exact_mod_cast (hl e)
    refine not_le.1 fun h' => ?_
    have h2 : Γ.edgeDist l v e t < 1 := h'.trans_lt one_pos
    have h3 : 0 < l e * (t : ℝ) := mul_pos h1 t.2.1
    have h4 : 0 < l e * (1 - (t : ℝ)) := mul_pos h1 (sub_pos.2 t.2.2)
    have h5 : ¬Γ.edgeDist l v e t < min 1 (min (l e * (t : ℝ)) (l e * (1 - (t : ℝ)))) := by
      rw [edgeDist_lt_iff (min_le_left _ _)]
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact h.not_ge ((min_le_right _ _).trans (min_le_left _ _))
      · exact h.not_ge ((min_le_right _ _).trans (min_le_right _ _))
    exact h5 (h'.trans_lt (lt_min one_pos (lt_min h3 h4)))

theorem vertexDist_nonneg {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) (v : V) (x : Γ.Realization) :
    0 ≤ vertexDist l v x := by
  by_cases h : x = vertex v
  · rw [h, vertexDist_self]
  · exact (vertexDist_pos hl h).le

/-! ### Compactness and metrizability -/

/-- The coordinates that separate the points. -/
def coordinates (Γ : Multigraph V E) (x : Γ.Realization) : (V → ℝ) × (E → ℝ) × (E → ℝ) :=
  (fun v => vertexDist (fun _ => 1) v x, fun e => coord e x * (1 - coord e x) * 1,
    fun e => coord e x * (1 - coord e x) * coord e x)

theorem continuous_coordinates : Continuous Γ.coordinates :=
  (continuous_pi fun v => continuous_vertexDist (fun _ => le_rfl) v).prodMk
    ((continuous_pi fun e => continuous_mul_coord e continuous_const).prodMk
      (continuous_pi fun e => continuous_mul_coord e continuous_id))

theorem injective_coordinates : Function.Injective Γ.coordinates := by
  intro x y h
  have h1 : ∀ v, vertexDist (fun _ => 1) v x = vertexDist (fun _ => 1) v y := fun v =>
    congrFun (congrArg Prod.fst h) v
  have h2 : ∀ e, coord e x * (1 - coord e x) * 1 = coord e y * (1 - coord e y) * 1 := fun e =>
    congrFun (congrArg (fun z => z.2.1) h) e
  have h3 : ∀ e, coord e x * (1 - coord e x) * coord e x =
      coord e y * (1 - coord e y) * coord e y := fun e =>
    congrFun (congrArg (fun z => z.2.2) h) e
  have key : ∀ {x y : Γ.Realization}, (∀ e, coord e x * (1 - coord e x) * 1 =
      coord e y * (1 - coord e y) * 1) → (∀ e, coord e x * (1 - coord e x) * coord e x =
      coord e y * (1 - coord e y) * coord e y) → ∀ {e}, x ∈ Γ.openEdge e → x = y := by
    intro x y h2 h3 e hx
    have h4 : 0 < coord e x * (1 - coord e x) :=
      mul_pos (coord_mem hx).1 (sub_pos.2 (coord_mem hx).2)
    have h5 := h2 e
    have h6 := h3 e
    simp only [mul_one] at h5
    rw [← h5] at h6
    have h7 : coord e x = coord e y := mul_left_cancel₀ h4.ne' h6
    rcases eq_vertex_or_eq_char y with ⟨v, rfl⟩ | ⟨e', t, ht, rfl⟩
    · rw [h7, coord_vertex, zero_mul] at h4
      exact absurd h4 (lt_irrefl _)
    · by_cases he : e' = e
      · subst he
        rw [coord_char ht] at h7
        rw [← char_coord hx, h7]
      · rw [h7, coord_char_of_ne he, zero_mul] at h4
        exact absurd h4 (lt_irrefl _)
  rcases eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
  · rcases eq_vertex_or_eq_char y with ⟨u, rfl⟩ | ⟨e, t, ht, rfl⟩
    · by_contra h'
      have h4 := h1 v
      rw [vertexDist_self, vertexDist_vertex_of_ne _ fun h5 => h' (congrArg vertex h5.symm)] at h4
      exact zero_ne_one h4
    · exact (key (fun e => (h2 e).symm) (fun e => (h3 e).symm) (char_mem_openEdge ht)).symm
  · exact key h2 h3 (char_mem_openEdge ht)

instance : T2Space Γ.Realization :=
  T2Space.of_injective_continuous injective_coordinates continuous_coordinates

instance [Finite V] [Finite E] : CompactSpace Γ.Realization := by
  refine ⟨?_⟩
  have h : (univ : Set Γ.Realization) = range vertex ∪ ⋃ e, Γ.char e '' Icc 0 1 := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rcases eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨e, t, Ioo_subset_Icc_self ht, rfl⟩)
  rw [h]
  exact (finite_range _).isCompact.union
    (isCompact_iUnion fun e => isCompact_Icc.image (continuous_char e))

instance [Finite V] [Finite E] : MetrizableSpace Γ.Realization :=
  (continuous_coordinates.isClosedEmbedding injective_coordinates).metrizableSpace

/-- **Neighbourhoods of a vertex.** A function converges to the vertex `v` if its distance to `v`
converges to `0`. -/
theorem tendsto_nhds_vertex [Finite V] [Finite E] {l : E → ℕ} (hl : ∀ e, 1 ≤ l e) {v : V}
    {T : Type*} {F : Filter T} {f : T → Γ.Realization}
    (h : Tendsto (fun x => vertexDist l v (f x)) F (𝓝 0)) : Tendsto f F (𝓝 (vertex v)) := by
  rw [tendsto_nhds]
  intro s hs hv
  rcases sᶜ.eq_empty_or_nonempty with h1 | h1
  · rw [compl_empty_iff.1 h1]
    exact univ_mem
  obtain ⟨x, hx, hmin⟩ := hs.isClosed_compl.isCompact.exists_isMinOn h1
    (continuous_vertexDist hl v).continuousOn
  have hpos : 0 < vertexDist l v x := vertexDist_pos hl fun h' => hx (h' ▸ hv)
  filter_upwards [h.eventually_lt_const hpos] with y hy
  by_contra h2
  exact hy.not_ge (hmin h2)

end Multigraph

end TopComb
