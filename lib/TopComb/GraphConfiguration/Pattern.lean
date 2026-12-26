module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import TopComb.GraphConfiguration.Realization

/-!
# Patterns of configurations on a graph

A configuration of `n` points on a graph is described by a *pattern*. Every point has a place: it
rests at a vertex `v`, or it moves on the edge `e` next to one of its ends, or it belongs to the
list of the points in the middle of the edge `e`. Every vertex is occupied by at most one resting or
moving point, and the points on an edge are linearly ordered, such that moving points come first or
last. The patterns with `k` moving points are the `k`-dimensional cubes of the cube complex of
J. Świątkowski: each moving point can be put at the vertex or into the list.

The *star* of a pattern is the open set of the configurations that are close to it. Here the edge
`e` has length `l e ≥ 2`; a resting or moving point has distance less than `1` to its vertex, and it
is closer to this vertex than all other points.

## Main definitions

* `TopComb.Multigraph.Place`, `TopComb.Multigraph.Pattern`: places and patterns, with the partial
  order given by the faces of the cubes.
* `TopComb.Multigraph.Pattern.star`: the star of a pattern.

## Main results

* `TopComb.Multigraph.Pattern.isOpen_star`, `TopComb.Multigraph.Pattern.star_anti`,
  `TopComb.Multigraph.Pattern.exists_mem_star`, `TopComb.Multigraph.Pattern.exists_le_le_mem_star`:
  the stars are open, they decrease with the pattern, they cover the configuration space, and every
  point in the intersection of two stars lies in the star of a pattern above both.

## References

* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v}

/-- **The place of a point** of a configuration on a graph. -/
inductive Place (V : Type u) (E : Type v) : Type (max u v)
  /-- The point rests at a vertex. -/
  | rest (v : V) : Place V E
  /-- The point moves on an edge next to one of its ends. -/
  | move (e : E) (b : Bool) : Place V E
  /-- The point is in the middle of an edge. -/
  | mid (e : E) : Place V E

namespace Place

/-- The edge that contains the point. -/
def edge? : Place V E → Option E
  | rest _ => none
  | move e _ => some e
  | mid e => some e

/-- The vertex that is occupied by the point. -/
def occ (Γ : Multigraph V E) : Place V E → Option V
  | rest v => some v
  | move e b => some (Γ.ends e b)
  | mid _ => none

/-- A moving point can be put at the vertex, or into the middle of the edge. -/
def IsFace (Γ : Multigraph V E) (a b : Place V E) : Prop :=
  a = b ∨ ∃ e c, b = move e c ∧ (a = rest (Γ.ends e c) ∨ a = mid e)

variable {Γ : Multigraph V E} {a b c : Place V E}

theorem IsFace.refl (a : Place V E) : IsFace Γ a a := Or.inl rfl

theorem IsFace.trans (h : IsFace Γ a b) (h' : IsFace Γ b c) : IsFace Γ a c := by
  rcases h' with rfl | ⟨e, d, rfl, h' | h'⟩
  · exact h
  all_goals
    subst h'
    rcases h with rfl | ⟨_, _, h, -⟩
    · exact Or.inr ⟨e, d, rfl, by simp⟩
    · cases h

theorem IsFace.antisymm (h : IsFace Γ a b) (h' : IsFace Γ b a) : a = b := by
  rcases h with h | ⟨e, c, rfl, h | h⟩
  · exact h
  all_goals
    subst h
    rcases h' with h' | ⟨_, _, h', -⟩
    · exact h'.symm
    · cases h'

theorem IsFace.edge?_eq {e : E} (h : IsFace Γ a b) (ha : a.edge? = some e) : b.edge? = some e := by
  rcases h with rfl | ⟨e, c, rfl, rfl | rfl⟩
  exacts [ha, (by cases ha), ha]

theorem IsFace.occ_eq {v : V} (h : IsFace Γ a b) (ha : a.occ Γ = some v) : b.occ Γ = some v := by
  rcases h with rfl | ⟨e, c, rfl, rfl | rfl⟩
  exacts [ha, ha, (by cases ha)]

theorem edge?_eq_none_iff : a.edge? = none ↔ ∃ v, a = rest v := by
  cases a <;> simp [edge?]

instance [Finite V] [Finite E] : Finite (Place V E) := by
  let f : Place V E → V ⊕ (E × Bool) ⊕ E := fun
    | rest v => Sum.inl v
    | move e b => Sum.inr (Sum.inl (e, b))
    | mid e => Sum.inr (Sum.inr e)
  refine Finite.of_injective f fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

end Place

/-- The distance to an end of the point with parameter `t` of an edge of length `l`. -/
def endDist (l : ℕ) : Bool → ℝ → ℝ
  | false, t => l * t
  | true, t => l * (1 - t)

theorem continuous_endDist (l : ℕ) (b : Bool) : Continuous (endDist l b) := by
  cases b <;> (unfold endDist; fun_prop)

theorem endDist_pos {l : ℕ} (hl : 0 < l) (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < endDist l b t := by
  have : (0 : ℝ) < l := by exact_mod_cast hl
  cases b
  exacts [mul_pos this ht.1, mul_pos this (sub_pos.2 ht.2)]

/-- The distances to the two ends add up to the length. -/
theorem endDist_add_endDist_not (l : ℕ) (b : Bool) (t : ℝ) :
    endDist l b t + endDist l (!b) t = l := by
  cases b <;> (simp only [endDist, Bool.not_false, Bool.not_true]; ring)

variable {Γ : Multigraph V E}

/-- The distance to a vertex is given by the distances to the ends. -/
theorem vertexDist_lt_iff {l : E → ℕ} {v : V} {e : E} {x : Γ.Realization} (hx : x ∈ Γ.openEdge e)
    {r : ℝ} (hr : r ≤ 1) :
    vertexDist l v x < r ↔ ∃ b, Γ.ends e b = v ∧ endDist (l e) b (coord e x) < r := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [coord_char ht, char_of_mem ht]
  change Γ.edgeDist l v e t < r ↔ _
  rw [edgeDist_lt_iff hr, Bool.exists_bool]
  rfl

theorem vertexDist_ends_le {l : E → ℕ} {e : E} {x : Γ.Realization} (hx : x ∈ Γ.openEdge e)
    (b : Bool) : vertexDist l (Γ.ends e b) x ≤ endDist (l e) b (coord e x) := by
  by_contra! h
  exact lt_irrefl _ ((vertexDist_lt_iff hx (vertexDist_le_one _ _ _)).2 ⟨b, rfl, h⟩)

/-- Close to an end, the distance to the vertex is the distance to this end. -/
theorem vertexDist_eq_endDist {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {e : E} {x : Γ.Realization}
    (hx : x ∈ Γ.openEdge e) {b : Bool} (h : endDist (l e) b (coord e x) < 1) :
    vertexDist l (Γ.ends e b) x = endDist (l e) b (coord e x) := by
  refine (vertexDist_ends_le hx b).antisymm (not_lt.1 fun h' => ?_)
  obtain ⟨c, -, hc⟩ := (vertexDist_lt_iff hx h.le).1 h'
  have h2 : (2 : ℝ) ≤ l e := by exact_mod_cast hl e
  have h3 := endDist_add_endDist_not (l e) b (coord e x)
  obtain rfl | rfl : c = b ∨ c = !b := by cases b <;> cases c <;> simp
  · exact lt_irrefl _ hc
  · linarith

variable (Γ) in
/-- **The region of a place**: the points that are close to the place. -/
def region (l : E → ℕ) : Place V E → Set Γ.Realization
  | .rest v => {x | vertexDist l v x < 1}
  | .move e b => {x | x ∈ Γ.openEdge e ∧ endDist (l e) b (coord e x) < 1}
  | .mid e => Γ.openEdge e

theorem region_anti {l : E → ℕ} {a b : Place V E} (h : a.IsFace Γ b) :
    Γ.region l b ⊆ Γ.region l a := by
  rcases h with rfl | ⟨e, c, rfl, rfl | rfl⟩
  · exact subset_rfl
  · exact fun x hx => (vertexDist_ends_le hx.1 c).trans_lt hx.2
  · exact fun x hx => hx.1

theorem vertexDist_lt_of_occ {l : E → ℕ} {a : Place V E} {v : V} (h : a.occ Γ = some v)
    {x : Γ.Realization} (hx : x ∈ Γ.region l a) : vertexDist l v x < 1 := by
  cases a with
  | rest u => cases h; exact hx
  | move e b => cases h; exact (vertexDist_ends_le hx.1 b).trans_lt hx.2
  | mid e => cases h

theorem mem_openEdge_of_mem_region {l : E → ℕ} {a : Place V E} {e : E} (h : a.edge? = some e)
    {x : Γ.Realization} (hx : x ∈ Γ.region l a) : x ∈ Γ.openEdge e := by
  cases a with
  | rest v => cases h
  | move e b => cases h; exact hx.1
  | mid e => cases h; exact hx

theorem isOpen_region {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) (a : Place V E) : IsOpen (Γ.region l a) := by
  cases a with
  | rest v =>
    exact isOpen_lt (continuous_vertexDist (fun e => one_le_two.trans (hl e)) v) continuous_const
  | move e b =>
    exact ((continuous_endDist _ b).comp_continuousOn
      (continuousOn_coord e)).isOpen_inter_preimage (isOpen_openEdge e) isOpen_Iio
  | mid e => exact isOpen_openEdge e

/-- A point close to a vertex is the vertex or lies close to an end of an edge. -/
theorem eq_vertex_or_of_vertexDist_lt {l : E → ℕ} {v : V} {x : Γ.Realization}
    (h : vertexDist l v x < 1) :
    x = vertex v ∨ ∃ e b, Γ.ends e b = v ∧ x ∈ Γ.region l (.move e b) := by
  rcases eq_vertex_or_eq_char x with ⟨u, rfl⟩ | ⟨e, t, ht, rfl⟩
  · by_cases h' : u = v
    · exact Or.inl (congrArg vertex h')
    · exact absurd h (vertexDist_vertex_of_ne l h').not_lt
  · obtain ⟨b, hb, h⟩ := (vertexDist_lt_iff (char_mem_openEdge ht) le_rfl).1 h
    exact Or.inr ⟨e, b, hb, char_mem_openEdge ht, h⟩

/-- A point is close to at most one vertex. -/
theorem eq_of_vertexDist_lt {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {x : Γ.Realization} {u v : V}
    (hu : vertexDist l u x < 1) (hv : vertexDist l v x < 1) : u = v := by
  have h2 : ∀ e, (2 : ℝ) ≤ l e := fun e => by exact_mod_cast hl e
  rcases eq_vertex_or_of_vertexDist_lt hu with rfl | ⟨e, b, rfl, he, h⟩
  · by_contra h
    exact hv.ne (vertexDist_vertex_of_ne l h)
  · rcases eq_vertex_or_of_vertexDist_lt hv with rfl | ⟨e', b', rfl, he', h'⟩
    · exact absurd he (vertex_notMem_openEdge _ _)
    · obtain rfl := openEdge_disjoint he he'
      by_cases hb : b' = b
      · rw [hb]
      · have h3 := endDist_add_endDist_not (l e) b (coord e x)
        rw [show (!b) = b' by cases b <;> cases b' <;> simp_all] at h3
        linarith [h2 e]

/-! ### Patterns -/

/-- **A pattern** of `n` points on a graph: the places of the points, and an order of the points on
each edge. -/
structure Pattern (Γ : Multigraph V E) (n : ℕ) where
  /-- The places of the points. -/
  place : Fin n → Place V E
  /-- The order of the points on an edge. -/
  lt : Fin n → Fin n → Prop
  /-- Only points on the same edge are compared. -/
  exists_edge : ∀ i j, lt i j → ∃ e, (place i).edge? = some e ∧ (place j).edge? = some e
  /-- The points on an edge are linearly ordered. -/
  irrefl : ∀ i, ¬lt i i
  /-- The points on an edge are linearly ordered. -/
  trans : ∀ i j k, lt i j → lt j k → lt i k
  /-- The points on an edge are linearly ordered. -/
  total : ∀ i j e, (place i).edge? = some e → (place j).edge? = some e → i ≠ j → lt i j ∨ lt j i
  /-- A point that moves next to the first end is the first point on the edge. -/
  first : ∀ i j e, place i = .move e false → (place j).edge? = some e → j ≠ i → lt i j
  /-- A point that moves next to the second end is the last point on the edge. -/
  last : ∀ i j e, place i = .move e true → (place j).edge? = some e → j ≠ i → lt j i
  /-- A vertex is occupied by at most one point. -/
  occ_inj : ∀ i j v, (place i).occ Γ = some v → (place j).occ Γ = some v → i = j

namespace Pattern

variable {n : ℕ}

@[ext] theorem ext {p q : Γ.Pattern n} (h : p.place = q.place)
    (h' : ∀ i j, p.lt i j ↔ q.lt i j) : p = q := by
  have h1 : p.lt = q.lt := funext fun i => funext fun j => propext (h' i j)
  cases p
  cases q
  congr

theorem asymm (p : Γ.Pattern n) {i j : Fin n} (h : p.lt i j) : ¬p.lt j i := fun h' =>
  p.irrefl i (p.trans i j i h h')

instance [Finite V] [Finite E] : Finite (Γ.Pattern n) := by
  refine Finite.of_injective (fun p : Γ.Pattern n => (p.place, p.lt)) fun p q h => ?_
  exact Pattern.ext (congrArg Prod.fst h) fun i j => by
    rw [show p.lt = q.lt from congrArg Prod.snd h]

/-- **The order of the patterns**: `p ≤ q` if `p` arises from `q` by putting some of the moving
points at their vertices, and others into the middle of their edges. -/
instance : PartialOrder (Γ.Pattern n) where
  le p q := (∀ i, (p.place i).IsFace Γ (q.place i)) ∧
    ∀ i j, p.lt i j ↔ q.lt i j ∧ (p.place i).edge? ≠ none ∧ (p.place j).edge? ≠ none
  le_refl p := ⟨fun i => .refl _, fun i j => ⟨fun h => ⟨h, by
    obtain ⟨e, h1, h2⟩ := p.exists_edge i j h
    simp [h1, h2]⟩, And.left⟩⟩
  le_trans p q r h h' := by
    refine ⟨fun i => (h.1 i).trans (h'.1 i), fun i j => ?_⟩
    rw [h.2, h'.2, and_assoc]
    refine and_congr_right fun _ => ⟨And.right, fun h1 => ⟨?_, h1⟩⟩
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h1.1
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 h1.2
    simp [(h.1 i).edge?_eq he, (h.1 j).edge?_eq he']
  le_antisymm p q h h' := by
    have h1 : p.place = q.place := funext fun i => (h.1 i).antisymm (h'.1 i)
    refine Pattern.ext h1 fun i j => ⟨fun h2 => ((h.2 i j).1 h2).1, fun h2 => ((h'.2 i j).1 h2).1⟩

theorem le_def {p q : Γ.Pattern n} : p ≤ q ↔ (∀ i, (p.place i).IsFace Γ (q.place i)) ∧
    ∀ i j, p.lt i j ↔ q.lt i j ∧ (p.place i).edge? ≠ none ∧ (p.place j).edge? ≠ none := Iff.rfl

/-- **The star of a pattern**: the configurations such that every point lies in the region of its
place, resting and moving points are closer to their vertices than all other points, and the points
on an edge have the given order. -/
def star (l : E → ℕ) (p : Γ.Pattern n) : Set (Fin n → Γ.Realization) :=
  {x | (∀ i, x i ∈ Γ.region l (p.place i)) ∧
    (∀ i v, (p.place i).occ Γ = some v → ∀ j ≠ i, vertexDist l v (x i) < vertexDist l v (x j)) ∧
    ∀ i j e, (p.place i).edge? = some e → p.lt i j → coord e (x i) < coord e (x j)}

/-- The points of a configuration in a star are different. -/
theorem injective_of_mem_star {l : E → ℕ} {p : Γ.Pattern n} {x : Fin n → Γ.Realization}
    (hx : x ∈ p.star l) : Function.Injective x := by
  intro i j h
  by_contra hij
  have key : ∀ i j, i ≠ j → x i = x j → ∀ v, (p.place i).occ Γ ≠ some v := fun i j hij h v hv =>
    (hx.2.1 i v hv j hij.symm).ne (by rw [h])
  have h1 : ∀ i, (∀ v, (p.place i).occ Γ ≠ some v) → ∃ e, (p.place i).edge? = some e := by
    intro i h1
    cases h2 : p.place i with
    | rest v => exact absurd (by rw [h2]; rfl) (h1 v)
    | move e b => exact ⟨e, rfl⟩
    | mid e => exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := h1 i (key i j hij h)
  obtain ⟨e', he'⟩ := h1 j (key j i (Ne.symm hij) h.symm)
  have h2 := mem_openEdge_of_mem_region he (hx.1 i)
  have h3 := mem_openEdge_of_mem_region he' (hx.1 j)
  rw [h] at h2
  obtain rfl := openEdge_disjoint h2 h3
  rcases p.total i j e he he' hij with h4 | h4
  · exact (hx.2.2 i j e he h4).ne (by rw [h])
  · exact (hx.2.2 j i e he' h4).ne (by rw [h])

/-- The star of a pattern is open. -/
theorem isOpen_star {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) (p : Γ.Pattern n) : IsOpen (p.star l) := by
  have hd : ∀ v i, Continuous fun x : Fin n → Γ.Realization => vertexDist l v (x i) := fun v i =>
    (continuous_vertexDist (fun e => one_le_two.trans (hl e)) v).comp (continuous_apply i)
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Γ.region l (p.place i) := eventually_all.2 fun i =>
    (continuous_apply i).continuousAt.eventually ((isOpen_region hl _).mem_nhds (hx.1 i))
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i v, (p.place i).occ Γ = some v → ∀ j ≠ i,
      vertexDist l v (y i) < vertexDist l v (y j) := by
    refine eventually_all.2 fun i => ?_
    cases h : (p.place i).occ Γ with
    | none => exact .of_forall fun y v hv => by cases hv
    | some v =>
      have : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → vertexDist l v (y i) < vertexDist l v (y j) := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : j = i
        · exact .of_forall fun y h => absurd hj h
        · filter_upwards [(hd v i).continuousAt.eventually_lt (hd v j).continuousAt
            (hx.2.1 i v h j hj)] with y hy _ using hy
      filter_upwards [this] with y hy u hu
      cases hu
      exact hy
  have hc : ∀ i e, (p.place i).edge? = some e →
      ContinuousAt (fun y : Fin n → Γ.Realization => coord e (y i)) x := fun i e he =>
    ContinuousAt.comp (f := fun y : Fin n → Γ.Realization => y i)
      ((continuousOn_coord e).continuousAt ((isOpen_openEdge e).mem_nhds
        (mem_openEdge_of_mem_region he (hx.1 i)))) (continuous_apply i).continuousAt
  have h3 : ∀ᶠ y in 𝓝 x, ∀ i j e, (p.place i).edge? = some e → p.lt i j →
      coord e (y i) < coord e (y j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : p.lt i j
    · obtain ⟨e, hi, hj⟩ := p.exists_edge i j hij
      filter_upwards [(hc i e hi).eventually_lt (hc j e hj) (hx.2.2 i j e hi hij)]
        with y hy e' he' _
      rw [hi] at he'
      cases he'
      exact hy
    · exact .of_forall fun y e _ h => absurd h hij
  filter_upwards [h1, h2, h3] with y a b c using ⟨a, b, c⟩

/-- The stars decrease. -/
theorem star_anti (l : E → ℕ) : Antitone (star l : Γ.Pattern n → Set (Fin n → Γ.Realization)) := by
  intro p q h x hx
  refine ⟨fun i => region_anti (h.1 i) (hx.1 i), fun i v hv => hx.2.1 i v ((h.1 i).occ_eq hv),
    fun i j e he hij => hx.2.2 i j e ((h.1 i).edge?_eq he) ((h.2 i j).1 hij).1⟩

/-- The pattern of a configuration, for given places of its points. -/
def ofPoint {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) (x : Fin n → Γ.Realization)
    (hx : Function.Injective x) (a : Fin n → Place V E) (h1 : ∀ i, x i ∈ Γ.region l (a i))
    (h2 : ∀ i v, (a i).occ Γ = some v → ∀ j ≠ i, vertexDist l v (x i) < vertexDist l v (x j)) :
    Γ.Pattern n where
  place := a
  lt i j := ∃ e, (a i).edge? = some e ∧ (a j).edge? = some e ∧ coord e (x i) < coord e (x j)
  exists_edge i j := fun ⟨e, h, h', _⟩ => ⟨e, h, h'⟩
  irrefl i := fun ⟨_, _, _, h⟩ => lt_irrefl _ h
  trans i j k := by
    rintro ⟨e, h, h', h3⟩ ⟨e', h4, h5, h6⟩
    obtain rfl : e = e' := Option.some_injective _ (h'.symm.trans h4)
    exact ⟨e, h, h5, h3.trans h6⟩
  total i j e h h' hij := by
    have hne : coord e (x i) ≠ coord e (x j) := fun h3 => hij (hx (by
      rw [← char_coord (mem_openEdge_of_mem_region h (h1 i)),
        ← char_coord (mem_openEdge_of_mem_region h' (h1 j)), h3]))
    rcases hne.lt_or_gt with h3 | h3
    exacts [Or.inl ⟨e, h, h', h3⟩, Or.inr ⟨e, h', h, h3⟩]
  first i j e h h' hij := by
    refine ⟨e, by rw [h]; rfl, h', ?_⟩
    have h3 := h1 i
    rw [h] at h3
    have h4 := h2 i (Γ.ends e false) (by rw [h]; rfl) j hij
    rw [vertexDist_eq_endDist hl h3.1 h3.2] at h4
    have h5 := h4.trans_le (vertexDist_ends_le (mem_openEdge_of_mem_region h' (h1 j)) false)
    exact lt_of_mul_lt_mul_left h5 (Nat.cast_nonneg _)
  last i j e h h' hij := by
    refine ⟨e, h', by rw [h]; rfl, ?_⟩
    have h3 := h1 i
    rw [h] at h3
    have h4 := h2 i (Γ.ends e true) (by rw [h]; rfl) j hij
    rw [vertexDist_eq_endDist hl h3.1 h3.2] at h4
    have h5 := h4.trans_le (vertexDist_ends_le (mem_openEdge_of_mem_region h' (h1 j)) true)
    have h6 := lt_of_mul_lt_mul_left h5 (Nat.cast_nonneg _)
    linarith
  occ_inj i j v h h' := by
    by_contra hij
    exact lt_asymm (h2 i v h j (Ne.symm hij)) (h2 j v h' i hij)

theorem mem_star_ofPoint {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {x : Fin n → Γ.Realization}
    (hx : Function.Injective x) {a : Fin n → Place V E} (h1 : ∀ i, x i ∈ Γ.region l (a i))
    (h2 : ∀ i v, (a i).occ Γ = some v → ∀ j ≠ i, vertexDist l v (x i) < vertexDist l v (x j)) :
    x ∈ (ofPoint hl x hx a h1 h2).star l := by
  refine ⟨h1, h2, fun i j e he => ?_⟩
  rintro ⟨e', he', -, h⟩
  obtain rfl : e = e' := Option.some_injective _ (he.symm.trans he')
  exact h

/-- A pattern whose star contains `x` lies below the pattern of `x` for finer places. -/
theorem le_ofPoint {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {x : Fin n → Γ.Realization}
    (hx : Function.Injective x) {a : Fin n → Place V E} (h1 : ∀ i, x i ∈ Γ.region l (a i))
    (h2 : ∀ i v, (a i).occ Γ = some v → ∀ j ≠ i, vertexDist l v (x i) < vertexDist l v (x j))
    {p : Γ.Pattern n} (hp : x ∈ p.star l) (hpa : ∀ i, (p.place i).IsFace Γ (a i)) :
    p ≤ ofPoint hl x hx a h1 h2 := by
  refine ⟨hpa, fun i j => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨e, hi, hj⟩ := p.exists_edge i j h
    exact ⟨⟨e, (hpa i).edge?_eq hi, (hpa j).edge?_eq hj, hp.2.2 i j e hi h⟩, by simp [hi], by
      simp [hj]⟩
  · rintro ⟨⟨e, hi, hj, h⟩, hi', hj'⟩
    obtain ⟨e₁, hi'⟩ := Option.ne_none_iff_exists'.1 hi'
    obtain ⟨e₂, hj'⟩ := Option.ne_none_iff_exists'.1 hj'
    obtain rfl := Option.some_injective _ (((hpa i).edge?_eq hi').symm.trans hi)
    obtain rfl := Option.some_injective _ (((hpa j).edge?_eq hj').symm.trans hj)
    refine (p.total i j _ hi' hj' fun h' => ?_).resolve_right fun h' =>
      lt_asymm h (hp.2.2 j i _ hj' h')
    rw [h'] at h
    exact lt_irrefl _ h

/-- The stars cover the configuration space. -/
theorem exists_mem_star {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {x : Fin n → Γ.Realization}
    (hx : Function.Injective x) : ∃ p : Γ.Pattern n, x ∈ p.star l := by
  have h : ∀ i, ∃ a : Place V E, x i ∈ Γ.region l a ∧ ∀ v, a.occ Γ = some v → x i = vertex v := by
    intro i
    rcases eq_vertex_or_eq_char (x i) with ⟨v, h⟩ | ⟨e, t, ht, h⟩
    · refine ⟨.rest v, ?_, fun u hu => by cases hu; exact h⟩
      rw [h]
      change vertexDist l v (vertex v) < 1
      rw [vertexDist_self]
      exact one_pos
    · exact ⟨.mid e, h ▸ char_mem_openEdge ht, fun v hv => by cases hv⟩
  choose a h1 h2 using h
  refine ⟨ofPoint hl x hx a h1 fun i v hv j hj => ?_, mem_star_ofPoint hl hx _ _⟩
  rw [h2 i v hv, vertexDist_self]
  exact vertexDist_pos (fun e => one_le_two.trans (hl e))
    fun h => hj (hx (h.trans (h2 i v hv).symm))

/-- Two places with a common point have a common refinement. -/
theorem exists_isFace_isFace {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {a b : Place V E}
    {x : Γ.Realization} (ha : x ∈ Γ.region l a) (hb : x ∈ Γ.region l b) :
    (∃ c : Place V E, a.IsFace Γ c ∧ b.IsFace Γ c ∧ x ∈ Γ.region l c ∧
      ∀ v, c.occ Γ = some v → a.occ Γ = some v ∨ b.occ Γ = some v) := by
  have h2 : ∀ e, (2 : ℝ) ≤ l e := fun e => by exact_mod_cast hl e
  have hvv : ∀ {u v : V}, vertexDist l u x < 1 → vertexDist l v x < 1 → u = v :=
    eq_of_vertexDist_lt hl
  have hbb : ∀ {e b b'}, x ∈ Γ.region l (.move e b) → x ∈ Γ.region l (.move e b') → b' = b := by
    intro e b b' h h'
    by_contra hb
    have h3 := endDist_add_endDist_not (l e) b (coord e x)
    rw [show (!b) = b' by cases b <;> cases b' <;> simp_all] at h3
    linarith [h2 e, h.2, h'.2]
  have key : ∀ {v e}, x ∈ Γ.region l (.rest v) → x ∈ Γ.openEdge e →
      ∃ b, Γ.ends e b = v ∧ x ∈ Γ.region l (.move e b) := by
    intro v e hv he
    rcases eq_vertex_or_of_vertexDist_lt hv with rfl | ⟨e', b, rfl, he', h⟩
    · exact absurd he (vertex_notMem_openEdge _ _)
    · obtain rfl := openEdge_disjoint he he'
      exact ⟨b, rfl, he, h⟩
  cases a with
  | rest u =>
    cases b with
    | rest v =>
      obtain rfl := hvv ha hb
      exact ⟨_, .refl _, .refl _, ha, fun _ h => Or.inl h⟩
    | move e b =>
      obtain rfl := hvv ha ((vertexDist_ends_le hb.1 b).trans_lt hb.2)
      exact ⟨_, Or.inr ⟨e, b, rfl, Or.inl rfl⟩, .refl _, hb, fun _ h => Or.inr h⟩
    | mid e =>
      obtain ⟨b, rfl, h⟩ := key ha hb
      exact ⟨_, Or.inr ⟨e, b, rfl, Or.inl rfl⟩, Or.inr ⟨e, b, rfl, Or.inr rfl⟩, h,
        fun _ h => Or.inl h⟩
  | move e c =>
    cases b with
    | rest v =>
      obtain rfl := hvv hb ((vertexDist_ends_le ha.1 c).trans_lt ha.2)
      exact ⟨_, .refl _, Or.inr ⟨e, c, rfl, Or.inl rfl⟩, ha, fun _ h => Or.inl h⟩
    | move e' b' =>
      obtain rfl := openEdge_disjoint ha.1 hb.1
      obtain rfl := hbb ha hb
      exact ⟨_, .refl _, .refl _, ha, fun _ h => Or.inl h⟩
    | mid e' =>
      obtain rfl := openEdge_disjoint ha.1 hb
      exact ⟨_, .refl _, Or.inr ⟨e, c, rfl, Or.inr rfl⟩, ha, fun _ h => Or.inl h⟩
  | mid e =>
    cases b with
    | rest v =>
      obtain ⟨b, rfl, h⟩ := key hb ha
      exact ⟨_, Or.inr ⟨e, b, rfl, Or.inr rfl⟩, Or.inr ⟨e, b, rfl, Or.inl rfl⟩, h,
        fun _ h => Or.inr h⟩
    | move e' b' =>
      obtain rfl := openEdge_disjoint ha hb.1
      exact ⟨_, Or.inr ⟨e, b', rfl, Or.inr rfl⟩, .refl _, hb, fun _ h => Or.inr h⟩
    | mid e' =>
      obtain rfl := openEdge_disjoint ha hb
      exact ⟨_, .refl _, .refl _, ha, fun _ h => Or.inl h⟩

/-- Every point in the intersection of two stars lies in the star of a pattern above both. -/
theorem exists_le_le_mem_star {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p q : Γ.Pattern n}
    {x : Fin n → Γ.Realization} (hp : x ∈ p.star l) (hq : x ∈ q.star l) :
    ∃ r : Γ.Pattern n, p ≤ r ∧ q ≤ r ∧ x ∈ r.star l := by
  choose a h1 h2 h3 h4 using fun i => exists_isFace_isFace hl (hp.1 i) (hq.1 i)
  have hx := injective_of_mem_star hp
  have h5 : ∀ i v, (a i).occ Γ = some v → ∀ j ≠ i, vertexDist l v (x i) < vertexDist l v (x j) :=
    fun i v hv => (h4 i v hv).elim (hp.2.1 i v) (hq.2.1 i v)
  exact ⟨ofPoint hl x hx a h3 h5, le_ofPoint hl hx h3 h5 hp h1, le_ofPoint hl hx h3 h5 hq h2,
    mem_star_ofPoint hl hx h3 h5⟩

end Pattern

end TopComb.Multigraph
