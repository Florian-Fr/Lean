module

public import TopComb.GraphConfiguration.Realization
public import Mathlib.Topology.EMetricSpace.Basic

/-!
# Walks in graphs with edge lengths

Let `Γ : Multigraph V E` be a graph, in which loops and multiple edges are allowed, and let
`ℓ e ≥ 0` be a length for every edge `e`. A walk is a list of oriented edges, the end of each being
the start of the next one (`IsWalk`). The distance `vertexEDist Γ ℓ u v` of two vertices is the
infimum of the lengths of the walks from `u` to `v`; it is `∞` if there is no walk.

* `edist_le_vertexEDist`: the universal property of this distance.
* `exists_isWalk_walkLength_eq`: if there are only finitely many different lengths, and all are
  positive, then the infimum is attained.
* `HasLengthsBoundedBelow.vertexEDist_eq_zero_iff`: different vertices have a positive distance if
  the lengths of the edges at each vertex are bounded below (`HasLengthsBoundedBelow`), for example
  if the graph is locally finite.
* `IsConnected`, `IsTree`: connected graphs and trees.
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace TopComb.MetricGraphs

variable {V E : Type*}

/-! ### Walks -/

/-- `IsWalk Γ u L v`: the list `L` of oriented edges is a **walk** from `u` to `v` in the graph `Γ`.
The pair `(e, b)` stands for the edge `e`, traversed from its end `ends e b` to the other end. -/
def IsWalk (Γ : Multigraph V E) : V → List (E × Bool) → V → Prop
  | u, [], v => u = v
  | u, p :: L, v => Γ.ends p.1 p.2 = u ∧ IsWalk Γ (Γ.ends p.1 !p.2) L v

/-- The **length** of a list of oriented edges. -/
def walkLength (ℓ : E → ℝ≥0) (L : List (E × Bool)) : ℝ≥0 := (L.map fun p => ℓ p.1).sum

variable {Γ : Multigraph V E} {ℓ : E → ℝ≥0} {u v w : V} {L M : List (E × Bool)} {p : E × Bool}

@[simp] theorem isWalk_nil : IsWalk Γ u [] v ↔ u = v := Iff.rfl

@[simp] theorem isWalk_cons :
    IsWalk Γ u (p :: L) v ↔ Γ.ends p.1 p.2 = u ∧ IsWalk Γ (Γ.ends p.1 !p.2) L v := Iff.rfl

theorem isWalk_append : IsWalk Γ u (L ++ M) v ↔ ∃ w, IsWalk Γ u L w ∧ IsWalk Γ w M v := by
  induction L generalizing u with
  | nil => simp
  | cons p L ih => simp only [List.cons_append, isWalk_cons, ih, and_assoc, exists_and_left]

theorem IsWalk.append (h : IsWalk Γ u L w) (h' : IsWalk Γ w M v) : IsWalk Γ u (L ++ M) v :=
  isWalk_append.2 ⟨w, h, h'⟩

theorem isWalk_singleton (e : E) (b : Bool) : IsWalk Γ (Γ.ends e b) [(e, b)] (Γ.ends e !b) := by
  simp

/-- The walk in the opposite direction. -/
def reverseWalk (L : List (E × Bool)) : List (E × Bool) := (L.map fun p => (p.1, !p.2)).reverse

theorem IsWalk.reverse (h : IsWalk Γ u L v) : IsWalk Γ v (reverseWalk L) u := by
  induction L generalizing u with
  | nil => exact Eq.symm h
  | cons p L ih =>
    obtain ⟨rfl, h⟩ := h
    simpa [reverseWalk] using (ih h).append (isWalk_singleton p.1 !p.2)

theorem mem_reverseWalk {e : E} {b : Bool} : (e, b) ∈ reverseWalk L ↔ (e, !b) ∈ L := by
  simp only [reverseWalk, List.mem_reverse, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨e, b, h, rfl, rfl⟩
    simpa using h
  · exact fun h => ⟨e, !b, h, rfl, by simp⟩

@[simp] theorem walkLength_nil : walkLength ℓ [] = 0 := rfl

@[simp] theorem walkLength_cons : walkLength ℓ (p :: L) = ℓ p.1 + walkLength ℓ L := by
  simp [walkLength]

@[simp] theorem walkLength_append : walkLength ℓ (L ++ M) = walkLength ℓ L + walkLength ℓ M := by
  simp [walkLength]

@[simp] theorem walkLength_reverseWalk : walkLength ℓ (reverseWalk L) = walkLength ℓ L := by
  simp [walkLength, reverseWalk, List.sum_reverse, Function.comp_def]

/-- If all edges have length `1`, then the length of a walk is the number of its edges. -/
theorem walkLength_one : walkLength (fun _ : E => 1) L = L.length := by
  simp [walkLength]

/-! ### The distance of vertices -/

variable (Γ ℓ) in
/-- The **distance of two vertices** of a graph with edge lengths: the infimum of the lengths of the
walks between them. -/
def vertexEDist (u v : V) : ℝ≥0∞ :=
  ⨅ (L : List (E × Bool)) (_ : IsWalk Γ u L v), (walkLength ℓ L : ℝ≥0∞)

theorem IsWalk.vertexEDist_le (h : IsWalk Γ u L v) : vertexEDist Γ ℓ u v ≤ walkLength ℓ L :=
  iInf₂_le L h

theorem vertexEDist_lt_iff {c : ℝ≥0∞} :
    vertexEDist Γ ℓ u v < c ↔ ∃ L, IsWalk Γ u L v ∧ (walkLength ℓ L : ℝ≥0∞) < c := by
  simp only [vertexEDist, iInf_lt_iff, exists_prop]

theorem le_vertexEDist_iff {c : ℝ≥0∞} :
    c ≤ vertexEDist Γ ℓ u v ↔ ∀ L, IsWalk Γ u L v → c ≤ walkLength ℓ L := by
  simp only [vertexEDist, le_iInf_iff]

@[simp] theorem vertexEDist_self (u : V) : vertexEDist Γ ℓ u u = 0 := by
  simpa using IsWalk.vertexEDist_le (ℓ := ℓ) (isWalk_nil (Γ := Γ).2 (rfl : u = u))

theorem vertexEDist_comm (u v : V) : vertexEDist Γ ℓ u v = vertexEDist Γ ℓ v u := by
  have h (u v : V) : vertexEDist Γ ℓ u v ≤ vertexEDist Γ ℓ v u := by
    refine le_vertexEDist_iff.2 fun L hL => ?_
    simpa using hL.reverse.vertexEDist_le (ℓ := ℓ)
  exact (h u v).antisymm (h v u)

theorem vertexEDist_triangle (u v w : V) :
    vertexEDist Γ ℓ u w ≤ vertexEDist Γ ℓ u v + vertexEDist Γ ℓ v w := by
  rw [vertexEDist.eq_1 Γ ℓ u v, vertexEDist.eq_1 Γ ℓ v w]
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun L hL => le_iInf₂ fun M hM => ?_
  simpa using (hM.append hL).vertexEDist_le (ℓ := ℓ)

/-- The ends of an edge have distance at most the length of the edge. -/
theorem vertexEDist_ends_le (e : E) (b : Bool) :
    vertexEDist Γ ℓ (Γ.ends e b) (Γ.ends e !b) ≤ ℓ e := by
  simpa using (isWalk_singleton e b).vertexEDist_le (ℓ := ℓ)

/-- **The universal property of the distance of vertices**: a map from the vertices to a space such
that the images of the ends of each edge have distance at most the length of the edge does not
increase distances. -/
theorem edist_le_vertexEDist {X : Type*} [PseudoEMetricSpace X] {f : V → X}
    (hf : ∀ e, edist (f (Γ.ends e false)) (f (Γ.ends e true)) ≤ ℓ e) (u v : V) :
    edist (f u) (f v) ≤ vertexEDist Γ ℓ u v := by
  refine le_vertexEDist_iff.2 fun L hL => ?_
  induction L generalizing u with
  | nil => simp [show u = v from hL]
  | cons p L ih =>
    obtain ⟨rfl, hL⟩ := hL
    refine (edist_triangle _ (f (Γ.ends p.1 !p.2)) _).trans ?_
    rw [walkLength_cons, ENNReal.coe_add]
    refine add_le_add ?_ (ih _ hL)
    obtain ⟨e, _ | _⟩ := p
    · exact hf e
    · rw [edist_comm]
      exact hf e

theorem vertexEDist_ne_top_iff : vertexEDist Γ ℓ u v ≠ ∞ ↔ ∃ L, IsWalk Γ u L v := by
  rw [← lt_top_iff_ne_top, vertexEDist_lt_iff]
  exact exists_congr fun L => and_iff_left ENNReal.coe_lt_top

/-- If all edges have length `1`, then the distance is attained and a natural number. -/
theorem exists_isWalk_length_eq (h : vertexEDist Γ (fun _ => 1) u v ≠ ∞) :
    ∃ L, IsWalk Γ u L v ∧ (L.length : ℝ≥0∞) = vertexEDist Γ (fun _ => 1) u v := by
  classical
  have h1 : ∃ n L, IsWalk Γ u L v ∧ L.length = n :=
    let ⟨L, hL⟩ := vertexEDist_ne_top_iff.1 h; ⟨_, L, hL, rfl⟩
  obtain ⟨L, hL, hn⟩ := Nat.find_spec h1
  refine ⟨L, hL, le_antisymm (le_vertexEDist_iff.2 fun M hM => ?_) ?_⟩
  · rw [walkLength_one, hn]
    exact_mod_cast Nat.find_min' h1 ⟨M, hM, rfl⟩
  · simpa [walkLength_one] using hL.vertexEDist_le (ℓ := fun _ => 1)

/-- The sums of at most `n` elements of a finite set of numbers form a finite set. -/
private theorem finite_setOf_walkLength (h : (range ℓ).Finite) (n : ℕ) :
    {c : ℝ≥0 | ∃ L : List (E × Bool), L.length ≤ n ∧ walkLength ℓ L = c}.Finite := by
  induction n with
  | zero =>
    refine (finite_singleton 0).subset ?_
    rintro c ⟨L, hL, rfl⟩
    simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)]
  | succ n ih =>
    refine ((finite_singleton 0).union (h.image2 (· + ·) ih)).subset ?_
    rintro c ⟨_ | ⟨p, L⟩, hL, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨ℓ p.1, mem_range_self _, _, ⟨L, Nat.le_of_succ_le_succ hL, rfl⟩, by simp⟩

/-- **The infimum is attained** if all edges have a positive length and only finitely many numbers
occur as lengths, for example in a finite graph. -/
theorem exists_isWalk_walkLength_eq (hpos : ∀ e, 0 < ℓ e) (hfin : (range ℓ).Finite)
    (h : vertexEDist Γ ℓ u v ≠ ∞) :
    ∃ L, IsWalk Γ u L v ∧ (walkLength ℓ L : ℝ≥0∞) = vertexEDist Γ ℓ u v := by
  obtain ⟨L₀, hL₀⟩ := vertexEDist_ne_top_iff.1 h
  rcases isEmpty_or_nonempty E with hE | hE
  · obtain rfl : L₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun p => (hE.false p.1).elim
    obtain rfl : u = v := hL₀
    exact ⟨[], rfl, by simp⟩
  obtain ⟨_, ⟨e₀, rfl⟩, he₀⟩ := hfin.exists_minimal (range_nonempty ℓ)
  have hmin (e : E) : ℓ e₀ ≤ ℓ e := by
    by_contra! h'
    exact h'.not_ge (he₀ (mem_range_self e) h'.le)
  have hle (L : List (E × Bool)) : L.length * ℓ e₀ ≤ walkLength ℓ L := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.length_cons, Nat.cast_succ, add_one_mul, walkLength_cons, add_comm]
      exact add_le_add (hmin _) ih
  obtain ⟨n, hn⟩ := exists_nat_ge (walkLength ℓ L₀ / ℓ e₀)
  have hlen {L : List (E × Bool)} (hL : walkLength ℓ L ≤ walkLength ℓ L₀) : L.length ≤ n := by
    have h1 : (L.length : ℝ≥0) ≤ n :=
      ((le_div_iff₀ (hpos e₀)).2 ((hle L).trans hL)).trans hn
    exact_mod_cast h1
  have hS : {c : ℝ≥0 | ∃ L, IsWalk Γ u L v ∧ walkLength ℓ L = c ∧ c ≤ walkLength ℓ L₀}.Finite :=
    (finite_setOf_walkLength hfin n).subset fun c ⟨L, _, h2, h3⟩ => ⟨L, hlen (h2 ▸ h3), h2⟩
  obtain ⟨_, ⟨L, hL, rfl, hL'⟩, hmin'⟩ := hS.exists_minimal ⟨_, L₀, hL₀, rfl, le_rfl⟩
  refine ⟨L, hL, le_antisymm (le_vertexEDist_iff.2 fun M hM => ?_) hL.vertexEDist_le⟩
  rw [ENNReal.coe_le_coe]
  by_contra! h'
  exact h'.not_ge (hmin' ⟨M, hM, rfl, h'.le.trans hL'⟩ h'.le)

/-! ### Different vertices have positive distance -/

variable (Γ ℓ) in
/-- The **lengths of the edges at each vertex are bounded below** by a positive number. This holds
if all lengths are at least some `ε > 0`, and if the graph is locally finite with positive lengths.
-/
def HasLengthsBoundedBelow : Prop :=
  ∀ v, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ e b, Γ.ends e b = v → ε ≤ ℓ e

variable (Γ) in
/-- A graph is **locally finite** if each vertex is an end of finitely many edges only. -/
def IsLocallyFinite : Prop := ∀ v, {p : E × Bool | Γ.ends p.1 p.2 = v}.Finite

theorem hasLengthsBoundedBelow_of_le {ε : ℝ≥0} (hε : 0 < ε) (h : ∀ e, ε ≤ ℓ e) :
    HasLengthsBoundedBelow Γ ℓ := fun _ => ⟨ε, hε, fun e _ _ => h e⟩

theorem IsLocallyFinite.hasLengthsBoundedBelow (h : IsLocallyFinite Γ) (hpos : ∀ e, 0 < ℓ e) :
    HasLengthsBoundedBelow Γ ℓ := by
  intro v
  rcases eq_empty_or_nonempty {p : E × Bool | Γ.ends p.1 p.2 = v} with he | he
  · exact ⟨1, one_pos, fun e b hb => absurd (show (e, b) ∈ _ from hb) (he ▸ notMem_empty _)⟩
  · obtain ⟨p, -, hp⟩ := exists_min_image _ (fun p : E × Bool => ℓ p.1) (h v) he
    exact ⟨ℓ p.1, hpos _, fun e b hb => hp (e, b) hb⟩

theorem HasLengthsBoundedBelow.pos (h : HasLengthsBoundedBelow Γ ℓ) (e : E) : 0 < ℓ e :=
  let ⟨_, hε, h'⟩ := h (Γ.ends e false); hε.trans_le (h' e false rfl)

theorem isLocallyFinite_of_finite [Finite E] : IsLocallyFinite Γ := fun _ => Set.toFinite _

/-- If all edges at `u` have length at least `ε`, then all other vertices have distance at least `ε`
from `u`. -/
theorem le_vertexEDist_of_ne {ε : ℝ≥0} (h : ∀ e b, Γ.ends e b = u → ε ≤ ℓ e) (huv : u ≠ v) :
    (ε : ℝ≥0∞) ≤ vertexEDist Γ ℓ u v := by
  refine le_vertexEDist_iff.2 fun L hL => ?_
  cases L with
  | nil => exact absurd hL huv
  | cons p L =>
    rw [walkLength_cons, ENNReal.coe_le_coe]
    exact (h p.1 p.2 hL.1).trans le_self_add

theorem HasLengthsBoundedBelow.vertexEDist_eq_zero_iff (h : HasLengthsBoundedBelow Γ ℓ) :
    vertexEDist Γ ℓ u v = 0 ↔ u = v := by
  refine ⟨fun h0 => ?_, fun h => h ▸ vertexEDist_self u⟩
  by_contra huv
  obtain ⟨ε, hε, h'⟩ := h u
  have := le_vertexEDist_of_ne h' huv
  rw [h0, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at this
  exact hε.ne' this

/-! ### Comparison of graphs with the same vertices -/

/-- If the ends of each edge of `Γ'` have distance at most its length in `Γ`, then distances in `Γ`
are at most the distances in `Γ'`. -/
theorem vertexEDist_le_of_forall_edge {E' : Type*} {Γ' : Multigraph V E'} {ℓ' : E' → ℝ≥0}
    (h : ∀ e, vertexEDist Γ ℓ (Γ'.ends e false) (Γ'.ends e true) ≤ ℓ' e) (u v : V) :
    vertexEDist Γ ℓ u v ≤ vertexEDist Γ' ℓ' u v := by
  let _ : PseudoEMetricSpace V :=
    { edist := vertexEDist Γ ℓ
      edist_self := vertexEDist_self
      edist_comm := vertexEDist_comm
      edist_triangle := vertexEDist_triangle }
  exact edist_le_vertexEDist (X := V) (f := id) h u v

/-! ### Connected graphs and trees -/

variable (Γ) in
/-- A graph is **connected** if it has a vertex and any two vertices are joined by a walk. -/
structure IsConnected : Prop where
  /-- There is a vertex. -/
  nonempty : Nonempty V
  /-- Any two vertices are joined by a walk. -/
  exists_isWalk : ∀ u v, ∃ L, IsWalk Γ u L v

variable (Γ) in
/-- A graph is a **tree** if it is connected and if each edge separates its ends: every walk between
the ends of an edge uses this edge. In particular there are no loops and no multiple edges. -/
structure IsTree : Prop extends IsConnected Γ where
  /-- A walk between the ends of an edge uses the edge. -/
  mem_of_isWalk : ∀ e L, IsWalk Γ (Γ.ends e false) L (Γ.ends e true) → ∃ b, (e, b) ∈ L

theorem IsConnected.vertexEDist_ne_top (h : IsConnected Γ) (u v : V) : vertexEDist Γ ℓ u v ≠ ∞ :=
  vertexEDist_ne_top_iff.2 (h.exists_isWalk u v)

end TopComb.MetricGraphs
