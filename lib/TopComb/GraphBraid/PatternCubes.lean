module

public import TopComb.CubeComplexes.Contractible
public import TopComb.GraphConfiguration.PatternCount

/-!
# The cube complex of the patterns of a graph without loops

Let `Γ` be a graph without loops; several edges may have the same ends. The patterns of `n` points
on `Γ` are the cells of a cubical complex, the cube complex of J. Świątkowski: the vertices are the
patterns without moving points, and the vertices of the cube of a pattern arise by putting every
moving point at its vertex or into the middle of its edge. All links of this complex are flag
complexes.

## Main definitions

* `TopComb.Multigraph.HasNoLoops`: the two ends of every edge are different.
* `TopComb.Multigraph.Pattern.IsStill`: the patterns without moving points.
* `TopComb.Multigraph.patternComplex`: the cubical complex of the patterns.

## Main results

* `TopComb.Multigraph.patternCellEquiv`: the poset of cells of the cubical complex is the poset of
  the patterns.
* `TopComb.Multigraph.hasFlagLinks_patternComplex`: **the cube complex of the patterns has flag
  links.**

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, thesis, University of California,
  Berkeley, 2000.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set TopComb.CubeComplexes

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

/-- A graph without loops: the two ends of every edge are different. -/
def HasNoLoops (Γ : Multigraph V E) : Prop := ∀ e, Γ.ends e false ≠ Γ.ends e true

theorem HasNoLoops.ends_injective (hΓ : Γ.HasNoLoops) (e : E) : Function.Injective (Γ.ends e) := by
  intro b c h
  cases b <;> cases c
  exacts [rfl, absurd h (hΓ e), absurd h.symm (hΓ e), rfl]

/-! ### Places without motion -/

namespace Place

/-- The place of a point that does not move. -/
def IsStill (a : Place V E) : Prop := ∀ e b, a ≠ move e b

variable (Γ) in
/-- Put a moving point at its vertex. -/
def toRest : Place V E → Place V E
  | rest v => rest v
  | move e b => rest (Γ.ends e b)
  | mid e => mid e

/-- Put a moving point into the middle of its edge. -/
def toMid : Place V E → Place V E
  | rest v => rest v
  | move e _ => mid e
  | mid e => mid e

variable {a a' b c c' : Place V E}

theorem isStill_toRest (a : Place V E) : (a.toRest Γ).IsStill := by
  intro e b
  cases a <;> simp [toRest]

theorem isStill_toMid (a : Place V E) : a.toMid.IsStill := by
  intro e b
  cases a <;> simp [toMid]

theorem isFace_toRest (a : Place V E) : (a.toRest Γ).IsFace Γ a := by
  cases a with
  | move e b => exact Or.inr ⟨e, b, rfl, Or.inl rfl⟩
  | _ => exact .refl _

theorem isFace_toMid (a : Place V E) : a.toMid.IsFace Γ a := by
  cases a with
  | move e b => exact Or.inr ⟨e, b, rfl, Or.inr rfl⟩
  | _ => exact .refl _

theorem edge?_toMid (a : Place V E) : a.toMid.edge? = a.edge? := by cases a <;> rfl

theorem toRest_of_isStill (h : a.IsStill) : a.toRest Γ = a := by
  cases a with
  | move e b => exact absurd rfl (h e b)
  | _ => rfl

theorem toMid_of_isStill (h : a.IsStill) : a.toMid = a := by
  cases a with
  | move e b => exact absurd rfl (h e b)
  | _ => rfl

theorem toMid_ne_toRest (h : ¬a.IsStill) : a.toMid ≠ a.toRest Γ := by
  cases a with
  | move e b => simp [toMid, toRest]
  | _ => exact absurd (fun _ _ => by simp) h

theorem IsFace.eq_of_isStill (h : a.IsFace Γ b) (hb : b.IsStill) : a = b := by
  rcases h with h | ⟨e, c, h, -⟩
  exacts [h, absurd h (hb e c)]

theorem IsFace.isStill (h : a.IsFace Γ b) (hb : b.IsStill) : a.IsStill := by
  rwa [h.eq_of_isStill hb]

/-- The faces of a place. -/
theorem isFace_iff_eq : a.IsFace Γ b ↔ a = b ∨ a = b.toRest Γ ∨ a = b.toMid := by
  constructor
  · rintro (h | ⟨e, c, rfl, h | h⟩)
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · rintro (rfl | rfl | rfl)
    exacts [.refl _, isFace_toRest _, isFace_toMid _]

theorem IsFace.eq_or_of_isStill (h : a.IsFace Γ b) (ha : a.IsStill) :
    a = b.toRest Γ ∨ a = b.toMid := by
  rcases isFace_iff_eq.1 h with rfl | h
  · exact Or.inl (toRest_of_isStill ha).symm
  · exact h

/-- A moving place has only two faces without motion. -/
theorem eq_of_ne_of_isFace (ha : a.IsStill) (hb : b.IsStill) (hc : c.IsStill) (hab : a ≠ b)
    (hac : a ≠ c) {d : Place V E} (h : a.IsFace Γ d) (h' : b.IsFace Γ d) (h'' : c.IsFace Γ d) :
    b = c := by
  rcases h.eq_or_of_isStill ha with h | h <;> rcases h'.eq_or_of_isStill hb with h' | h' <;>
    rcases h''.eq_or_of_isStill hc with h'' | h'' <;> simp_all

/-- In a graph without loops, a moving place is given by two different faces. -/
theorem eq_of_two_faces (hΓ : Γ.HasNoLoops) (ha : a.IsStill) (hb : b.IsStill) (hab : a ≠ b)
    (h : a.IsFace Γ c) (h' : b.IsFace Γ c) (k : a.IsFace Γ c') (k' : b.IsFace Γ c') : c = c' := by
  have key : ∀ {d : Place V E}, a.IsFace Γ d → b.IsFace Γ d →
      ∃ e i, d = move e i ∧ ((a = rest (Γ.ends e i) ∧ b = mid e) ∨
        (a = mid e ∧ b = rest (Γ.ends e i))) := by
    intro d h h'
    cases d with
    | move e i =>
      refine ⟨e, i, rfl, ?_⟩
      rcases h.eq_or_of_isStill ha with h | h <;> rcases h'.eq_or_of_isStill hb with h' | h' <;>
        simp_all [toRest, toMid]
    | rest v =>
      exact absurd ((h.eq_of_isStill fun _ _ => by simp).trans
        (h'.eq_of_isStill fun _ _ => by simp).symm) hab
    | mid v =>
      exact absurd ((h.eq_of_isStill fun _ _ => by simp).trans
        (h'.eq_of_isStill fun _ _ => by simp).symm) hab
  obtain ⟨e, i, rfl, h | h⟩ := key h h' <;> obtain ⟨e', i', rfl, k | k⟩ := key k k' <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [rest.injEq, mid.injEq, reduceCtorEq,
      and_false] at k
  · obtain ⟨h1, rfl⟩ := k
    rw [hΓ.ends_injective _ h1]
  · obtain ⟨rfl, h1⟩ := k
    rw [hΓ.ends_injective _ h1]

end Place

namespace Pattern

variable {n : ℕ}

/-! ### Patterns below a common pattern -/

/-- Patterns below a common pattern are compared by their places. -/
theorem le_of_isFace {p p' q : Γ.Pattern n} (hp : p ≤ q) (hp' : p' ≤ q)
    (h : ∀ i, (p.place i).IsFace Γ (p'.place i)) : p ≤ p' := by
  refine ⟨h, fun i j => ?_⟩
  rw [hp.2, hp'.2]
  refine ⟨fun h' => ⟨⟨h'.1, ?_, ?_⟩, h'.2⟩, fun h' => ⟨h'.1.1, h'.2⟩⟩
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h'.2.1
    simp [(h i).edge?_eq he]
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h'.2.2
    simp [(h j).edge?_eq he]

/-- Patterns below a common pattern are given by their places. -/
theorem eq_of_place_eq {p p' q : Γ.Pattern n} (hp : p ≤ q) (hp' : p' ≤ q)
    (h : p.place = p'.place) : p = p' :=
  (le_of_isFace hp hp' fun _ => h ▸ .refl _).antisymm
    (le_of_isFace hp' hp fun _ => h ▸ .refl _)

theorem restrict_le (q : Γ.Pattern n) (a : Fin n → Place V E)
    (ha : ∀ i, (a i).IsFace Γ (q.place i)) : q.restrict a ha ≤ q := ⟨ha, fun _ _ => Iff.rfl⟩

/-- The order of a moving point and another point on its edge is determined by the places. -/
theorem lt_iff_of_move {p q : Γ.Pattern n} {i j : Fin n} {e : E} {b : Bool}
    (hp : p.place i = .move e b) (hq : q.place i = .move e b)
    (hj : (p.place j).edge? = (q.place j).edge?) :
    (p.lt i j ↔ q.lt i j) ∧ (p.lt j i ↔ q.lt j i) := by
  have hpi : (p.place i).edge? = some e := by rw [hp]; rfl
  have hqi : (q.place i).edge? = some e := by rw [hq]; rfl
  by_cases hij : j = i
  · subst hij
    simp [p.irrefl, q.irrefl]
  by_cases h : (p.place j).edge? = some e
  · cases b
    · have h1 := p.first i j e hp h hij
      have h2 := q.first i j e hq (hj ▸ h) hij
      simp [h1, h2, p.asymm h1, q.asymm h2]
    · have h1 := p.last i j e hp h hij
      have h2 := q.last i j e hq (hj ▸ h) hij
      simp [h1, h2, p.asymm h1, q.asymm h2]
  · have h1 : ∀ r : Γ.Pattern n, (r.place i).edge? = some e → (r.place j).edge? ≠ some e →
        ¬r.lt i j ∧ ¬r.lt j i := by
      intro r h1 h2
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;> obtain ⟨e', h4, h5⟩ := r.exists_edge _ _ h3
      · exact h2 (h5.trans (h4.symm.trans h1))
      · exact h2 (h4.trans (h5.symm.trans h1))
    simp [h1 p hpi h, h1 q hqi (hj ▸ h)]

/-- **Comparison of the orders of two patterns above a common pattern.** If the points `i` and `j`
have the same places in `d` and `e`, or stay on an edge in the common pattern `v`, then their
order in `d` and `e` is the same. -/
theorem lt_iff_of_le {v d e : Γ.Pattern n} (hd : v ≤ d) (he : v ≤ e) {i j : Fin n}
    (hi : d.place i = e.place i ∨
      (v.place i).edge? ≠ none ∧ (d.place i).edge? = (e.place i).edge?)
    (hj : d.place j = e.place j ∨
      (v.place j).edge? ≠ none ∧ (d.place j).edge? = (e.place j).edge?) :
    d.lt i j ↔ e.lt i j := by
  have hi' : (d.place i).edge? = (e.place i).edge? := hi.elim (congrArg _) And.right
  have hj' : (d.place j).edge? = (e.place j).edge? := hj.elim (congrArg _) And.right
  have key : ∀ k, (d.place k = e.place k ∨
      (v.place k).edge? ≠ none ∧ (d.place k).edge? = (e.place k).edge?) →
      (∃ a b, d.place k = .move a b ∧ e.place k = .move a b) ∨
      ((d.place k).edge? ≠ none → (v.place k).edge? ≠ none) := by
    rintro k (h | h)
    · by_cases hs : (d.place k).IsStill
      · exact Or.inr fun h' => by rwa [(hd.1 k).eq_of_isStill hs]
      · unfold Place.IsStill at hs
        push Not at hs
        obtain ⟨a, b, hab⟩ := hs
        exact Or.inl ⟨a, b, hab, h ▸ hab⟩
    · exact Or.inr fun _ => h.1
  rcases key i hi with ⟨a, b, h, h'⟩ | hi1
  · exact (lt_iff_of_move h h' hj').1
  rcases key j hj with ⟨a, b, h, h'⟩ | hj1
  · exact (lt_iff_of_move h h' hi').2
  have hn : ∀ r : Γ.Pattern n, r.lt i j → (r.place i).edge? ≠ none ∧ (r.place j).edge? ≠ none := by
    intro r hr
    obtain ⟨a, h1, h2⟩ := r.exists_edge i j hr
    simp [h1, h2]
  have h1 := hd.2 i j
  have h2 := he.2 i j
  constructor
  · intro h
    have h3 := hn d h
    exact (h2.1 (h1.2 ⟨h, hi1 h3.1, hj1 h3.2⟩)).1
  · intro h
    have h3 := hn e h
    rw [← hi', ← hj'] at h3
    exact (h1.1 (h2.2 ⟨h, hi1 h3.1, hj1 h3.2⟩)).1

/-! ### Patterns without motion -/

/-- A pattern without moving points. -/
def IsStill (p : Γ.Pattern n) : Prop := ∀ i, (p.place i).IsStill

variable (Γ n) in
/-- The vertices of the cube complex: the patterns without moving points. -/
abbrev Still : Type (max u v) := {p : Γ.Pattern n // p.IsStill}

/-- The vertices of the cube of a pattern. -/
def cube (q : Γ.Pattern n) : Set (Still Γ n) := {p | p.1 ≤ q}

theorem mem_cube {p : Still Γ n} {q : Γ.Pattern n} : p ∈ q.cube ↔ p.1 ≤ q := Iff.rfl

/-- The vertex of a cube with all moving points at their vertices. -/
def restVertex (q : Γ.Pattern n) : Still Γ n :=
  ⟨q.restrict (fun i => (q.place i).toRest Γ) fun _ => Place.isFace_toRest _,
    fun _ => Place.isStill_toRest _⟩

/-- The vertex of a cube with all moving points in the middle of their edges. -/
def midVertex (q : Γ.Pattern n) : Still Γ n :=
  ⟨q.restrict (fun i => (q.place i).toMid) fun _ => Place.isFace_toMid _,
    fun _ => Place.isStill_toMid _⟩

theorem restVertex_mem (q : Γ.Pattern n) : q.restVertex ∈ q.cube :=
  restrict_le q _ fun _ => Place.isFace_toRest _

theorem midVertex_mem (q : Γ.Pattern n) : q.midVertex ∈ q.cube :=
  restrict_le q _ fun _ => Place.isFace_toMid _

/-- In a graph without loops, the faces of a cube are given by their vertices. -/
theorem cube_subset_iff (hΓ : Γ.HasNoLoops) {q q' : Γ.Pattern n} : q'.cube ⊆ q.cube ↔ q' ≤ q := by
  refine ⟨fun h => ?_, fun h p hp => le_trans hp h⟩
  have h1 : q'.restVertex.1 ≤ q := h q'.restVertex_mem
  have h2 : q'.midVertex.1 ≤ q := h q'.midVertex_mem
  have h2' : q'.midVertex.1 ≤ q' := q'.midVertex_mem
  have hplace : ∀ i, (q'.place i).IsFace Γ (q.place i) := by
    intro i
    have h3 : ((q'.place i).toRest Γ).IsFace Γ (q.place i) := h1.1 i
    have h4 : (q'.place i).toMid.IsFace Γ (q.place i) := h2.1 i
    by_cases hs : (q'.place i).IsStill
    · rwa [Place.toRest_of_isStill hs] at h3
    · rw [Place.eq_of_two_faces hΓ (Place.isStill_toMid _) (Place.isStill_toRest _)
        (Place.toMid_ne_toRest hs) h4 h3 (Place.isFace_toMid _) (Place.isFace_toRest _)]
      exact .refl _
  refine ⟨hplace, fun i j => ?_⟩
  have hm : ∀ k, (q'.midVertex.1.place k).edge? = (q'.place k).edge? := fun k =>
    Place.edge?_toMid _
  have h3 := h2.2 i j
  rw [h2'.2 i j, hm, hm] at h3
  rw [← h3]
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  obtain ⟨e, h4, h5⟩ := q'.exists_edge i j h
  simp [h4, h5]

theorem cube_injective (hΓ : Γ.HasNoLoops) :
    Function.Injective (cube : Γ.Pattern n → Set (Still Γ n)) := fun _ _ h =>
  ((cube_subset_iff hΓ).1 h.subset).antisymm ((cube_subset_iff hΓ).1 h.symm.subset)

theorem cube_of_isStill (p : Still Γ n) : p.1.cube = {p} := by
  ext w
  refine ⟨fun hw => Subtype.ext ?_, fun h => h ▸ le_refl p.1⟩
  exact eq_of_place_eq hw le_rfl (funext fun i => (hw.1 i).eq_of_isStill (p.2 i))

/-! ### The coordinates of a cube -/

section Param

variable (q : Γ.Pattern n)

/-- The moving points of a pattern, numbered. -/
def moverEquiv : {i // ¬(q.place i).IsStill} ≃ Fin (Nat.card {i // ¬(q.place i).IsStill}) :=
  Finite.equivFin _

/-- The point with number `k` belongs to `A`. -/
def InMovers (A : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) (i : Fin n) : Prop :=
  ∃ h : ¬(q.place i).IsStill, q.moverEquiv ⟨i, h⟩ ∈ A

open scoped Classical in
/-- The place of a point in the face of the cube of `q` between `A` and `B`. -/
def facePlace (A B : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) (i : Fin n) :
    Place V E :=
  if q.InMovers A i then (q.place i).toMid else if q.InMovers B i then q.place i
    else (q.place i).toRest Γ

theorem isFace_facePlace (A B : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) (i : Fin n) :
    (q.facePlace A B i).IsFace Γ (q.place i) := by
  unfold facePlace
  split_ifs
  exacts [Place.isFace_toMid _, .refl _, Place.isFace_toRest _]

/-- The face of the cube of `q` between `A` and `B`: the points in `A` are in the middle of
their edges, the points outside `B` rest, and the other ones move. -/
def face (A B : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) : Γ.Pattern n :=
  q.restrict (q.facePlace A B) (q.isFace_facePlace A B)

theorem face_le (A B : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) : q.face A B ≤ q :=
  restrict_le _ _ _

theorem isStill_face (A : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) :
    (q.face A A).IsStill := by
  intro i
  change (q.facePlace A A i).IsStill
  unfold facePlace
  split_ifs
  exacts [Place.isStill_toMid _, Place.isStill_toRest _]

/-- The vertex of the cube of `q` with the points in `A` in the middle of their edges. -/
def cubeVertex (A : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) : Still Γ n :=
  ⟨q.face A A, q.isStill_face A⟩

variable {q}

theorem facePlace_of_isStill {A B : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))}
    {i : Fin n} (h : (q.place i).IsStill) : q.facePlace A B i = q.place i := by
  unfold facePlace
  split_ifs
  exacts [Place.toMid_of_isStill h, rfl, Place.toRest_of_isStill h]

theorem inMovers_iff {A : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))}
    {i : Fin n} (h : ¬(q.place i).IsStill) : q.InMovers A i ↔ q.moverEquiv ⟨i, h⟩ ∈ A :=
  ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩

/-- A pattern below `q` is a face of the cube of `q`. -/
theorem exists_eq_face {d : Γ.Pattern n} (hd : d ≤ q) :
    ∃ A B, A ⊆ B ∧ d = q.face A B := by
  classical
  let A : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill})) := Finset.univ.filter fun k =>
    d.place (q.moverEquiv.symm k).1 = (q.place (q.moverEquiv.symm k).1).toMid
  let B : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill})) := Finset.univ.filter fun k =>
    d.place (q.moverEquiv.symm k).1 ≠ (q.place (q.moverEquiv.symm k).1).toRest Γ
  refine ⟨A, B, fun k hk => ?_, eq_of_place_eq hd (q.face_le A B) (funext fun i => ?_)⟩
  · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [hk]
    exact Place.toMid_ne_toRest (q.moverEquiv.symm k).2
  · change d.place i = q.facePlace A B i
    by_cases h : (q.place i).IsStill
    · rw [facePlace_of_isStill h, (hd.1 i).eq_of_isStill h]
    · unfold facePlace
      rw [inMovers_iff h, inMovers_iff h]
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      rcases Place.isFace_iff_eq.1 (hd.1 i) with h' | h' | h'
      · split_ifs with h1 h2
        exacts [h1, h', by push Not at h2; exact h2]
      · rw [ite_eq_right, ite_eq_right (not_not.2 h')]
        · exact h'
        · rw [h']; exact (Place.toMid_ne_toRest h).symm
      · rw [ite_eq_left h', h']

theorem cubeVertex_mem (A : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))) :
    q.cubeVertex A ∈ q.cube := q.face_le A A

theorem cubeVertex_injective : Function.Injective q.cubeVertex := by
  intro A B h
  ext k
  have h1 := congrArg (fun p : Still Γ n => p.1.place (q.moverEquiv.symm k).1) h
  change q.facePlace A A _ = q.facePlace B B _ at h1
  have h2 := (q.moverEquiv.symm k).2
  unfold facePlace at h1
  rw [inMovers_iff h2, inMovers_iff h2] at h1
  simp only [Subtype.coe_eta, Equiv.apply_symm_apply] at h1
  have h3 := Place.toMid_ne_toRest (Γ := Γ) h2
  split_ifs at h1 with h4 h5 h5
  · simp [h4, h5]
  · exact absurd h1 h3
  · exact absurd h1.symm h3
  · simp [h4, h5]

theorem face_le_face {A B A' B' : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))}
    (hA : A ⊆ A') (hAB : A' ⊆ B') (hB : B' ⊆ B) : q.face A' B' ≤ q.face A B :=
  le_of_isFace (q.face_le _ _) (q.face_le _ _) fun i => by
    change (q.facePlace A' B' i).IsFace Γ (q.facePlace A B i)
    by_cases hs : (q.place i).IsStill
    · rw [facePlace_of_isStill hs, facePlace_of_isStill hs]
      exact .refl _
    · unfold facePlace
      rw [inMovers_iff hs, inMovers_iff hs, inMovers_iff hs, inMovers_iff hs]
      have h1 := @hA (q.moverEquiv ⟨i, hs⟩)
      have h2 := @hB (q.moverEquiv ⟨i, hs⟩)
      have h3 := @hAB (q.moverEquiv ⟨i, hs⟩)
      split_ifs <;> first | exact .refl _ | exact Place.isFace_toMid _ |
        exact Place.isFace_toRest _ | tauto

/-- The vertices of a face of a cube form an interval. -/
theorem cube_face {A B : Finset (Fin (Nat.card {i // ¬(q.place i).IsStill}))} (hAB : A ⊆ B) :
    (q.face A B).cube = q.cubeVertex '' Icc A B := by
  ext p
  constructor
  · intro hp
    obtain ⟨S, T, hST, h⟩ := exists_eq_face (le_trans hp (q.face_le A B))
    have key : ∀ i (hs : ¬(q.place i).IsStill),
        (q.moverEquiv ⟨i, hs⟩ ∈ T → q.moverEquiv ⟨i, hs⟩ ∈ S) ∧
        (q.moverEquiv ⟨i, hs⟩ ∈ A → q.moverEquiv ⟨i, hs⟩ ∈ S) ∧
        (q.moverEquiv ⟨i, hs⟩ ∈ S → q.moverEquiv ⟨i, hs⟩ ∈ B) := by
      intro i hs
      have h1 : (q.facePlace S T i).IsStill := by
        have := p.2 i
        rwa [h] at this
      have h2 : (q.facePlace S T i).IsFace Γ (q.facePlace A B i) := by
        have := hp.1 i
        rwa [h] at this
      unfold facePlace at h1 h2
      rw [inMovers_iff hs, inMovers_iff hs] at h1 h2
      rw [inMovers_iff hs, inMovers_iff hs] at h2
      have h3 := Place.toMid_ne_toRest (Γ := Γ) hs
      refine ⟨fun hT => by_contra fun hS => ?_, fun hA => by_contra fun hS => ?_,
        fun hS => by_contra fun hB => ?_⟩
      · rw [ite_eq_right hS, ite_eq_left hT] at h1
        exact hs h1
      · rw [ite_eq_right hS, ite_eq_left hA] at h2
        rw [ite_eq_right hS] at h1
        split_ifs at h1 h2 with hT
        · exact hs h1
        · exact h3 (h2.eq_of_isStill (Place.isStill_toMid _)).symm
      · have hA : q.moverEquiv ⟨i, hs⟩ ∉ A := fun h => hB (hAB h)
        rw [ite_eq_left hS, ite_eq_right hA, ite_eq_right hB] at h2
        exact h3 (h2.eq_of_isStill (Place.isStill_toRest _))
    have key' : ∀ k, (k ∈ T → k ∈ S) ∧ (k ∈ A → k ∈ S) ∧ (k ∈ S → k ∈ B) := fun k => by
      have := key (q.moverEquiv.symm k).1 (q.moverEquiv.symm k).2
      simpa using this
    obtain rfl : S = T := hST.antisymm fun k hk => (key' k).1 hk
    exact ⟨S, ⟨fun k hk => (key' k).2.1 hk, fun k hk => (key' k).2.2 hk⟩, Subtype.ext h.symm⟩
  · rintro ⟨S, hS, rfl⟩
    exact face_le_face hS.1 subset_rfl hS.2

theorem cube_eq_range : q.cube = range q.cubeVertex := by
  ext p
  constructor
  · intro hp
    obtain ⟨S, T, hST, h⟩ := exists_eq_face hp
    have hp' : p ∈ (q.face S T).cube := le_of_eq h
    rw [cube_face hST] at hp'
    exact image_subset_range _ _ hp'
  · rintro ⟨S, rfl⟩
    exact cubeVertex_mem S

end Param

/-! ### Intersections of cubes -/

open scoped Classical in
/-- The intersection of two cubes with a common vertex is a cube. -/
theorem exists_cube_eq_inter (hΓ : Γ.HasNoLoops) {d e : Γ.Pattern n} {v : Still Γ n}
    (hd : v ∈ d.cube) (he : v ∈ e.cube) : ∃ c : Γ.Pattern n, c.cube = d.cube ∩ e.cube := by
  let a : Fin n → Place V E := fun i => if d.place i = e.place i then d.place i else v.1.place i
  have had : ∀ i, (a i).IsFace Γ (d.place i) := fun i => by
    dsimp only [a]
    split_ifs
    exacts [.refl _, hd.1 i]
  have hae : ∀ i, (a i).IsFace Γ (e.place i) := fun i => by
    dsimp only [a]
    split_ifs with h
    exacts [h ▸ .refl _, he.1 i]
  have hcd := d.restrict_le a had
  have hce : d.restrict a had ≤ e := by
    refine ⟨hae, fun i j => ?_⟩
    change d.lt i j ∧ _ ↔ _
    refine and_congr_left fun h => lt_iff_of_le hd he ?_ ?_
    all_goals refine or_iff_not_imp_left.2 fun hne => ?_
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.1
      refine ⟨by simpa [a, hne] using h.1, ?_⟩
      rw [(had i).edge?_eq hx, (hae i).edge?_eq hx]
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.2
      refine ⟨by simpa [a, hne] using h.2, ?_⟩
      rw [(had j).edge?_eq hx, (hae j).edge?_eq hx]
  refine ⟨d.restrict a had, Subset.antisymm (fun w hw => ⟨le_trans hw hcd, le_trans hw hce⟩) ?_⟩
  rintro w ⟨hwd, hwe⟩
  refine le_of_isFace hwd hcd fun i => ?_
  change (w.1.place i).IsFace Γ (a i)
  dsimp only [a]
  split_ifs with h
  · exact hwd.1 i
  · by_cases hvw : v.1.place i = w.1.place i
    · exact hvw ▸ .refl _
    · exact absurd (Place.eq_of_two_faces hΓ (v.2 i) (w.2 i) hvw (hd.1 i) (hwd.1 i) (he.1 i)
        (hwe.1 i)) h

/-! ### Flag links -/

/-- **Pairwise bounded vertices are bounded.** If any two elements of a set `N` of vertices lie in
a common cube with the vertex `x`, then all elements of `N` and `x` lie in a common cube. -/
theorem exists_forall_mem_cube (hΓ : Γ.HasNoLoops) {x : Still Γ n} {N : Set (Still Γ n)}
    (hxN : x ∈ N) (hN : ∀ y ∈ N, ∀ z ∈ N, ∃ q : Γ.Pattern n, x ∈ q.cube ∧ y ∈ q.cube ∧ z ∈ q.cube) :
    ∃ q : Γ.Pattern n, ∀ y ∈ N, y ∈ q.cube := by
  classical
  -- the elements of `N` that change the place of a point
  have h1 : ∀ i, ∃ y ∈ N, (∃ z ∈ N, z.1.place i ≠ x.1.place i) → y.1.place i ≠ x.1.place i := by
    intro i
    by_cases h : ∃ z ∈ N, z.1.place i ≠ x.1.place i
    · obtain ⟨z, hz, h'⟩ := h
      exact ⟨z, hz, fun _ => h'⟩
    · exact ⟨x, hxN, fun h' => absurd h' h⟩
  choose y hyN hy using h1
  choose q₀ hq₀x hq₀y hq₀z using fun i => hN (y i) (hyN i) (y i) (hyN i)
  let a : Fin n → Place V E := fun i =>
    if (y i).1.place i = x.1.place i then x.1.place i else (q₀ i).place i
  have ha₁ : ∀ i, (y i).1.place i = x.1.place i → a i = x.1.place i := fun i h => by simp [a, h]
  have ha₂ : ∀ i (q : Γ.Pattern n), x ∈ q.cube → y i ∈ q.cube →
      (y i).1.place i ≠ x.1.place i → a i = q.place i := by
    intro i q hx hyq h
    have : a i = (q₀ i).place i := by simp [a, h]
    rw [this]
    exact Place.eq_of_two_faces hΓ (x.2 i) ((y i).2 i) (Ne.symm h) ((hq₀x i).1 i) ((hq₀y i).1 i)
      (hx.1 i) (hyq.1 i)
  have ha₃ : ∀ i (q : Γ.Pattern n), x ∈ q.cube → y i ∈ q.cube → (a i).IsFace Γ (q.place i) := by
    intro i q hx hyq
    by_cases h : (y i).1.place i = x.1.place i
    · rw [ha₁ i h]; exact hx.1 i
    · rw [ha₂ i q hx hyq h]; exact .refl _
  have hxa : ∀ i, (x.1.place i).IsFace Γ (a i) := by
    intro i
    by_cases h : (y i).1.place i = x.1.place i
    · rw [ha₁ i h]; exact .refl _
    · rw [ha₂ i _ (hq₀x i) (hq₀y i) h]; exact (hq₀x i).1 i
  -- elements of `N` are below the places `a`
  have hNa : ∀ w ∈ N, ∀ i, (w.1.place i).IsFace Γ (a i) := by
    intro w hw i
    by_cases h : (y i).1.place i = x.1.place i
    · have h' : w.1.place i = x.1.place i := by_contra fun h' => hy i ⟨w, hw, h'⟩ h
      rw [h']; exact hxa i
    · obtain ⟨q, hqx, hqw, hqy⟩ := hN w hw (y i) (hyN i)
      rw [ha₂ i q hqx hqy h]; exact hqw.1 i
  -- a pattern for every pair of points
  have h2 : ∀ i j, ∃ r : Γ.Pattern n, x.1 ≤ r ∧ r.place i = a i ∧ r.place j = a j := by
    intro i j
    obtain ⟨q, hqx, hqi, hqj⟩ := hN (y i) (hyN i) (y j) (hyN j)
    let c : Fin n → Place V E := fun k => if k = i ∨ k = j then a k else x.1.place k
    have hc : ∀ k, (c k).IsFace Γ (q.place k) := by
      intro k
      dsimp only [c]
      split_ifs with hk
      · rcases hk with rfl | rfl
        exacts [ha₃ _ q hqx hqi, ha₃ _ q hqx hqj]
      · exact hqx.1 k
    refine ⟨q.restrict c hc, le_of_isFace hqx (restrict_le _ _ _) fun k => ?_, ?_, ?_⟩
    · change (x.1.place k).IsFace Γ (c k)
      dsimp only [c]
      split_ifs
      exacts [hxa k, .refl _]
    · exact ite_eq_left (Or.inl rfl)
    · exact ite_eq_left (Or.inr rfl)
  choose r hrx hri hrj using h2
  have hlt : ∀ i j (s : Γ.Pattern n), x.1 ≤ s → s.place i = a i → s.place j = a j →
      ((r i j).lt i j ↔ s.lt i j) := fun i j s hs hsi hsj =>
    lt_iff_of_le (hrx i j) hs (Or.inl ((hri i j).trans hsi.symm))
      (Or.inl ((hrj i j).trans hsj.symm))
  have hlt' : ∀ i j, (r i j).lt j i ↔ (r j i).lt j i := fun i j =>
    (hlt j i (r i j) (hrx i j) (hrj i j) (hri i j)).symm
  have hasymm : ∀ i j, (r i j).lt i j → ¬(r j i).lt j i := fun i j h h' =>
    (r i j).asymm h ((hlt' i j).2 h')
  have hfirst : ∀ i j e, a i = .move e false → (a j).edge? = some e → j ≠ i → (r i j).lt i j :=
    fun i j e h h' hij => (r i j).first i j e ((hri i j).trans h) (by rw [hrj, h']) hij
  have hlast : ∀ i j e, a i = .move e true → (a j).edge? = some e → j ≠ i → (r j i).lt j i :=
    fun i j e h h' hij => (r j i).last i j e ((hrj j i).trans h) (by rw [hri, h']) hij
  have hedge : ∀ i j, (r i j).lt i j → ∃ e, (a i).edge? = some e ∧ (a j).edge? = some e := by
    intro i j h
    have := (r i j).exists_edge i j h
    rwa [hri, hrj] at this
  let Q : Γ.Pattern n :=
    { place := a
      lt := fun i j => (r i j).lt i j
      exists_edge := hedge
      irrefl := fun i => (r i i).irrefl i
      trans := by
        intro i j k hij hjk
        obtain ⟨e, h1, h2⟩ := hedge i j hij
        obtain ⟨e', h3, h4⟩ := hedge j k hjk
        obtain rfl : e = e' := Option.some_injective _ (h2.symm.trans h3)
        have hik : k ≠ i := by
          rintro rfl
          exact hasymm _ _ hij hjk
        have hmove : ∀ l, (a l).edge? = some e → (∃ b, a l = .move e b) ∨ (a l).IsStill := by
          intro l hl
          cases h : a l with
          | rest v => exact Or.inr fun _ _ => by simp
          | mid e' => exact Or.inr fun _ _ => by simp
          | move e' b =>
            rw [h] at hl
            cases hl
            exact Or.inl ⟨b, rfl⟩
        have hij' : j ≠ i := by rintro rfl; exact (r _ _).irrefl _ hij
        have hjk' : k ≠ j := by rintro rfl; exact (r _ _).irrefl _ hjk
        rcases hmove i h1 with ⟨b, hi⟩ | hi
        · cases b
          · exact hfirst i k e hi h4 hik
          · exact absurd hij (hasymm _ _ (hlast i j e hi h2 hij'))
        rcases hmove k h4 with ⟨b, hk⟩ | hk
        · cases b
          · exact absurd hjk (hasymm _ _ (hfirst k j e hk h2 hjk'.symm))
          · exact hlast k i e hk h1 hik.symm
        rcases hmove j h2 with ⟨b, hj⟩ | hj
        · cases b
          · exact absurd hij (hasymm _ _ (hfirst j i e hj h1 hij'.symm))
          · exact absurd hjk (hasymm _ _ (hlast j k e hj h4 hjk'))
        have hs : ∀ l m, (a l).IsStill → (a m).IsStill → (a l).edge? = some e →
            (a m).edge? = some e → ((r l m).lt l m ↔ x.1.lt l m) := by
          intro l m hl hm hle hme
          rw [(hrx l m).2, (hxa l).eq_of_isStill hl, (hxa m).eq_of_isStill hm, hle, hme]
          simp
        rw [hs i j hi hj h1 h2] at hij
        rw [hs j k hj hk h2 h4] at hjk
        rw [hs i k hi hk h1 h4]
        exact x.1.trans _ _ _ hij hjk
      total := by
        intro i j e hi hj hij
        rw [← hlt' i j]
        exact (r i j).total i j e (by rw [hri, hi]) (by rw [hrj, hj]) hij
      first := hfirst
      last := hlast
      occ_inj := fun i j v hi hj =>
        (r i j).occ_inj i j v (by rw [hri, hi]) (by rw [hrj, hj]) }
  refine ⟨Q, fun w hw => ⟨hNa w hw, fun i j => ?_⟩⟩
  change w.1.lt i j ↔ (r i j).lt i j ∧ _
  -- the order in the pattern `w`
  by_cases hne : (w.1.place i).edge? ≠ none ∧ (w.1.place j).edge? ≠ none
  swap
  · refine iff_of_false (fun h => hne ?_) fun h => hne h.2
    obtain ⟨e, h1, h2⟩ := w.1.exists_edge i j h
    simp [h1, h2]
  simp only [hne, ne_eq, not_false_eq_true, and_self, and_true]
  obtain ⟨e₁, he₁⟩ := Option.ne_none_iff_exists'.1 hne.1
  obtain ⟨e₂, he₂⟩ := Option.ne_none_iff_exists'.1 hne.2
  have hai := (hNa w hw i).edge?_eq he₁
  have haj := (hNa w hw j).edge?_eq he₂
  have hstill : ∀ l, (y l).1.place l = x.1.place l → w.1.place l = a l := fun l h =>
    (by_contra fun h' => hy l ⟨w, hw, h'⟩ h : w.1.place l = x.1.place l).trans (ha₁ l h).symm
  by_cases hyi : (y i).1.place i = x.1.place i
  · by_cases hyj : (y j).1.place j = x.1.place j
    · obtain ⟨q, hqx, hqw, -⟩ := hN w hw w hw
      have hwi := hstill i hyi
      have hwj := hstill j hyj
      rw [(hqw).2 i j, ← and_iff_left (a := (r i j).lt i j) hne, hwi, hwj]
      have h5 := (hrx i j).2 i j
      have h6 := hqx.2 i j
      rw [← ha₁ i hyi, ← ha₁ j hyj] at h5 h6
      rw [← h5, ← h6]
    · obtain ⟨q, hqx, hqw, hqy⟩ := hN w hw (y j) (hyN j)
      have hq := ha₂ j q hqx hqy hyj
      rw [hqw.2 i j, and_iff_left hne]
      by_cases hs : (a j).IsStill
      · exact absurd ((hxa j).eq_of_isStill hs ▸ (ha₂ j _ (hq₀x j) (hq₀y j) hyj ▸
          ((hq₀y j).1 j) : ((y j).1.place j).IsFace Γ (a j)).eq_of_isStill hs) hyj
      · unfold Place.IsStill at hs
        push Not at hs
        obtain ⟨e, b, hab⟩ := hs
        exact (lt_iff_of_move (hq ▸ hab) ((hrj i j).trans hab)
          (by rw [hri, hai, (hqw.1 i).edge?_eq he₁])).2
  · obtain ⟨q, hqx, hqw, hqy⟩ := hN w hw (y i) (hyN i)
    have hq := ha₂ i q hqx hqy hyi
    rw [hqw.2 i j, and_iff_left hne]
    by_cases hs : (a i).IsStill
    · exact absurd ((hxa i).eq_of_isStill hs ▸ (ha₂ i _ (hq₀x i) (hq₀y i) hyi ▸
        ((hq₀y i).1 i) : ((y i).1.place i).IsFace Γ (a i)).eq_of_isStill hs) hyi
    · unfold Place.IsStill at hs
      push Not at hs
      obtain ⟨e, b, hab⟩ := hs
      exact (lt_iff_of_move (hq ▸ hab) ((hri i j).trans hab)
        (by rw [hrj, haj, (hqw.1 j).edge?_eq he₂])).1

end Pattern

/-! ### The cubical complex -/

open Pattern

/-- **The cube complex of the patterns** of `n` points on a graph without loops. -/
def patternComplex (hΓ : Γ.HasNoLoops) (n : ℕ) : CubicalComplex (Still Γ n) where
  cubes := range cube
  singleton_mem p := ⟨p.1, cube_of_isStill p⟩
  exists_param := by
    rintro _ ⟨q, rfl⟩
    refine ⟨_, q.cubeVertex, cubeVertex_injective, cube_eq_range, fun D hD => ⟨?_, ?_⟩⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨A, B, hAB, rfl⟩ := exists_eq_face ((cube_subset_iff hΓ).1 hD)
      exact ⟨A, B, hAB, cube_face hAB⟩
    · rintro ⟨A, B, hAB, rfl⟩
      exact ⟨q.face A B, cube_face hAB⟩
  inter_mem := by
    rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ ⟨v, hd, he⟩
    exact exists_cube_eq_inter hΓ hd he

/-- The poset of cells of the cube complex is the poset of the patterns. -/
def patternCellEquiv (hΓ : Γ.HasNoLoops) (n : ℕ) :
    Γ.Pattern n ≃o (patternComplex hΓ n).Cell where
  toEquiv := Equiv.ofBijective (fun q => ⟨q.cube, q, rfl⟩)
    ⟨fun _ _ h => cube_injective hΓ (congrArg Subtype.val h), by
      rintro ⟨_, q, rfl⟩; exact ⟨q, rfl⟩⟩
  map_rel_iff' := cube_subset_iff hΓ

/-- **The cube complex of the patterns has flag links** (Abrams, Świątkowski). -/
theorem hasFlagLinks_patternComplex (hΓ : Γ.HasNoLoops) (n : ℕ) :
    (patternComplex hΓ n).HasFlagLinks := by
  intro x N _ _ hN
  have hself : ∀ y ∈ N, ∃ q : Γ.Pattern n, x ∈ q.cube ∧ y ∈ q.cube := by
    intro y hy
    obtain ⟨_, ⟨q, rfl⟩, hx, hy, -⟩ := hN y hy y hy
    exact ⟨q, hx, hy⟩
  obtain ⟨q, hq⟩ := exists_forall_mem_cube hΓ (mem_insert x N) (by
    rintro y (rfl | hy) z (rfl | hz)
    · exact ⟨z.1, mem_cube.2 le_rfl, mem_cube.2 le_rfl, mem_cube.2 le_rfl⟩
    · obtain ⟨q, hx, hz⟩ := hself z hz
      exact ⟨q, hx, hx, hz⟩
    · obtain ⟨q, hx, hy⟩ := hself y hy
      exact ⟨q, hx, hy, hx⟩
    · obtain ⟨_, ⟨q, rfl⟩, h⟩ := hN y hy z hz
      exact ⟨q, h⟩)
  exact ⟨q.cube, ⟨q, rfl⟩, hq x (mem_insert x N), fun y hy => hq y (mem_insert_of_mem x hy)⟩

end TopComb.Multigraph
