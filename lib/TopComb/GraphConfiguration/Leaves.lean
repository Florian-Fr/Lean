module

public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TopComb.GraphConfiguration.PatternCount
public import TopComb.Nerve.RetractionCollapse

/-!
# The homotopy dimension of configuration spaces of graphs

The points of a configuration on a graph can leave the vertices of degree one. This gives a smaller
finite model of the configuration space, the order complex of the poset of patterns without a point
at a leaf. In a chain of patterns the number of moving points increases, and no two points move at
the same vertex. Hence the dimension of the model is at most the number of vertices of degree at
least two, and at most the number of points.

## Main results

* `TopComb.Multigraph.nonempty_homotopyEquiv_orderComplex_leafFree`: the space of `n` ordered points
  on a finite graph is homotopy equivalent to the order complex of the poset of patterns without a
  point at a leaf.
* `TopComb.Multigraph.card_le_of_mem_orderComplex_leafFree`: the dimension of this complex is at
  most the number of points and at most the number of vertices of degree at least two.
* `TopComb.Multigraph.isZero_singularHomology_configuration`: **the homology of the configuration
  space vanishes** above the number of points and above the number of vertices of degree at least
  two.

## References

* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti.AbstractSimplicialComplex TopComb.InverseBundle
  AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Multigraph

universe u v w

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

variable (Γ) in
/-- A leaf of a graph is a vertex at exactly one end of an edge. -/
def IsLeafEnd (h : E × Bool) (v : V) : Prop := ∀ h' : E × Bool, Γ.ends h'.1 h'.2 = v ↔ h' = h

variable (Γ) in
/-- A leaf of a graph is a vertex at exactly one end of an edge. -/
def IsLeaf (v : V) : Prop := ∃ h, Γ.IsLeafEnd h v

theorem isLeaf_iff_degree_eq_one {v : V} :
    Γ.IsLeaf v ↔ Γ.degree v = 1 := by
  rw [degree, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨⟨h, (hh h).2 rfl⟩, fun h' => Subtype.ext ((hh h').1 h'.2)⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, fun h' => ⟨fun h1 => congrArg Subtype.val (hh ⟨h', h1⟩), fun h1 => h1 ▸ h.2⟩⟩

namespace Place

open Classical in
variable (Γ) in
/-- A point that rests at a leaf begins to move. -/
def out : Place V E → Place V E
  | rest v => if h : Γ.IsLeaf v then move h.choose.1 h.choose.2 else rest v
  | move e b => move e b
  | mid e => mid e

open Classical in
variable (Γ) in
/-- A point that moves at a leaf is put into the middle of its edge. -/
def away : Place V E → Place V E
  | rest v => rest v
  | move e b => if Γ.IsLeaf (Γ.ends e b) then mid e else move e b
  | mid e => mid e

theorem out_rest_of_isLeaf {e : E} {b : Bool} (h : Γ.IsLeaf (Γ.ends e b)) :
    (rest (Γ.ends e b)).out Γ = move e b := by
  rw [out, dite_eq_left h]
  have h1 : ((e, b) : E × Bool) = h.choose := (h.choose_spec (e, b)).1 rfl
  rw [← h1]

theorem out_rest_of_not_isLeaf {v : V} (h : ¬Γ.IsLeaf v) :
    (rest v : Place V E).out Γ = rest v := by
  rw [out, dite_eq_right h]

theorem exists_ends_of_isLeaf {v : V} (h : Γ.IsLeaf v) : ∃ e b, Γ.ends e b = v :=
  ⟨h.choose.1, h.choose.2, (h.choose_spec h.choose).2 rfl⟩

theorem isFace_out (a : Place V E) : a.IsFace Γ (a.out Γ) := by
  cases a with
  | rest v =>
    by_cases h : Γ.IsLeaf v
    · obtain ⟨e, b, rfl⟩ := exists_ends_of_isLeaf h
      rw [out_rest_of_isLeaf h]
      exact Or.inr ⟨e, b, rfl, Or.inl rfl⟩
    · rw [out_rest_of_not_isLeaf h]
      exact .refl _
  | move e b => exact .refl _
  | mid e => exact .refl _

theorem occ_out (a : Place V E) : (a.out Γ).occ Γ = a.occ Γ := by
  cases a with
  | rest v =>
    by_cases h : Γ.IsLeaf v
    · obtain ⟨e, b, rfl⟩ := exists_ends_of_isLeaf h
      rw [out_rest_of_isLeaf h]
      rfl
    · rw [out_rest_of_not_isLeaf h]
  | move e b => rfl
  | mid e => rfl

theorem isLeaf_of_out_eq_rest {a : Place V E} {v : V} (h : a.out Γ = rest v) : ¬Γ.IsLeaf v := by
  intro h'
  cases a with
  | rest u =>
    by_cases hu : Γ.IsLeaf u
    · obtain ⟨e, b, rfl⟩ := exists_ends_of_isLeaf hu
      rw [out_rest_of_isLeaf hu] at h
      cases h
    · rw [out_rest_of_not_isLeaf hu] at h
      cases h
      exact hu h'
  | move e b => cases h
  | mid e => cases h

theorem out_out (a : Place V E) : (a.out Γ).out Γ = a.out Γ := by
  cases h : a.out Γ with
  | rest v => exact out_rest_of_not_isLeaf (isLeaf_of_out_eq_rest h)
  | move e b => rfl
  | mid e => rfl

theorem IsFace.out {a b : Place V E} (h : a.IsFace Γ b) : (a.out Γ).IsFace Γ (b.out Γ) := by
  rcases h with rfl | ⟨e, c, rfl, rfl | rfl⟩
  · exact .refl _
  · by_cases h : Γ.IsLeaf (Γ.ends e c)
    · rw [out_rest_of_isLeaf h]
      exact .refl _
    · rw [out_rest_of_not_isLeaf h]
      exact Or.inr ⟨e, c, rfl, Or.inl rfl⟩
  · exact Or.inr ⟨e, c, rfl, Or.inr rfl⟩

theorem isFace_away (a : Place V E) : (a.away Γ).IsFace Γ a := by
  cases a with
  | rest v => exact .refl _
  | move e b =>
    simp only [away]
    split_ifs
    exacts [Or.inr ⟨e, b, rfl, Or.inr rfl⟩, .refl _]
  | mid e => exact .refl _

theorem edge?_away (a : Place V E) : (a.away Γ).edge? = a.edge? := by
  cases a with
  | rest v => rfl
  | move e b =>
    simp only [away]
    split_ifs <;> rfl
  | mid e => rfl

theorem IsFace.away_out {a b : Place V E} (h : (a.out Γ).IsFace Γ (b.out Γ)) :
    ((a.out Γ).away Γ).IsFace Γ ((b.out Γ).away Γ) := by
  rcases h with h | ⟨e, c, h, h' | h'⟩
  · rw [h]
    exact .refl _
  · have h1 := isLeaf_of_out_eq_rest h'
    rw [h, h']
    simp only [away, ite_eq_right h1]
    exact Or.inr ⟨e, c, rfl, Or.inl rfl⟩
  · rw [h, h']
    simp only [away]
    split_ifs
    exacts [.refl _, Or.inr ⟨e, c, rfl, Or.inr rfl⟩]

theorem not_isLeaf_of_occ_away_out {a : Place V E} {v : V}
    (h : ((a.out Γ).away Γ).occ Γ = some v) : ¬Γ.IsLeaf v := by
  cases h1 : a.out Γ with
  | rest u =>
    rw [h1] at h
    cases h
    exact isLeaf_of_out_eq_rest h1
  | move e b =>
    rw [h1] at h
    simp only [away] at h
    split_ifs at h with h2
    · cases h
    · cases h
      exact h2
  | mid e => rw [h1] at h; cases h

theorem away_out_of_not_isLeaf {a : Place V E} (h : ∀ v, a.occ Γ = some v → ¬Γ.IsLeaf v) :
    a.out Γ = a ∧ a.away Γ = a := by
  cases a with
  | rest v => exact ⟨out_rest_of_not_isLeaf (h v rfl), rfl⟩
  | move e b => exact ⟨rfl, by rw [away, ite_eq_right (h _ rfl)]⟩
  | mid e => exact ⟨rfl, rfl⟩

end Place

namespace Pattern

/-- A criterion for the order of patterns. -/
theorem le_of_lt_imp {p q : Γ.Pattern n} (h : ∀ i, (p.place i).IsFace Γ (q.place i))
    (h' : ∀ i j, p.lt i j → q.lt i j) : p ≤ q := by
  refine ⟨h, fun i j => ⟨fun hij => ⟨h' i j hij, ?_⟩, fun ⟨hij, hi, hj⟩ => ?_⟩⟩
  · obtain ⟨e, h1, h2⟩ := p.exists_edge i j hij
    simp [h1, h2]
  · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 hj
    have h1 := q.edge?_of_lt hij ((h i).edge?_eq he)
    rw [(h j).edge?_eq he'] at h1
    exact (p.total i j e he (he'.trans h1) (q.ne_of_lt hij)).resolve_right fun h2 =>
      q.asymm hij (h' j i h2)

theorem eq_of_le_of_place_eq {p q : Γ.Pattern n} (h : p ≤ q) (h' : p.place = q.place) : p = q := by
  refine Pattern.ext h' fun i j => ⟨fun h1 => ((h.2 i j).1 h1).1, fun h1 => (h.2 i j).2 ⟨h1, ?_⟩⟩
  obtain ⟨e, h2, h3⟩ := q.exists_edge i j h1
  rw [h', h2, h3]
  simp

/-- The points that rest at a leaf begin to move. -/
def out (p : Γ.Pattern n) : Γ.Pattern n where
  place i := (p.place i).out Γ
  lt i j := i ≠ j ∧ ∃ e, ((p.place i).out Γ).edge? = some e ∧ ((p.place j).out Γ).edge? = some e ∧
    ((p.place i).out Γ = .move e false ∨ (p.place j).out Γ = .move e true ∨ p.lt i j)
  exists_edge := fun _ _ ⟨_, e, h1, h2, _⟩ => ⟨e, h1, h2⟩
  irrefl i h := h.1 rfl
  trans := by
    have hinj : ∀ {i j e b}, (p.place i).out Γ = .move e b → (p.place j).out Γ = .move e b →
        i = j := fun {i j e b} hi hj => p.occ_inj i j (Γ.ends e b)
      (by rw [← Place.occ_out, hi]; rfl) (by rw [← Place.occ_out, hj]; rfl)
    have hlt : ∀ {i j e}, p.lt i j → ((p.place i).out Γ).edge? = some e →
        (p.place i).edge? = some e ∧ (p.place j).edge? = some e := by
      intro i j e hij hi
      obtain ⟨e', h1, h2⟩ := p.exists_edge i j hij
      have h3 := (Place.isFace_out (Γ := Γ) (p.place i)).edge?_eq h1
      rw [hi] at h3
      cases h3
      exact ⟨h1, h2⟩
    have hout : ∀ {i e}, (p.place i).edge? = some e → (p.place i).out Γ = p.place i := by
      intro i e hi
      cases h : p.place i with
      | rest v => rw [h] at hi; cases hi
      | move e b => rfl
      | mid e => rfl
    rintro i j k ⟨hij, e, h1, h2, h3⟩ ⟨hjk, e', h2', h4, h5⟩
    obtain rfl : e = e' := Option.some_injective _ (h2.symm.trans h2')
    have h6 : i ≠ k ∧ ((p.place i).out Γ = .move e false ∨ (p.place k).out Γ = .move e true ∨
        p.lt i k) := by
      rcases h3 with h3 | h3 | h3
      · refine ⟨?_, Or.inl h3⟩
        rintro rfl
        rcases h5 with h5 | h5 | h5
        · exact hij (hinj h3 h5)
        · rw [h3] at h5; cases h5
        · have h7 := hlt h5 h2
          rw [hout h7.2] at h3
          exact p.asymm h5 (p.first i j e h3 h7.1 hjk)
      · rcases h5 with h5 | h5 | h5
        · rw [h3] at h5; cases h5
        · exact absurd (hinj h3 h5) hjk
        · have h7 := hlt h5 h2
          rw [hout h7.1] at h3
          exact absurd h5 (p.asymm (p.last j k e h3 h7.2 hjk.symm))
      · have h7 := hlt h3 h1
        rcases h5 with h5 | h5 | h5
        · rw [hout h7.2] at h5
          exact absurd h3 (p.asymm (p.first j i e h5 h7.1 hij))
        · refine ⟨?_, Or.inr (Or.inl h5)⟩
          rintro rfl
          rw [hout h7.1] at h5
          exact p.asymm h3 (p.last i j e h5 h7.2 hij.symm)
        · have h8 := p.trans i j k h3 h5
          exact ⟨p.ne_of_lt h8, Or.inr (Or.inr h8)⟩
    exact ⟨h6.1, e, h1, h4, h6.2⟩
  total i j e hi hj hij := by
    by_cases h1 : (p.place i).out Γ = .move e false
    · exact Or.inl ⟨hij, e, hi, hj, Or.inl h1⟩
    by_cases h2 : (p.place i).out Γ = .move e true
    · exact Or.inr ⟨hij.symm, e, hj, hi, Or.inr (Or.inl h2)⟩
    by_cases h3 : (p.place j).out Γ = .move e false
    · exact Or.inr ⟨hij.symm, e, hj, hi, Or.inl h3⟩
    by_cases h4 : (p.place j).out Γ = .move e true
    · exact Or.inl ⟨hij, e, hi, hj, Or.inr (Or.inl h4)⟩
    have key : ∀ k, ((p.place k).out Γ).edge? = some e → (p.place k).out Γ ≠ .move e false →
        (p.place k).out Γ ≠ .move e true → (p.place k).edge? = some e := by
      intro k hk h5 h6
      cases h : p.place k with
      | rest v =>
        rw [h] at hk h5 h6
        by_cases hv : Γ.IsLeaf v
        · obtain ⟨e', b, rfl⟩ := Place.exists_ends_of_isLeaf hv
          rw [Place.out_rest_of_isLeaf hv] at hk h5 h6
          cases hk
          cases b
          exacts [absurd rfl h5, absurd rfl h6]
        · rw [Place.out_rest_of_not_isLeaf hv] at hk
          cases hk
      | move e' b => rw [h] at hk; exact hk
      | mid e' => rw [h] at hk; exact hk
    exact (p.total i j e (key i hi h1 h2) (key j hj h3 h4) hij).imp
      (fun h => ⟨hij, e, hi, hj, Or.inr (Or.inr h)⟩)
      fun h => ⟨hij.symm, e, hj, hi, Or.inr (Or.inr h)⟩
  first i j e hi hj hij := ⟨hij.symm, e, by rw [hi]; rfl, hj, Or.inl hi⟩
  last i j e hi hj hij := ⟨hij, e, hj, by rw [hi]; rfl, Or.inr (Or.inl hi)⟩
  occ_inj i j v hi hj := p.occ_inj i j v (by rwa [← Place.occ_out]) (by rwa [← Place.occ_out])

theorem le_out (p : Γ.Pattern n) : p ≤ p.out := by
  refine le_of_lt_imp (fun i => Place.isFace_out _) fun i j h => ?_
  obtain ⟨e, h1, h2⟩ := p.exists_edge i j h
  exact ⟨p.ne_of_lt h, e, (Place.isFace_out _).edge?_eq h1, (Place.isFace_out _).edge?_eq h2,
    Or.inr (Or.inr h)⟩

theorem out_mono {p q : Γ.Pattern n} (h : p ≤ q) : p.out ≤ q.out := by
  refine le_of_lt_imp (fun i => (h.1 i).out) ?_
  rintro i j ⟨hij, e, hi, hj, h1⟩
  have key : ∀ {i b}, (p.place i).out Γ = .move e b → (q.place i).out Γ = .move e b := by
    intro i b hi
    have h2 := (h.1 i).out
    rw [hi] at h2
    rcases h2 with h2 | ⟨_, _, _, h2 | h2⟩ <;> [exact h2.symm; cases h2; cases h2]
  exact ⟨hij, e, (h.1 i).out.edge?_eq hi, (h.1 j).out.edge?_eq hj,
    h1.imp key (Or.imp key fun h2 => ((h.2 i j).1 h2).1)⟩

/-- The points at the leaves are put into the middle of their edges. -/
def leaveLeaves (p : Γ.Pattern n) : Γ.Pattern n :=
  p.out.restrict (fun i => ((p.place i).out Γ).away Γ) fun _ => Place.isFace_away _

theorem leaveLeaves_le_out (p : Γ.Pattern n) : p.leaveLeaves ≤ p.out :=
  ⟨fun _ => Place.isFace_away _, fun _ _ => Iff.rfl⟩

theorem leaveLeaves_mono {p q : Γ.Pattern n} (h : p ≤ q) : p.leaveLeaves ≤ q.leaveLeaves := by
  refine le_of_lt_imp (fun i => (h.1 i).out.away_out) fun i j hij => ?_
  have h1 := ((out_mono h).2 i j).1 hij.1
  obtain ⟨e, h2, h3⟩ := q.out.exists_edge i j h1.1
  refine ⟨h1.1, ?_, ?_⟩
  · rw [Place.edge?_away]
    exact fun h4 => Option.some_ne_none e (h2.symm.trans h4)
  · rw [Place.edge?_away]
    exact fun h4 => Option.some_ne_none e (h3.symm.trans h4)

variable (Γ n) in
/-- The patterns without a point at a leaf. -/
def leafFree : Set (Γ.Pattern n) := {p | ∀ i v, (p.place i).occ Γ = some v → ¬Γ.IsLeaf v}

theorem leaveLeaves_mem (p : Γ.Pattern n) : p.leaveLeaves ∈ leafFree Γ n :=
  fun _ _ h => Place.not_isLeaf_of_occ_away_out h

theorem leaveLeaves_eq {p : Γ.Pattern n} (hp : p ∈ leafFree Γ n) : p.leaveLeaves = p := by
  have h1 : p = p.out := eq_of_le_of_place_eq p.le_out
    (funext fun i => (Place.away_out_of_not_isLeaf (hp i)).1.symm)
  have h2 : p.leaveLeaves.place = p.place := funext fun i => by
    change ((p.place i).out Γ).away Γ = _
    rw [(Place.away_out_of_not_isLeaf (hp i)).1, (Place.away_out_of_not_isLeaf (hp i)).2]
  exact eq_of_le_of_place_eq (p.leaveLeaves_le_out.trans_eq h1.symm) h2

/-- The set of the moving points of a pattern. -/
def moving (p : Γ.Pattern n) : Set (Fin n) := {i | ∃ e b, p.place i = .move e b}

theorem moving_ssubset {p q : Γ.Pattern n} (h : p < q) : p.moving ⊂ q.moving := by
  have h1 : p.moving ⊆ q.moving := by
    rintro i ⟨e, b, hi⟩
    have h2 := h.le.1 i
    rw [hi] at h2
    rcases h2 with h2 | ⟨_, _, h2, -⟩
    exacts [⟨e, b, h2.symm⟩, ⟨_, _, h2⟩]
  refine ⟨h1, fun h2 => h.ne (eq_of_le_of_place_eq h.le (funext fun i => ?_))⟩
  rcases h.le.1 i with h3 | ⟨e, c, h3, h4⟩
  · exact h3
  · obtain ⟨e', b', h5⟩ := h2 (show i ∈ q.moving from ⟨e, c, h3⟩)
    rw [h5] at h4
    rcases h4 with h4 | h4 <;> cases h4

/-- No two points move at the same vertex, and no point moves at a leaf. -/
theorem ncard_moving_le [Finite V] [Finite E] {p : Γ.Pattern n} (hp : p ∈ leafFree Γ n) :
    p.moving.ncard ≤ {v | 2 ≤ Γ.degree v}.ncard := by
  choose e b h using fun i : p.moving => i.2
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun i => ⟨Γ.ends (e i) (b i), ?_⟩) fun i j hij => ?_
  · have h1 : ¬Γ.IsLeaf (Γ.ends (e i) (b i)) := hp i _ (by rw [h i]; rfl)
    rw [isLeaf_iff_degree_eq_one] at h1
    have h2 : 0 < Γ.degree (Γ.ends (e i) (b i)) :=
      Nat.card_pos_iff.2 ⟨⟨⟨(e i, b i), rfl⟩⟩, inferInstance⟩
    rw [mem_ofPred_eq]
    omega
  · refine Subtype.ext (p.occ_inj i j (Γ.ends (e j) (b j)) ?_ (by rw [h j]; rfl))
    rw [h i]
    exact congrArg some (congrArg Subtype.val hij)

/-- **The points at the leaves can leave them.** The passage to the patterns without a point at a
leaf is the composition of an ascending and a descending closure operator. -/
theorem closureRetraction_leaveLeaves : Nerve.ClosureRetraction
    (OrderEmbedding.subtype (· ∈ leafFree Γ n))
    ⟨fun p => ⟨p.leaveLeaves, p.leaveLeaves_mem⟩, fun _ _ h => leaveLeaves_mono h⟩ where
  left_inv p := Subtype.ext (leaveLeaves_eq p.2)
  exists_closure := ⟨⟨out, fun _ _ => out_mono⟩, le_out,
    fun p => (eq_of_le_of_place_eq p.out.le_out
      (funext fun i => (Place.out_out (p.place i)).symm)).symm,
    leaveLeaves_le_out, fun p => (eq_of_le_of_place_eq p.1.le_out
      (funext fun i => (Place.away_out_of_not_isLeaf (p.2 i)).1.symm)).symm⟩

end Pattern

/-! ### The homotopy dimension -/

variable [Finite V] [Finite E]

/-- **The model without leaves.** The space of `n` ordered points on a finite graph is homotopy
equivalent to the order complex of the poset of patterns without a point at a leaf. -/
theorem nonempty_homotopyEquiv_orderComplex_leafFree (Γ : Multigraph V E) (n : ℕ) :
    Nonempty (OrderedConfiguration Γ.Realization n ≃ₕ
      (orderComplex (Pattern.leafFree Γ n)).Realization) := by
  classical
  exact ⟨(nonempty_homotopyEquiv_orderComplex_pattern Γ n).some.trans
    Pattern.closureRetraction_leaveLeaves.homotopyRetraction.homotopyEquiv⟩

/-- The number of the moving points increases in a chain. -/
theorem card_le_of_isChain {s : Finset (Pattern.leafFree Γ n)}
    (hs : IsChain (· ≤ ·) (s : Set (Pattern.leafFree Γ n))) :
    s.card ≤ min n {v | 2 ≤ Γ.degree v}.ncard + 1 := by
  have h1 : ∀ p : Pattern.leafFree Γ n, p.1.moving.ncard < min n {v | 2 ≤ Γ.degree v}.ncard + 1 :=
    fun p => Nat.lt_succ_of_le (le_min ((ncard_le_ncard (subset_univ _)).trans
      (by simp [ncard_univ])) (Pattern.ncard_moving_le p.2))
  rw [← Finset.card_range (min n _ + 1)]
  refine Finset.card_le_card_of_injOn (fun p => p.1.moving.ncard)
    (fun p _ => by simpa using h1 p) fun p hp q hq hpq => ?_
  have key : ∀ {p q : Pattern.leafFree Γ n}, p < q → p.1.moving.ncard < q.1.moving.ncard :=
    fun h => ncard_lt_ncard (Pattern.moving_ssubset h) (toFinite _)
  rcases (hs.total hp hq).imp lt_or_eq_of_le lt_or_eq_of_le with (h | h) | (h | h)
  exacts [absurd hpq (key h).ne, h, absurd hpq (key h).ne', h.symm]

/-- **The dimension of the model without leaves** is at most the number of points, and at most the
number of vertices of degree at least two. -/
theorem card_le_of_mem_orderComplex_leafFree {s : Finset (Pattern.leafFree Γ n)}
    (hs : s ∈ orderComplex (Pattern.leafFree Γ n)) :
    s.card ≤ min n {v | 2 ≤ Γ.degree v}.ncard + 1 :=
  card_le_of_isChain (mem_orderComplex_iff.1 hs).2

/-- **The homology of configuration spaces of graphs** (J. Świątkowski, *Estimates for homological
dimension of configuration spaces of graphs*, Colloq. Math. 89 (2001)). The homology of the space of
`n` ordered points on a finite graph vanishes, with arbitrary coefficients, in all degrees above the
number of points and in all degrees above the number of vertices of degree at least two. If no
vertex has degree two, the latter is the number of essential vertices. -/
theorem isZero_singularHomology_configuration (Γ : Multigraph V E) (n : ℕ) {k : Type (max u v)}
    [Ring k] (M : ModuleCat.{max u v} k) {i : ℕ} (hi : min n {v | 2 ≤ Γ.degree v}.ncard < i) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor.{max u v} (ModuleCat.{max u v} k)
      i).obj M).obj (TopCat.of (OrderedConfiguration Γ.Realization n))) := by
  let K := orderComplex (Pattern.leafFree Γ n)
  let : LinearOrder (Pattern.leafFree Γ n) := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  refine ((nonempty_homotopyEquiv_orderComplex_leafFree Γ n).some.trans
    (Homeomorph.Set.univ K.Realization).symm.toHomotopyEquiv)
    |>.isZero_singularHomology_of_isEmpty_cell_gt M (fun m hm => ⟨fun c => ?_⟩) hi
  have h1 := (realizationCellEquiv K m c).2
  have h2 := card_le_of_mem_orderComplex_leafFree (realizationCellEquiv K m c).1.2
  omega

end TopComb.Multigraph
