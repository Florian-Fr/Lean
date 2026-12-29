module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TopComb.GraphAsymptotics.ComponentLinks
public import TopComb.GraphAsymptotics.PartTensor

/-!
# Links between multisets

In a reduced system of links, each link joins a word to itself or a multiset to a multiset. If two
different multisets are linked, then there is a multiset `m₁` that is linked to another multiset and
whose removal does not increase the number of classes of linked components with a multiset. For this
one takes a multiset in a class with the largest distance from another multiset of the class.

## Main definitions

* `TopComb.GraphAsymptotics.ComponentLinks.eraseSet`: the system without a multiset and without the
  links at this multiset.
* `TopComb.GraphAsymptotics.ComponentLinks.setGraph`: the graph on the multisets whose edges are the
  pairs of linked multisets.

## Main results

* `TopComb.GraphAsymptotics.ComponentLinks.IsReduced.exists_numSets_eraseSet_le`: **the removal of a
  multiset.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {W M L : Type u}

theorem ComponentEnd.mapPart_val_injective {m₁ : M} : Function.Injective
    (ComponentEnd.mapPart id Subtype.val : ComponentEnd W {m // m ≠ m₁} → ComponentEnd W M) :=
  Sum.map_injective.2 ⟨Function.injective_id.prodMap Function.injective_id,
    Subtype.val_injective⟩

theorem ComponentEnd.exists_mapPart_eq {m₁ : M} {z : ComponentEnd W M} (h : z ≠ .inr m₁) :
    ∃ y : ComponentEnd W {m // m ≠ m₁}, y.mapPart id Subtype.val = z := by
  rcases z with x | m
  · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr ⟨m, fun h1 => h (congrArg _ h1)⟩, rfl⟩

theorem ComponentEnd.component_mapPart {m₁ : M} (y : ComponentEnd W {m // m ≠ m₁}) :
    (y.mapPart id Subtype.val).component = Sum.map id Subtype.val y.component := by
  rcases y with y | m <;> rfl

namespace ComponentLinks

variable (A : ComponentLinks W M L) {m₁ : M}

/-- **The system without the multiset `m₁`** and without the links at `m₁`. -/
def eraseSet (m₁ : M) : ComponentLinks W {m // m ≠ m₁} {e // ∀ b, A.ends e b ≠ .inr m₁} where
  ends e b := (ComponentEnd.exists_mapPart_eq (e.2 b)).choose
  eq_of_ends_eq {e b e' b' x} h h' := by
    have h1 := A.eq_of_ends_eq (x := x)
      ((ComponentEnd.exists_mapPart_eq (e.2 b)).choose_spec.symm.trans (congrArg _ h))
      ((ComponentEnd.exists_mapPart_eq (e'.2 b')).choose_spec.symm.trans (congrArg _ h'))
    exact ⟨Subtype.ext h1.1, h1.2⟩

theorem mapPart_eraseSet_ends (e : {e // ∀ b, A.ends e b ≠ .inr m₁}) (b : Bool) :
    ((A.eraseSet m₁).ends e b).mapPart id Subtype.val = A.ends e b :=
  (ComponentEnd.exists_mapPart_eq (e.2 b)).choose_spec

/-- **The graph of linked multisets.** -/
def setGraph : SimpleGraph M where
  Adj m m' := m ≠ m' ∧ ∃ e b, A.ends e b = .inr m ∧ A.ends e (!b) = .inr m'
  symm := ⟨fun _ _ ⟨h, e, b, h1, h2⟩ => ⟨h.symm, e, !b, h2, (congrArg _ b.not_not).trans h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {A}

/-- Two multisets that are linked and different from `m₁` are linked in the system without `m₁`. -/
theorem classOf_eraseSet_eq {m m' : {m // m ≠ m₁}} (h : A.setGraph.Adj m.1 m'.1) :
    (A.eraseSet m₁).classOf (.inr m) = (A.eraseSet m₁).classOf (.inr m') := by
  obtain ⟨-, e, b, h1, h2⟩ := h
  have h3 (b') : A.ends e b' ≠ .inr m₁ := by
    by_cases h4 : b' = b
    · rw [h4, h1]
      exact fun h5 => m.2 (Sum.inr_injective h5)
    · rw [Bool.eq_not_of_ne h4, h2]
      exact fun h5 => m'.2 (Sum.inr_injective h5)
  have h4 : (A.eraseSet m₁).ends ⟨e, h3⟩ b = .inr m :=
    ComponentEnd.mapPart_val_injective ((A.mapPart_eraseSet_ends ⟨e, h3⟩ b).trans h1)
  have h5 : (A.eraseSet m₁).ends ⟨e, h3⟩ (!b) = .inr m' :=
    ComponentEnd.mapPart_val_injective ((A.mapPart_eraseSet_ends ⟨e, h3⟩ (!b)).trans h2)
  have h6 := (A.eraseSet m₁).classOf_component_eq ⟨e, h3⟩ b (!b)
  rw [h4, h5] at h6
  exact h6

variable (hA : A.IsReduced)
include hA

theorem IsReduced.eraseSet (m₁ : M) : (A.eraseSet m₁).IsReduced := by
  intro e b x h
  have h1 := hA e b x ((A.mapPart_eraseSet_ends e b).symm.trans (congrArg _ h))
  rw [← A.mapPart_eraseSet_ends e (!b)] at h1
  rcases h2 : (A.eraseSet m₁).ends e (!b) with y | m
  · rw [h2] at h1
    exact congrArg Sum.inl (Sum.inl_injective h1)
  · rw [h2] at h1
    cases h1

/-- In a reduced system, linked components are equal or linked multisets. -/
theorem IsReduced.eq_or_adj {k k' : W ⊕ M} (h : A.Rel k k') :
    k = k' ∨ ∃ m m', k = .inr m ∧ k' = .inr m' ∧ A.setGraph.Adj m m' := by
  obtain ⟨e, rfl, rfl⟩ := h
  rcases h1 : A.ends e false with x | m
  · exact .inl (hA e false x h1).symm
  · rcases h2 : A.ends e true with x | m'
    · exact .inl ((congrArg _ h1).symm.trans (hA e true x h2))
    · by_cases h3 : m = m'
      · exact .inl (congrArg Sum.inr h3)
      · exact .inr ⟨m, m', rfl, rfl, h3, e, false, h1, h2⟩

/-- **The removal of a multiset.** If two different multisets are linked in a reduced system, then
there is a multiset `m₁` that is linked to another multiset, such that the number of classes with a
multiset is not larger for the system without `m₁`. -/
theorem IsReduced.exists_numSets_eraseSet_le [Finite W] [Finite M] {m m' : M}
    (h : A.setGraph.Adj m m') :
    ∃ m₁ m₂, A.setGraph.Adj m₁ m₂ ∧ (A.eraseSet m₁).numSets ≤ A.numSets := by
  let G := A.setGraph
  obtain ⟨m₁, h1, h2⟩ := Set.exists_max_image {n | G.Reachable m n} (G.dist m) (Set.toFinite _)
    ⟨m, .refl m⟩
  have pred {n : M} (hn : G.Reachable m n) (hn' : n ≠ m) :
      ∃ n', G.Adj n n' ∧ G.Reachable m n' ∧ G.dist m n' < G.dist m n := by
    obtain ⟨p, hp⟩ := hn.exists_walk_length_eq_dist
    rcases h3 : p.reverse with _ | ⟨h4, q⟩
    · exact (hn' rfl).elim
    · refine ⟨_, h4, q.reverse.reachable, ?_⟩
      have h5 := congrArg SimpleGraph.Walk.length h3
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons, hp] at h5
      have h6 := SimpleGraph.dist_le q.reverse
      rw [SimpleGraph.Walk.length_reverse] at h6
      omega
  have h3 : m₁ ≠ m := by
    rintro rfl
    have h4 := h2 m' h.reachable
    rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.2 h] at h4
    omega
  obtain ⟨m₂, h4, -, -⟩ := pred h1 h3
  refine ⟨m₁, m₂, h4, ?_⟩
  have key (n : M) (hn : G.Reachable m n) (hn' : n ≠ m₁) :
      (A.eraseSet m₁).classOf (.inr ⟨n, hn'⟩) = (A.eraseSet m₁).classOf (.inr ⟨m, h3.symm⟩) := by
    induction h5 : G.dist m n using Nat.strong_induction_on generalizing n with
    | _ d ih =>
      subst h5
      by_cases h6 : n = m
      · subst h6; rfl
      · obtain ⟨n', h7, h8, h9⟩ := pred hn h6
        have h10 : n' ≠ m₁ := fun h10 => (h9.trans_le (h2 n hn)).ne (congrArg _ h10)
        exact (classOf_eraseSet_eq (m := ⟨n, hn'⟩) (m' := ⟨n', h10⟩) h7).trans
          (ih _ h9 n' h8 h10 rfl)
  -- the classes of the system without `m₁` as classes of `A`, and a left inverse
  let g : Quot (A.eraseSet m₁).Rel → Quot A.Rel := Quot.map (Sum.map id Subtype.val)
    fun k k' ⟨e, h5, h6⟩ => ⟨e.1, by
      rw [← A.mapPart_eraseSet_ends, ← h5]
      exact ComponentEnd.component_mapPart _, by
      rw [← A.mapPart_eraseSet_ends, ← h6]
      exact ComponentEnd.component_mapPart _⟩
  let f : W ⊕ M → Quot (A.eraseSet m₁).Rel
    | .inl w => (A.eraseSet m₁).classOf (.inl w)
    | .inr n => if hn : G.Reachable m n ∨ n = m₁ then (A.eraseSet m₁).classOf (.inr ⟨m, h3.symm⟩)
        else (A.eraseSet m₁).classOf (.inr ⟨n, fun h5 => hn (.inr h5)⟩)
  have hf {n : M} (hn : n ≠ m₁) : f (.inr n) = (A.eraseSet m₁).classOf (.inr ⟨n, hn⟩) := by
    by_cases h5 : G.Reachable m n
    · exact (dite_eq_left (Or.inl h5)).trans (key n h5 hn).symm
    · exact dite_eq_right fun h6 => h6.elim h5 hn
  have hf' (n : M) (hn : G.Reachable m n) :
      f (.inr n) = (A.eraseSet m₁).classOf (.inr ⟨m, h3.symm⟩) := dite_eq_left (Or.inl hn)
  let f' : Quot A.Rel → Quot (A.eraseSet m₁).Rel := Quot.lift f fun k k' hk => by
    rcases hA.eq_or_adj hk with rfl | ⟨n, n', rfl, rfl, h5⟩
    · rfl
    · by_cases h6 : G.Reachable m n
      · rw [hf' n h6, hf' n' (h6.trans h5.reachable)]
      · have h7 : ¬G.Reachable m n' := fun h7 => h6 (h7.trans h5.symm.reachable)
        have h8 : n ≠ m₁ := fun h8 => h6 (h8 ▸ h1)
        have h9 : n' ≠ m₁ := fun h8 => h7 (h8 ▸ h1)
        rw [hf h8, hf h9]
        exact classOf_eraseSet_eq (m := ⟨n, h8⟩) (m' := ⟨n', h9⟩) h5
  have hg : Function.LeftInverse f' g := by
    rintro ⟨w | n⟩
    · rfl
    · exact hf n.2
  have h5 : Finite (Quot A.Rel) := Quot.finite _
  exact Nat.card_le_card_of_injective (fun q : {q // (A.eraseSet m₁).IsEssential q} =>
    (⟨g q.1, q.2.elim fun n hn => ⟨n.1, hn ▸ rfl⟩⟩ : {q // A.IsEssential q})) fun q q' h6 =>
      Subtype.ext (hg.injective (congrArg Subtype.val h6))

end ComponentLinks

end TopComb.GraphAsymptotics
