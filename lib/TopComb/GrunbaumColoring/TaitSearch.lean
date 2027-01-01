module

public import TopComb.GrunbaumColoring.TaitColorings

/-!
# A search for Tait colourings

* `TopComb.GrunbaumColoring.edgeListGraph`: the graph on `Fin n` with a given list of edges.
* `TopComb.GrunbaumColoring.noTaitColoring`: a test that colours the edges of a list one after the
  other, in all possible ways, and stops as soon as two edges with a common end have the same
  colour.
* `TopComb.GrunbaumColoring.not_edgeColorable_of_noTaitColoring`: if the test succeeds, then the
  graph has no Tait colouring.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

variable {n : ℕ}

/-- The graph on `Fin n` with the given list of edges. -/
def edgeListGraph (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ E

instance (E : List (Fin n × Fin n)) : DecidableRel (edgeListGraph E).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)))

/-- A graph on `Fin n` is cubic if this holds for the numbers of neighbours, computed as finite
sets. -/
theorem isCubic_of_card {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : ∀ x, (Finset.univ.filter fun y => G.Adj x y).card = 3) : IsCubic G := fun x => by
  rw [← h x, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

/-- The edges `a` and `e` are different and have a common end. -/
def isAdjacentEdge (a e : Fin n × Fin n) : Bool :=
  (a.1 == e.1 && a.2 != e.2) || (a.1 == e.2 && a.2 != e.1) || (a.2 == e.1 && a.1 != e.2) ||
    (a.2 == e.2 && a.1 != e.1)

/-- The result is `true` if the colours of the edges in the list `acc` cannot be extended to the
edges in the given list so that edges with a common end have different colours. -/
def noTaitColoring : List (Fin n × Fin n) → List ((Fin n × Fin n) × Fin 3) → Bool
  | [], _ => false
  | e :: E, acc => [0, 1, 2].all fun k =>
      (acc.any fun a => a.2 == k && isAdjacentEdge a.1 e) || noTaitColoring E ((e, k) :: acc)

theorem noTaitColoring_eq_false {G : SimpleGraph (Fin n)} {c : Fin n → Fin n → Fin 3}
    (hc : IsTaitColoring G c) (E : List (Fin n × Fin n)) :
    ∀ acc : List ((Fin n × Fin n) × Fin 3), (∀ e ∈ E, G.Adj e.1 e.2) →
      (∀ a ∈ acc, G.Adj a.1.1 a.1.2 ∧ c a.1.1 a.1.2 = a.2) → noTaitColoring E acc = false := by
  induction E with
  | nil => exact fun _ _ _ => rfl
  | cons e E ih =>
    intro acc hE hacc
    rw [noTaitColoring, List.all_eq_false]
    refine ⟨c e.1 e.2, ?_, ?_⟩
    · generalize c e.1 e.2 = k
      revert k
      decide
    have he := hE e (List.mem_cons_self ..)
    rw [ih _ (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) (by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨he, rfl⟩
      · exact hacc a ha), Bool.or_false, List.any_eq_true]
    rintro ⟨⟨⟨a, b⟩, k⟩, ha, h1⟩
    obtain ⟨h2, h3⟩ := hacc _ ha
    obtain ⟨x, y⟩ := e
    simp only [isAdjacentEdge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    simp only at h2 h3 he
    rcases h1 with ⟨rfl, ((⟨rfl, h4⟩ | ⟨rfl, h4⟩) | ⟨rfl, h4⟩) | ⟨rfl, h4⟩⟩
    · exact h4 (hc.2 _ _ _ h2 he h3)
    · exact h4 (hc.2 _ _ _ h2 he.symm (h3.trans (hc.1 _ _)))
    · exact h4 (hc.2 _ _ _ h2.symm he ((hc.1 _ _).trans h3))
    · exact h4 (hc.2 _ _ _ h2.symm he.symm ((hc.1 _ _).trans (h3.trans (hc.1 _ _))))

/-- **The search for Tait colourings.** If all pairs in a list are edges of a graph and the test
succeeds, then the graph has no Tait colouring. -/
theorem not_edgeColorable_of_noTaitColoring {G : SimpleGraph (Fin n)} (E : List (Fin n × Fin n))
    (hE : ∀ e ∈ E, G.Adj e.1 e.2) (h : noTaitColoring E [] = true) : ¬ G.EdgeColorable 3 := by
  intro h1
  obtain ⟨c, hc⟩ := edgeColorable_three_iff.1 h1
  rw [noTaitColoring_eq_false hc E [] hE (by simp)] at h
  exact absurd h (by decide)

end TopComb.GrunbaumColoring
