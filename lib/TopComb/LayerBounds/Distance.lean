module

public import TopComb.LayerBounds.Pascal
public import TopComb.FacetPaths.NonRevisiting

/-!
# Distance layers and normality

A finite pure complex is specified by its family of facets. Distance is measured
in the graph of these facets, with adjacency along ridges.
-/

@[expose] public section

open Finset TopComb.FacetPaths

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι]

/-- All facets have size `d` and are supported on the given ground set. -/
def Pure (S : Set (Finset ι)) (d : ℕ) (W : Finset ι) : Prop :=
  ∀ A ∈ S, A ⊆ W ∧ A.card = d

/-- Connectivity of the induced dual graph on facets containing a given face. -/
def Linked (S : Set (Finset ι)) (d : ℕ) (T : Finset ι) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, T ⊆ A → T ⊆ B →
    Relation.ReflTransGen (fun X Y => (facetPathGraph S d).Adj X Y ∧ T ⊆ X ∧ T ⊆ Y) A B

/-- Connectivity in all stars above the cutoff. Zero includes the whole dual graph. -/
def QNormal (S : Set (Finset ι)) (d q : ℕ) : Prop :=
  ∀ T : Finset ι, q ≤ T.card → Linked S d T

/-- Labels varying by at most one at a ridge. -/
def Lipschitz (S : Set (Finset ι)) (d : ℕ) (f : Finset ι → ℕ) : Prop :=
  ∀ ⦃A B⦄, (facetPathGraph S d).Adj A B → f B ≤ f A + 1

/-- Partition by labels. -/
def layers (S : Set (Finset ι)) (f : Finset ι → ℕ) (i : ℕ) : Set (Finset ι) :=
  {A | A ∈ S ∧ f A = i}

variable {S : Set (Finset ι)} {A B W T : Finset ι} {d q i j : ℕ} {f : Finset ι → ℕ}

theorem distance_lipschitz (S : Set (Finset ι)) (d : ℕ) (A : Finset ι) :
    Lipschitz S d ((facetPathGraph S d).dist A) := by
  intro X Y h
  simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr h] using h.reachable.dist_triangle_right A

theorem Linked.reachable (hc : Linked S d T) (ha : A ∈ S) (hb : B ∈ S) (hta : T ⊆ A)
    (htb : T ⊆ B) : (facetPathGraph S d).Reachable A B :=
  (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
    (Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ (hc A ha B hb hta htb))

theorem Linked.intermediate (hc : Linked S d T) (hf : Lipschitz S d f)
    (ha : A ∈ S) (hb : B ∈ S) (hta : T ⊆ A) (htb : T ⊆ B)
    (hi : f A ≤ i) (hj : i ≤ f B) : Hit (layers S f) T i := by
  have hp := hc A ha B hb hta htb
  clear hb htb
  induction hp with
  | refl => exact ⟨A, ⟨ha, le_antisymm hi hj⟩, hta⟩
  | @tail X Y _ h ih =>
    by_cases hle : i ≤ f X
    · exact ih hle
    have := hf h.1
    exact ⟨Y, ⟨h.1.2.1.1, by omega⟩, h.2.2⟩

theorem QNormal.segment (hn : QNormal S d q) (h : Pure S d W)
    (hf : Lipschitz S d f) (ht : q ≤ T.card)
    (ha : A ∈ S) (hb : B ∈ S) (hta : T ⊆ A) (htb : T ⊆ B) (hle : f A ≤ f B) :
    Segment (layers S f) d T (f A) (f B) W where
  le := hle
  hit _ hi hj := (hn T ht).intermediate hf ha hb hta htb hi hj
  ground _ _ _ X hX _ := h X hX.1
  unique _ _ _ hX hY := hX.2.symm.trans hY.2
  mid U hu l m n _ hl hr _ h₁ h₂ := by
    obtain ⟨X, ⟨hx, rfl⟩, hU⟩ := h₁
    obtain ⟨Y, ⟨hy, rfl⟩, hV⟩ := h₂
    exact (hn U (ht.trans (card_le_card hu.1))).intermediate hf hx hy hU hV hl hr

/-- Corollary 2.2, in pairwise form for every pair of facets. -/
theorem kleitman_distance (hn : QNormal S d 0) (h : Pure S d W)
    (ha : A ∈ S) (hb : B ∈ S) :
    (facetPathGraph S d).dist A B ≤
      (W.card - d + 1) * (Nat.log 2 (W.card - d + 1) + (d - 1)).choose (d - 1) - 1 := by
  have hseg := hn.segment h (distance_lipschitz S d A) (Nat.zero_le _)
    ha hb (empty_subset _) (empty_subset _) (by simp)
  have hc := hseg.kleitman
  simp only [SimpleGraph.dist_self, Nat.sub_zero, card_empty] at hc
  omega

end TopComb.LayerBounds
