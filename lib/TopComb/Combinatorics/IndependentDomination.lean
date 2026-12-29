module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ENat.Lattice

/-!
# The independent domination number of a graph

A set `D` of vertices of a graph `G` *dominates* a set `A` if every vertex of `A` has a neighbour in
`D`, and it *weakly dominates* `A` if every vertex of `A` lies in `D` or has a neighbour in `D`. The
smallest size of a set that dominates `A` is `γ(G; A)`, with the value `∞` if there is no such set.
The *independent domination number* `iγ(G)` is the maximum of `γ(G; I)` over all independent sets
`I`. It is `∞` if and only if `G` has an isolated vertex. Weak domination gives the number `iγ_w(G)`
in the same way.

* `TopComb.Domination.indepDominationNumber`, `TopComb.Domination.weakIndepDominationNumber`: the
  numbers `iγ(G)` and `iγ_w(G)`;
* `TopComb.Domination.indepDominationNumber_eq_top_iff`: `iγ(G) = ∞` if and only if there is an
  isolated vertex;
* `TopComb.Domination.weakIndepDominationNumber_eq`: `iγ_w(G) = iγ(G)` without isolated vertices;
* `TopComb.Domination.weakIndepDominationNumber_add_one_le`: `iγ_w(G) + 1 ≤ |V(G)|` if `G` has an
  edge.

## References

* I. Choi, J. Kim, B. Park, *Collapsibility of non-cover complexes of graphs*, arXiv:1904.10320.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Domination

variable {V : Type*} (G : SimpleGraph V)

/-- The set `D` **dominates** `A` if every vertex of `A` has a neighbour in `D`. -/
def Dominates (D A : Finset V) : Prop := ∀ v ∈ A, ∃ w ∈ D, G.Adj v w

/-- The set `D` **weakly dominates** `A` if every vertex of `A` lies in `D` or has a neighbour in
`D`. -/
def WeaklyDominates (D A : Finset V) : Prop := ∀ v ∈ A, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- The smallest size `γ(G; A)` of a set that dominates `A`, or `∞` if there is no such set. -/
def dominationNumber (A : Finset V) : ℕ∞ := ⨅ (D : Finset V) (_ : Dominates G D A), (#D : ℕ∞)

/-- The smallest size `γ_w(G; A)` of a set that weakly dominates `A`. -/
def weakDominationNumber (A : Finset V) : ℕ∞ :=
  ⨅ (D : Finset V) (_ : WeaklyDominates G D A), (#D : ℕ∞)

/-- The **independent domination number** `iγ(G)`: the maximum of `γ(G; I)` over all independent
sets `I` of `G`. -/
def indepDominationNumber : ℕ∞ :=
  ⨆ (I : Finset V) (_ : G.IsIndepSet I), dominationNumber G I

/-- The **weak independent domination number** `iγ_w(G)`: the maximum of `γ_w(G; I)` over all
independent sets `I` of `G`. -/
def weakIndepDominationNumber : ℕ∞ :=
  ⨆ (I : Finset V) (_ : G.IsIndepSet I), weakDominationNumber G I

variable {G}

theorem Dominates.weaklyDominates {D A : Finset V} (h : Dominates G D A) : WeaklyDominates G D A :=
  fun v hv => .inr (h v hv)

theorem weakDominationNumber_le {D A : Finset V} (h : WeaklyDominates G D A) :
    weakDominationNumber G A ≤ #D := iInf₂_le D h

theorem weakDominationNumber_le_card (A : Finset V) : weakDominationNumber G A ≤ #A :=
  weakDominationNumber_le fun _ hv => .inl hv

theorem weakDominationNumber_mono {A B : Finset V} (h : A ⊆ B) :
    weakDominationNumber G A ≤ weakDominationNumber G B :=
  le_iInf₂ fun _ hD => weakDominationNumber_le fun v hv => hD v (h hv)

theorem weakDominationNumber_le_dominationNumber (A : Finset V) :
    weakDominationNumber G A ≤ dominationNumber G A :=
  le_iInf₂ fun _ hD => weakDominationNumber_le hD.weaklyDominates

variable (G) in
theorem weakIndepDominationNumber_le : weakIndepDominationNumber G ≤ indepDominationNumber G :=
  iSup₂_mono fun I _ => weakDominationNumber_le_dominationNumber I

/-- For an independent set without isolated vertices, a vertex of the set in a weakly dominating set
can be replaced by one of its neighbours. -/
theorem dominationNumber_eq_weakDominationNumber {I : Finset V} (hI : G.IsIndepSet I)
    (h : ∀ v ∈ I, ∃ w, G.Adj v w) : dominationNumber G I = weakDominationNumber G I := by
  classical
  refine le_antisymm (le_iInf₂ fun D hD => ?_) (weakDominationNumber_le_dominationNumber I)
  choose! f hf using h
  refine (iInf₂_le (D.image fun v => if v ∈ I then f v else v) fun v hv => ?_).trans
    (Nat.cast_le.2 card_image_le)
  rcases hD v hv with hvD | ⟨w, hw, hvw⟩
  · exact ⟨f v, mem_image.2 ⟨v, hvD, ite_eq_left hv⟩, hf v hv⟩
  · exact ⟨w, mem_image.2 ⟨w, hw, ite_eq_right fun hwI => hI hv hwI hvw.ne hvw⟩, hvw⟩

/-- For graphs without isolated vertices `iγ_w(G) = iγ(G)` (Section 3 of arXiv:1904.10320). -/
theorem weakIndepDominationNumber_eq (h : ∀ v, ∃ w, G.Adj v w) :
    weakIndepDominationNumber G = indepDominationNumber G :=
  iSup_congr fun _ => iSup_congr fun hI =>
    (dominationNumber_eq_weakDominationNumber hI fun v _ => h v).symm

variable [Fintype V]

variable (G) in
theorem weakIndepDominationNumber_le_card : weakIndepDominationNumber G ≤ Fintype.card V :=
  iSup₂_le fun I _ => (weakDominationNumber_le_card I).trans (Nat.cast_le.2 (card_le_univ I))

variable (G) in
theorem weakIndepDominationNumber_ne_top : weakIndepDominationNumber G ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (weakIndepDominationNumber_le_card G)

/-- If `G` has an edge, then `iγ_w(G) ≤ |V(G)| - 1`. -/
theorem weakIndepDominationNumber_add_one_le (h : G ≠ ⊥) :
    weakIndepDominationNumber G + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.1 h
  have : Nonempty V := ⟨a⟩
  have h1 : weakIndepDominationNumber G ≤ (Fintype.card V - 1 : ℕ) :=
    iSup₂_le fun I hI => (weakDominationNumber_le_card I).trans <| Nat.cast_le.2 <|
      Nat.le_sub_one_of_lt <| card_lt_univ_of_notMem (x := if a ∈ I then b else a) <| by
        split_ifs with ha
        · exact fun hb => hI ha hb hab.ne hab
        · exact ha
  calc weakIndepDominationNumber G + 1 ≤ (Fintype.card V - 1 : ℕ) + 1 := by gcongr
    _ = Fintype.card V := by exact_mod_cast Nat.sub_add_cancel Fintype.card_pos

/-- The independent domination number is `∞` if and only if there is an isolated vertex. This is the
convention of arXiv:1904.10320. -/
theorem indepDominationNumber_eq_top_iff :
    indepDominationNumber G = ⊤ ↔ ∃ v, ∀ w, ¬ G.Adj v w := by
  constructor
  · intro h
    by_contra! hcon
    exact weakIndepDominationNumber_ne_top G ((weakIndepDominationNumber_eq hcon).trans h)
  · rintro ⟨v, hv⟩
    refine top_unique (le_trans ?_ (le_iSup₂ (f := fun (I : Finset V) (_ : G.IsIndepSet I) =>
      dominationNumber G I) {v} (by simp)))
    exact le_iInf₂ fun D hD =>
      absurd (hD v (mem_singleton_self v)) fun ⟨w, _, hw⟩ => hv w hw

variable (G) in
/-- The number `iγ_w(G)` is attained by an independent set that is maximal with respect to
inclusion. -/
theorem exists_weakDominationNumber_eq : ∃ I : Finset V, G.IsIndepSet I ∧
    (∀ a ∉ I, ∃ b ∈ I, G.Adj a b) ∧ weakDominationNumber G I = weakIndepDominationNumber G := by
  classical
  obtain ⟨I, hI, hmax⟩ := (univ.filter fun I : Finset V => G.IsIndepSet I).exists_max_image
    (weakDominationNumber G) ⟨∅, by simp⟩
  obtain ⟨J, hIJ, hJ⟩ := (Set.toFinite {I : Finset V | G.IsIndepSet I}).exists_le_maximal
    (mem_filter.1 hI).2
  refine ⟨J, hJ.prop, fun a ha => ?_, le_antisymm (le_iSup₂ (f := fun (I : Finset V)
    (_ : G.IsIndepSet I) => weakDominationNumber G I) J hJ.prop) (iSup₂_le fun K hK =>
      (hmax K (mem_filter.2 ⟨mem_univ K, hK⟩)).trans (weakDominationNumber_mono hIJ))⟩
  by_contra! hcon
  refine ha (hJ.le_of_ge (y := insert a J) ?_ (subset_insert a J) (mem_insert_self a J))
  change G.IsIndepSet (insert a J : Finset V)
  rw [coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
  exact ⟨hJ.prop, fun b hb _ => ⟨hcon b hb, fun h => hcon b hb h.symm⟩⟩

end TopComb.Domination
