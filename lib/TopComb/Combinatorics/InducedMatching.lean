module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import TopComb.Leray.CrossPolytope

/-!
# Induced matchings

An induced matching of a graph `G` is a matching `M` that is an induced subgraph: the only edges of
`G` between the ends of the edges of `M` are the edges of `M`.

* `TopComb.inducedMatchingNumber G`: the greatest number of edges of an induced matching;
* `TopComb.le_inducedMatchingNumber_iff`: the description by pairs of vertices;
* `TopComb.inducedMatchingNumber_le_lerayNumber`: **the induced matching number is at most the Leray
  number of the independence complex**, over every nonzero commutative ring.

## References

* M. Katzman, *Characteristic-independence of Betti numbers of graph ideals*, J. Combin. Theory
  Ser. A 113 (2006), 435–454.
* S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*,
  arXiv:2611.20820, Theorem 2.8.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {V : Type*} {G : SimpleGraph V}

/-- The **induced matching number** of `G`: the greatest number of edges of a matching of `G` that
is an induced subgraph. -/
def inducedMatchingNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (M : G.Subgraph) (_ : M.IsMatching ∧ M.IsInduced), M.edgeSet.encard

/-- Two edges of a matching with a common end are equal. -/
theorem eq_of_mem_of_isMatching {M : G.Subgraph} (hM : M.IsMatching) {e e' : Sym2 V}
    (he : e ∈ M.edgeSet) (he' : e' ∈ M.edgeSet) {x : V} (hx : x ∈ e) (hx' : x ∈ e') : e = e' := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hx'
  have h1 : M.Adj x y := he
  have h2 : M.Adj x z := he'
  rw [(hM h1.fst_mem).unique h1 h2]

/-- **Induced matchings by pairs of vertices**: there is an induced matching with at least `m` edges
if and only if there are edges `{aᵢ, bᵢ}`, `i < m`, such that no vertex of one of them is adjacent
to a vertex of another one. -/
theorem le_inducedMatchingNumber_iff {m : ℕ} : (m : ℕ∞) ≤ inducedMatchingNumber G ↔
    ∃ a b : Fin m → V, (∀ i, G.Adj (a i) (b i)) ∧
      ∀ i j, i ≠ j → ¬ G.Adj (a i) (a j) ∧ ¬ G.Adj (a i) (b j) ∧ ¬ G.Adj (b i) (b j) := by
  constructor
  · intro h
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    obtain ⟨M, ⟨hM, hI⟩, hle⟩ : ∃ M : G.Subgraph, (M.IsMatching ∧ M.IsInduced) ∧
        (m : ℕ∞) ≤ M.edgeSet.encard := by
      by_contra! hcon
      have h1 : inducedMatchingNumber G ≤ ((m - 1 : ℕ) : ℕ∞) := iSup₂_le fun M hM => by
        have := hcon M hM
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 this.ne_top
        rw [← hk] at this ⊢
        norm_cast at this ⊢
        omega
      have := h.trans h1
      norm_cast at this
      omega
    obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq hle
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htf.toFinset.card = m := by
      rw [htf.encard_eq_coe_toFinset_card] at htc
      exact_mod_cast htc
    let e : Fin m ≃ htf.toFinset := (finCongr hcard.symm).trans htf.toFinset.equivFin.symm
    have he : ∀ i, (e i).1 ∈ M.edgeSet := fun i => ht (htf.mem_toFinset.1 (e i).2)
    have hab : ∀ i, ∃ p : V × V, (e i).1 = s(p.1, p.2) := fun i => by
      induction (e i).1 with | _ x y => exact ⟨(x, y), rfl⟩
    choose p hp using hab
    have key : ∀ i j, i ≠ j → ∀ x ∈ (e i).1, ∀ y ∈ (e j).1, ¬ G.Adj x y := by
      intro i j hij x hx y hy hxy
      have hx' : x ∈ M.verts := M.mem_verts_of_mem_edge (he i) hx
      have hy' : y ∈ M.verts := M.mem_verts_of_mem_edge (he j) hy
      have h1 : s(x, y) ∈ M.edgeSet := hI hx' hy' hxy
      have h2 := eq_of_mem_of_isMatching hM (he i) h1 hx (Sym2.mem_mk_left x y)
      have h3 := eq_of_mem_of_isMatching hM (he j) h1 hy (Sym2.mem_mk_right x y)
      exact hij (e.injective (Subtype.ext (h2.trans h3.symm)))
    refine ⟨fun i => (p i).1, fun i => (p i).2, fun i => ?_, fun i j hij => ⟨?_, ?_, ?_⟩⟩
    · have := he i
      rw [hp i] at this
      exact this.adj_sub
    all_goals exact key i j hij _ (by simp [hp]) _ (by simp [hp])
  · rintro ⟨a, b, hab, h⟩
    let M : G.Subgraph := (⊤ : G.Subgraph).induce (Set.range a ∪ Set.range b)
    have hba : ∀ i j, i ≠ j → ¬ G.Adj (b i) (a j) :=
      fun i j hij hadj => (h j i hij.symm).2.1 hadj.symm
    have hadj : ∀ x y, M.Adj x y ↔ ∃ i, (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i) := by
      intro x y
      simp only [M, SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
      constructor
      · rintro ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, ⟨j, rfl⟩ | ⟨j, rfl⟩, hxy⟩ <;>
          rcases eq_or_ne i j with rfl | hij
        · exact absurd hxy (G.irrefl)
        · exact absurd hxy (h i j hij).1
        · exact ⟨i, .inl ⟨rfl, rfl⟩⟩
        · exact absurd hxy (h i j hij).2.1
        · exact ⟨i, .inr ⟨rfl, rfl⟩⟩
        · exact absurd hxy (hba i j hij)
        · exact absurd hxy (G.irrefl)
        · exact absurd hxy (h i j hij).2.2
      · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩, hab i⟩
        · exact ⟨.inr ⟨i, rfl⟩, .inl ⟨i, rfl⟩, (hab i).symm⟩
    have hdis : ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ b j := fun i j hij =>
      ⟨fun he => (h i j hij).2.1 (he ▸ hab j), fun he => (h i j hij).1 (he ▸ (hab j).symm),
        fun he => (h j i hij.symm).2.1 (he ▸ hab j)⟩
    have hM : M.IsMatching := by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨b i, (hadj _ _).2 ⟨i, .inl ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
        obtain ⟨j, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := (hadj _ _).1 hy
        · by_contra hne
          exact (hdis i j fun hij => hne (hij ▸ rfl)).1 h1
        · by_cases hij : i = j
          · subst hij; exact absurd h1 (hab i).ne
          · exact absurd h1 (hdis i j hij).2.1
      · refine ⟨a i, (hadj _ _).2 ⟨i, .inr ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
        obtain ⟨j, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := (hadj _ _).1 hy
        · by_cases hij : i = j
          · subst hij; exact absurd h1.symm (hab i).ne
          · exact absurd h1.symm (hdis j i (Ne.symm hij)).2.1
        · by_contra hne
          exact (hdis i j fun hij => hne (hij ▸ rfl)).2.2 h1
    have hI : M.IsInduced := fun x hx y hy hxy => ⟨hx, hy, hxy⟩
    refine le_trans ?_ (le_iSup₂ (f := fun (M : G.Subgraph) (_ : M.IsMatching ∧ M.IsInduced) =>
      M.edgeSet.encard) M ⟨hM, hI⟩)
    have hinj : Function.Injective fun i => s(a i, b i) := fun i j hij => by
      by_contra hne
      rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (hdis i j hne).1 h1
      · exact (hdis i j hne).2.1 h1
    have hsub : Set.range (fun i => s(a i, b i)) ⊆ M.edgeSet := by
      rintro _ ⟨i, rfl⟩
      exact (hadj _ _).2 ⟨i, .inl ⟨rfl, rfl⟩⟩
    refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
    rw [← Set.image_univ, hinj.encard_image, Set.encard_univ]
    simp

/-- An induced subgraph does not have a larger induced matching number. -/
theorem inducedMatchingNumber_comap_le {W : Type*} (G : SimpleGraph V) (f : W → V) :
    inducedMatchingNumber (G.comap f) ≤ inducedMatchingNumber G := by
  refine ENat.forall_natCast_le_iff_le.1 fun m hm => ?_
  obtain ⟨a, b, h1, h2⟩ := le_inducedMatchingNumber_iff.1 hm
  exact le_inducedMatchingNumber_iff.2 ⟨f ∘ a, f ∘ b, h1, h2⟩

open Leray in
/-- The edges `{aᵢ, bᵢ}`, `i < m`, `m ≥ 1`, of an induced matching are disjoint pairs, and the sets
with at most one vertex of each pair and no other elements are independent. The pairs are indexed
here by the natural numbers. -/
theorem exists_pairsDisjoint_of_isInducedMatching {m : ℕ} (hm0 : 0 < m) {a b : Fin m → V}
    (hab : ∀ i, G.Adj (a i) (b i))
    (h : ∀ i j, i ≠ j → ¬ G.Adj (a i) (a j) ∧ ¬ G.Adj (a i) (b j) ∧ ¬ G.Adj (b i) (b j)) :
    ∃ g : ℕ → Fin m, PairsDisjoint (a ∘ g) (b ∘ g) m ∧
      ∀ s : Finset V, IsPartialTransversal (a ∘ g) (b ∘ g) m s →
        (∀ x ∈ s, ∃ i, x = a i ∨ x = b i) ∧ s ∈ independentFaces G := by
  let g : ℕ → Fin m := fun i => if h : i < m then ⟨i, h⟩ else ⟨0, hm0⟩
  have hg : ∀ i < m, ∀ j < m, i ≠ j → g i ≠ g j := fun i hi j hj hij he => by
    simp only [g, hi, hj, dite_true, Fin.mk.injEq] at he
    exact hij he
  refine ⟨g, ⟨fun i _ => (hab _).ne, fun i hi j hj hij he => ?_, fun i hi j hj hij he => ?_,
      fun i hi j hj hij he => ?_⟩, fun s hs => ⟨fun x hx => ?_,
        (mem_independentFaces G).2 fun x hx y hy hxy => ?_⟩⟩
  · exact (h _ _ (hg i hi j hj hij)).2.1 (by simpa [show a (g i) = a (g j) from he] using hab (g j))
  · exact (h _ _ (hg j hj i hi hij.symm)).2.1
      (by simpa [show b (g i) = b (g j) from he] using hab (g j))
  · exact (h _ _ (hg i hi j hj hij)).1
      (by simpa [show a (g i) = b (g j) from he] using (hab (g j)).symm)
  · obtain ⟨i, -, hxi⟩ := hs.1 x hx
    exact ⟨g i, hxi⟩
  · obtain ⟨i, hi, hxi⟩ := hs.1 x hx
    obtain ⟨j, hj, hyj⟩ := hs.1 y hy
    rcases eq_or_ne i j with rfl | hij
    · rcases hxi with rfl | rfl <;> rcases hyj with rfl | rfl
      · exact hxy.ne rfl
      · exact hs.2 i hi ⟨hx, hy⟩
      · exact hs.2 i hi ⟨hy, hx⟩
      · exact hxy.ne rfl
    · have h1 := h _ _ (hg i hi j hj hij)
      rcases hxi with rfl | rfl <;> rcases hyj with rfl | rfl
      · exact h1.1 hxy
      · exact h1.2.1 hxy
      · exact (h _ _ (hg j hj i hi hij.symm)).2.1 hxy.symm
      · exact h1.2.2 hxy

open Leray in
/-- Let `{aᵢ, bᵢ}`, `i < m`, be edges of `G` that form an induced matching. Let `S` be a complex
such that no `{aᵢ, bᵢ}` is a face and all independent sets of ends of these edges are faces. Then
the Leray number of `S` is at least `m`, over every nonzero commutative ring. -/
theorem le_lerayNumber_of_isInducedMatching [LinearOrder V] (R : Type*) [CommRing R] [Nontrivial R]
    {S : Set (Finset V)} (hS : IsLowerSet S) {m : ℕ} {a b : Fin m → V}
    (hab : ∀ i, G.Adj (a i) (b i))
    (h : ∀ i j, i ≠ j → ¬ G.Adj (a i) (a j) ∧ ¬ G.Adj (a i) (b j) ∧ ¬ G.Adj (b i) (b j))
    (hmem : ∀ s : Finset V, (∀ x ∈ s, ∃ i, x = a i ∨ x = b i) → s ∈ independentFaces G → s ∈ S)
    (hnot : ∀ i, {a i, b i} ∉ S) : (m : ℕ∞) ≤ lerayNumber R S := by
  obtain rfl | hm0 := Nat.eq_zero_or_pos m
  · simp
  obtain ⟨g, hg, hs⟩ := exists_pairsDisjoint_of_isInducedMatching hm0 hab h
  exact le_lerayNumber_of_crossPolytope R hS hg (fun s h => hmem s (hs s h).1 (hs s h).2)
    fun i _ => hnot (g i)

open Leray in
/-- **The induced matching number is a lower bound for the Leray number** of the independence
complex, over every nonzero commutative ring (Theorem 2.8 of arXiv:2611.20820). -/
theorem inducedMatchingNumber_le_lerayNumber [LinearOrder V] (R : Type*) [CommRing R] [Nontrivial R]
    (G : SimpleGraph V) : inducedMatchingNumber G ≤ lerayNumber R (independentFaces G) := by
  refine ENat.forall_natCast_le_iff_le.1 fun m hm => ?_
  obtain ⟨a, b, hab, h⟩ := le_inducedMatchingNumber_iff.1 hm
  exact le_lerayNumber_of_isInducedMatching R (isLowerSet_independentFaces G) hab h
    (fun _ _ hs => hs) fun i hcon => (mem_independentFaces G).1 hcon _ (mem_insert_self _ _) _
      (mem_insert_of_mem (mem_singleton_self _)) (hab i)

end TopComb
