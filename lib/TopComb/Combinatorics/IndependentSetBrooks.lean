module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Independent sets in graphs of bounded degree

A graph with `n` vertices and maximal degree at most `Δ`, `Δ ≥ 3`, that contains no complete graph
with `Δ + 1` vertices has an independent set of at least `n / Δ` vertices. This is a consequence of
the theorem of R. L. Brooks, *On colouring the nodes of a network* (1941). It is proved here
directly by induction on the number of vertices.

* `TopComb.exists_isIndepSet_of_cliqueFree`: this bound, for the vertices in a finite set `U`.
* `TopComb.exists_isIndepSet_of_degree_le`: without the hypothesis on complete subgraphs, there are
  an independent set `I` and pairwise disjoint complete graphs with `Δ + 1` vertices, `c` in number,
  such that `n ≤ Δ |I| + c`.
-/

@[expose] public section

open Finset

namespace TopComb

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

/-- The closed neighborhood of `S` in the set `U`. -/
def closedNhd (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) : Finset V :=
  {u ∈ U | u ∈ S ∨ ∃ s ∈ S, G.Adj s u}

theorem closedNhd_subset {U S : Finset V} : closedNhd G U S ⊆ U := filter_subset _ _

/-- An independent set outside of the closed neighborhood of an independent set `S` together with
`S` is independent. -/
theorem exists_isIndepSet_of_sdiff {U S : Finset V} (hSU : S ⊆ U) (hS : G.IsIndepSet (S : Set V))
    {c : ℕ} (h : ∃ I ⊆ U \ closedNhd G U S, G.IsIndepSet (I : Set V) ∧ c ≤ Δ * #I) :
    ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ Δ * #S + c ≤ Δ * #I := by
  obtain ⟨I, hIU, hI, hc⟩ := h
  have h1 : ∀ i ∈ I, i ∉ S ∧ ∀ s ∈ S, ¬ G.Adj s i := fun i hi => by
    obtain ⟨h2, h3⟩ := mem_sdiff.mp (hIU hi)
    refine ⟨fun h => h3 (mem_filter.mpr ⟨h2, Or.inl h⟩), fun s hs h => h3 (mem_filter.mpr
      ⟨h2, Or.inr ⟨s, hs, h⟩⟩)⟩
  refine ⟨S ∪ I, union_subset hSU (hIU.trans sdiff_subset), ?_, ?_⟩
  · intro x hx y hy hxy
    rcases mem_union.mp (mem_coe.mp hx) with hx | hx <;>
      rcases mem_union.mp (mem_coe.mp hy) with hy | hy
    · exact hS hx hy hxy
    · exact (h1 y hy).2 x hx
    · exact fun h => (h1 x hx).2 y hy h.symm
    · exact hI hx hy hxy
  · rw [card_union_of_disjoint (disjoint_right.mpr fun i hi => (h1 i hi).1), mul_add]
    omega

omit [DecidableRel G.Adj] in
private theorem isIndepSet_pair {p q : V} (h : ¬ G.Adj p q) :
    G.IsIndepSet ((({p, q} : Finset V)) : Set V) := by
  intro u hu v hv huv
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact h
  · exact fun h' => h h'.symm
  · exact absurd rfl huv

/-- Two vertices of a set that is not complete. -/
private theorem exists_pair_of_not_isClique {U A : Finset V} (hAU : A ⊆ U) (hΔ : 1 ≤ Δ)
    (hA : ¬ G.IsClique (A : Set V)) :
    ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ Δ + 1 ≤ Δ * #I := by
  obtain ⟨p, hp, q, hq, hpq, hadj⟩ : ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ¬ G.Adj p q := by
    by_contra! hcon
    exact hA fun p hp q hq hpq => hcon p hp q hq hpq
  refine ⟨{p, q}, insert_subset (hAU hp) (singleton_subset_iff.mpr (hAU hq)),
    isIndepSet_pair hadj, ?_⟩
  rw [card_pair hpq]
  omega

private theorem closedNhd_singleton {U : Finset V} {v : V} (hv : v ∈ U) :
    closedNhd G U {v} = insert v {u ∈ U | G.Adj v u} := by
  ext u
  simp only [closedNhd, mem_filter, mem_singleton, exists_eq_left, mem_insert]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩
  · rintro (rfl | h)
    · exact ⟨hv, Or.inl rfl⟩
    · exact ⟨h.1, Or.inr h.2⟩

private theorem card_closedNhd_singleton {U : Finset V} {v : V} (hv : v ∈ U) :
    #(closedNhd G U {v}) = #{u ∈ U | G.Adj v u} + 1 := by
  rw [closedNhd_singleton hv, card_insert_of_notMem (by simp)]

/-- If every nonempty proper subset of `U` has a neighbor in `U`, and there is no complete graph
with `Δ` vertices, then a nonempty proper subset `A` has an independent set of more than `|A| / Δ`
elements. -/
private theorem exists_isIndepSet_of_ssubset (hΔ : 2 ≤ Δ) {U : Finset V}
    (hdeg : ∀ v ∈ U, #{u ∈ U | G.Adj v u} ≤ Δ)
    (hconn : ∀ A ⊂ U, A.Nonempty → ∃ a ∈ A, ∃ u ∈ U, u ∉ A ∧ G.Adj a u)
    (hK : ∀ K ⊆ U, G.IsClique (K : Set V) → #K ≠ Δ) (A : Finset V) (hAU : A ⊂ U)
    (hA : A.Nonempty) : ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ #A + 1 ≤ Δ * #I := by
  induction A using Finset.strongInduction with
  | H A ih =>
    obtain ⟨a, ha, u, hu, huA, hau⟩ := hconn A hAU hA
    have h1 : #(closedNhd G A {a}) ≤ Δ := by
      rw [card_closedNhd_singleton ha]
      refine (card_lt_card (t := {u ∈ U | G.Adj a u}) ?_).trans_le (hdeg a (hAU.1 ha))
      refine ⟨filter_subset_filter _ hAU.1, fun h => huA (mem_filter.mp (h ?_)).1⟩
      exact mem_filter.mpr ⟨hu, hau⟩
    have haN : a ∈ closedNhd G A {a} := mem_filter.mpr ⟨ha, Or.inl (mem_singleton_self a)⟩
    rcases (A \ closedNhd G A {a}).eq_empty_or_nonempty with h2 | h2
    · have h3 : #A ≤ Δ := (card_le_card (sdiff_eq_empty_iff_subset.mp h2)).trans h1
      rcases h3.lt_or_eq with h4 | h4
      · exact ⟨{a}, singleton_subset_iff.mpr ha, by simp, by simpa using h4⟩
      · obtain ⟨I, hI1, hI2, hI3⟩ := exists_pair_of_not_isClique (Δ := Δ) (subset_refl A)
          (by omega) fun hc => hK A hAU.1 hc h4
        exact ⟨I, hI1, hI2, by omega⟩
    · have h3 : A \ closedNhd G A {a} ⊂ A :=
        ⟨sdiff_subset, fun h => (mem_sdiff.mp (h ha)).2 haN⟩
      obtain ⟨I, hI1, hI2, hI3⟩ := exists_isIndepSet_of_sdiff (S := {a})
        (singleton_subset_iff.mpr ha) (by simp)
        (ih _ h3 (Finset.ssubset_of_ssubset_of_subset h3 hAU.1) h2)
      refine ⟨I, hI1, hI2, ?_⟩
      have := card_sdiff_add_card_eq_card (closedNhd_subset (G := G) (U := A) (S := {a}))
      rw [card_singleton] at hI3
      omega

/-- **Independent sets in graphs without large complete subgraphs**, a consequence of the theorem of
R. L. Brooks, *On colouring the nodes of a network* (1941). Let `Δ ≥ 3`, and let `U` be a finite set
of vertices with at most `Δ` neighbors in `U` each. If `U` does not contain a complete graph with
`Δ + 1` vertices, then `U` has an independent subset with at least `|U| / Δ` elements. -/
theorem exists_isIndepSet_of_cliqueFree (hΔ : 3 ≤ Δ) (U : Finset V)
    (hdeg : ∀ v ∈ U, #{u ∈ U | G.Adj v u} ≤ Δ)
    (hK : ∀ K ⊆ U, G.IsClique (K : Set V) → #K ≠ Δ + 1) :
    ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ #U ≤ Δ * #I := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = #U := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G U with
  | _ n ih =>
  subst hn
  -- The induction hypothesis for the same graph.
  have ih' : ∀ A ⊂ U, ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ #A ≤ Δ * #I := fun A hA =>
    ih _ (card_lt_card hA) A (fun v hv => (card_le_card (filter_subset_filter _ hA.1)).trans
      (hdeg v (hA.1 hv))) (fun K hKA => hK K (hKA.trans hA.1)) rfl
  -- The removal of the closed neighborhood of an independent set.
  have step : ∀ S ⊆ U, S.Nonempty → G.IsIndepSet (S : Set V) → #(closedNhd G U S) ≤ Δ * #S →
      ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ #U ≤ Δ * #I := fun S hSU ⟨s, hs⟩ hS hc => by
    obtain ⟨I, hI1, hI2, hI3⟩ := exists_isIndepSet_of_sdiff hSU hS (ih' (U \ closedNhd G U S)
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hSU hs))).2
        (mem_filter.mpr ⟨hSU hs, Or.inl hs⟩)⟩)
    have := card_sdiff_add_card_eq_card (closedNhd_subset (G := G) (U := U) (S := S))
    exact ⟨I, hI1, hI2, by omega⟩
  by_cases hreg : ∃ v ∈ U, #{u ∈ U | G.Adj v u} < Δ
  · obtain ⟨v, hv, hlt⟩ := hreg
    refine step {v} (singleton_subset_iff.mpr hv) (singleton_nonempty v) (by simp) ?_
    rw [card_closedNhd_singleton hv]
    simpa using hlt
  push Not at hreg
  have hreg' : ∀ v ∈ U, #{u ∈ U | G.Adj v u} = Δ := fun v hv => (hdeg v hv).antisymm (hreg v hv)
  by_cases hQ : ∃ Q ⊆ U, G.IsClique (Q : Set V) ∧ #Q = Δ
  · obtain ⟨Q, hQU, hQc, hQ⟩ := hQ
    -- Every vertex of `Q` has exactly one neighbor in `U` outside of `Q`.
    have h1 : ∀ x ∈ Q, ∃ a, {u ∈ U | G.Adj x u} \ Q.erase x = {a} := fun x hx => by
      refine card_eq_one.mp ?_
      rw [card_sdiff_of_subset, hreg' x (hQU hx), card_erase_of_mem hx, hQ]
      · omega
      · exact fun y hy => mem_filter.mpr ⟨hQU (mem_of_mem_erase hy),
          hQc hx (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm⟩
    choose! φ hφ using h1
    have hφ1 : ∀ x ∈ Q, φ x ∈ U ∧ G.Adj x (φ x) ∧ φ x ∉ Q := fun x hx => by
      have h2 : φ x ∈ {u ∈ U | G.Adj x u} \ Q.erase x := by rw [hφ x hx]; exact mem_singleton_self _
      obtain ⟨h3, h4⟩ := mem_sdiff.mp h2
      obtain ⟨h5, h6⟩ := mem_filter.mp h3
      exact ⟨h5, h6, fun h => h4 (mem_erase.mpr ⟨h6.ne', h⟩)⟩
    have hφ2 : ∀ x ∈ Q, ∀ u ∈ U, u ∉ Q → G.Adj x u → u = φ x := fun x hx u hu huQ hxu => by
      have h2 : u ∈ {u ∈ U | G.Adj x u} \ Q.erase x :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu, hxu⟩, fun h => huQ (mem_of_mem_erase h)⟩
      rwa [hφ x hx, mem_singleton] at h2
    -- Not all of these neighbors are equal.
    obtain ⟨x, hx⟩ : Q.Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Q, φ y ≠ φ x := by
      by_contra! hcon
      refine hK (insert (φ x) Q) (insert_subset (hφ1 x hx).1 hQU) ?_ (by
        rw [card_insert_of_notMem (hφ1 x hx).2.2, hQ])
      rw [coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hQc, fun z hz _ => hcon z hz ▸ (hφ1 z hz).2.1.symm⟩
    -- The graph with the edge between these two neighbors.
    obtain ⟨a, ha⟩ : ∃ a, a = φ x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = φ y := ⟨_, rfl⟩
    have hab : a ≠ b := by rw [ha, hb]; exact hxy.symm
    obtain ⟨haU, hxa, haQ⟩ := ha ▸ hφ1 x hx
    obtain ⟨hbU, hyb, hbQ⟩ := hb ▸ hφ1 y hy
    have hadj : ∀ u v, (G ⊔ SimpleGraph.edge a b).Adj u v ↔
        G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := fun u v => by
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      refine or_congr_right ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rintro rfl
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.symm.trans h2)
      · exact hab (h2.symm.trans h1)
    have hss : U \ Q ⊂ U := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hQU hx))).2 hx⟩
    have hsub : ∀ z ∈ Q, ∀ c ∈ U, G.Adj z c → #({u ∈ U \ Q | G.Adj c u}) + 1 ≤ Δ :=
      fun z hz c hc hzc => by
        refine (Nat.succ_le_of_lt (card_lt_card (t := {u ∈ U | G.Adj c u})
          ⟨filter_subset_filter _ sdiff_subset, fun h => ?_⟩)).trans (hdeg c hc)
        exact (mem_sdiff.mp (mem_filter.mp (h (mem_filter.mpr ⟨hQU hz, hzc.symm⟩))).1).2 hz
    by_cases hcl : ∃ K ⊆ U \ Q, (G ⊔ SimpleGraph.edge a b).IsClique (K : Set V) ∧ #K = Δ + 1
    · -- The set `K` is complete except for the pair `a`, `b`.
      obtain ⟨K, hKU, hKc, hKcard⟩ := hcl
      have h2 : a ∈ K ∧ b ∈ K ∧ ¬ G.Adj a b := by
        by_contra hcon
        refine hK K (hKU.trans sdiff_subset) (fun u hu v hv huv => ?_) hKcard
        rcases (hadj u v).mp (hKc hu hv huv) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · by_contra h
          exact hcon ⟨hu, hv, h⟩
        · by_contra h
          exact hcon ⟨hv, hu, fun h' => h h'.symm⟩
      obtain ⟨haK, hbK, hnab⟩ := h2
      have hnhd : ∀ c d z, c ∈ K → d ∈ K → c ≠ d → z ∈ Q → c ∈ U → G.Adj z c →
          (∀ u ∈ K, u ≠ c → u ≠ d → G.Adj c u) → ∀ u ∈ U, G.Adj c u → u ∈ insert z K := by
        intro c d z hc hd hcd hz hcU hzc hall
        have h3 : insert z ((K.erase c).erase d) ⊆ {u ∈ U | G.Adj c u} := by
          refine insert_subset (mem_filter.mpr ⟨hQU hz, hzc.symm⟩) fun u hu => ?_
          have hu1 := mem_of_mem_erase hu
          exact mem_filter.mpr ⟨(mem_sdiff.mp (hKU (mem_of_mem_erase hu1))).1,
            hall u (mem_of_mem_erase hu1) (ne_of_mem_erase hu1) (ne_of_mem_erase hu)⟩
        have h4 : {u ∈ U | G.Adj c u} = insert z ((K.erase c).erase d) := by
          refine (eq_of_subset_of_card_le h3 ?_).symm
          rw [hreg' c hcU, card_insert_of_notMem, card_erase_of_mem (mem_erase.mpr ⟨hcd.symm, hd⟩),
            card_erase_of_mem hc, hKcard]
          · omega
          · exact fun h => (mem_sdiff.mp (hKU (mem_of_mem_erase (mem_of_mem_erase h)))).2 hz
        intro u hu hcu
        have h5 : u ∈ insert z ((K.erase c).erase d) := h4 ▸ mem_filter.mpr ⟨hu, hcu⟩
        exact insert_subset_insert _ ((erase_subset _ _).trans (erase_subset _ _)) h5
      have h3 := hnhd a b x haK hbK hab hx haU hxa fun u hu hua hub => by
        rcases (hadj a u).mp (hKc haK hu hua.symm) with h | h | h
        · exact h
        · exact absurd h.2 hub
        · exact absurd h.1 hab
      have h4 := hnhd b a y hbK haK hab.symm hy hbU hyb fun u hu hub hua => by
        rcases (hadj b u).mp (hKc hbK hu hub.symm) with h | h | h
        · exact h
        · exact absurd h.1 hab.symm
        · exact absurd h.2 hua
      refine step {a, b} (insert_subset haU (singleton_subset_iff.mpr hbU)) ⟨a, by simp⟩
        (isIndepSet_pair hnab) ?_
      have h5 : closedNhd G U {a, b} ⊆ insert x (insert y K) := by
        intro u hu
        obtain ⟨hu, h⟩ := mem_filter.mp hu
        simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left] at h ⊢
        rcases h with (rfl | rfl) | h | h
        · exact Or.inr (Or.inr haK)
        · exact Or.inr (Or.inr hbK)
        · rcases mem_insert.mp (h3 u hu h) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (mem_insert.mp (h4 u hu h))
      refine (card_le_card h5).trans ?_
      have h6 := card_insert_le x (insert y K)
      have h7 := card_insert_le y K
      rw [card_pair hab]
      omega
    · push Not at hcl
      have hdeg' : ∀ v ∈ U \ Q, #{u ∈ U \ Q | (G ⊔ SimpleGraph.edge a b).Adj v u} ≤ Δ := by
        intro v hv
        have hvU := (mem_sdiff.mp hv).1
        by_cases hva : v = a
        · subst hva
          refine (card_le_card (t := insert b {u ∈ U \ Q | G.Adj v u}) fun u hu => ?_).trans
            ((card_insert_le _ _).trans (hsub x hx v hvU hxa))
          obtain ⟨h2, h3⟩ := mem_filter.mp hu
          rcases (hadj v u).mp h3 with h | h | h
          · exact mem_insert_of_mem (mem_filter.mpr ⟨h2, h⟩)
          · exact mem_insert.mpr (Or.inl h.2)
          · exact absurd h.1 hab
        · by_cases hvb : v = b
          · subst hvb
            refine (card_le_card (t := insert a {u ∈ U \ Q | G.Adj v u}) fun u hu => ?_).trans
              ((card_insert_le _ _).trans (hsub y hy v hvU hyb))
            obtain ⟨h2, h3⟩ := mem_filter.mp hu
            rcases (hadj v u).mp h3 with h | h | h
            · exact mem_insert_of_mem (mem_filter.mpr ⟨h2, h⟩)
            · exact absurd h.1 hva
            · exact mem_insert.mpr (Or.inl h.2)
          · refine (card_le_card fun u hu => ?_).trans (hdeg v hvU)
            obtain ⟨h2, h3⟩ := mem_filter.mp hu
            rcases (hadj v u).mp h3 with h | h | h
            · exact mem_filter.mpr ⟨(mem_sdiff.mp h2).1, h⟩
            · exact absurd h.1 hva
            · exact absurd h.1 hvb
      obtain ⟨I, hI1, hI2, hI3⟩ :=
        ih _ (card_lt_card hss) (G := G ⊔ SimpleGraph.edge a b) (U \ Q) hdeg' hcl rfl
      -- One of the vertices `x`, `y` can be added.
      have key : ∀ z ∈ Q, φ z ∉ I → ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ #U ≤ Δ * #I := by
        intro z hz hzI
        have hzI' : z ∉ I := fun h => (mem_sdiff.mp (hI1 h)).2 hz
        have hno : ∀ i ∈ I, ¬ G.Adj z i := fun i hi h => by
          obtain ⟨h2, h3⟩ := mem_sdiff.mp (hI1 hi)
          exact hzI (hφ2 z hz i h2 h3 h ▸ hi)
        refine ⟨insert z I, insert_subset (hQU hz) (hI1.trans sdiff_subset), ?_, ?_⟩
        · intro u hu v hv huv
          rcases mem_insert.mp (mem_coe.mp hu) with rfl | hu' <;>
            rcases mem_insert.mp (mem_coe.mp hv) with rfl | hv'
          · exact absurd rfl huv
          · exact hno v hv'
          · exact fun h => hno u hu' h.symm
          · exact fun h => hI2 hu' hv' huv ((hadj u v).mpr (Or.inl h))
        · have := card_sdiff_add_card_eq_card hQU
          rw [card_insert_of_notMem hzI', mul_add]
          omega
      by_cases haI : φ x ∈ I
      · refine key y hy fun hbI => hI2 haI hbI hxy.symm ?_
        rw [← ha, ← hb]
        exact (hadj a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact key x hx haI
  · push Not at hQ
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    by_cases hconn : ∀ A ⊂ U, A.Nonempty → ∃ a ∈ A, ∃ u ∈ U, u ∉ A ∧ G.Adj a u
    · have hvN : v ∈ closedNhd G U {v} := mem_filter.mpr ⟨hv, Or.inl (mem_singleton_self v)⟩
      have h1 : #(closedNhd G U {v}) = Δ + 1 := by rw [card_closedNhd_singleton hv, hreg' v hv]
      have h2 := card_sdiff_add_card_eq_card (closedNhd_subset (G := G) (U := U) (S := {v}))
      rcases (U \ closedNhd G U {v}).eq_empty_or_nonempty with h3 | h3
      · rw [h3, card_empty] at h2
        obtain ⟨I, hI1, hI2, hI3⟩ := exists_pair_of_not_isClique (Δ := Δ) (subset_refl U) (by omega)
          fun h => hK U subset_rfl h (by omega)
        exact ⟨I, hI1, hI2, by omega⟩
      · obtain ⟨I, hI1, hI2, hI3⟩ := exists_isIndepSet_of_sdiff (singleton_subset_iff.mpr hv)
          (by simp) (exists_isIndepSet_of_ssubset (by omega) hdeg hconn hQ
            (U \ closedNhd G U {v}) ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hv)).2 hvN⟩ h3)
        refine ⟨I, hI1, hI2, ?_⟩
        rw [card_singleton] at hI3
        omega
    · -- The set `A` is not connected with the other vertices.
      push Not at hconn
      obtain ⟨A, hAU, hA, hno⟩ := hconn
      obtain ⟨I, hI1, hI2, hI3⟩ := ih' A hAU
      obtain ⟨a, ha⟩ := hA
      obtain ⟨J, hJ1, hJ2, hJ3⟩ := ih' (U \ A) ⟨sdiff_subset, fun h => (mem_sdiff.mp
        (h (hAU.1 ha))).2 ha⟩
      have hIJ : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j := fun i hi j hj => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp (hJ1 hj)
        exact hno i (hI1 hi) j h1 h2
      refine ⟨I ∪ J, union_subset (hI1.trans hAU.1) (hJ1.trans sdiff_subset), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases mem_union.mp (mem_coe.mp hx) with hx | hx <;>
          rcases mem_union.mp (mem_coe.mp hy) with hy | hy
        · exact hI2 hx hy hxy
        · exact hIJ x hx y hy
        · exact fun h => hIJ y hy x hx h.symm
        · exact hJ2 hx hy hxy
      · have := card_sdiff_add_card_eq_card hAU.1
        rw [card_union_of_disjoint (disjoint_left.mpr fun i hi hj =>
          (mem_sdiff.mp (hJ1 hj)).2 (hI1 hi)), mul_add]
        omega

/-- If all degrees are at most `Δ`, a complete graph with `Δ + 1` vertices contains all neighbors of
its vertices. -/
theorem mem_of_adj_of_isClique {U K : Finset V} (hdeg : ∀ v ∈ U, #{u ∈ U | G.Adj v u} ≤ Δ)
    (hKU : K ⊆ U) (hKc : G.IsClique (K : Set V)) (hK : #K = Δ + 1) {y u : V} (hy : y ∈ K)
    (hu : u ∈ U) (hyu : G.Adj y u) : u ∈ K := by
  have h1 : K.erase y ⊆ {u ∈ U | G.Adj y u} := fun z hz => mem_filter.mpr
    ⟨hKU (mem_of_mem_erase hz), hKc hy (mem_of_mem_erase hz) (ne_of_mem_erase hz).symm⟩
  have h2 := eq_of_subset_of_card_le h1 ((hdeg y (hKU hy)).trans_eq (by
    rw [card_erase_of_mem hy, hK, Nat.add_sub_cancel]))
  exact mem_of_mem_erase (h2 ▸ mem_filter.mpr ⟨hu, hyu⟩)

/-- **Independent sets and complete subgraphs.** Let `Δ ≥ 3`, and let `U` be a finite set of
vertices with at most `Δ` neighbors in `U` each. There are an independent subset `I` of `U` and a
family `𝒦` of pairwise disjoint complete subgraphs with `Δ + 1` vertices in `U`, such that
`|U| ≤ Δ |I| + |𝒦|`. -/
theorem exists_isIndepSet_of_degree_le (hΔ : 3 ≤ Δ) (U : Finset V)
    (hdeg : ∀ v ∈ U, #{u ∈ U | G.Adj v u} ≤ Δ) :
    ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ ∃ 𝒦 : Finset (Finset V),
      (∀ K ∈ 𝒦, K ⊆ U ∧ #K = Δ + 1 ∧ G.IsClique (K : Set V)) ∧
        (𝒦 : Set (Finset V)).PairwiseDisjoint id ∧ #U ≤ Δ * #I + #𝒦 := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hK : ∃ K ⊆ U, G.IsClique (K : Set V) ∧ #K = Δ + 1
    · obtain ⟨K, hKU, hKc, hK⟩ := hK
      obtain ⟨x, hx⟩ : K.Nonempty := card_pos.mp (by omega)
      obtain ⟨I, hI1, hI2, 𝒦, h1, h2, h3⟩ := ih (U \ K) ⟨sdiff_subset, fun h =>
        (mem_sdiff.mp (h (hKU hx))).2 hx⟩ fun v hv => (card_le_card (filter_subset_filter _
          sdiff_subset)).trans (hdeg v (mem_sdiff.mp hv).1)
      have hxI : x ∉ I := fun h => (mem_sdiff.mp (hI1 h)).2 hx
      have hno : ∀ i ∈ I, ¬ G.Adj x i := fun i hi h =>
        (mem_sdiff.mp (hI1 hi)).2 (mem_of_adj_of_isClique hdeg hKU hKc hK hx
          (mem_sdiff.mp (hI1 hi)).1 h)
      have hdisj : ∀ L ∈ 𝒦, Disjoint K L := fun L hL => disjoint_right.mpr fun z hz =>
        (mem_sdiff.mp ((h1 L hL).1 hz)).2
      have hK𝒦 : K ∉ 𝒦 := fun h => disjoint_left.mp (hdisj K h) hx hx
      refine ⟨insert x I, insert_subset (hKU hx) (hI1.trans sdiff_subset), ?_, insert K 𝒦,
        fun L hL => ?_, ?_, ?_⟩
      · intro u hu v hv huv
        rcases mem_insert.mp (mem_coe.mp hu) with rfl | hu' <;>
          rcases mem_insert.mp (mem_coe.mp hv) with rfl | hv'
        · exact absurd rfl huv
        · exact hno v hv'
        · exact fun h => hno u hu' h.symm
        · exact hI2 hu' hv' huv
      · rcases mem_insert.mp hL with rfl | hL
        · exact ⟨hKU, hK, hKc⟩
        · exact ⟨(h1 L hL).1.trans sdiff_subset, (h1 L hL).2⟩
      · rw [coe_insert]
        exact h2.insert fun L hL _ => hdisj L hL
      · have := card_sdiff_add_card_eq_card hKU
        rw [card_insert_of_notMem hxI, card_insert_of_notMem hK𝒦, mul_add]
        omega
    · push Not at hK
      obtain ⟨I, h1, h2, h3⟩ := exists_isIndepSet_of_cliqueFree hΔ U hdeg hK
      exact ⟨I, h1, h2, ∅, by simp, by simp, by simpa using h3⟩

end TopComb
