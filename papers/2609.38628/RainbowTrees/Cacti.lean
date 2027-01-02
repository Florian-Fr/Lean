module

public import RainbowTrees.LongCycles
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Triangular cacti

* `IsBlock`, `IsTriangularCactus`: blocks and triangular cacti.
* `lemma_7_2`: Lemma 7.2 of arXiv:2609.38628, a finite connected graph contains no cycle of length
  at least four if and only if it is a triangular cactus. In a nonseparable set of vertices
  without such cycles adjacency is transitive, so that the set is a clique.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.TreePartitions
open scoped Classical

namespace RainbowTrees

variable {V : Type*} {G : SimpleGraph V}

/-! ### Short cycles -/

/-- Four different vertices `a, b, c, d` with the edges `ab`, `bc`, `cd`, `da` form a cycle of
length four. -/
theorem hasLongCycle_of_square {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : HasLongCycle G := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, by simp⟩
  rw [Walk.cons_isCycle_iff]
  simp [hab.ne, hab.ne', hbc.ne, hcd.ne, hda.ne, hda.ne', hac, hac.symm, hbd]

/-- In a graph without cycles of length at least four, a path of the length at least two between
adjacent vertices has the length two. -/
theorem exists_middle (h : ¬ HasLongCycle G) {S : SimpleGraph V} (hS : S.IsTree) (hSG : S ≤ G)
    {x y : V} (hxy : G.Adj x y) (hn : ¬ S.Adj x y) : ∃ z, S.Adj x z ∧ S.Adj z y := by
  obtain ⟨p, hp⟩ := (hS.connected y x).exists_isPath
  have hp' : (p.mapLe hSG).IsPath := (Walk.isPath_mapLe hSG).2 hp
  have hedge : s(x, y) ∉ (p.mapLe hSG).edges := fun he => by
    rw [Walk.edges_mapLe_eq_edges] at he
    exact hn (p.edges_subset_edgeSet he)
  have hlen : p.length + 1 < 4 := by
    by_contra! hlt
    exact h ⟨x, .cons hxy (p.mapLe hSG), (Walk.cons_isCycle_iff _ _).2 ⟨hp', hedge⟩, by
      simp only [Walk.length_cons, Walk.length_map]; omega⟩
  match p, hlen with
  | .nil, _ => exact absurd rfl hxy.ne
  | .cons h1 .nil, _ => exact absurd h1.symm hn
  | .cons h1 (.cons h2 .nil), _ => exact ⟨_, h2.symm, h1.symm⟩
  | .cons _ (.cons _ (.cons _ q)), h => simp only [Walk.length_cons] at h; omega

/-! ### Blocks -/

/-- Connected sets of vertices without a cut vertex: the deletion of a vertex leaves a connected or
empty set. -/
def IsNonseparable (G : SimpleGraph V) (B : Finset V) : Prop :=
  IsConnectedSet G B ∧ ∀ v ∈ B, (B.erase v).Nonempty → IsConnectedSet G (B.erase v)

/-- **Blocks** (Section 7.2 of arXiv:2609.38628): the vertex sets of the maximal connected subgraphs
without a cut vertex. These subgraphs are the induced subgraphs on these sets. -/
def IsBlock (G : SimpleGraph V) (B : Finset V) : Prop := Maximal (IsNonseparable G) B

/-- **Triangular cacti** (Section 7.2 of arXiv:2609.38628): connected graphs in which every block
is a single edge or a triangle, that is, its vertices are two or three pairwise adjacent vertices.
The block of a graph with one vertex is this vertex. -/
def IsTriangularCactus (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B, IsBlock G B →
    G.IsClique B ∧ (#B = 2 ∨ #B = 3 ∨ (B : Set V) = Set.univ ∧ #B = 1)

/-- In a nonseparable set without cycles of length at least four, adjacency is transitive. -/
theorem IsNonseparable.isClique {B : Finset V} (hB : IsNonseparable G B) (h : ¬ HasLongCycle G) :
    G.IsClique B := by
  have htrans : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c := by
    intro a ha b hb c hc hab hbc hac
    have hconn := hB.2 b hb ⟨a, mem_erase.2 ⟨hab.ne, ha⟩⟩
    obtain ⟨p, hp⟩ := (hconn.preconnected ⟨c, mem_coe.2 (mem_erase.2 ⟨hbc.ne', hc⟩)⟩
      ⟨a, mem_coe.2 (mem_erase.2 ⟨hab.ne, ha⟩)⟩).exists_isPath
    let q : G.Walk c a := p.map (Embedding.induce _).toHom
    have hq : q.IsPath := hp.map Subtype.val_injective
    have hbq : b ∉ q.support := fun hmem => by
      obtain ⟨z, -, hz⟩ := List.mem_map.1 (Walk.support_map (Embedding.induce _).toHom p ▸ hmem)
      exact (mem_erase.1 (mem_coe.1 z.2)).1 hz
    have hq' : (Walk.cons hbc q).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hq, hbq⟩
    have hlen : q.length < 2 := by
      by_contra! hlt
      refine h ⟨a, .cons hab (.cons hbc q), (Walk.cons_isCycle_iff _ _).2 ⟨hq', fun he => ?_⟩, by
        simp only [Walk.length_cons]; omega⟩
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
        exacts [hab.ne h1, hac h1]
      · exact hbq (Walk.snd_mem_support_of_mem_edges q he)
    clear_value q
    cases q with
    | nil => exact (hac rfl).elim
    | cons h1 r =>
      cases r with
      | nil => exact h1.symm
      | cons h2 r => simp only [Walk.length_cons] at hlen; omega
  intro a ha b hb hab
  obtain ⟨hne, -⟩ := hB.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩ |> fun h => And.intro h trivial
  have key : ∀ z : (B : Set V), (G.induce (B : Set V)).Reachable ⟨a, ha⟩ z →
      a = z.1 ∨ G.Adj a z.1 := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact .inl rfl
    | @tail z w _ hzw ih =>
      have hzw : G.Adj z.1 w.1 := by simpa using hzw
      by_cases haw : a = w.1
      · exact .inl haw
      · rcases ih with ih | ih
        · exact .inr (ih ▸ hzw)
        · exact .inr (htrans a ha z.1 z.2 w.1 w.2 ih hzw haw)
  exact (key ⟨b, hb⟩ hne).resolve_left hab

/-- The vertices of a cycle are a nonseparable set. -/
theorem IsCyclicSequence.isNonseparable {n : ℕ} {f : ℕ → V} (hf : IsCyclicSequence G n f)
    (hn : 0 < n) : IsNonseparable G ((Ico 0 n).image f) := by
  refine ⟨hf.connected_segment 0 n hn, fun v hv hne => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
  rw [mem_Ico] at hi
  have h : ((Ico 0 n).image f).erase (f i) = (Ico (i + 1) (i + n)).image f := by
    ext x
    simp only [mem_erase, mem_image, mem_Ico]
    constructor
    · rintro ⟨hx, j, hj, rfl⟩
      rcases lt_trichotomy i j with h | h | h
      · exact ⟨j, by omega, rfl⟩
      · exact absurd (h ▸ rfl) hx
      · exact ⟨j + n, by omega, hf.periodic j⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(hf.ne (by omega) (by omega)).symm, j % n, ⟨Nat.zero_le _, Nat.mod_lt _ hn⟩,
        hf.mod j⟩
  rw [h] at hne ⊢
  have := (Finset.image_nonempty.1 hne)
  rw [nonempty_Ico] at this
  exact hf.connected_segment _ _ this

/-- **Lemma 7.2** of arXiv:2609.38628: a finite connected graph contains no cycle of length at least
four if and only if it is a triangular cactus. -/
theorem lemma_7_2 [Fintype V] (hG : G.Connected) : ¬ HasLongCycle G ↔ IsTriangularCactus G := by
  constructor
  · refine fun h => ⟨hG, fun B hB => ?_⟩
    have hcl := hB.prop.isClique h
    refine ⟨hcl, ?_⟩
    have hle : #B ≤ 3 := by
      by_contra! hlt
      obtain ⟨C, hCB, hC⟩ := exists_subset_card_eq (show 4 ≤ #B by omega)
      obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, rfl⟩ := card_eq_four.1 hC
      have hadj : ∀ x ∈ ({a, b, c, d} : Finset V), ∀ y ∈ ({a, b, c, d} : Finset V), x ≠ y →
          G.Adj x y := fun x hx y hy hxy => hcl (hCB hx) (hCB hy) hxy
      exact h (hasLongCycle_of_square (hadj a (by simp) b (by simp) h1)
        (hadj b (by simp) c (by simp) h4) (hadj c (by simp) d (by simp) h6)
        (hadj d (by simp) a (by simp) h3.symm) h2 h5)
    have hpos := card_pos.2 hB.prop.1.nonempty
    rcases (show #B = 1 ∨ #B = 2 ∨ #B = 3 by omega) with h1 | h1 | h1
    · -- a block with one vertex
      obtain ⟨v, rfl⟩ := card_eq_one.1 h1
      refine .inr (.inr ⟨Set.eq_univ_of_forall fun w => ?_, h1⟩)
      by_contra hw
      obtain ⟨u, hu⟩ : ∃ u, G.Adj v u := by
        obtain ⟨p⟩ := hG.preconnected v w
        cases p with
        | nil => exact absurd (by simp) hw
        | cons h _ => exact ⟨_, h⟩
      have hsing : ∀ x : V, IsConnectedSet G {x} := isConnectedSet_singleton
      have hpair : IsNonseparable G {v, u} := by
        refine ⟨by
          rw [IsConnectedSet, coe_pair]; exact induce_pair_connected_of_adj hu, fun x hx _ => ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · rw [erase_insert (by simpa using hu.ne)]
          exact hsing u
        · rw [mem_singleton.1 hx, pair_comm, erase_insert (by simpa using hu.ne')]
          exact hsing v
      have := hB.le_of_ge hpair (by simp)
      exact hu.ne' (mem_singleton.1 (this (by simp : u ∈ ({v, u} : Finset V))))
    exacts [.inl h1, .inr (.inl h1)]
  · rintro ⟨-, hB⟩ h
    obtain ⟨n, hn, f, hf⟩ := hasLongCycle_iff.1 h
    obtain ⟨B, hfB, hmax⟩ := Finite.exists_le_maximal (hf.isNonseparable (by omega))
    have h1 := card_le_card hfB
    rw [card_image_of_injOn fun i hi j hj h => hf.injOn i (mem_Ico.1 hi).2 j (mem_Ico.1 hj).2 h,
      Nat.card_Ico] at h1
    have := (hB B hmax).2
    omega

end RainbowTrees
