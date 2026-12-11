module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TopologicalFLM.CographFamilies

@[expose] public section
noncomputable section
open Set
namespace TopologicalFLM
open TopComb
namespace Cographs
variable {V : Type*} [DecidableEq V]

/-- The cograph recursion on an induced subgraph. Complement and disjoint
union generate disjoint union and join, starting with single vertices. -/
inductive Built : SimpleGraph V → Finset V → Prop
| vertex (G : SimpleGraph V) (x : V) : Built G {x}
| compl {G s} : Built G s → Built Gᶜ s
| union {G s t} : Built G s → Built G t → Disjoint s t →
    (∀ x ∈ s, ∀ y ∈ t, ¬G.Adj x y) → Built G (s ∪ t)

variable {G : SimpleGraph V} {s t : Finset V}
theorem Built.join (hs : Built G s) (ht : Built G t) (hd : Disjoint s t)
    (h : ∀ x ∈ s, ∀ y ∈ t, G.Adj x y) : Built G (s ∪ t) := by
  have hh := (hs.compl.union ht.compl hd (by
    intro x hx y hy e
    exact e.2 (h x hx y hy))).compl
  simpa using hh

def Extends (G : SimpleGraph V) (s : Finset V) := ∀ (a b : Set V), a ⊆ ↑s → b ⊆ ↑s →
  G.IsClique a → Gᶜ.IsClique b → Disjoint a b → (a ∪ b).Nonempty →
  (∃ i ∈ b, ∀ j ∈ a, G.Adj i j) ∨ (∃ i ∈ a, ∀ j ∈ b, ¬G.Adj i j)

theorem union_side (hs : Extends G s) (h : ∀ x ∈ s, ∀ y ∈ t, ¬G.Adj x y)
    {a b : Set V} (ha : a ⊆ ↑s) (hb : b ⊆ ↑(s ∪ t)) (ac : G.IsClique a)
    (bc : Gᶜ.IsClique b) (hd : Disjoint a b) (an : a.Nonempty) :
    (∃ i ∈ b, ∀ j ∈ a, G.Adj i j) ∨ (∃ i ∈ a, ∀ j ∈ b, ¬G.Adj i j) := by
  rcases hs a (b ∩ ↑s) ha inter_subset_right ac (fun _ hi _ hj => bc hi.1 hj.1)
    (hd.mono_right inter_subset_left) (an.mono subset_union_left) with ⟨i,hi,e⟩|⟨i,hi,e⟩
  · exact .inl ⟨i,hi.1,e⟩
  refine .inr ⟨i,hi,fun j hj => ?_⟩
  rcases Finset.mem_union.mp (hb hj) with he|he
  · exact e j ⟨hj,he⟩
  exact h i (ha hi) j he

theorem Built.extends' (hg : Built G s) : Extends G s := by
  induction hg with
  | vertex G x =>
    intro a b ha hb _ _ hd hn
    obtain ⟨i,hi|hi⟩ := hn
    · refine .inr ⟨i,hi,fun j hj => ?_⟩
      have e : i = j := (Finset.mem_singleton.mp (ha hi)).trans (Finset.mem_singleton.mp (hb hj)).symm
      exact (Set.disjoint_left.mp hd hi (e ▸ hj)).elim
    refine .inl ⟨i,hi,fun j hj => ?_⟩
    have e : i = j := (Finset.mem_singleton.mp (hb hi)).trans (Finset.mem_singleton.mp (ha hj)).symm
    exact (Set.disjoint_left.mp hd hj (e ▸ hi)).elim
  | compl _ ih =>
    intro a b ha hb ac bc hd hn
    rw [compl_compl] at bc
    rcases ih b a hb ha bc ac hd.symm (by rwa [union_comm]) with ⟨i,hi,e⟩|⟨i,hi,e⟩
    · exact .inr ⟨i,hi,fun j hj h => h.2 (e j hj)⟩
    exact .inl ⟨i,hi,fun j hj => ⟨fun eq => Set.disjoint_left.mp hd hj (eq ▸ hi),e j hj⟩⟩
  | @union G s t _ _ ds h is it =>
    intro a b ha hb ac bc hd hn
    rcases a.eq_empty_or_nonempty with rfl|an
    · obtain ⟨i,hi⟩ := hn
      exact .inl ⟨i,by simpa using hi,by simp⟩
    by_cases has : a ⊆ ↑s
    · exact union_side is h has hb ac bc hd an
    obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp has
    have xt := (Finset.mem_union.mp (ha hx)).resolve_left hnx
    have hat : a ⊆ ↑t := by
      intro y hy
      rcases Finset.mem_union.mp (ha hy) with ys|yt
      · have ne : y ≠ x := by rintro rfl; exact hnx ys
        exact (h y ys x xt (ac hy hx ne)).elim
      exact yt
    exact union_side it (fun i hi j hj e => h j hj i hi e.symm) hat
      (by rwa [Finset.union_comm]) ac bc hd an

omit [DecidableEq V] in
theorem insert_clique {a : Set V} {i : V} (ha : G.IsClique a) (h : ∀ j ∈ a, G.Adj i j) :
    G.IsClique (insert i a) := by
  rintro x (rfl|hx) y (rfl|hy) hn
  · exact (hn rfl).elim
  · exact h _ hy
  · exact (h _ hx).symm
  exact ha hx hy hn

variable [Fintype V]
def IsCograph (G : SimpleGraph V) := Built G Finset.univ

/-- Lemma 18. Independence is expressed as being a clique in the complement. -/
theorem maximal_meet [Nonempty V] (hG : IsCograph G) {a b : Set V}
    (ha : Maximal G.IsClique a) (hb : Maximal Gᶜ.IsClique b) : (a ∩ b).Nonempty := by
  by_contra he
  have hd : Disjoint a b := Set.disjoint_left.mpr (fun i hi hj => he ⟨i,hi,hj⟩)
  have hn : (a ∪ b).Nonempty := by
    rcases a.eq_empty_or_nonempty with rfl|hn
    · let i := Classical.arbitrary V
      have e := ha.2 (insert_clique (i := i) ha.1 (by simp)) (subset_insert _ _) (mem_insert i ∅)
      exact e.elim
    exact hn.mono subset_union_left
  rcases Built.extends' hG a b (by simp) (by simp) ha.1 hb.1 hd hn with ⟨i,hi,e⟩|⟨i,hi,e⟩
  · exact he ⟨i,ha.2 (insert_clique ha.1 e) (subset_insert _ _) (mem_insert i a),hi⟩
  exact he ⟨i,hi,hb.2 (insert_clique hb.1 (fun j hj => ⟨fun eq => he ⟨j,eq ▸ hi,hj⟩,e j hj⟩))
    (subset_insert _ _) (mem_insert i b)⟩

def Split (G : SimpleGraph V) (a : Set V) := ∃ c i : Set V, G.IsClique c ∧ Gᶜ.IsClique i ∧ c ∪ i = a

/-- Lemma 19 for the family of unions of a clique and an independent set. -/
theorem weak_exchange (hG : IsCograph G) {a b : Set V} (ha : Split G a) (hb : Split G b)
    (hn : a.Nonempty) (hm : b.Nonempty) (hd : Disjoint a b) :
    (∃ i ∈ b, Split G (insert i a)) ∨ (∃ i ∈ a, Split G (insert i b)) := by
  obtain ⟨c,i,hc,hi,rfl⟩ := ha
  obtain ⟨d,j,hd',hj,rfl⟩ := hb
  rcases c.eq_empty_or_nonempty with rfl|hc'
  · obtain ⟨x,hx⟩ := hm
    exact .inl ⟨x,hx,insert x ∅,i,insert_clique hc (by simp),hi,by ext; simp⟩
  have dis := hd.mono (subset_union_left (s := c) (t := i)) (subset_union_right (s := d) (t := j))
  rcases Built.extends' hG c j (by simp) (by simp) hc hj dis (hc'.mono subset_union_left) with
    ⟨x,hx,e⟩|⟨x,hx,e⟩
  · exact .inl ⟨x,.inr hx,insert x c,i,insert_clique hc e,hi,by ext; simp [or_assoc]⟩
  exact .inr ⟨x,.inl hx,d,insert x j,hd',insert_clique hj (fun y hy =>
    ⟨fun eq => Set.disjoint_left.mp dis (eq ▸ hx) hy,e y hy⟩),by ext; simp⟩
end Cographs
end TopologicalFLM
