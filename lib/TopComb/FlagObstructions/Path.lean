module

public import TopComb.FlagObstructions.Cycle

/-!
# Simplicial paths on three vertices

The proof of the path lemma used by Woodroofe (arXiv:0810.0311, Lemma 14) uses a maximal
connected set whose closed neighborhood misses a chordless path on three vertices. If that
path extends on both sides, both ends must stay outside the closed neighborhood.
-/

@[expose] public section

open Finset Relation

namespace TopComb.FlagObstructions

variable {V : Type} {G : SimpleGraph V} {A X : Finset V} {a b x y z : V}

/-- There is a chordless path on three vertices in the induced graph. -/
def HasTriple (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, Triple G x y z

/-- Every chordless path on three vertices extends on both sides at once. -/
def Extendible (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Triple G x y z → ∃ a ∈ A, ∃ b ∈ A, Extends G x y z a b

section
variable [DecidableEq V]

private theorem add_vertex (hc : Joined G X) (ha : ∃ u ∈ X, G.Adj a u) :
    Joined G (insert a X) := by
  obtain ⟨u,hu,ha⟩ := ha
  let r (i j : V) := G.Adj i j ∧ i ∈ insert a X ∧ j ∈ insert a X
  have key (i : V) (hi : i ∈ insert a X) (j : V) (hj : j ∈ X) : ReflTransGen r i j := by
    have h (v : V) (hv : v ∈ X) : ReflTransGen r v j :=
      ReflTransGen.mono (fun _ _ e => ⟨e.1,mem_insert_of_mem e.2.1,mem_insert_of_mem e.2.2⟩)
        _ _ (hc v hv j hj)
    rcases mem_insert.mp hi with rfl|hi
    · exact (h u hu).head ⟨ha,mem_insert_self _ _,mem_insert_of_mem hu⟩
    exact h _ hi
  intro i hi j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact (key _ hi u hu).tail ⟨ha.symm,mem_insert_of_mem hu,mem_insert_self _ _⟩
  exact key _ hi _ hj

private theorem insert_outside (hx : x ∈ outside G A X) (ha : Apart G x a) :
    x ∈ outside G A (insert a X) := by
  obtain ⟨h,h'⟩ := mem_outside.mp hx
  exact mem_outside.mpr ⟨h,by simpa [ha] using h'⟩

end

private theorem boundary (hx : x ∈ outside G A X) (ha : a ∈ A) (he : G.Adj a x)
    (h : a ∉ outside G A X) : a ∉ X ∧ ∃ u ∈ X, G.Adj a u := by
  have hn : a ∉ X := fun u => ((mem_outside.mp hx).2 _ u).2 he.symm
  refine ⟨hn,?_⟩
  by_contra! hc
  exact h (mem_outside.mpr ⟨ha,fun u hu => ⟨fun e => hn (e ▸ hu),hc u hu⟩⟩)

private theorem shift (hmax : ∀ X' : Finset V, X' ⊆ A → Joined G X' →
      HasTriple G (outside G A X') → #X' ≤ #X)
    (hc : Joined G X) (hX : X ⊆ A)
    (hx : x ∈ outside G A X) (hy : y ∈ outside G A X) (hz : z ∈ outside G A X)
    (ht : Triple G x y z) (ha : a ∈ A) (e : Extends G x y z a b)
    (hna : a ∉ outside G A X) : b ∉ outside G A X := by
  classical
  intro hb
  obtain ⟨h₁,h₂⟩ := boundary hx ha e.ax hna
  have h := hmax (insert a X) (insert_subset ha hX) (add_vertex hc h₂)
    ⟨y,insert_outside hy e.ay.symm,z,insert_outside hz e.az.symm,
      b,insert_outside hb e.ab.symm,ht.right,e.bz.symm,e.by'.symm⟩
  rw [card_insert_of_notMem h₁] at h
  omega

/-- The path lemma of Chvátal, Rusu and Sritharan, in the case used in Theorem 1 of
arXiv:0810.0311. A graph with only triangles and pentagons as induced cycles, and with
an induced three-vertex path, has such a path that does not extend at both ends. -/
theorem Allowed.not_extendible (h : Allowed G A) (hp : HasTriple G A) : ¬ Extendible G A := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    intro he
    obtain ⟨x,hx,y,hy,z,hz,ht⟩ := hp
    obtain ⟨a,ha,b,hb,e⟩ := he x hx y hy z hz ht
    let fam := {X ∈ A.powerset | Joined G X ∧ HasTriple G (outside G A X)}
    have small (u : V) (hu : u ∈ A) (h' : Apart G a u) : u ∈ outside G A {a} :=
      mem_outside.mpr ⟨hu,by simpa using h'.symm⟩
    have ha' : {a} ∈ fam := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),?_,
        y,small y hy e.ay,z,small z hz e.az,b,small b hb e.ab,ht.right,e.bz.symm,e.by'.symm⟩
      intro i hi j hj
      rw [mem_singleton.mp hi,mem_singleton.mp hj]
    obtain ⟨X,hX,hmax⟩ := exists_max_image fam card ⟨_,ha'⟩
    obtain ⟨hsub,hc,hy⟩ := mem_filter.mp hX
    have hs := mem_powerset.mp hsub
    have hmax' (X' : Finset V) (hs' : X' ⊆ A) (hc' : Joined G X')
        (hy' : HasTriple G (outside G A X')) : #X' ≤ #X :=
      hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hs',hc',hy'⟩)
    have hss : outside G A X ⊂ A := by
      obtain ⟨u,hu⟩ := card_pos.mp ((card_pos.mpr (singleton_nonempty a)).trans_le (hmax _ ha'))
      refine ⟨fun _ hu => (mem_outside.mp hu).1, fun h' => ?_⟩
      exact ((mem_outside.mp (h' (hs hu))).2 u hu).1 rfl
    refine ih _ hss (h.mono hss.1) hy ?_
    intro x hx y hy z hz ht
    obtain ⟨a,ha,b,hb,e⟩ := he _ (hss.1 hx) _ (hss.1 hy) _ (hss.1 hz) ht
    by_cases hna : a ∈ outside G A X
    · exact ⟨a,hna,b,Classical.byContradiction fun hnb =>
        shift hmax' hc hs hz hy hx ht.rev hb e.rev hnb hna,e⟩
    have hnb := shift hmax' hc hs hx hy hz ht ha e hna
    exact (h.no_extension hc hs hx hy hz ht ha hb (boundary hx ha e.ax hna).2
      (boundary hz hb e.bz hnb).2 e).elim

end TopComb.FlagObstructions
