module

public import TopComb.Elser.Signs

/-! # Minimal sides and leaf blocks. Theorem 1.2 of arXiv:1905.11330 -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

/-- No vertex deletion separates two remaining members of the set. -/
def Graph.Cohesive (G : Graph V E) (W : Finset V) :=
  ∀ z ∈ G.v, (G.drop z).Joined (G.drop z).e (W.erase z)

/-- A block is a maximal set of at least two pairwise inseparable vertices.
In particular the two endpoints of a bridge form a block. -/
def Graph.Block (G : Graph V E) (W : Finset V) :=
  W ⊆ G.v ∧ 2 ≤ #W ∧ G.Cohesive W ∧
    ∀ B, B ⊆ G.v → G.Cohesive B → W ⊆ B → B ⊆ W

/-- Leaf blocks of the block-cutpoint tree, counted by their vertex sets. -/
def Graph.leaves (G : Graph V E) := G.v.powerset.filter fun W =>
  G.Block W ∧ ∃! x, x ∈ W ∧ G.Cut x

theorem side_min (ha : G.Side x A) :
    ∃ y B, G.Side y B ∧ B ⊆ A ∧ ∀ z C, G.Side z C → C ⊆ B → B ⊆ C := by
  let F := A.powerset.filter fun B => ∃ z, G.Side z B
  obtain ⟨B,hB,hmin⟩ := exists_min_image F card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),x,ha⟩⟩
  obtain ⟨hB,y,hy⟩ := mem_filter.mp hB
  have hs := mem_powerset.mp hB
  exact ⟨y,B,hy,hs,fun z C h h' => (eq_of_subset_of_card_le h'
    (hmin C (mem_filter.mpr ⟨mem_powerset.mpr (h'.trans hs),z,h⟩))).ge⟩

theorem Graph.Side.link (ha : G.Side x A) (hg : G.Conn) (hy : y ∈ A)
    {z : V} (hz : z ∉ A) (hne : x ≠ z) : (G.drop z).Link (G.drop z).e x y := by
  intro P hp
  by_contra h
  have he (u) (hu : u ∈ A ∧ ¬ (P x ↔ P u)) (v) (hv : v ∈ G.nb u) :
      v ∈ A ∧ ¬ (P x ↔ P v) := by
    have huu : u ≠ z := by rintro rfl; exact hz hu.1
    have hvv : v ≠ z := by rintro rfl; exact hz (ha.closed _ hu.1 _ hv (Ne.symm hne))
    have hs := nb_drop.mpr ⟨hv,huu,hvv⟩
    have hP : P u ↔ P v := by
      obtain ⟨_,e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp hs
      · exact hp e he
      exact (hp e he).symm
    exact ⟨ha.closed _ hu.1 _ hv (by rintro rfl; exact hu.2 hP.symm),
      fun hh => hu.2 (hh.trans hP.symm)⟩
  exact ha.out (hg.propagate (P := fun u => u ∈ A ∧ ¬ (P x ↔ P u))
    (ha.mem hy) ⟨hy,h⟩ he ha.base).1

theorem side_min_leaf (ha : G.Side x A) (hg : G.Conn) (hc : ∃ z, G.Cut z)
    (hm : ∀ z C, G.Side z C → C ⊆ A → A ⊆ C) : A.Nonempty ∧ G.Cut x ∧
      insert x A ∈ G.leaves := by
  have hn (z) (hz : z ∈ A) : ¬ G.Cut z := by
    intro h
    obtain ⟨B,hb,hb'⟩ := h.avoid x
    exact hb.out (hm z B hb (ha.within hb hg hz hb') hz)
  have hx : G.Cut x := by
    refine ⟨ha.base,fun h => ?_⟩
    obtain ⟨z,hz⟩ := hc
    by_cases he : z = x
    · subst z; exact hz.2 h
    exact hn z (ha.all h (mem_erase.mpr ⟨he,hz.1⟩)) hz
  have hs : insert x A ⊆ G.v := insert_subset ha.base fun _ h => ha.mem h
  refine ⟨ha.ne,hx,mem_filter.mpr ⟨mem_powerset.mpr hs,⟨hs,?_,?_,?_⟩,x,
    ⟨mem_insert_self ..,hx⟩,fun z hz => (mem_insert.mp hz.1).resolve_right
      (fun h => hn _ h hz.2)⟩⟩
  · rw [card_insert_of_notMem ha.out]
    have := card_pos.mpr ha.ne
    omega
  · intro z hz u hu v hv
    by_cases h : z ∈ A
    · have hd : (G.drop z).Conn := by
        by_contra hd
        exact hn z h ⟨hz,hd⟩
      exact hd u (erase_subset_erase _ hs hu) v (erase_subset_erase _ hs hv)
    by_cases h' : x = z
    · subst z
      simp only [erase_insert ha.out] at hu hv
      let B := (G.drop x).part (G.drop x).e u
      have hb : G.Side x B := by
        refine ⟨ha.base,⟨u,part_mem (ha.sub hu) _⟩,filter_subset _ _,?_⟩
        intro t ht w hw hw'
        have hf := (part_component (ha.sub hu) (Subset.refl (G.drop x).e)).2.2
        have htw := nb_drop.mpr ⟨hw,(mem_erase.mp (mem_filter.mp ht).1).1,hw'⟩
        obtain ⟨_,e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := mem_filter.mp htw
        · exact (hf _ he).mp ht
        exact (hf _ he).mpr ht
      have hs : B ⊆ A := fun _ hw => ((mem_filter.mp hw).2 _ ha.flat).mp hu
      exact (mem_filter.mp (hm _ _ hb hs hv)).2
    have hl (y) (hy : y ∈ (insert x A).erase z) : (G.drop z).Link (G.drop z).e x y := by
      rcases mem_insert.mp (mem_erase.mp hy).2 with rfl|hy
      · exact link_refl _ _ _
      exact ha.link hg hy h h'
    exact (hl u hu).symm.trans (hl v hv)
  · intro B _ hB hsub y hy
    by_cases he : y = x
    · exact mem_insert.mpr (Or.inl he)
    obtain ⟨z,hz⟩ := ha.ne
    exact mem_insert_of_mem ((hB x ha.base z
      (mem_erase.mpr ⟨(mem_erase.mp (ha.sub hz)).1,hsub (mem_insert_of_mem hz)⟩)
      y (mem_erase.mpr ⟨he,hy⟩) _ ha.flat).mp hz)

end TopComb.Elser
