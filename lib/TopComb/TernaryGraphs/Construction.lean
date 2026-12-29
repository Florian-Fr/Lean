module

public import TopComb.TernaryGraphs.Sections
public import TopComb.TernaryGraphs.Cycle

/-! # The diagram of a minimal obstruction -/

@[expose] public section

noncomputable section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {W : Finset V}
  {K : Type*} [Field K]

/-- Proper induced subcomplexes have labels. -/
def Minimal (K : Type*) [Field K] (G : SimpleGraph V) (W : Finset V) : Prop :=
  ¬ Good K (indep G W) ∧ ∀ T ⊂ W, Good K (indep G T)

/-- Choose the degree label on a section whenever it exists. -/
def label (K : Type*) [Field K] (G : SimpleGraph V) (W X Y : Finset V) : ℤ := by
  classical
  exact if h : Good K (minor G W X Y) then h.choose else -1

theorem section_tag (h : Minimal K G W) (X Y : Finset V)
    (hne : X.Nonempty ∨ ∃ y ∈ Y, y ∈ W) : Tag K (minor G W X Y) (label K G W X Y) := by
  classical
  have he : Good K (minor G W X Y) := by
    by_cases hX : X ∈ indep G W
    · obtain ⟨T, ht, hx, hy, he⟩ := minor_induced Y hX
      rw [he]
      refine h.2 T ⟨ht, fun h' => ?_⟩
      rcases hne with ⟨v, hv⟩ | ⟨v, hv, hv'⟩
      · exact disjoint_left.mp hx hv (h' (hX.1 hv))
      · exact disjoint_left.mp hy hv (h' hv')
    · rw [minor_empty Y hX]
      exact ⟨_, tag_empty⟩
  unfold label
  split
  · exact he.choose_spec
  · contradiction

theorem no_isolated (h : Minimal K G W) (v : W) : ∃ u : W, G.Adj v.val u.val := by
  by_contra! hn
  have hc : ∀ u ∈ W, ¬ G.Adj v.val u := fun u hu => hn ⟨u, hu⟩
  exact h.1 ⟨_, tag_vanishing (lower_indep _ _) (acyc_of_cone K (cone_indep v.2 hc))⟩

/-- Inclusion of finite sets of vertices of an induced subgraph. -/
def up (X : Finset W) : Finset V := X.image Subtype.val

omit [Fintype V] in
theorem up_insert (x : W) (X : Finset W) : up (insert x X) = insert x.val (up X) := by
  simp [up]

omit [Fintype V] in
theorem up_notMem {x : W} {X : Finset W} (h : x ∉ X) : x.val ∉ up X := by
  intro hm
  obtain ⟨y, hy, he⟩ := mem_image.mp hm
  exact h (Subtype.ext he ▸ hy)

theorem lifted_tag (h : Minimal K G W) (X Y : Finset W) (hne : X.Nonempty ∨ Y.Nonempty) :
    Tag K (minor G W (up X) (up Y)) (label K G W (up X) (up Y)) := by
  apply section_tag h
  rcases hne with hx | ⟨y, hy⟩
  · exact .inl (hx.image _)
  · exact .inr ⟨_, mem_image_of_mem Subtype.val hy, y.2⟩

/-- Link and deletion of a prescribed vertex in the induced subgraph. -/
theorem section_first (h : Minimal K G W) (x : W) :
    0 ≤ label K G W (up {x}) (up (∅ : Finset W)) ∧
      0 ≤ label K G W (up (∅ : Finset W)) (up {x}) := by
  have hl := lifted_tag h {x} ∅ (.inl (singleton_nonempty _))
  have hd := lifted_tag h ∅ {x} (.inr (singleton_nonempty _))
  rw [show ({x} : Finset W) = insert x ∅ from rfl, up_insert,
    ← minor_link G W (up_notMem (notMem_empty x)) (up_notMem (notMem_empty x))] at hl
  rw [show ({x} : Finset W) = insert x ∅ from rfl, up_insert, ← minor_delete] at hd
  have he : minor G W (up (∅ : Finset W)) (up (∅ : Finset W)) = indep G W := by
    simp [up, minor_base]
  rw [he] at hl hd
  simpa only [up, image_singleton, image_empty, insert_empty_eq] using
    obstruction (lower_indep G W) h.1 hl hd

/-- Construction of the degree diagram on the vertices of a minimal obstruction. -/
def diagram (h : Minimal K G W) : Diagram (G.induce (W : Set V)) where
  val X Y := label K G W (up X) (up Y)
  first := section_first h
  tri X Y hne v hx hy := by
    have hl := lifted_tag h (insert v X) Y (.inl (insert_nonempty _ _))
    have hd := lifted_tag h X (insert v Y) (.inr (insert_nonempty _ _))
    rw [up_insert, ← minor_link G W (up_notMem hx) (up_notMem hy)] at hl
    rw [up_insert, ← minor_delete] at hd
    rw [up_insert, up_insert]
    exact triangle_rule (lower_minor _ _ _ _) (lifted_tag h X Y hne) hl hd
  edge := by
    intro u v huv X Y
    have ht := lifted_tag h (insert u (insert v X)) Y (.inl (insert_nonempty _ _))
    rw [up_insert, up_insert, minor_edge _ _ _ (show G.Adj u.val v.val from huv)] at ht
    rw [up_insert, up_insert]
    have he : IsLowerSet (∅ : Set (Finset V)) := fun _ _ _ h => h.elim
    exact ht.unique he tag_empty
  cone v Y hv hn := by
    obtain ⟨u, hu⟩ := no_isolated h v
    have ht := lifted_tag h ∅ Y (.inr ⟨u, hn u hu⟩)
    have hv' : v.val ∈ W \ up Y := mem_sdiff.mpr ⟨v.2, up_notMem hv⟩
    have hh (w) (hw : w ∈ W \ up Y) : ¬ G.Adj v.val w := by
      intro he
      obtain ⟨hw, hw'⟩ := mem_sdiff.mp hw
      exact hw' (mem_image_of_mem Subtype.val (hn ⟨w, hw⟩ he))
    have he : up (∅ : Finset W) = ∅ := by simp [up]
    rw [he, minor_deleting] at ht
    rw [he]
    exact ht.unique (lower_indep _ _) (tag_vanishing (lower_indep _ _)
      (acyc_of_cone K (cone_indep hv' hh)))
  neighbor := no_isolated h

end TopComb.TernaryGraphs
