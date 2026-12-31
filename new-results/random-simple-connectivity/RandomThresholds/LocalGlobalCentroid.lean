import RandomThresholds.LocalGlobalBandCuts

/-! Weighted centroid for a finite rooted dual cotree.

The rooted subtree identities and primal fundamental cuts are explicit
certificates. The weighted centroid and its branch decomposition are proved
from these identities, not assumed. In particular, weights can be indicator
weights of an arbitrary subset of faces, not only a connected region. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E : Type*} [DecidableEq F] [DecidableEq E]
namespace TriangleIncidence
variable (D : TriangleIncidence F E)

/-- A rooted, at most cubic, dual cotree with its concrete subtree cuts.
The remaining geometric task is to construct this certificate from the
primal BFS tree and complementary dual tree on an actual sphere. -/
structure RootedCotreeCuts (d : D.DepthData) where
  root : F
  root_mem : root ∈ D.faces
  level : F → ℕ
  root_level : level root = 0
  subtree : F → Finset F
  subtree_subset : ∀ f ∈ D.faces, subtree f ⊆ D.faces
  root_subtree : subtree root = D.faces
  children : F → Finset F
  children_subset : ∀ f ∈ D.faces, children f ⊆ D.faces
  child_deeper : ∀ f ∈ D.faces, ∀ g ∈ children f, level f < level g
  subtree_children : ∀ f ∈ D.faces, subtree f = {f} ∪ (children f).biUnion subtree
  child_subtree_subset : ∀ f ∈ D.faces, ∀ g ∈ children f, subtree g ⊆ subtree f
  child_disjoint : ∀ f ∈ D.faces, ∀ g ∈ children f, ∀ h ∈ children f,
    g ≠ h → Disjoint (subtree g) (subtree h)
  max_degree : ∀ f ∈ D.faces, (children f).card + (if f = root then 0 else 1) ≤ 3
  cut : ∀ f ∈ D.faces, f ≠ root → D.FundamentalCut d (subtree f)

variable {D}

/-- Choose a deepest subtree containing more than half of the indicated
faces. Its children are all light, and the complement of the selected
subtree is light. This is the finite weighted centroid argument. -/
theorem RootedCotreeCuts.exists_centroid (d : D.DepthData) (C : D.RootedCotreeCuts d)
    {H : Finset F} (hH : H ⊆ D.faces) :
    ∃ f ∈ D.faces, (∀ g ∈ C.children f, 2*(H ∩ C.subtree g).card ≤ H.card) ∧
      2*(H \ C.subtree f).card ≤ H.card := by
  classical
  by_cases h : H.Nonempty
  · let heavy := D.faces.filter fun f => H.card < 2*(H ∩ C.subtree f).card
    have hh : heavy.Nonempty := by
      refine ⟨C.root,mem_filter.mpr ⟨C.root_mem,?_⟩⟩
      rw [C.root_subtree,inter_eq_left.mpr hH]
      have hp := card_pos.mpr h
      omega
    obtain ⟨f,hf,hmax⟩ := exists_max_image heavy C.level hh
    obtain ⟨hfF,hfH⟩ := mem_filter.mp hf
    refine ⟨f,hfF,?_,?_⟩
    · intro g hg
      by_contra! hgH
      have hgF := C.children_subset f hfF hg
      have hg' : g ∈ heavy := mem_filter.mpr ⟨hgF,hgH⟩
      have := hmax g hg'
      have := C.child_deeper f hfF g hg
      omega
    · have hs : (H ∩ C.subtree f) ⊆ H := inter_subset_left
      have he : H \ (H ∩ C.subtree f) = H \ C.subtree f := by ext g; simp
      have hcard := card_sdiff_add_card_eq_card hs
      rw [he] at hcard
      omega
  · have h0 := not_nonempty_iff_eq_empty.mp h
    exact ⟨C.root,C.root_mem,by simp [h0],by simp [h0]⟩

/-- Taking the opposite side of a cut in a closed face system changes no
boundary edges or path-depth budget. -/
def FundamentalCut.complement (d : D.DepthData)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {S : Finset F} (hS : S ⊆ D.faces) (C : D.FundamentalCut d S) :
    D.FundamentalCut d (D.faces \ S) where
  leftPath := C.leftPath
  rightPath := C.rightPath
  extra := C.extra
  left_depth := C.left_depth
  right_depth := C.right_depth
  extra_card := C.extra_card
  boundary_sub := by rw [D.boundary_complement hclosed hS]; exact C.boundary_sub

/-- Produce the actual branch data of the separator theorem from a rooted
cotree. No weighting-dependent centroid is part of the input certificate. -/
theorem RootedCotreeCuts.exists_centroidCutData (d : D.DepthData) (C : D.RootedCotreeCuts d)
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {H : Finset F} (hH : H ⊆ D.faces) : Nonempty (D.CentroidCutData d H) := by
  classical
  obtain ⟨f,hf,hlight,hout⟩ := C.exists_centroid d hH
  let ids := if f = C.root then C.children f else insert f (C.children f)
  let eqv : Fin (Fintype.card ↥ids) ≃ ↥ids := (Fintype.equivFin _).symm
  let c := fun i => (eqv i).val
  have c_mem : ∀ i, c i ∈ ids := fun i => (eqv i).property
  have c_cases : ∀ i, (c i = f ∧ f ≠ C.root) ∨ c i ∈ C.children f := by
    intro i
    have h := c_mem i
    by_cases he : f = C.root
    · exact Or.inr (by simpa [ids,he] using h)
    · simp only [ids,he,ite_false,mem_insert] at h
      exact h.elim (fun hi => Or.inl ⟨hi,he⟩) Or.inr
  have f_not_child : f ∉ C.children f := fun h => Nat.lt_irrefl _ (C.child_deeper f hf f h)
  have c_ne : ∀ i k, i ≠ k → c i ≠ c k := by
    intro i k hn h
    exact hn (eqv.injective (Subtype.ext h))
  have card_ids : Fintype.card ↥ids ≤ 3 := by
    rw [Fintype.card_coe]
    have hm := C.max_degree f hf
    by_cases he : f = C.root
    · simpa [ids,he] using hm
    · simp only [ids,he,ite_false,card_insert_of_notMem f_not_child] at ⊢ hm
      exact hm
  let side := fun i => if c i = f then D.faces \ C.subtree f else C.subtree (c i)
  have side_out : ∀ i, c i = f → side i = D.faces \ C.subtree f := by
    intro i hi; simp [side,hi]
  have side_child : ∀ i, c i ∈ C.children f → side i = C.subtree (c i) := by
    intro i hi
    have hne : c i ≠ f := fun h => f_not_child (h ▸ hi)
    simp [side,hne]
  have neqroot_child : ∀ g ∈ C.children f, g ≠ C.root := by
    intro g hg h
    have hdep := C.child_deeper f hf g hg
    rw [h,C.root_level] at hdep
    omega
  have outBalance : 3*(H ∩ (D.faces \ C.subtree f)).card ≤ 2*H.card := by
    have he : H ∩ (D.faces \ C.subtree f) = H \ C.subtree f := by
      ext g
      simp only [mem_inter,mem_sdiff]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,hH h.1,h.2⟩
    rw [he]
    omega
  refine ⟨⟨f,_,card_ids,side,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rcases c_cases i with ⟨hi,-⟩ | hi
    · rw [side_out i hi]; exact sdiff_subset
    · rw [side_child i hi]; exact C.subtree_subset _ (C.children_subset f hf hi)
  · intro i k hik
    rcases c_cases i with ⟨hi,-⟩ | hi <;> rcases c_cases k with ⟨hk,-⟩ | hk
    · exact False.elim (c_ne i k hik (hi.trans hk.symm))
    · rw [side_out i hi,side_child k hk]
      exact (disjoint_sdiff (s := C.subtree f) (t := D.faces)).symm.mono_right (C.child_subtree_subset f hf _ hk)
    · rw [side_child i hi,side_out k hk]
      exact (disjoint_sdiff (s := C.subtree f) (t := D.faces)).mono_left (C.child_subtree_subset f hf _ hi)
    · rw [side_child i hi,side_child k hk]
      exact C.child_disjoint f hf _ hi _ hk (c_ne i k hik)
  · intro g hg hgf
    by_cases hin : g ∈ C.subtree f
    · rw [C.subtree_children f hf,mem_union,mem_singleton] at hin
      rcases hin with h | h
      · exact False.elim (hgf h)
      · obtain ⟨a,ha,hga⟩ := mem_biUnion.mp h
        have ha' : a ∈ ids := by
          by_cases hroot : f = C.root
          · simpa [ids,hroot] using ha
          · simp [ids,hroot,ha]
        let i := eqv.symm ⟨a,ha'⟩
        have hi : c i = a := by simp [c,i]
        refine ⟨i,?_⟩
        rw [side_child i (hi.symm ▸ ha),hi]
        exact hga
    · have hne : f ≠ C.root := by
        intro h
        rw [h,C.root_subtree] at hin
        exact hin hg
      have hf' : f ∈ ids := by simp [ids,hne]
      let i := eqv.symm ⟨f,hf'⟩
      have hi : c i = f := by simp [c,i]
      exact ⟨i,by rw [side_out i hi]; exact mem_sdiff.mpr ⟨hg,hin⟩⟩
  · intro i
    rcases c_cases i with ⟨hi,-⟩ | hi
    · rw [side_out i hi]; exact outBalance
    · rw [side_child i hi]
      have := hlight _ hi
      omega
  · intro i
    apply Classical.choice
    rcases c_cases i with ⟨hi,hne⟩ | hi
    · rw [side_out i hi]
      exact ⟨(C.cut f hf hne).complement d hclosed (C.subtree_subset f hf)⟩
    · rw [side_child i hi]
      exact ⟨C.cut _ (C.children_subset f hf hi) (neqroot_child _ hi)⟩

end TriangleIncidence
end RandomThresholds.LocalGlobal
