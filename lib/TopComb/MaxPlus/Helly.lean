module

public import TopComb.MaxPlus.Partitions
public import TopComb.AbstractConvexity.Helly

/-! # Helly's theorem for max-plus convexity, arXiv:0804.1361 -/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus
open TropicalConvexity AbstractConvexity Finset
open scoped Classical

/-- The closure space of max-plus convex sets. -/
def space (D : Type) : Convex.ClosureSpace (D → WithBot ℝ) where
  sets := {S | IsConvex S}
  empty_mem := by
    rintro x ⟨s, c, hs, hc, _⟩
    have : s = ∅ := by simpa using hs
    simp [this] at hc
  univ_mem := Set.subset_univ _
  sInter_mem A hA := by
    intro x hx
    refine Set.mem_sInter.mpr fun S hS => ?_
    exact (show IsConvex S from hA hS)
      (tropicalConvexHull_mono (Set.sInter_subset_of_mem hS) hx)

variable {D I : Type} [Fintype D]

theorem radon_bound (D : Type) [Fintype D] :
    PartitionBound (space D) 2 (Fintype.card D + 2) := by
  intro x
  obtain ⟨c,_,p,hp⟩ := radon x (Fintype.card_fin _)
  refine ⟨c,p,Set.mem_iInter.mpr fun k => ?_⟩
  exact (show IsConvex _ from (space D).hull_mem (x '' (c ⁻¹' {k})))
    (tropicalConvexHull_mono ((space D).subset_hull _) (hp k))

/-- **Theorem 10** of arXiv:0804.1361. As in the proof, the family has at
least `d+1` members when testing subfamilies of exactly this size. -/
theorem helly (s : Finset I) (C : I → Set (D → WithBot ℝ))
    (hs : Fintype.card D + 1 ≤ #s) (hc : ∀ i ∈ s, IsConvex (C i))
    (h : ∀ t ⊆ s, #t = Fintype.card D + 1 → (⋂ i ∈ t, C i).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty :=
  (radon_bound D).hellyBound.biInter_nonempty_of_card_eq hs hc h

/-- The ordinary max-plus Carathéodory statement, using the same point set
for every color in Theorem 7. -/
theorem caratheodory (s : Finset (D → WithBot ℝ)) (hs : Fintype.card D + 1 ≤ #s)
    {p} (hp : p ∈ tropicalConvexHull (s : Set (D → WithBot ℝ))) :
    ∃ t ⊆ s, #t = Fintype.card D + 1 ∧ p ∈ tropicalConvexHull (t : Set (D → WithBot ℝ)) := by
  obtain ⟨x,hx,h⟩ := colorful (fun _ => (s : Set (D → WithBot ℝ))) p (fun _ => hp)
  have ht : univ.image x ⊆ s := image_subset_iff.mpr fun i _ => hx i
  obtain ⟨t,hsub,ht',hct⟩ := exists_subsuperset_card_eq ht
    (card_image_le.trans (by simp)) hs
  exact ⟨t,ht',hct,tropicalConvexHull_mono (Set.range_subset_iff.mpr fun i =>
    hsub (mem_image_of_mem x (mem_univ i))) h⟩

end TopComb.MaxPlus
