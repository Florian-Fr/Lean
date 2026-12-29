module

public import TopComb.LefschetzFixedPoint.SimplicialTrace

/-!
# Contiguity on reduced simplicial homology

Contiguous maps of a finite complex induce the same map on reduced homology, as in the remark
after Corollary 5 of arXiv:2409.05241. Change one vertex at a time. At each step the difference
of the two images of a cycle bounds its cone with vertex the changed image.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {α β : Type*} [LinearOrder α] [LinearOrder β] (R : Type*) [CommRing R]
  {S : Set (Finset α)} {T : Set (Finset β)} {f g : α → β}

private theorem supp_oriented {l : List β} (hl : l.toFinset ∈ T) :
    supp R T l.length (oriented R l) := by
  by_cases h : l.Nodup
  · rw [oriented_eq_smul]
    exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported R _
      ⟨hl, List.toFinset_card_of_nodup h⟩)
  · rw [oriented_of_not_nodup R h]
    exact Submodule.zero_mem _

private theorem supp_cone_sub (x : α) (h : ∀ y, y ≠ x → f y = g y)
    (hfg : ∀ s ∈ S, ∀ t ⊆ s.image f ∪ s.image g, t ∈ T) {m : ℕ} {c : Finset α →₀ R}
    (hc : supp R S m c) :
    supp R T (m + 1) (cone R (g x) (chainMap R f c - chainMap R g c)) := by
  suffices hle : supported R R (faces S m) ≤
      (supported R R (faces T (m + 1))).comap
        ((cone R (g x)).comp (chainMap R f - chainMap R g)) from hle hc
  rw [supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨s, ⟨hs, hm⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.sub_apply,
    chainMap_single, chainMap_single, one_smul, one_smul]
  by_cases hx : x ∈ s
  · have hmem (k : α → β) (hk : s.image k ⊆ s.image f ∪ s.image g) :
        supp R T (m + 1) (cone R (g x) (oriented R ((s.sort (· ≤ ·)).map k))) := by
      have hi : insert (g x) (s.image k) ∈ T :=
        hfg s hs _ (insert_subset (mem_union_right _ (mem_image_of_mem g hx)) hk)
      have he : ((s.sort (· ≤ ·)).map k).toFinset = s.image k := by ext; simp
      have h₁ : (g x :: (s.sort (· ≤ ·)).map k).toFinset ∈ T := by
        rwa [List.toFinset_cons, he]
      simpa only [List.length_cons, List.length_map, length_sort, hm, oriented_cons] using
        supp_oriented R h₁
    rw [map_sub]
    exact Submodule.sub_mem _ (hmem f subset_union_left) (hmem g subset_union_right)
  · have he : (s.sort (· ≤ ·)).map f = (s.sort (· ≤ ·)).map g :=
      List.map_congr_left fun y hy => h y fun hxy => hx (hxy ▸ (mem_sort _).1 hy)
    rw [he, sub_self, map_zero]
    exact Submodule.zero_mem _

private theorem simplicialMap_eq_one (x : α) (h : ∀ y, y ≠ x → f y = g y)
    (hf : ∀ s ∈ S, s.image f ∈ T) (hg : ∀ s ∈ S, s.image g ∈ T)
    (hfg : ∀ s ∈ S, ∀ t ⊆ s.image f ∪ s.image g, t ∈ T) (p : ℕ) :
    RedHom.simplicialMap R hf p = RedHom.simplicialMap R hg p := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨z, rfl⟩ := homClass_surjective p a
  rw [RedHom.simplicialMap_homClass, RedHom.simplicialMap_homClass, homClass_eq_iff]
  obtain ⟨hz, hb⟩ := mem_cycles.1 z.2
  refine ⟨_, supp_cone_sub R x h hfg hz, ?_⟩
  rw [bd_cone_eq, map_sub, bd_chainMap_of_map, bd_chainMap_of_map, hb, map_zero, map_zero,
    sub_zero, map_zero, sub_zero]

/-- Contiguous maps out of a finite simplicial complex induce the same map on reduced homology.
The condition includes all subsets of the union, so it also applies to augmented face sets.
See the remark after Corollary 5 of arXiv:2409.05241. -/
theorem RedHom.simplicialMap_eq_of_contiguous [Finite α]
    (hf : ∀ s ∈ S, s.image f ∈ T) (hg : ∀ s ∈ S, s.image g ∈ T)
    (hfg : ∀ s ∈ S, ∀ t ⊆ s.image f ∪ s.image g, t ∈ T) (p : ℕ) :
    RedHom.simplicialMap R hf p = RedHom.simplicialMap R hg p := by
  let := Fintype.ofFinite α
  let u (A : Finset α) (x : α) := if x ∈ A then g x else f x
  have hu (A : Finset α) (s : Finset α) : s.image (u A) ⊆ s.image f ∪ s.image g := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    by_cases ha : x ∈ A
    · rw [show u A x = g x from ite_eq_left ha]
      exact mem_union_right _ (mem_image_of_mem _ hx)
    · rw [show u A x = f x from ite_eq_right ha]
      exact mem_union_left _ (mem_image_of_mem _ hx)
  have hm (A : Finset α) : ∀ s ∈ S, s.image (u A) ∈ T := fun s hs => hfg s hs _ (hu A s)
  have hall (A : Finset α) : RedHom.simplicialMap R hf p =
      RedHom.simplicialMap R (hm A) p := by
    induction A using Finset.induction_on with
    | empty => simp [u]
    | @insert x A _ ih =>
      refine ih.trans (simplicialMap_eq_one R x (fun y hy => ?_) _ _ ?_ p)
      · simp [u, hy]
      · exact fun s hs t ht => hfg s hs t (ht.trans (union_subset (hu A s) (hu _ s)))
  simpa [u] using hall univ

end TopComb.SetChain
