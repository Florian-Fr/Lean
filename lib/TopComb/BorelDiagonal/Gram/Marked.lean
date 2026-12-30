module

public import TopComb.BorelDiagonal.Gram.Clique

/-!
# Anchored parity with a marked vertex

In the anchored parity of the complete `k`-skeleton on `2k + 3` vertices, each anchored pair `s, t`
partitions the vertices other than the anchor `v`. For a symmetric evaluation the orientation
weights can be replaced by the condition that a fixed vertex `b ≠ v` lies in `s`
(`TopComb.BorelDiagonal.Gram.anchored_marked_sum`,
`TopComb.BorelDiagonal.Gram.marked_partition_sum`). Hence:

*  `TopComb.BorelDiagonal.Gram.complete_marked_C2`: for a map as in
  `TopComb.BorelDiagonal.Gram.complete_skeleton_C2`, the sum over the `(k + 1)`-sets `s` with
  `b ∈ s` and `v ∉ s` of the evaluation of `u 0` on the images of `∂(v * s)` and of `∂(v * s')`,
  where `s'` is the complement of `s` and `v`, is `1`.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Disjoint pairs of faces avoiding the anchor `v`. -/
abbrev anchoredPairs (v : V) (_k : ℕ) (s t : Finset V) : Prop :=
 Disjoint s t ∧ v∉s∪t

theorem anchored_union (v : V) (k : ℕ) (hV : Fintype.card V=2*k+3)
 {s t : Finset V} (hs : s.card=k+1) (ht : t.card=k+1) (hd : anchoredPairs v k s t) :
 s∪t=univ.erase v := by
 apply eq_of_subset_of_card_le
 · intro x hx; exact mem_erase.mpr ⟨fun h=>hd.2 (h ▸ hx),mem_univ _⟩
 · rw [card_erase_of_mem (mem_univ _),card_univ,hV,card_union_of_disjoint hd.1,hs,ht]; omega

theorem anchored_marked_sum (v b : V) (k : ℕ) (hV : Fintype.card V=2*k+3) (hbv : b≠v)
 (f : Cochain V)
 (hsym : ∀ s t, s.card=k+1→t.card=k+1→anchoredPairs v k s t→f s t=f t s) :
 (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),
     if anchoredPairs v k s t then orientation s t*f s t else 0)=
 (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),
     if anchoredPairs v k s t ∧ b∈s then f s t else 0) := by
 have hsplit : (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),
     if anchoredPairs v k s t then orientation s t*f s t else 0)=
   (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),
     if anchoredPairs v k s t ∧ b∈s then orientation s t*f s t else 0)+
   ∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),
     if anchoredPairs v k s t ∧ b∈t then orientation s t*f s t else 0 := by
   rw [←sum_add_distrib]
   apply sum_congr rfl
   intro s hs
   rw [←sum_add_distrib]
   apply sum_congr rfl
   intro t ht
   by_cases hd : anchoredPairs v k s t
   · have hu := anchored_union v k hV ((mem_fixedSize _ _).mp hs) ((mem_fixedSize _ _).mp ht) hd
     have hbu : b∈s∪t := hu.symm ▸ mem_erase.mpr ⟨hbv,mem_univ _⟩
     rcases mem_union.mp hbu with hbs|hbt
     · have hn : b∉t := fun h=>disjoint_left.mp hd.1 hbs h
       simp [hbs,hn]
     · have hn : b∉s := fun h=>disjoint_left.mp hd.1 h hbt
       simp [hbt,hn]
   · simp [hd]
 rw [hsplit]
 conv_lhs => rhs; rw [Finset.sum_comm]
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro s hs
 rw [←sum_add_distrib]
 apply sum_congr rfl
 intro t ht
 have hswap : anchoredPairs v k t s ↔ anchoredPairs v k s t := by
   unfold anchoredPairs
   rw [union_comm,disjoint_comm]
 by_cases hd : anchoredPairs v k s t ∧ b∈s
 · have hd' : anchoredPairs v k t s ∧ b∈s := ⟨hswap.mpr hd.1,hd.2⟩
   rw [ite_eq_left hd,ite_eq_left hd',ite_eq_left hd,←hsym s t ((mem_fixedSize _ _).mp hs)
       ((mem_fixedSize _ _).mp ht) hd.1,←add_mul,orientation_sum s t hd.1.1
       ⟨b,mem_union_left _ hd.2⟩,one_mul]
 · rw [ite_eq_right hd,ite_eq_right (by simpa [hswap] using hd),ite_eq_right hd,zero_add]

/-- The marked orientation can use any distinguished b other than the
anchor, independent of its position in the vertex ordering. -/
theorem marked_partition_sum (v b : V) (k : ℕ) (hV : Fintype.card V=2*k+3)
 (_hbv : b≠v) (f : Cochain V) :
 (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),
     if anchoredPairs v k s t ∧ b∈s then f s t else 0)=
 ∑ s∈(fixedSize (k+1)).filter (fun s=>v∉s ∧ b∈s), f s ((univ.erase v)\s) := by
 rw [sum_filter]
 apply sum_congr rfl
 intro s hs
 have hsc := (mem_fixedSize _ _).mp hs
 by_cases h : v∉s ∧ b∈s
 · rw [ite_eq_left h]
   let t0 := (univ.erase v)\s
   have hsub : s⊆univ.erase v := fun x hx=>mem_erase.mpr ⟨fun he=>h.1 (he ▸ hx),mem_univ _⟩
   have htc : t0.card=k+1 := by
     unfold t0
     rw [card_sdiff_of_subset hsub,card_erase_of_mem (mem_univ _),card_univ,hV,hsc]; omega
   have htd : Disjoint s t0 := by
     apply disjoint_left.mpr
     intro x hx ht
     exact (mem_sdiff.mp ht).2 hx
   have htv : v∉t0 := fun hv=>notMem_erase _ _ (mem_sdiff.mp hv).1
   rw [Finset.sum_eq_single t0]
   · rw [ite_eq_left ⟨⟨htd,by simp [h.1,htv]⟩,h.2⟩]
   · intro t ht hne
     rw [ite_eq_right]
     intro hh
     have hu := anchored_union v k hV hsc ((mem_fixedSize _ _).mp ht) hh.1
     apply hne
     ext x
     constructor
     · intro hx
       exact mem_sdiff.mpr ⟨hu ▸ mem_union_right _ hx,fun hxs=>disjoint_left.mp hh.1.1 hxs hx⟩
     · intro hx
       obtain ⟨hx',hxn⟩ := mem_sdiff.mp hx
       rcases mem_union.mp (hu.symm ▸ hx') with hxs|hxt
       · exact False.elim (hxn hxs)
       · exact hxt
   · exact fun hn=>False.elim (hn ((mem_fixedSize _ _).mpr htc))
 · rw [ite_eq_right h]
   apply sum_eq_zero
   intro t ht
   rw [ite_eq_right]
   intro hh
   exact h ⟨fun hvs=>hh.1.2 (mem_union_left _ hvs),hh.2⟩

variable {W : Type*} [DecidableEq W]
theorem complete_marked_C2 (v b : V) (k : ℕ) (hk : 0<k) (hV : Fintype.card V=2*k+3)
 (hbv : b≠v) {T : Set (Finset W)} (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (skeleton k) a) (hg : GradedMap (skeleton k) T a)
 (hd : DisjointMapOn (skeleton k) a) (hv : AugmentedVertices a)
 {u : ℕ→Cochain W} (hu : PartialLift T (2*k) (2*k) u) (hdiag : DiagonalData T u (2*k)) :
 (∑ s∈(fixedSize (k+1)).filter (fun s=>v∉s ∧ b∈s),
  linEval (u 0) (a (chainBd (e (insert v s)))) (a (chainBd (e (insert v ((univ.erase v)\s))))))=1 :=
      by
 let f : Cochain V := fun s t=>linEval (u 0) (a (chainBd (e (insert v s)))) (a (chainBd (e (insert v
     t))))
 have hsym : ∀ s t, s.card=k+1→t.card=k+1→anchoredPairs v k s t→f s t=f t s := by
   intro s t hs ht hd'
   have hvs : v∉s := fun h=>hd'.2 (mem_union_left _ h)
   have hvt : v∉t := fun h=>hd'.2 (mem_union_right _ h)
   have h1 := map_actual_cycle hg ha ⟨coneProjection v k (e s),coneProjection_top_cycle v k hk s hs⟩
   have h2 := map_actual_cycle hg ha ⟨coneProjection v k (e t),coneProjection_top_cycle v k hk t ht⟩
   change a (coneProjection v k (e s))∈cycles T k at h1
   rw [projection_top_anchor_boundary v k hk s hs hvs] at h1
   change a (coneProjection v k (e t))∈cycles T k at h2
   rw [projection_top_anchor_boundary v k hk t ht hvt] at h2
   exact pairing_cycles_symm hdiag hk ⟨_,h1⟩ ⟨_,h2⟩
 have he := complete_skeleton_C2 v k hk hV ha hg hd hv hu hdiag
 unfold anchoredParity at he
 change (∑ s∈fixedSize (k+1),∑ t∈fixedSize (k+1),
     if anchoredPairs v k s t then orientation s t*f s t else 0)=1 at he
 rw [anchored_marked_sum v b k hV hbv f hsym,marked_partition_sum v b k hV hbv f] at he
 exact he

end TopComb.BorelDiagonal.Gram
