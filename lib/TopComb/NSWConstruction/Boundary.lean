module

public import TopComb.NSWConstruction.Main
public import TopComb.Combinatorics.Pseudomanifold.Subdivision

/-!
# The last cone is on the boundary of the modified ball

The antistar of the closing vertex consists of the triangulated blocks.
The antistar theorem identifies its boundary with the link of the vertex.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex
open TopComb.NSWSpheres TopComb.NSWSpheres.Tile

namespace TopComb.NSWConstruction

variable {d : ℕ} {n : ℤ} {c : Cell d → Prop}

/-- Modified ball before the final cone is attached. -/
def modified (n : ℤ) (c : Cell d → Prop) := generated (fun F => F.Valid n c)

theorem closing_vertex (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    {ap (-1)} ∈ sphere n c := by
  let x : Cell d := fun _ => 0
  have hb : Box n x := by intro i; simp [x, hn.le]
  have hi : Inside n x := hb.block (by simp [x, total]; nlinarith)
  let i : Fin d := ⟨0, by omega⟩
  have hr : Rim n x i true := .inl ⟨hi, by simp [x, End]⟩
  exact generated_iff.mpr
    ⟨singleton_nonempty _, _, .inr hr.cap, singleton_subset_iff.mpr (mem_insert_self _ _)⟩

/-- The antistar of the closing vertex. -/
theorem modified_eq (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    modified n c = deletion (sphere n c) {ap (-1)} := by
  have hs := (NSWSpheres.shellable_sphere hn hd c).2
  rw [show 2*d-1 = 2*d-2+1 by omega] at hs
  have hb := Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion hs
    (closing_vertex hn hd c)
  apply le_antisymm
  · intro T ht
    obtain ⟨hne,F,hF,hT⟩ := generated_iff.mp ht
    change T ∈ deletion (sphere n c) {ap (-1)}
    rw [mem_deletion, singleton_subset_iff]
    refine ⟨generated_iff.mpr ⟨hne,F,.inl hF,hT⟩,fun ha => ?_⟩
    have hp := (hF.ap_mem (hT ha)).band.1
    omega
  · intro T ht
    obtain ⟨U,hu,htu,hc⟩ := hb.isPure.exists_coface ht
    rw [mem_deletion, singleton_subset_iff] at hu
    obtain ⟨_,F,hF,hsub⟩ := generated_iff.mp hu.1
    have he := eq_of_subset_of_card_le hsub (show F.face.card ≤ U.card by rw [F.card]; omega)
    have hvalid : F.Valid n c := by
      rcases hF with hv | ⟨x,i,b,rfl,_⟩
      · exact hv
      exact (hu.2 (he.symm ▸ (show ap (-1) ∈ (side x i b (-1)).face from
        mem_insert_self _ _))).elim
    exact generated_iff.mpr ⟨(deletion (sphere n c) {ap (-1)}).isRelLowerSet_faces ht |>.1,
      F,hvalid,htu.trans hsub⟩

/-- The modified blocks give a shellable PL ball whose boundary is the link
of the closing vertex. -/
theorem ball_boundary (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    (modified n c).IsShellable (2*d-1) ∧ (modified n c).IsCombinatorialBall (2*d-1) ∧
      (modified n c).pseudomanifoldBoundary (2*d-1) = link (sphere n c) {ap (-1)} := by
  refine ⟨ball_shellable (by omega) n c,?_⟩
  have hs := (NSWSpheres.shellable_sphere hn hd c).2
  have hv := closing_vertex hn hd c
  rw [modified_eq hn hd]
  rw [show 2*d-1 = 2*d-2+1 by omega] at hs ⊢
  exact ⟨Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion hs hv,
    Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion hs hv⟩

theorem by_cone {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : {v} ∈ K) : K = deletion K {v} ⊔ disjJoin (link K {v}) (point v) := by
  apply le_antisymm
  · intro T ht
    change T ∈ deletion K {v} ⊔ disjJoin (link K {v}) (point v)
    rw [mem_sup, mem_deletion, singleton_subset_iff, mem_disjJoin_iff, mem_point]
    by_cases hm : v ∈ T
    · right
      by_cases he : T = {v}
      · exact .inr (.inl he)
      have hne := (K.isRelLowerSet_faces ht).1
      have hp : (T.erase v).Nonempty := nonempty_iff_ne_empty.mpr fun h =>
        ((erase_eq_empty_iff T v).mp h).elim hne.ne_empty he
      have hu : T.erase v ∪ {v} = T := (union_singleton _ _).trans (insert_erase hm)
      exact .inr (.inr ⟨_,mem_link.mpr ⟨(K.isRelLowerSet_faces ht).2 (erase_subset v T) hp,
        disjoint_singleton_right.mpr (notMem_erase _ _), hu.symm ▸ ht⟩,_,mem_point.mpr rfl,hu⟩)
    exact .inl ⟨ht,hm⟩
  · intro T ht
    change T ∈ deletion K {v} ⊔ disjJoin (link K {v}) (point v) at ht
    rw [mem_sup, mem_deletion, mem_disjJoin_iff, mem_point] at ht
    rcases ht with h | h | rfl | ⟨R,hr,S,hs,rfl⟩
    · exact h.1
    · exact (mem_link.mp h).1
    · exact hv
    rw [mem_point.mp hs]
    exact (mem_link.mp hr).2.2

/-- The final step of §2.2 as a union with the cone on the boundary. -/
theorem coning (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    construction n c = modified n c ⊔
      disjJoin ((modified n c).pseudomanifoldBoundary (2*d-1)) (point (ap (-1))) := by
  rw [construction_eq, (ball_boundary hn hd c).2.2, modified_eq hn hd]
  exact by_cone (closing_vertex hn hd c)

end TopComb.NSWConstruction
