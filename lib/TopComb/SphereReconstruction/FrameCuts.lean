module

public import TopComb.SphereReconstruction.Compatible
import Mathlib.Tactic.Tauto

/-!
# Paired cuts for an abstract family of systems

A rank-(d−1) member serves as one vertex label of the second system.
The only facts needed are that it has a unique exterior edge at each
vertex and that it contains a polygon if it contains a polygon frame.
-/

@[expose] public section

noncomputable section

open Set TopComb.Polytopes
open scoped Classical

namespace TopComb.SphereReconstruction

variable {V ι : Type*}

/-- Use the single label `()` precisely on the chosen set of facets. -/
def label (Y : Set V) (v : V) : Finset Unit := if v ∈ Y then {()} else ∅

@[simp] theorem mem_label {Y : Set V} {v : V} : () ∈ label Y v ↔ v ∈ Y := by
  by_cases h : v ∈ Y <;> simp [label,h]

@[simp] theorem label_star (Y : Set V) : star (label Y) {()} = Y := by
  ext v
  simp [mem_star]

variable [Finite V] {G : SimpleGraph V} {F : V → Finset ι} {P : ℕ → Set (Set V)}
  {d : ℕ} {r : V → ℕ} {U T Y S : Set V} {v w u t : V}

/-- On a common polygon the new marking is again a cut. -/
theorem Compatible.cut (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) (hd : 3 ≤ d)
    (hU : U ∈ regularPart G (stars F) 2) (hU' : U ∈ P 2)
    (hY : Y ∈ P (d-1)) (x : ι) : IsCut G U (Mark F (label Y) x ()) := by
  by_cases h : ∃ v ∈ U, ∃ w ∈ U, G.Adj v w ∧ Drops F x v w ∧ Drops (label Y) () v w
  · obtain ⟨v,hv,w,hw,hvw,hx,hy⟩ := h
    have hvY := mem_label.mp hy.1
    have hwY : w ∉ Y := fun hw' => hy.2 (mem_label.mpr hw')
    obtain ⟨u,hu,hne⟩ : ∃ u ∈ G.neighborSet v ∩ U, w ≠ u := by
      by_contra! he
      have hle := (ncard_le_one_iff (toFinite (G.neighborSet v ∩ U))).mpr
        (fun ha hb => (he _ ha).symm.trans (he _ hb))
      rw [hU.2.2 _ hv] at hle
      omega
    have huY := b.other_neighbor a hd hY hvY hvw hwY hu.1 hne
    have fx := a.drops_pair hs hU hv hw hu.2 hvw hu.1 hne hx
    have hk (i : V) (hi : i ∈ U) (hix : x ∈ F i) : i ∈ Y :=
      ((fx i hi).mp hix).elim (fun he => he.symm ▸ hvY) (fun he => he.symm ▸ huY)
    have hdrop (i : V) (hi : i ∈ U) (j : V) (hij : G.Adj i j) (hz : Drops F x i j) :
        Drops (label Y) () i j := by
      have hiY := hk i hi hz.1
      refine ⟨mem_label.mpr hiY,fun hjY => hwY ?_⟩
      apply b.nested le_rfl (by omega) (by omega) hU' hY (v := i) ⟨hi,hiY⟩ _ hw
      rintro z ⟨hiz,hz'⟩
      by_cases hzx : x ∈ F z
      · exact hk z hz' hzx
      have he := a.drops_unique hij hz hiz ⟨hz.1,hzx⟩
      exact he ▸ mem_label.mp hjY
    refine ⟨fun i => x ∈ F i,?_⟩
    intro i hi j hj hij
    have e := hdrop i hi j hij
    have f := hdrop j hj i hij.symm
    unfold Mark
    clear * - e f
    unfold Drops at e f ⊢
    tauto
  · refine ⟨fun _ => False,?_⟩
    intro i hi j hj hij
    refine ⟨fun _ hm => ?_,fun _ => Iff.rfl⟩
    rcases hm with hm | hm
    · exact h ⟨i,hi,j,hj,hij,hm⟩
    · exact h ⟨j,hj,i,hi,hij.symm,hm⟩

/-- A competing polygon with the same two later neighbors must agree. -/
theorem Compatible.match_polygon (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) (ht : Shells G (members d P) r) (hd : 3 ≤ d)
    (hc : ∀ Y ∈ P (d-1), ∀ x, IsCut G S (Mark F (label Y) x ()))
    (hS : ∀ i, r t < r i → i ∈ S) (hU : U ∈ regularPart G (stars F) 2)
    (hu : t ∈ U) (hm : ∀ i ∈ U, r t ≤ r i) : U ∈ P 2 := by
  obtain ⟨T,hT,hk,hf⟩ := b.frame le_rfl (by omega) t _ inter_subset_left (hU.2.2 t hu)
  have hT' : T ∈ members d P := ⟨2,le_rfl,hd,hT⟩
  have hp : Polygon G T := (b.system 2 le_rfl hd).regular T hT
  have hm' (i) (hi : i ∈ T) : r t ≤ r i := by
    apply ht.le_of_sink hT' _ hi
    refine ⟨hk,fun j hj hjt => ?_⟩
    have hj' : j ∈ G.neighborSet t ∩ T := ⟨hjt.1,hj⟩
    rw [hf] at hj'
    exact hjt.2.not_ge (hm j hj'.2)
  have hsub (i) (hi : r t ≤ r i) : i ∈ insert t S := by
    rcases hi.eq_or_lt with h | h
    · exact .inl (hs.1 h).symm
    · exact .inr (hS i h)
  have hcut (Y : Set V) (hy : Y ∈ P (d-1)) (hTY : T ⊆ Y) (x : ι) :
      ∀ z ∈ ({()} : Finset Unit), IsCut G U (Mark F (label Y) x z) := by
    rintro ⟨⟩ _
    apply transfer_cut mark_symm (hc Y hy x) hp hu hk (fun i hi => hsub i (hm i hi))
      (fun i hi => hsub i (hm' i hi)) hf.symm
    refine ⟨fun _ => True,?_⟩
    intro i hi j hj _
    exact ⟨fun _ h => h.elim (fun h' => h'.2.2 (mem_label.mpr (hTY hj)))
      (fun h' => h'.2.2 (mem_label.mpr (hTY hi))),fun _ => Iff.rfl⟩
  let C := {i ∈ T | G.neighborSet i ∩ U ⊆ T}
  have hC : U ⊆ C := by
    apply hs.closed hU.1 hu hm (show t ∈ C from ⟨hk,hf.symm.trans_subset inter_subset_right⟩)
    rintro i ⟨hi,hiC⟩ j ⟨hij,hj⟩
    have hjT := hiC.2 ⟨hij,hj⟩
    refine ⟨hjT,?_⟩
    rintro w ⟨hjw,hw⟩
    by_contra hn
    obtain ⟨Y,hY,hTY,hwY⟩ := b.separate a hd hT hjT hjw hn
    have hf' := a.follow_turn hs hU (hcut Y hY hTY) hi hj hij
    rw [label_star] at hf'
    exact hwY (hf' (hTY hiC.1) (hiC.2.trans hTY) ⟨hjw,hw⟩)
  have hUT : U ⊆ T := fun i hi => (hC hi).1
  have hTU : T ⊆ U := by
    apply ht.closed hT' hk hm' hu
    rintro i ⟨hi,hi'⟩
    have he := eq_of_subset_of_ncard_le (inter_subset_inter_right (G.neighborSet i) hUT)
      (by rw [hU.2.2 i hi',hp i hi])
    exact he.symm.trans_subset inter_subset_right
  exact hTU.antisymm hUT ▸ hT

end TopComb.SphereReconstruction
