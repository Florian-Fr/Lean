module

public import TopComb.SphereReconstruction.FirstFacet

/-!
# The complement of a two-dimensional dual face

In a cubic graph with a shellable star system the deletion of a two-dimensional dual face
leaves a connected graph. An edge of the deleted face can be bypassed along the other
two-dimensional face incident to it. See Example 5.3 of arXiv:2401.04220.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V : Type*} [Finite V] {G : SimpleGraph V} {𝒮 : Set (Set V)} {r : V → ℕ}
  {S T : Set V} {x y : V}

theorem Shells.constant_on (hs : Shells G 𝒮 r) (hS : S ∈ 𝒮) (P : V → Prop)
    (hp : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u → P v) (hx : x ∈ S) (hy : y ∈ S)
    (hx' : P x) : P y := by
  obtain ⟨t, ht, hm⟩ := S.toFinite.exists_minimalFor r _ ⟨x, hx⟩
  have hmin : ∀ u ∈ S, r t ≤ r u := fun u hu => (le_total _ _).elim id (hm hu)
  have hstep : ∀ u ∈ S ∩ {u | P u}, G.neighborSet u ∩ S ⊆ {u | P u} :=
    fun u hu v hv => hp u hu.1 v hv.2 hv.1 hu.2
  exact hs.closed hS ht hmin (hs.mem_first hS ht hmin ⟨x, hx, hx'⟩ hstep) hstep hy

private theorem two_inter (a : IsStarSystem G 𝒮) (hs : Shells G 𝒮 r)
    (hS : S ∈ regularPart G 𝒮 2) (hT : T ∈ regularPart G 𝒮 2) (hne : S ≠ T)
    (hx : x ∈ S ∩ T) (hy : y ∈ S ∩ T) (hxy : x ≠ y) : S ∩ T = {x, y} := by
  have hi := a.inter S hS.1 T hT.1 ⟨x, hx⟩
  have hle : ∀ v ∈ S ∩ T, (G.neighborSet v ∩ (S ∩ T)).ncard ≤ 1 := by
    intro v hv
    by_contra! hn
    apply hne
    have he₁ : G.neighborSet v ∩ (S ∩ T) = G.neighborSet v ∩ S :=
      eq_of_subset_of_ncard_le (inter_subset_inter_right _ inter_subset_left)
        (by rw [hS.2.2 _ hv.1]; exact hn)
    have he₂ : G.neighborSet v ∩ (S ∩ T) = G.neighborSet v ∩ T :=
      eq_of_subset_of_ncard_le (inter_subset_inter_right _ inter_subset_right)
        (by rw [hT.2.2 _ hv.2]; exact hn)
    exact a.eq_of_frame hS.1 hT.1 hv (he₁.symm.trans he₂)
  obtain ⟨t, ht, hm⟩ := (S ∩ T).toFinite.exists_minimalFor r _ ⟨x, hx⟩
  have hb := pair_subset_of_le_one hs hi hle ht
    (fun _ hu => (le_total _ _).elim id (hm hu))
  have hsub : S ∩ T ⊆ insert t (G.neighborSet t ∩ (S ∩ T)) := by
    intro z hz
    exact (hb hz).imp id fun h => ⟨h, hz⟩
  symm
  refine eq_of_subset_of_ncard_le (insert_subset hx (singleton_subset_iff.mpr hy)) ?_
  rw [ncard_pair hxy]
  exact (ncard_le_ncard hsub).trans ((ncard_insert_le _ _).trans (Nat.succ_le_succ (hle _ ht)))

private theorem bypass (a : IsStarSystem G 𝒮) (hs : Shells G 𝒮 r)
    (hS : S ∈ regularPart G 𝒮 2)
    (P : V → Prop) (hp : ∀ u ∉ S, ∀ v ∉ S, G.Adj u v → P u → P v)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y)
    {u : V} (hu : u ∉ S) (hxu : G.Adj x u) (hpu : P u) :
    ∃ v ∉ S, G.Adj y v ∧ P v := by
  classical
  have huy : u ≠ y := fun h => hu (h.symm ▸ hy)
  obtain ⟨T, hT, hxt, he⟩ := a.frame x {u, y}
    (insert_subset hxu (singleton_subset_iff.mpr hxy))
  have htr : T ∈ regularPart G 𝒮 2 :=
    ⟨hT, ⟨x, hxt⟩, fun z hz => by rw [a.regular _ hT z hz x hxt, he, ncard_pair huy]⟩
  have hut := (he.symm.trans_subset inter_subset_right) (mem_insert u _)
  have hyt := (he.symm.trans_subset inter_subset_right) (show y ∈ ({u, y} : Set V) from .inr rfl)
  have hi := two_inter a hs hS htr (fun he' => hu (he' ▸ hut)) ⟨hx, hxt⟩ ⟨hy, hyt⟩ hxy.ne
  let C := insert x {z ∈ T | z ∉ S ∧ P z}
  have hct : C ⊆ T := insert_subset hxt fun _ h => h.1
  have hc : G.neighborSet x ∩ C = {u} := by
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxu, .inr ⟨hut, hu, hpu⟩⟩)
    rintro w ⟨hw, hw'⟩
    have hwu := (Set.ext_iff.mp he w).mp ⟨hw, hct hw'⟩
    rcases (mem_insert_iff.mp hwu) with he' | he'
    · exact mem_singleton_iff.mpr he'
    obtain rfl := mem_singleton_iff.mp he'
    exact (hw'.elim (fun h => hxy.ne h.symm) (fun h => h.2.1 hy)).elim
  obtain ⟨v, hv, hvx, ho⟩ := odd_neighbor (G := G) (C := C) (t := x) (mem_insert _ _)
    (by rw [hc, ncard_singleton])
  obtain ⟨hvt, hv', hpv⟩ := (mem_insert_iff.mp hv).resolve_left hvx
  refine ⟨v, hv', ?_, hpv⟩
  by_contra hn
  have hvn : G.neighborSet v ∩ T ⊆ C := by
    rintro w ⟨hvw, hwt⟩
    by_cases hw : w ∈ S
    · have hw' := (Set.ext_iff.mp hi w).mp ⟨hw, hwt⟩
      exact .inl (hw'.resolve_right (fun h =>
        hn ((mem_singleton_iff.mp h) ▸ (show G.Adj v w from hvw).symm)))
    exact .inr ⟨hwt, hw, hp v hv' w hw hvw hpv⟩
  have he' : G.neighborSet v ∩ C = G.neighborSet v ∩ T :=
    (inter_subset_inter_right _ hct).antisymm (subset_inter inter_subset_left hvn)
  rw [he', htr.2.2 v hvt] at ho
  exact (by decide : ¬ Odd 2) ho

/-- In a cubic facet-ridge graph every two-dimensional dual face is nonseparating.
A predicate preserved by edges outside the face is constant there. -/
theorem IsStarSystem.constant_off_cycle (a : IsStarSystem G 𝒮) (hs : Shells G 𝒮 r)
    (hall : univ ∈ 𝒮) (hc : ∀ v, (G.neighborSet v).ncard = 3)
    (hS : S ∈ regularPart G 𝒮 2)
    (P : V → Prop) (hp : ∀ u ∉ S, ∀ v ∉ S, G.Adj u v → P u → P v)
    (hx : x ∉ S) (hy : y ∉ S) (hx' : P x) : P y := by
  classical
  let Q := fun v => if v ∈ S then ∃ w ∉ S, G.Adj v w ∧ P w else P v
  have hstep : ∀ u ∈ (univ : Set V), ∀ v ∈ (univ : Set V), G.Adj u v → Q u → Q v := by
    intro u _ v _ huv hu
    by_cases hus : u ∈ S
    · obtain ⟨w, hw, huw, hpw⟩ := (ite_eq_left hus).mp hu
      by_cases hvs : v ∈ S
      · exact (ite_eq_left hvs).mpr (bypass a hs hS P hp hus hvs huv hw huw hpw)
      have hn : (G.neighborSet u \ S).ncard = 1 := by
        have he : G.neighborSet u \ S = G.neighborSet u \ (G.neighborSet u ∩ S) := by
          ext z
          simp only [mem_sdiff, mem_inter_iff]
          tauto
        rw [he, ncard_sdiff inter_subset_left, hc, hS.2.2 u hus]
      have hEq : v = w := (ncard_le_one_iff (toFinite _)).mp hn.le ⟨huv, hvs⟩ ⟨huw, hw⟩
      exact (ite_eq_right hvs).mpr (hEq.symm ▸ hpw)
    · have hpu : P u := (ite_eq_right hus).mp hu
      by_cases hvs : v ∈ S
      · exact (ite_eq_left hvs).mpr ⟨u, hus, huv.symm, hpu⟩
      exact (ite_eq_right hvs).mpr (hp u hus v hvs huv hpu)
  exact (ite_eq_right hy).mp (hs.constant_on hall Q hstep (mem_univ x) (mem_univ y)
    ((ite_eq_right hx).mpr hx'))

end TopComb.SphereReconstruction
