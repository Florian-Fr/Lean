module

public import TopComb.Polytopes.FrameSystems

/-!
# Stars and shellings of a facet-ridge graph

Sections 3 and 4 of Y. Yang, *Reconstructing a shellable sphere from its facet-ridge graph*,
arXiv:2401.04220. A star is represented by the set of facets that contain its defining face.
A shelling gives a good orientation by directing edges towards earlier facets. Counting sinks
on stars of each codimension shows that the graph determines the good orientations.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V : Type*}

/-- The stars of faces, including the empty face. A frame at a vertex lies in a unique star
whose neighbors at that vertex are precisely the leaves of the frame. -/
structure IsStarSystem (G : SimpleGraph V) (𝒮 : Set (Set V)) : Prop where
  nonempty : ∀ S ∈ 𝒮, S.Nonempty
  regular : ∀ S ∈ 𝒮, ∀ v ∈ S, ∀ w ∈ S, (G.neighborSet v ∩ S).ncard =
    (G.neighborSet w ∩ S).ncard
  frame : ∀ v, ∀ T ⊆ G.neighborSet v, ∃ S ∈ 𝒮, v ∈ S ∧ G.neighborSet v ∩ S = T
  mono : ∀ S ∈ 𝒮, ∀ U ∈ 𝒮, ∀ v ∈ S ∩ U, G.neighborSet v ∩ S ⊆ U → S ⊆ U
  inter : ∀ S ∈ 𝒮, ∀ U ∈ 𝒮, (S ∩ U).Nonempty → S ∩ U ∈ 𝒮

/-- A good acyclic orientation in the sense of Section 3 of arXiv:2401.04220. -/
def Good (G : SimpleGraph V) (𝒮 : Set (Set V)) (O : V → V → Prop) : Prop :=
  IsAcyclicOrientation G O ∧ ∀ S ∈ 𝒮, ∃! v, IsSink O S v

/-- In the restriction of the order to each star, every facet after the first shares a
ridge with an earlier one. -/
def Shells (G : SimpleGraph V) (𝒮 : Set (Set V)) (r : V → ℕ) : Prop :=
  Function.Injective r ∧ ∀ S ∈ 𝒮, ∀ v ∈ S, ∀ w ∈ S, r w < r v →
    ∃ u ∈ S, G.Adj v u ∧ r u < r v

/-- The edges directed towards earlier facets. -/
def toward (G : SimpleGraph V) (r : V → ℕ) (v w : V) : Prop := G.Adj v w ∧ r w < r v

variable {G : SimpleGraph V} {𝒮 𝒯 : Set (Set V)} {O : V → V → Prop} {r : V → ℕ}

theorem acyclic_toward (G : SimpleGraph V) (hr : Function.Injective r) :
    IsAcyclicOrientation G (toward G r) := by
  refine ⟨fun v w => ⟨fun hvw => ?_, fun h => ?_⟩, fun v hv => ?_⟩
  · exact (hr.ne hvw.ne.symm).lt_or_gt.imp (fun h => ⟨hvw, h⟩) fun h => ⟨hvw.symm, h⟩
  · exact h.elim (fun hvw => hvw.1) fun hwv => hwv.1.symm
  · have hdec : ∀ a b, Relation.TransGen (toward G r) a b → r b < r a := by
      intro a b hab
      induction hab with
      | single h => exact h.2
      | tail _ h ih => exact h.2.trans ih
    exact lt_irrefl _ (hdec v v hv)

theorem Shells.le_of_sink (h : Shells G 𝒮 r) {S : Set V} (hS : S ∈ 𝒮) {v : V}
    (hv : IsSink (toward G r) S v) {w : V} (hw : w ∈ S) : r v ≤ r w := by
  by_contra! hlt
  obtain ⟨u, hu, hvu⟩ := h.2 _ hS v hv.1 w hw hlt
  exact hv.2 u hu hvu

variable [Finite V]

/-- Proposition 3.1 of arXiv:2401.04220. A shelling gives a good acyclic orientation. -/
theorem Shells.good (h : Shells G 𝒮 r) (h𝒮 : IsStarSystem G 𝒮) : Good G 𝒮 (toward G r) := by
  have ha := acyclic_toward G h.1
  refine ⟨ha, fun S hS => ?_⟩
  obtain ⟨x, hx⟩ := h𝒮.nonempty S hS
  obtain ⟨v, hv, -⟩ := ha.exists_isSink hx
  exact ⟨v, hv, fun w hw => h.1 ((h.le_of_sink hS hw hv.1).antisymm (h.le_of_sink hS hv hw.1))⟩

/-- Proposition 3.2 of arXiv:2401.04220. Every order obtained by successive sink deletions
from a good acyclic orientation is a shelling. -/
theorem Good.shells (h : Good G 𝒮 O) (hr : Function.Injective r)
    (hdec : ∀ v w, O v w → r w < r v) : Shells G 𝒮 r := by
  refine ⟨hr, fun S hS v hv w hw hwv => ?_⟩
  by_contra! hn
  have hs : IsSink O S v :=
    ⟨hv, fun u hu hO => hn u hu ((h.1.adj_iff _ _).2 (.inl hO)) |>.not_gt (hdec _ _ hO)⟩
  obtain ⟨x, hx, hwx⟩ := h.1.exists_isSink hw
  have hle : r x ≤ r w := by
    clear hx
    induction hwx with
    | refl => exact le_rfl
    | tail _ h' ih => exact (hdec _ _ h'.1).le.trans ih
  rw [(h.2 S hS).unique hx hs] at hle
  exact hwv.not_ge hle

/-- The regularity and frame assertions of Lemma 4.7 of arXiv:2401.04220, in every
codimension. Compatibility follows from the local inclusion property `IsStarSystem.mono`. -/
theorem IsStarSystem.isFrameSystem (h : IsStarSystem G 𝒮) (k : ℕ) :
    IsFrameSystem G k (regularPart G 𝒮 k) := by
  refine ⟨fun S hS => hS.2.1, fun S hS => hS.2.2, fun v T hT hk => ?_⟩
  obtain ⟨S, hS, hv, hST⟩ := h.frame v T hT
  refine ⟨S, ⟨⟨hS, ⟨v, hv⟩, fun w hw => ?_⟩, insert_subset hv (hST ▸ inter_subset_right)⟩, ?_⟩
  · rw [h.regular S hS w hw v hv, hST, hk]
  rintro U ⟨⟨hU, -, hreg⟩, hsub⟩
  have hu := hsub (mem_insert _ _)
  have hTU := (subset_insert _ _).trans hsub
  have hUT : G.neighborSet v ∩ U = T :=
    (eq_of_subset_of_ncard_le (subset_inter hT hTU) (by rw [hreg v hu, hk]) (toFinite _)).symm
  exact (h.mono U hU S hS v ⟨hu, hv⟩ (by rw [hUT, ← hST]; exact inter_subset_right)).antisymm
    (h.mono S hS U hU v ⟨hv, hu⟩ (by rw [hST]; exact hTU))

omit [Finite V] in
theorem IsStarSystem.mem_regularPart (h : IsStarSystem G 𝒮) {S : Set V} (hS : S ∈ 𝒮) :
    ∃ k, S ∈ regularPart G 𝒮 k := by
  obtain ⟨v, hv⟩ := h.nonempty S hS
  exact ⟨_, hS, ⟨v, hv⟩, fun w hw => h.regular S hS w hw v hv⟩

/-- The star-like property of Lemma 4.7 of arXiv:2401.04220 in the comparison of two
shellable complexes. Every good orientation for either system is good for the other. -/
theorem Good.transfer (h : Good G 𝒮 O) (h𝒮 : IsStarSystem G 𝒮) (h𝒯 : IsStarSystem G 𝒯)
    {P : V → V → Prop} (hP : Good G 𝒯 P) : Good G 𝒯 O := by
  let := Fintype.ofFinite V
  refine ⟨h.1, fun T hT => ?_⟩
  obtain ⟨k, hk⟩ := h𝒯.mem_regularPart hT
  have hS := h𝒮.isFrameSystem k
  have hU := h𝒯.isFrameSystem k
  refine (hU.ncard_eq_frameSum_iff h.1).mp (le_antisymm (hU.ncard_le_frameSum h.1) ?_) T hk
  rw [← (hS.ncard_eq_frameSum_iff h.1).mpr fun S hS' => h.2 S hS'.1,
    (hU.ncard_eq_frameSum_iff hP.1).mpr fun S hU' => hP.2 S hU'.1]
  exact hS.ncard_le_frameSum hP.1

theorem Shells.transfer (h : Shells G 𝒮 r) (h𝒮 : IsStarSystem G 𝒮) (h𝒯 : IsStarSystem G 𝒯)
    {q : V → ℕ} (hq : Shells G 𝒯 q) : Shells G 𝒯 r :=
  ((h.good h𝒮).transfer h𝒮 h𝒯 (hq.good h𝒯)).shells h.1 fun _ _ h' => h'.2

end TopComb.SphereReconstruction
