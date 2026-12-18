module

public import TopComb.Dimension.Covering
public import TopComb.Dimension.Iteration
public import TopComb.Dimension.PaperLib
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ShrinkingLemma

/-!
# Locally finite shrinkings of order at most `n + 1`

`TopComb.CoveringDimLE.exists_locallyFinite_shrinking`: on a paracompact Hausdorff space `X`
with `dim X ≤ n`, every open cover `U : ι → Set X`, for any index type `ι`, has a locally finite
open shrinking `W` (`W i ⊆ U i`, same index type) in which every point lies in at most `n + 1`
members. `TopComb.HasCoveringDimLE.exists_locallyFinite_shrinking` is the same statement for the
vendored PaperLib form `HasCoveringDimLE` of the dimension bound.

The proof is the sum theorem for locally finite closed covers: a locally finite open shrinking `V`
of `U` exists by paracompactness; a locally finite closed cover `C` of `X` in which every member
meets finitely many `V i` is shrunk step by step along a well-order
(`TopComb.exists_shrinking_of_locallyFinite_steps`), the step on `C t` being the relative
shrinking `TopComb.CoveringDimLE.exists_shrinking_on`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- **Locally finite shrinkings of order at most `n + 1`.** On a paracompact Hausdorff space of
covering dimension at most `n`, every open cover `U` has a locally finite open shrinking `W`
(`W i ⊆ U i`, with the same index type) covering the space in which every point lies in at most
`n + 1` members. -/
theorem CoveringDimLE.exists_locallyFinite_shrinking [ParacompactSpace X] [T2Space X]
    (hdim : CoveringDimLE X n) {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ LocallyFinite W ∧
      ⋃ i, W i = univ ∧ ∀ x, {i | x ∈ W i}.encard ≤ n + 1 := by
  -- a locally finite open shrinking `V`
  obtain ⟨V, hVo, hVc, hVlf, hVU⟩ := precise_refinement U hUo hUc
  -- small open sets, each meeting finitely many `V i`
  have hsmall : ∀ x, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ {i | (V i ∩ N).Nonempty}.Finite := by
    intro x
    obtain ⟨N, hN, hfin⟩ := hVlf x
    obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
    exact ⟨N', hN'o, hxN', hfin.subset fun i ⟨z, hz, hzN⟩ => ⟨z, hz, hN'N hzN⟩⟩
  choose N hNo hxN hNfin using hsmall
  obtain ⟨v, hvo, hvc, hvlf, hvN⟩ := precise_refinement N hNo
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxN x⟩)
  -- a locally finite closed cover `C` with `C t ⊆ N t`
  obtain ⟨C, hCc, hCcl, hCv⟩ := exists_subset_iUnion_closed_subset isClosed_univ hvo
    (fun x _ => hvlf.point_finite x) (by rw [hvc])
  have hClf : LocallyFinite C := hvlf.subset hCv
  have hCcov : ⋃ t, C t = univ := univ_subset_iff.1 hCc
  obtain ⟨W, hWo, hWV, -, hWc, hWord⟩ := exists_shrinking_of_locallyFinite_steps V hVo hVc C hClf
    hCcov (fun _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    trivial (n + 1) (fun t V' hV'o hV'V _ hV'c => by
      obtain ⟨W', hW'o, hW'V', hCW', hW'ord⟩ := hdim.exists_shrinking_on (hCcl t) V' hV'o hV'c
        ((hNfin t).subset fun i ⟨z, hz, hzC⟩ => ⟨z, hV'V i hz, hvN t (hCv t hzC)⟩)
      refine ⟨fun i => C t \ W' i, fun i => (hCcl t).sdiff (hW'o i), fun i => sdiff_subset,
        fun _ => trivial, eq_univ_of_forall fun x => ?_, fun x hx => ?_⟩
      · by_cases hx : x ∈ C t
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hCW' hx)
          exact mem_iUnion.2 ⟨i, hW'V' i hi, fun h => h.2 hi⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hV'c ▸ mem_univ x)
          exact mem_iUnion.2 ⟨i, hi, fun h => hx h.1⟩
      · refine (encard_le_encard fun i hi => ?_).trans (hW'ord x hx)
        by_contra hni
        exact hi.2 ⟨hx, hni⟩)
  exact ⟨W, hWo, fun i => (hWV i).trans (hVU i), hVlf.subset hWV, hWc, hWord⟩

/-- **Locally finite shrinkings of order at most `n + 1`**, for the PaperLib form
`HasCoveringDimLE X n` of the dimension bound. See
`TopComb.CoveringDimLE.exists_locallyFinite_shrinking`. -/
theorem HasCoveringDimLE.exists_locallyFinite_shrinking [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X n) {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ LocallyFinite W ∧
      ⋃ i, W i = univ ∧ ∀ x, {i | x ∈ W i}.encard ≤ n + 1 :=
  (coveringDimLE_iff_hasCoveringDimLE.2 hdim).exists_locallyFinite_shrinking U hUo hUc

end TopComb
