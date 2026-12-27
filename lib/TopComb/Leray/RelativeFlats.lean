module

public import TopComb.Leray.MatroidHall
public import TopComb.MatroidGeometry.FlatLattice

/-!
# Families of complexes indexed by the flats of a matroid

Let `M` be a matroid of positive rank on a finite set `E`, and let `Z_F` be a complex for every flat
`F ≠ E`. Suppose that `Z_F ∪ Z_G = Z_{F ∩ G}` for all `F` and `G`, and that the empty set is the
only common face of all these complexes. Then some `Z_F` has nonzero reduced homology in some degree
at most `r(M) - r(F) - 2` (`TopComb.Leray.exists_not_acyc_of_union_eq_inter`).

The proof compares the full simplex on the vertices of the complexes with the order complex of the
poset of the flats `F ≠ E`, which is a cone with apex the smallest flat. For every nonempty set `s`
of vertices there is a smallest flat `F_s` with `s ∉ Z_{F_s}`. The sets `F_t` for `∅ ≠ t ⊆ s` give
acyclic carriers for a chain map from the simplex to the order complex. If the homology of every
`Z_F` vanished in the degrees in question, there would be a chain map in the other direction that
sends a chain of flats with smallest element `F` to a chain of `Z_F`. The composition would be
homotopic to a constant map, so some nonempty `s` would occur in its own image; but then
`s ∈ Z_{F_t}` for a nonempty subset `t` of `s`.

## References

* G. Kalai, R. Meshulam, *Relative Leray numbers via spectral sequences*, arXiv:2002.06630.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α β : Type*}

/-- Let `Z F` be a family of complexes, indexed by the flats `F ≠ E` of a matroid on a finite set,
with `Z F ∪ Z G = Z (F ∩ G)`. If `s` is not a common face of these complexes, then there is a
smallest flat `F` with `s ∉ Z F`. -/
theorem exists_least_isFlat_notMem [Finite α] (M : Matroid α) {Z : Set α → Set (Finset β)}
    (hZ : ∀ F G, M.IsFlat F → F ≠ M.E → M.IsFlat G → G ≠ M.E → Z F ∪ Z G = Z (F ∩ G))
    {s : Finset β} (hs : ∃ F, M.IsFlat F ∧ F ≠ M.E ∧ s ∉ Z F) :
    ∃ F, M.IsFlat F ∧ F ≠ M.E ∧ s ∉ Z F ∧
      ∀ G, M.IsFlat G → G ≠ M.E → s ∉ Z G → F ⊆ G := by
  obtain ⟨F, ⟨hF, hFE, hsF⟩, hmin⟩ :=
    (Set.toFinite {F : Set α | M.IsFlat F ∧ F ≠ M.E ∧ s ∉ Z F}).exists_minimal hs
  refine ⟨F, hF, hFE, hsF, fun G hG hGE hsG => ?_⟩
  have h1 : F ∩ G ≠ M.E := fun h => hFE (hF.subset_ground.antisymm (h ▸ Set.inter_subset_left))
  have h2 : s ∉ Z (F ∩ G) := by
    rw [← hZ F G hF hFE hG hGE]
    exact fun h => h.elim hsF hsG
  exact (hmin ⟨MatroidGeometry.isFlat_inter hF hG, h1, h2⟩ Set.inter_subset_left).trans
    Set.inter_subset_right

variable [LinearOrder β] (R : Type*) [CommRing R]

/-- **Empty intersections and nonzero homology** (Corollary 3.3 of arXiv:2002.06630, with a bound
for the degree). Let `M` be a matroid of positive rank on a finite set `E`, and for every flat
`F ≠ E` let `Z F` be a complex on a finite set of vertices, with `Z F ∪ Z G = Z (F ∩ G)`. Suppose
that the empty set is the only common face of all `Z F`. Then there are a flat `F ≠ E` and a number
`p` with `p + 1 + r(F) ≤ r(M)` such that `Z F` has a cycle with `p` vertices that does not bound;
that is, `H̃ₚ₋₁(Z F)` with coefficients in a nonzero ring is not zero. -/
theorem exists_not_acyc_of_union_eq_inter [Finite α] [Finite β] [Nontrivial R] (M : Matroid α)
    (hM : 0 < M.eRank) {Z : Set α → Set (Finset β)}
    (hlow : ∀ F, M.IsFlat F → F ≠ M.E → IsLowerSet (Z F))
    (hZ : ∀ F G, M.IsFlat F → F ≠ M.E → M.IsFlat G → G ≠ M.E → Z F ∪ Z G = Z (F ∩ G))
    (hinter : ∀ s, (∀ F, M.IsFlat F → F ≠ M.E → s ∈ Z F) ↔ s = ∅) :
    ∃ F, M.IsFlat F ∧ F ≠ M.E ∧ ∃ p : ℕ, (p : ℕ∞) + 1 + M.eRk F ≤ M.eRank ∧
      ¬ Acyc R (Z F) p := by
  classical
  have := Fintype.ofFinite β
  by_contra hcon
  push Not at hcon
  -- the complexes decrease with the flat
  have hanti : ∀ F G, M.IsFlat F → F ≠ M.E → M.IsFlat G → G ≠ M.E → F ⊆ G → Z G ⊆ Z F := by
    intro F G hF hFE hG hGE hFG
    have h1 := hZ F G hF hFE hG hGE
    rw [Set.inter_eq_self_of_subset_left hFG] at h1
    exact Set.union_eq_left.1 h1
  -- the smallest flat whose complex does not contain a given nonempty set
  have hleast : ∀ s : Finset β, ∃ F, s.Nonempty → M.IsFlat F ∧ F ≠ M.E ∧ s ∉ Z F ∧
      ∀ G, M.IsFlat G → G ≠ M.E → s ∉ Z G → F ⊆ G := by
    intro s
    by_cases hs : s.Nonempty
    · have h1 : ∃ F, M.IsFlat F ∧ F ≠ M.E ∧ s ∉ Z F := by
        by_contra h2
        push Not at h2
        exact hs.ne_empty ((hinter s).1 h2)
      obtain ⟨F, hF⟩ := exists_least_isFlat_notMem M hZ h1
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => absurd h hs⟩
  choose L hL using hleast
  have hLanti : ∀ s t : Finset β, t.Nonempty → t ⊆ s → L s ⊆ L t := fun s t ht hts => by
    obtain ⟨h1, h2, h3, -⟩ := hL t ht
    exact (hL s (ht.mono hts)).2.2.2 _ h1 h2 fun h => h3 (hlow _ h1 h2 hts h)
  -- the smallest flat is not the ground set
  have hcl : M.closure ∅ ≠ M.E := fun h => by
    rw [← M.eRk_ground, ← h, M.eRk_closure_eq, M.eRk_empty] at hM
    exact lt_irrefl _ hM
  -- the order complex of the poset of flats different from the ground set
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set α)
  let F : Fin N → Set α := e.symm
  have hFinj : Function.Injective F := e.symm.injective
  let Q : Set (Finset (Fin N)) := {c | (∀ i ∈ c, M.IsFlat (F i) ∧ F i ≠ M.E) ∧
    ∀ i ∈ c, ∀ j ∈ c, F i ⊆ F j ∨ F j ⊆ F i}
  have hQ : IsLowerSet Q := fun c c' hcc' hc =>
    ⟨fun i hi => hc.1 i (hcc' hi), fun i hi j hj => hc.2 i (hcc' hi) j (hcc' hj)⟩
  have hFe : ∀ X, F (e X) = X := fun X => e.symm_apply_apply X
  have hinsQ : ∀ X, M.IsFlat X → X ≠ M.E → ∀ c ∈ Q, (∀ i ∈ c, X ⊆ F i) → insert (e X) c ∈ Q := by
    intro X hX hXE c hc hcX
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · rw [hFe]; exact ⟨hX, hXE⟩
      · exact hc.1 i hi
    · rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
      · exact .inl subset_rfl
      · rw [hFe]; exact .inl (hcX j hj)
      · rw [hFe]; exact .inr (hcX i hi)
      · exact hc.2 i hi j hj
  -- the chain map from the flats to the complexes
  let T : Finset (Fin N) → Set (Finset β) := fun c => {s | s = ∅ ∨ ∃ i ∈ c, s ∈ Z (F i)}
  obtain ⟨φ, hφ0, hφs, hφb⟩ := exists_chainMap_of_carrier (R := R) hQ (T := T)
    (fun c c' hcc' s hs => hs.imp_right fun ⟨i, hi, hi'⟩ => ⟨i, hcc' hi, hi'⟩) (.inl rfl) (by
      intro c hc hcne
      -- the smallest flat of the chain
      obtain ⟨i₀, hi₀, hmin⟩ : ∃ i₀ ∈ c, ∀ i ∈ c, F i₀ ⊆ F i := by
        obtain ⟨i₀, hi₀, hmin⟩ := c.exists_minimalFor F hcne
        exact ⟨i₀, hi₀, fun i hi => (hc.2 i₀ hi₀ i hi).elim id fun h' => hmin hi h'⟩
      obtain ⟨h1, h2⟩ := hc.1 i₀ hi₀
      have h3 : T c = Z (F i₀) := by
        ext s
        refine ⟨?_, fun h => .inr ⟨i₀, hi₀, h⟩⟩
        rintro (rfl | ⟨i, hi, hi'⟩)
        · exact (hinter ∅).2 rfl _ h1 h2
        · exact hanti _ _ h1 h2 (hc.1 i hi).1 (hc.1 i hi).2 (hmin i hi) hi'
      rw [h3]
      refine hcon _ h1 h2 _ ?_
      have h4 := card_add_eRk_le hFinj.injOn hc.1 hc.2 hi₀ hmin
      have h5 : #c - 1 + 1 = #c := Nat.sub_add_cancel hcne.card_pos
      rwa [← Nat.cast_add_one, h5])
  -- the chain map from the full simplex to the flats
  let T' : Finset β → Set (Finset (Fin N)) := fun s =>
    {c | c ∈ Q ∧ ∀ i ∈ c, ∃ t ⊆ s, t.Nonempty ∧ F i = L t}
  obtain ⟨ψ, hψ0, hψs, hψb⟩ := exists_chainMap_of_carrier (R := R)
    (isLowerSet_univ (α := Finset β)) (T := T')
    (fun s t hts c hc => ⟨hc.1, fun i hi =>
      let ⟨B, hB, hB'⟩ := hc.2 i hi; ⟨B, hB.trans hts, hB'⟩⟩)
    ⟨⟨by simp, by simp⟩, by simp⟩ (by
      intro s _ hsne
      obtain ⟨h1, h2, -, -⟩ := hL s hsne
      refine acyc_of_cone R (S := T' s) (v := e (L s)) (fun c hc => ⟨?_, ?_⟩) _
      · refine hinsQ _ h1 h2 c hc.1 fun i hi => ?_
        obtain ⟨t, hts, ht, hti⟩ := hc.2 i hi
        rw [hti]
        exact hLanti s t ht hts
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact ⟨s, Subset.refl s, hsne, hFe _⟩
        · exact hc.2 i hi)
  -- a set that occurs in its own image
  obtain ⟨s, hs, hsne, hne'⟩ := exists_apply_ne_zero_of_cone (R := R)
    (isLowerSet_univ (α := Finset β)) Set.univ_nonempty (Q := Q) (v := e (M.closure ∅))
    (fun c hc => hinsQ _ (M.isFlat_closure ∅) hcl c hc fun i hi =>
      (M.closure_subset_closure (Set.empty_subset (F i))).trans (hc.1 i hi).1.closure.subset)
    hψ0 hφ0 (fun s hs => supp_mono R (Set.sep_subset _ _) (hψs s hs))
    (fun c hc => supp_mono R (Set.subset_univ _) (hφs c hc)) hψb hφb
  obtain ⟨c, hc, hcs⟩ : ∃ c, ψ (single s 1) c ≠ 0 ∧ φ (single c 1) s ≠ 0 := by
    by_contra h1
    push Not at h1
    apply hne'
    conv_lhs => rw [← Finsupp.sum_single (ψ (single s 1)), Finsupp.sum, map_sum]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    have h2 : single c (ψ (single s 1) c) = ψ (single s 1) c • single c (1 : R) := by simp
    rw [h2, map_smul, Finsupp.smul_apply, h1 c (Finsupp.mem_support_iff.1 hc), smul_zero]
  obtain ⟨h1, -⟩ := (supp_iff R).1 (hψs s hs) c hc
  obtain ⟨h2, -⟩ := (supp_iff R).1 (hφs c h1.1) s hcs
  rcases h2 with rfl | ⟨i, hi, hsi⟩
  · exact not_nonempty_empty hsne
  · obtain ⟨t, hts, ht, hti⟩ := h1.2 i hi
    obtain ⟨h3, h4, h5, -⟩ := hL t ht
    rw [hti] at hsi
    exact h5 (hlow _ h3 h4 hts hsi)

end TopComb.Leray
