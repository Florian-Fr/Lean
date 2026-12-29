module

public import Mathlib.Combinatorics.Matroid.Loop
public import TopComb.MatroidGeometry.ModularElimination

/-!
# Modular pairs of circuits of a matroid

Tools for modular pairs of circuits of a matroid, and for circuits that meet a cocircuit in few
elements.

## Main results

* `exists_isCocircuit_of_notMem_closure`: an element outside the closure of `X` is in a cocircuit
  that is disjoint from `X`.
* `eq_of_forall_isModularPairIn`: **circuits through an element are connected by modular pairs.** A
  function of the circuits through `b` in a set `S` that agrees on modular pairs is constant.
* `exists_isBase_inter_eq_singleton`, `exists_isCircuit_inter_eq_pair`: bases that meet a cocircuit
  in one element, and their fundamental circuits.
* `isModularPairIn_of_subset_insert`: two fundamental circuits of a base are a modular pair.
* `exists_isModularPairIn_inter_ssubset`: if a circuit `C` meets a cocircuit `K` in more than two
  elements, then there is a circuit `C'` that forms a modular pair with `C` such that `C' ∩ K` is
  nonempty and a proper subset of `C ∩ K`.

## References

* W. T. Tutte, *A homotopy theorem for matroids, I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
* E. Delucchi, *Modular elimination in matroids and oriented matroids*, European J. Combin. 32
  (2011), 339–343, arXiv:1002.2357.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {α : Type*} {M : Matroid α} {A B C K S I : Set α} {a b c f : α}

/-- An element `f` that is not in the closure of `X` is in a cocircuit that is disjoint from `X`. -/
theorem exists_isCocircuit_of_notMem_closure {X : Set α} (hX : X ⊆ M.E) (hf : f ∈ M.E)
    (hfX : f ∉ M.closure X) : ∃ K, M.IsCocircuit K ∧ f ∈ K ∧ Disjoint X K := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X
  have hfI : f ∉ M.closure I := by rwa [hI.closure_eq_closure]
  have hfI' : f ∉ I := fun h => hfI (M.subset_closure I hI.indep.subset_ground h)
  obtain ⟨B, hB, hIB⟩ := ((hI.indep.notMem_closure_iff_of_notMem hfI').1 hfI).exists_isBase_superset
  have hfB : f ∈ B := hIB (mem_insert f I)
  refine ⟨_, hB.compl_closure_sdiff_singleton_isCocircuit hfB,
    ⟨hf, hB.indep.notMem_closure_sdiff_of_mem hfB⟩, disjoint_left.2 fun x hx h => h.2 ?_⟩
  refine M.closure_subset_closure ?_ (hI.subset_closure hx)
  exact fun y hy => ⟨hIB (mem_insert_of_mem f hy), fun h => hfI' (h ▸ hy)⟩

/-- If `(A, B)` is a modular pair of circuits, then `A` forms a modular pair with every other
circuit in `A ∪ B`. -/
theorem IsModularPairIn.of_subset (h : IsModularPairIn {C | M.IsCircuit C} A B)
    (hC : M.IsCircuit C) (hne : A ≠ C) (hsub : C ⊆ A ∪ B) :
    IsModularPairIn {C | M.IsCircuit C} A C := by
  have h1 := (isModularPairIn_iff M.isCircuit_antichain h.1 h.2.1 h.ne).1 h
  have h2 := h1 A h.1 C hC hne (union_subset subset_union_left hsub)
  exact (isModularPairIn_iff M.isCircuit_antichain h.1 hC hne).2 (h2 ▸ h1)

/-- If the circuits `A` and `B` are not a modular pair, then there is a circuit in `A ∪ B` that
contains some but not all of the elements of `B \ A`. -/
theorem exists_isCircuit_of_not_isModularPairIn (hA : M.IsCircuit A) (hB : M.IsCircuit B)
    (hne : A ≠ B) (h : ¬IsModularPairIn {C | M.IsCircuit C} A B) :
    ∃ C, M.IsCircuit C ∧ C ⊆ A ∪ B ∧ (∃ f ∈ C, f ∉ A) ∧ ∃ g ∈ B, g ∉ A ∧ g ∉ C := by
  rw [isModularPairIn_iff M.isCircuit_antichain hA hB hne] at h
  push Not at h
  obtain ⟨C, hC, D, hD, hCD, hsub, hne'⟩ := h
  rw [mem_ofPred_eq] at hC hD
  obtain ⟨g, hg, hgCD⟩ := exists_of_ssubset (lt_of_le_of_ne hsub hne')
  obtain ⟨hgC, hgD⟩ := not_or.1 hgCD
  have hCs := subset_union_left.trans hsub
  have hDs := subset_union_right.trans hsub
  have hout : ∀ {F}, M.IsCircuit F → F ≠ A → ∃ f ∈ F, f ∉ A := fun hF hFA =>
    not_subset.1 fun h => hFA (hF.eq_of_subset_isCircuit hA h)
  by_cases hgA : g ∈ A
  · obtain ⟨h, hhB, hhA⟩ := hout hB hne.symm
    by_cases hhC : h ∈ C
    swap
    · exact ⟨C, hC, hCs, hout hC fun h => hgC (h ▸ hgA), h, hhB, hhA, hhC⟩
    obtain ⟨F, hF, hFc⟩ := hC.elimination hD hCD h
    have hgF : g ∉ F := fun h => (hF h).1.elim hgC hgD
    exact ⟨F, hFc, (hF.trans sdiff_subset).trans hsub, hout hFc fun h => hgF (h ▸ hgA), h, hhB, hhA,
      fun h => (hF h).2 rfl⟩
  · have hgB := hg.resolve_left hgA
    by_cases hCA : C = A
    · exact ⟨D, hD, hDs, hout hD fun h => hCD (hCA.trans h.symm), g, hgB, hgA, hgD⟩
    · exact ⟨C, hC, hCs, hout hC hCA, g, hgB, hgA, hgC⟩

/-- Let `C` and `A` be circuits and `f ∈ C \ A`. Every element of `A` can be avoided by a circuit in
`C ∪ A` that contains `f`. -/
theorem exists_isCircuit_notMem (hC : M.IsCircuit C) (hA : M.IsCircuit A) (hf : f ∈ C)
    (hfA : f ∉ A) (hc : c ∈ A) : ∃ D, M.IsCircuit D ∧ D ⊆ C ∪ A ∧ f ∈ D ∧ c ∉ D := by
  by_cases hcC : c ∈ C
  · obtain ⟨D, hD, hDc, hfD⟩ := hC.strong_elimination hA hcC hc hf hfA
    exact ⟨D, hDc, hD.trans sdiff_subset, hfD, fun h => (hD h).2 rfl⟩
  · exact ⟨C, hC, subset_union_left, hf, hcC⟩

/-- **Circuits through an element are connected by modular pairs.** If a function `φ` has the same
value on the two members of every modular pair of circuits in `S` that contain `b`, then it is
constant on the circuits in `S` that contain `b`. -/
theorem eq_of_forall_isModularPairIn [Finite α] {β : Type*} (φ : Set α → β)
    (h : ∀ A B, IsModularPairIn {C | M.IsCircuit C} A B → A ⊆ S → B ⊆ S → b ∈ A → b ∈ B →
      φ A = φ B) (hA : M.IsCircuit A) (hB : M.IsCircuit B) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hbA : b ∈ A) (hbB : b ∈ B) : φ A = φ B := by
  suffices H : ∀ n, ∀ A B, M.IsCircuit A → M.IsCircuit B → A ⊆ S → B ⊆ S → b ∈ A → b ∈ B →
      (A ∪ B).ncard = n → φ A = φ B from H _ A B hA hB hAS hBS hbA hbB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hA hB hAS hBS hbA hbB hn
    by_cases hne : A = B
    · rw [hne]
    by_cases hm : IsModularPairIn {C | M.IsCircuit C} A B
    · exact h A B hm hAS hBS hbA hbB
    obtain ⟨F, hF, hFs, ⟨f, hfF, hfA⟩, g, hgB, hgA, hgF⟩ :=
      exists_isCircuit_of_not_isModularPairIn hA hB hne hm
    obtain ⟨c, hcA, hcB⟩ : ∃ c ∈ A, c ∉ B :=
      not_subset.1 fun h => hne (hA.eq_of_subset_isCircuit hB h)
    -- a circuit through `b` that avoids `c` and an element of `B \ A`
    obtain ⟨D, hD, hDs, hbD, hcD, g, hgB, hgA, hgD⟩ :
        ∃ D, M.IsCircuit D ∧ D ⊆ A ∪ B ∧ b ∈ D ∧ c ∉ D ∧ ∃ g ∈ B, g ∉ A ∧ g ∉ D := by
      obtain ⟨G, hG, hGs, hfG, hcG⟩ := exists_isCircuit_notMem hF hA hfF hfA hcA
      have hGs' : G ⊆ A ∪ B := hGs.trans (union_subset hFs subset_union_left)
      by_cases hbG : b ∈ G
      · exact ⟨G, hG, hGs', hbG, hcG, g, hgB, hgA, fun h => (hGs h).elim hgF hgA⟩
      -- otherwise eliminate `f` between `B` and `G`
      obtain ⟨W, hW, hWs, hbW, hfW⟩ := exists_isCircuit_notMem hB hG hbB hbG hfG
      exact ⟨W, hW, hWs.trans (union_subset subset_union_right hGs'), hbW,
        fun h => (hWs h).elim hcB hcG, f, (hFs hfF).resolve_left hfA, hfA, hfW⟩
    have h1 : (A ∪ D).ncard < n := hn ▸ ncard_lt_ncard ((ssubset_iff_of_subset
      (union_subset subset_union_left hDs)).2 ⟨g, Or.inr hgB, fun h => h.elim hgA hgD⟩)
    have h2 : (D ∪ B).ncard < n := hn ▸ ncard_lt_ncard ((ssubset_iff_of_subset
      (union_subset hDs subset_union_right)).2 ⟨c, Or.inl hcA, fun h => h.elim hcD hcB⟩)
    have hDS : D ⊆ S := hDs.trans (union_subset hAS hBS)
    exact (ih _ h1 A D hA hD hAS hDS hbA hbD rfl).trans (ih _ h2 D B hD hB hDS hBS hbD hbB rfl)

/-! ### Circuits and cocircuits -/

/-- An independent set that meets a cocircuit `K` only in `a` is contained in a base that meets `K`
only in `a`. -/
theorem exists_isBase_inter_eq_singleton (hK : M.IsCocircuit K) (hI : M.Indep I)
    (hIK : I ∩ K = {a}) : ∃ B, M.IsBase B ∧ I ⊆ B ∧ B ∩ K = {a} := by
  have haIK : a ∈ I ∩ K := hIK ▸ mem_singleton a
  have hS : M.Spanning (M.E \ (K \ {a})) := not_not.1 fun h =>
    (isCocircuit_iff_minimal_compl_nonspanning.1 hK).not_prop_of_ssubset
      (sdiff_singleton_ssubset.2 haIK.2) h
  obtain ⟨B, hB, hIB, hBS⟩ := hI.exists_isBase_subset_spanning hS fun x hx =>
    ⟨hI.subset_ground hx, fun h => h.2 (hIK ▸ (⟨hx, h.1⟩ : x ∈ I ∩ K))⟩
  refine ⟨B, hB, hIB, Subset.antisymm (fun x hx => ?_)
    (singleton_subset_iff.2 ⟨hIB haIK.1, haIK.2⟩)⟩
  by_contra h
  exact (hBS hx.1).2 ⟨hx.2, h⟩

/-- Let a base `B` meet a cocircuit `K` only in `a`. For every other element `b` of `K` there is a
circuit in `B ∪ {b}` that meets `K` in `a` and `b`. -/
theorem exists_isCircuit_inter_eq_pair (hK : M.IsCocircuit K) (hB : M.IsBase B)
    (hBK : B ∩ K = {a}) (hb : b ∈ K) (hne : b ≠ a) :
    ∃ C, M.IsCircuit C ∧ C ⊆ insert b B ∧ C ∩ K = {a, b} := by
  have hbB : b ∉ B := fun h => hne (hBK ▸ (⟨h, hb⟩ : b ∈ B ∩ K) : b ∈ ({a} : Set α))
  have hC := hB.fundCircuit_isCircuit (hK.subset_ground hb) hbB
  have hbC := M.mem_fundCircuit b B
  have hs : M.fundCircuit b B ∩ K ⊆ {a, b} := fun x hx =>
    (M.fundCircuit_subset_insert b B hx.1).elim Or.inr fun h =>
      Or.inl (hBK ▸ (⟨h, hx.2⟩ : x ∈ B ∩ K) : x ∈ ({a} : Set α))
  refine ⟨_, hC, M.fundCircuit_subset_insert b B, hs.antisymm (insert_subset ?_
    (singleton_subset_iff.2 ⟨hbC, hb⟩))⟩
  obtain ⟨x, hx, hxb⟩ := (hC.isCocircuit_inter_nontrivial hK ⟨b, hbC, hb⟩).exists_ne b
  exact (hs hx).resolve_right hxb ▸ hx

/-- Two fundamental circuits of an independent set are a modular pair. -/
theorem isModularPairIn_of_subset_insert (hI : M.Indep I) (hA : M.IsCircuit A)
    (hB : M.IsCircuit B) (hAI : A ⊆ insert a I) (hBI : B ⊆ insert b I) (hne : A ≠ B) :
    IsModularPairIn {C | M.IsCircuit C} A B := by
  refine (isModularPairIn_iff M.isCircuit_antichain hA hB hne).2 fun C hC D hD hCD hsub => ?_
  rw [mem_ofPred_eq] at hC hD
  have hsub' : C ∪ D ⊆ insert a (insert b I) := hsub.trans (union_subset
    (hAI.trans (insert_subset_insert (subset_insert _ _))) (hBI.trans (subset_insert _ _)))
  refine hsub.antisymm (union_subset ?_ ?_)
  · obtain ⟨F, hF, hFc⟩ := hC.elimination hD hCD b
    have hFI : F ⊆ insert a I := fun x hx => (hsub' (hF hx).1).imp_right fun h =>
      h.resolve_left (hF hx).2
    rw [hA.eq_fundCircuit_of_subset hI hAI, ← hFc.eq_fundCircuit_of_subset hI hFI]
    exact hF.trans sdiff_subset
  · obtain ⟨F, hF, hFc⟩ := hC.elimination hD hCD a
    have hFI : F ⊆ insert b I := fun x hx => (hsub' (hF hx).1).resolve_left (hF hx).2
    rw [hB.eq_fundCircuit_of_subset hI hBI, ← hFc.eq_fundCircuit_of_subset hI hFI]
    exact hF.trans sdiff_subset

/-- **Modular pairs that reduce the intersection with a cocircuit.** Let a circuit `C` meet a
cocircuit `K` in three different elements `a`, `b` and `c`. There is a circuit `C'` that forms a
modular pair with `C` such that `C' ∩ K` is nonempty and a proper subset of `C ∩ K`. -/
theorem exists_isModularPairIn_inter_ssubset [Finite α] (hC : M.IsCircuit C)
    (hK : M.IsCocircuit K) (ha : a ∈ C ∩ K) (hb : b ∈ C ∩ K) (hc : c ∈ C ∩ K) (hab : b ≠ a)
    (hac : c ≠ a) (hbc : c ≠ b) : ∃ C', IsModularPairIn {C | M.IsCircuit C} C C' ∧
      (C' ∩ K).Nonempty ∧ C' ∩ K ⊂ C ∩ K := by
  let 𝒟 : Set (Set α) := {D | M.IsCircuit D ∧ (D ∩ K).Nonempty ∧ D ∩ K ⊂ C ∩ K}
  have h𝒟 : 𝒟.Nonempty := by
    have hI : M.Indep (C \ (K \ {a})) := hC.ssubset_indep ((ssubset_iff_of_subset sdiff_subset).2
      ⟨b, hb.1, fun h => h.2 ⟨hb.2, hab⟩⟩)
    obtain ⟨B, hB, -, hBK⟩ := exists_isBase_inter_eq_singleton hK hI (a := a) (by
      ext x
      constructor
      · rintro ⟨⟨-, h⟩, hx⟩
        by_contra h'
        exact h ⟨hx, h'⟩
      · rintro rfl
        exact ⟨⟨ha.1, fun h => h.2 rfl⟩, ha.2⟩)
    obtain ⟨D, hD, -, hDK⟩ := exists_isCircuit_inter_eq_pair hK hB hBK hb.2 hab
    refine ⟨D, hD, hDK ▸ insert_nonempty _ _, hDK ▸ (ssubset_iff_of_subset
      (insert_subset ha (singleton_subset_iff.2 hb))).2 ⟨c, hc, fun h => h.elim hac hbc⟩⟩
  obtain ⟨D, ⟨hD, hDn, hDs⟩, hmin⟩ := 𝒟.toFinite.exists_minimalFor (fun D => (C ∪ D).ncard) _ h𝒟
  have hCD : C ≠ D := fun h => hDs.ne (h ▸ rfl)
  refine ⟨D, ?_, hDn, hDs⟩
  by_contra hm
  -- no element of `𝒟` in `C ∪ D` avoids an element of `D \ C`
  have key : ∀ F, M.IsCircuit F → F ⊆ C ∪ D → (F ∩ K).Nonempty → F ∩ K ⊂ C ∩ K →
      ∀ g ∈ D, g ∉ C → g ∈ F := by
    intro F hF hFs hFn hFK g hgD hgC
    by_contra hgF
    have h1 : (C ∪ F).ncard < (C ∪ D).ncard := ncard_lt_ncard ((ssubset_iff_of_subset
      (union_subset subset_union_left hFs)).2 ⟨g, Or.inr hgD, fun h => h.elim hgC hgF⟩)
    exact h1.not_ge (hmin ⟨hF, hFn, hFK⟩ h1.le)
  obtain ⟨F, hF, hFs, ⟨f, hfF, hfC⟩, g, hgD, hgC, hgF⟩ :=
    exists_isCircuit_of_not_isModularPairIn hC hD hCD hm
  have hKs : ∀ {x}, x ∈ C ∪ D → x ∈ K → x ∈ C := fun hx hxK =>
    hx.elim id fun h => (hDs.subset ⟨h, hxK⟩).1
  -- a circuit that does not meet `K` leads to a contradiction
  have key' : ∀ F, M.IsCircuit F → F ⊆ C ∪ D → f ∈ F → ¬(F ∩ K).Nonempty → False := by
    intro F hF hFs hfF hFn
    obtain ⟨x, hxD, hxK⟩ := hDn
    obtain ⟨G, hG, hGs, hxG, hfG⟩ :=
      exists_isCircuit_notMem hD hF hxD (fun h => hFn ⟨x, h, hxK⟩) hfF
    have hGK : G ∩ K ⊆ D ∩ K := fun y hy =>
      ⟨(hGs hy.1).resolve_right fun h => hFn ⟨y, h, hy.2⟩, hy.2⟩
    exact hfG (key G hG (hGs.trans (union_subset subset_union_right hFs)) ⟨x, hxG, hxK⟩
      (hGK.trans_ssubset hDs) f ((hFs hfF).resolve_left hfC) hfC)
  obtain ⟨G, hG, hGs, hfG, haG⟩ := exists_isCircuit_notMem hF hC hfF hfC ha.1
  have hGs' : G ⊆ C ∪ D := hGs.trans (union_subset hFs subset_union_left)
  have hGK : G ∩ K ⊆ C ∩ K := fun x hx => ⟨hKs (hGs' hx.1) hx.2, hx.2⟩
  by_cases hGn : (G ∩ K).Nonempty
  · exact (hGs (key G hG hGs' hGn ((ssubset_iff_of_subset hGK).2 ⟨a, ha, fun h => haG h.1⟩)
      g hgD hgC)).elim hgF hgC
  · exact key' G hG hGs' hfG hGn

end TopComb.MatroidGeometry
