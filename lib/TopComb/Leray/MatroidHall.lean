module

public import TopComb.Leray.AcyclicCarrier
public import TopComb.Simplicial.Homology.FlagVanishing
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# The matroid version of the topological Hall theorem, in homology

Let `M` be a matroid on a finite set and let `C` be a simplicial complex on the same set. If for
every flat `F` of `M` the subcomplex of `C` induced on the complement of `F` has vanishing reduced
homology in all degrees at most `r(M) - r(F) - 2`, then `C` contains a basis of `M`
(`TopComb.Leray.exists_isBase_mem`). For the matroid whose independent sets are the partial
transversals of a partition this is the homological topological Hall theorem
(`TopComb.SetChain.exists_face_image_eq_univ`).

The proof compares `C` with the order complex of the poset of the flats `F ≠ E`, which is a cone
with apex the smallest flat. The hypothesis gives a chain map that sends a chain `F₁ ⊂ ⋯ ⊂ Fₖ` of
flats to faces of `C` disjoint from `F₁`. If no face of `C` spans `M`, then taking closures of the
subsets of a face gives a chain map in the other direction. The composition is homotopic to a
constant map, so a nonempty face `s` occurs in its own image; but the faces in the image of `s`
avoid the closure of a nonempty subset of `s`.

## References

* R. Aharoni, E. Berger, *The intersection of a matroid and a simplicial complex*, Trans. Amer.
  Math. Soc. 358 (2006), 4895–4917.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} {M : Matroid α}

/-- The ranks along a chain of flats are strictly increasing. -/
theorem eRk_lt_of_isFlat_of_ssubset [M.RankFinite] {F G : Set α} (hF : M.IsFlat F) (hG : M.IsFlat G)
    (h : F ⊂ G) : M.eRk F < M.eRk G := by
  by_contra hle
  have := (M.isRkFinite_set F).closure_eq_closure_of_subset_of_eRk_ge_eRk h.subset (not_lt.1 hle)
  rw [hF.closure, hG.closure] at this
  exact h.ne this

/-- A chain of flats `F₁ ⊂ ⋯ ⊂ Fₖ`, none of them the ground set, has `k + r(F₁) ≤ r(M)`. -/
theorem card_add_eRk_le [M.RankFinite] {ι : Type*} {c : Finset ι} {F : ι → Set α}
    (hinj : Set.InjOn F c) (hF : ∀ i ∈ c, M.IsFlat (F i) ∧ F i ≠ M.E)
    (hchain : ∀ i ∈ c, ∀ j ∈ c, F i ⊆ F j ∨ F j ⊆ F i) {i₀ : ι} (hi₀ : i₀ ∈ c)
    (hmin : ∀ i ∈ c, F i₀ ⊆ F i) : (#c : ℕ∞) + M.eRk (F i₀) ≤ M.eRank := by
  have hfin : ∀ X : Set α, ((M.eRk X).toNat : ℕ∞) = M.eRk X := fun X =>
    ENat.natCast_toNat (M.eRk_ne_top_iff.2 (M.isRkFinite_set X))
  have hr : ((M.eRank).toNat : ℕ∞) = M.eRank :=
    ENat.natCast_toNat (M.eRank_ne_top_iff.2 inferInstance)
  have hlt : ∀ i ∈ c, (M.eRk (F i)).toNat < M.eRank.toNat := fun i hi => by
    have h1 := eRk_lt_of_isFlat_of_ssubset (hF i hi).1 M.ground_isFlat
      ((hF i hi).1.subset_ground.ssubset_of_ne (hF i hi).2)
    rw [M.eRk_ground, ← hfin, ← hr] at h1
    exact_mod_cast h1
  have hcard : #c ≤ #(Finset.Ico (M.eRk (F i₀)).toNat M.eRank.toNat) := by
    refine Finset.card_le_card_of_injOn (fun i => (M.eRk (F i)).toNat) (fun i hi => ?_) ?_
    · refine Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨?_, hlt i hi⟩)
      have h1 := M.eRk_mono (hmin i hi)
      rw [← hfin, ← hfin (F i)] at h1
      exact_mod_cast h1
    · intro i hi j hj hij
      by_contra hne
      have hFne : F i ≠ F j := fun h => hne (hinj hi hj h)
      have h2 : M.eRk (F i) = M.eRk (F j) := by
        rw [← hfin (F i), ← hfin (F j)]
        exact congrArg _ hij
      rcases hchain i hi j hj with h | h
      · exact (eRk_lt_of_isFlat_of_ssubset (hF i hi).1 (hF j hj).1 (h.ssubset_of_ne hFne)).ne h2
      · exact (eRk_lt_of_isFlat_of_ssubset (hF j hj).1 (hF i hi).1
          (h.ssubset_of_ne hFne.symm)).ne h2.symm
  rw [Nat.card_Ico] at hcard
  have := hlt i₀ hi₀
  rw [← hfin, ← hr]
  exact_mod_cast (by omega : #c + (M.eRk (F i₀)).toNat ≤ M.eRank.toNat)

variable [LinearOrder α] (R : Type*) [CommRing R]

/-- **The matroid version of the topological Hall theorem, in homology** (after R. Aharoni and E.
Berger, *The intersection of a matroid and a simplicial complex* (2006)). Let `M` be a matroid on a
finite set and `C` a nonempty complex. Suppose that for every flat `F` of `M` and every `n < r(M) -
r(F)` the cycles with `n` vertices bound in the subcomplex of `C` induced on the complement of `F`;
that is, its reduced homology with coefficients in a nonzero ring `R` vanishes in all degrees at
most `r(M) - r(F) - 2`. Then `C` contains a basis of `M`. -/
theorem exists_isBase_mem [Finite α] [Nontrivial R] (M : Matroid α) {C : Set (Finset α)}
    (hC : IsLowerSet C) (hne : C.Nonempty)
    (h : ∀ F, M.IsFlat F → ∀ n : ℕ, (n : ℕ∞) + M.eRk F < M.eRank →
      Acyc R {s | s ∈ C ∧ (s : Set α) ⊆ M.E \ F} n) :
    ∃ s ∈ C, M.IsBase (s : Set α) := by
  classical
  have := Fintype.ofFinite α
  -- it is enough to find a face that spans `M`
  suffices hs : ∃ s ∈ C, (s : Set α) ⊆ M.E ∧ M.closure s = M.E by
    obtain ⟨s, hs, hsE, hcl⟩ := hs
    obtain ⟨B, hB, hBs⟩ := ((M.spanning_iff_closure_eq hsE).2 hcl).exists_isBase_subset
    refine ⟨s.filter (· ∈ B), hC (filter_subset _ s) hs, ?_⟩
    have h1 : ((s.filter (· ∈ B) : Finset α) : Set α) = B := by
      ext x
      simp only [coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hBs h, h⟩⟩
    rwa [h1]
  by_contra hcon
  push Not at hcon
  -- sets of elements of `M` as vertices
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set α)
  let F : Fin N → Set α := e.symm
  have hFinj : Function.Injective F := e.symm.injective
  let S : Set (Finset α) := {s | s ∈ C ∧ (s : Set α) ⊆ M.E}
  have hS : IsLowerSet S := fun s t hts hs =>
    ⟨hC hts hs.1, (coe_subset.2 hts).trans hs.2⟩
  have h0 : ∅ ∈ S := let ⟨s, hs⟩ := hne; ⟨hC (empty_subset s) hs, by simp⟩
  -- the order complex of the poset of flats different from the ground set
  let Q : Set (Finset (Fin N)) := {c | (∀ i ∈ c, M.IsFlat (F i) ∧ F i ≠ M.E) ∧
    ∀ i ∈ c, ∀ j ∈ c, F i ⊆ F j ∨ F j ⊆ F i}
  have hQ : IsLowerSet Q := fun c c' hcc' hc =>
    ⟨fun i hi => hc.1 i (hcc' hi), fun i hi j hj => hc.2 i (hcc' hi) j (hcc' hj)⟩
  have hFe : ∀ X, F (e X) = X := fun X => e.symm_apply_apply X
  have hinsQ : ∀ X, M.IsFlat X → X ≠ M.E → ∀ c ∈ Q, (∀ i ∈ c, F i ⊆ X ∨ X ⊆ F i) →
      insert (e X) c ∈ Q := by
    intro X hX hXE c hc hcX
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · rw [hFe]; exact ⟨hX, hXE⟩
      · exact hc.1 i hi
    · rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
      · exact .inl subset_rfl
      · rw [hFe]; exact (hcX j hj).symm
      · rw [hFe]; exact hcX i hi
      · exact hc.2 i hi j hj
  -- the chain map from the flats to `C`
  let T : Finset (Fin N) → Set (Finset α) := fun c =>
    {s | s ∈ S ∧ (s = ∅ ∨ ∃ i ∈ c, Disjoint (s : Set α) (F i))}
  obtain ⟨φ, hφ0, hφs, hφb⟩ := exists_chainMap_of_carrier (R := R) hQ (T := T)
    (fun c c' hcc' s hs => ⟨hs.1, hs.2.imp_right fun ⟨i, hi, hi'⟩ => ⟨i, hcc' hi, hi'⟩⟩)
    ⟨h0, .inl rfl⟩ (by
      intro c hc hcne
      -- the smallest flat of the chain
      obtain ⟨i₀, hi₀, hmin⟩ : ∃ i₀ ∈ c, ∀ i ∈ c, F i₀ ⊆ F i := by
        obtain ⟨i₀, hi₀, hmin⟩ := c.exists_minimalFor F hcne
        exact ⟨i₀, hi₀, fun i hi => (hc.2 i₀ hi₀ i hi).elim id fun h' => hmin hi h'⟩
      have h1 := card_add_eRk_le hFinj.injOn hc.1 hc.2 hi₀ hmin
      have h2 : T c = {s | s ∈ C ∧ (s : Set α) ⊆ M.E \ F i₀} := by
        ext s
        simp only [T, S, Set.mem_ofPred_eq, Set.subset_sdiff, and_assoc]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => .inr ⟨i₀, hi₀, h⟩⟩
        rintro (rfl | ⟨i, hi, hi'⟩)
        · simp
        · exact hi'.mono_right (hmin i hi)
      rw [h2]
      refine h _ (hc.1 i₀ hi₀).1 _ (lt_of_lt_of_le ?_ h1)
      refine (ENat.add_lt_add_iff_right (M.eRk_ne_top_iff.2 (M.isRkFinite_set _))).2 ?_
      have := hcne.card_pos
      exact_mod_cast (by omega : #c - 1 < #c))
  -- the chain map from `C` to the flats
  let T' : Finset α → Set (Finset (Fin N)) := fun s =>
    {c | c ∈ Q ∧ ∀ i ∈ c, ∃ B : Finset α, B ⊆ s ∧ B.Nonempty ∧ F i = M.closure B}
  obtain ⟨ψ, hψ0, hψs, hψb⟩ := exists_chainMap_of_carrier (R := R) hS (T := T')
    (fun s t hts c hc => ⟨hc.1, fun i hi =>
      let ⟨B, hB, hB'⟩ := hc.2 i hi; ⟨B, hB.trans hts, hB'⟩⟩)
    ⟨⟨by simp, by simp⟩, by simp⟩ (by
      intro s hs hsne
      refine acyc_of_cone R (S := T' s) (v := e (M.closure s)) (fun c hc => ⟨?_, ?_⟩) _
      · refine hinsQ _ (M.isFlat_closure s) (hcon s hs.1 hs.2) c hc.1 fun i hi => .inl ?_
        obtain ⟨B, hB, -, h1⟩ := hc.2 i hi
        rw [h1]
        exact M.closure_subset_closure (coe_subset.2 hB)
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact ⟨s, Subset.refl s, hsne, hFe _⟩
        · exact hc.2 i hi)
  -- a face that occurs in its own image
  obtain ⟨s, hs, hsne, hne'⟩ := exists_apply_ne_zero_of_cone (R := R) hS ⟨∅, h0⟩ (Q := Q)
    (v := e (M.closure ∅)) (fun c hc => hinsQ _ (M.isFlat_closure ∅)
      (by simpa using hcon ∅ h0.1 (by simp)) c hc fun i hi => .inr
        ((M.closure_subset_closure (Set.empty_subset (F i))).trans (hc.1 i hi).1.closure.subset))
    hψ0 hφ0 (fun s hs => supp_mono R (Set.sep_subset _ _) (hψs s hs))
    (fun c hc => supp_mono R (Set.sep_subset _ _) (hφs c hc)) hψb hφb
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
  rcases h2.2 with rfl | ⟨i, hi, hdisj⟩
  · exact not_nonempty_empty hsne
  · obtain ⟨B, hB, ⟨x, hx⟩, hFi⟩ := h1.2 i hi
    refine Set.disjoint_left.1 hdisj (hB hx) ?_
    rw [hFi]
    exact M.mem_closure_of_mem' (mem_coe.2 hx) (hs.2 (hB hx))

end TopComb.Leray
