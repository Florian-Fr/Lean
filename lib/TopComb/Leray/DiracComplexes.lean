module

public import TopComb.Leray.HigherChordality

/-!
# Elimination orders and cuts of higher dimension

By a theorem of G. A. Dirac a graph is chordal if and only if its vertices can be deleted one after
the other such that the neighbors of the deleted vertex are a clique. K. A. Adiprasito, E. Nevo and
J. A. Samper define an analog for complexes: a complex is `k`-Dirac if its `k`-skeleton is that of a
simplex, or if a face `σ` of dimension less than `k` can be deleted such that the deletion is
`k`-Dirac and the extended link of `σ` satisfies a condition in dimension `k - 1`.

* `TopComb.Leray.extendedLink`, `TopComb.Leray.faceDeletion`, `TopComb.Leray.IsDirac`.
* `TopComb.Leray.isDecompositionChordal_of_isDirac`: **`k`-Dirac complexes are decomposition
  `k`-chordal** over every commutative ring.
* `TopComb.Leray.CutConnected`: the relation that two faces of the same dimension are connected by a
  path of faces of this dimension that does not pass through faces of a cut;
  `TopComb.Leray.IsHomologyCutOn`: homology cuts.
* `TopComb.Leray.isResolutionChordal_of_twoSided`,
  `TopComb.Leray.isDecompositionChordal_extendedLink`: **reverse propagation**. If a
  subcomplex is a two-sided homology cut of a decomposition `(k + 1)`-chordal complex and separates
  the two sides also in the next dimension, then it is `k`-chordal.

## References

* K. A. Adiprasito, E. Nevo, J. A. Samper, *Higher chordality: from graphs to complexes*, Proc.
  Amer. Math. Soc., arXiv:1503.05620.
* G. A. Dirac, *On rigid circuit graphs*, Abh. Math. Sem. Univ. Hamburg 25 (1961), 71–76.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.Laplacian

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α]

/-! ### Dirac complexes -/

/-- The deletion of a face `σ`: the faces that do not contain `σ`. -/
def faceDeletion (S : Set (Finset α)) (σ : Finset α) : Set (Finset α) := {s | s ∈ S ∧ ¬ σ ⊆ s}

/-- The **extended link** of `σ`: the faces of the closed star of `σ` that do not contain `σ`. -/
def extendedLink (S : Set (Finset α)) (σ : Finset α) : Set (Finset α) :=
  {s | s ∪ σ ∈ S ∧ ¬ σ ⊆ s}

/-- **Dirac complexes.** A complex is `k`-Dirac if it has the same faces of dimension at most `k` as
a simplex, or if there is a face `σ` of dimension at most `k - 1` such that the deletion of `σ` is
`k`-Dirac and the extended link of `σ` is `(k - 1)`-Dirac and its `(k - 1)`-clique complex is the
extended link of `σ` in the `k`-clique complex. For `k = 0` only the first condition
is possible. -/
inductive IsDirac : ℕ → Set (Finset α) → Prop
  | of_complete {k : ℕ} {S : Set (Finset α)} (V : Finset α)
      (h : ∀ s : Finset α, #s ≤ k + 1 → (s ∈ S ↔ s ⊆ V)) : IsDirac k S
  | of_face {k : ℕ} {S : Set (Finset α)} {σ : Finset α} (hσ : σ ∈ S) (hk : #σ ≤ k + 1)
      (hdel : IsDirac (k + 1) (faceDeletion S σ)) (hlink : IsDirac k (extendedLink S σ))
      (hclique : cliqueComplex α k (extendedLink S σ) =
        extendedLink (cliqueComplex α (k + 1) S) σ) : IsDirac (k + 1) S

variable {S : Set (Finset α)} {σ : Finset α} {k : ℕ}

omit [LinearOrder α] in
theorem isLowerSet_faceDeletion (hS : IsLowerSet S) : IsLowerSet (faceDeletion S σ) :=
  fun _ _ hts hs => ⟨hS hts hs.1, fun h => hs.2 (h.trans hts)⟩

theorem isLowerSet_extendedLink (hS : IsLowerSet S) : IsLowerSet (extendedLink S σ) :=
  fun _ _ hts hs => ⟨hS (union_subset_union_left hts) hs.1, fun h => hs.2 (h.trans hts)⟩

theorem IsDirac.empty_mem (h : IsDirac k S) (hS : IsLowerSet S) : ∅ ∈ S := by
  cases h with
  | of_complete V h => exact (h ∅ (by simp)).2 (empty_subset V)
  | of_face hσ => exact hS (empty_subset _) hσ

theorem IsDirac.nonempty_of_faceDeletion (h : IsDirac k (faceDeletion S σ)) (hS : IsLowerSet S) :
    σ.Nonempty := by
  by_contra h0
  exact (h.empty_mem (isLowerSet_faceDeletion hS)).2 (not_nonempty_iff_eq_empty.1 h0).le

omit [LinearOrder α] in
/-- The clique complex of the deletion of a face of small dimension. -/
theorem cliqueComplex_faceDeletion (hσ : #σ ≤ k + 1) :
    cliqueComplex α k (faceDeletion S σ) = faceDeletion (cliqueComplex α k S) σ := by
  ext s
  constructor
  · intro h
    exact ⟨fun t ht hk => (h t ht hk).1, fun hσs => (h σ hσs hσ).2 Subset.rfl⟩
  · rintro ⟨h1, h2⟩ t ht hk
    exact ⟨h1 t ht hk, fun h => h2 (h.trans ht)⟩

/-- The gluing step: a complex is the union of the deletion and of the star of a face, which meet in
the extended link. -/
theorem IsResolutionChordal.of_faceDeletion {R : Type*} [CommRing R] (hS : IsLowerSet S)
    (hσ : σ.Nonempty) (h1 : IsResolutionChordal R (k + 1) (faceDeletion S σ))
    (h2 : IsResolutionChordal R k (extendedLink S σ)) : IsResolutionChordal R (k + 1) S := by
  rw [isResolutionChordal_iff] at h1 h2 ⊢
  intro W
  by_cases hW : σ ⊆ W
  · have h3 : induced S W = induced (faceDeletion S σ) W ∪ {s | s ⊆ W ∧ s ∪ σ ∈ S} := by
      ext s
      constructor
      · rintro ⟨hs, hsW⟩
        by_cases h : σ ⊆ s
        · exact .inr ⟨hsW, by rwa [union_eq_left.2 h]⟩
        · exact .inl ⟨⟨hs, h⟩, hsW⟩
      · rintro (⟨⟨hs, -⟩, hsW⟩ | ⟨hsW, hs⟩)
        · exact ⟨hs, hsW⟩
        · exact ⟨hS subset_union_left hs, hsW⟩
    have h4 : induced (faceDeletion S σ) W ∩ {s | s ⊆ W ∧ s ∪ σ ∈ S} =
        induced (extendedLink S σ) W := by
      ext s
      constructor
      · rintro ⟨⟨⟨-, h5⟩, hsW⟩, -, hs⟩
        exact ⟨⟨hs, h5⟩, hsW⟩
      · rintro ⟨⟨hs, h5⟩, hsW⟩
        exact ⟨⟨⟨hS subset_union_left hs, h5⟩, hsW⟩, hsW, hs⟩
    obtain ⟨v, hv⟩ := hσ
    have hstar : ∀ s ∈ {s | s ⊆ W ∧ s ∪ σ ∈ S}, insert v s ∈ {s | s ⊆ W ∧ s ∪ σ ∈ S} := by
      rintro s ⟨hsW, hs⟩
      exact ⟨insert_subset (hW hv) hsW, by
        rwa [insert_union, insert_eq_of_mem (mem_union_right s hv)]⟩
    rw [h3]
    have hlow : ∀ s ∈ {s | s ⊆ W ∧ s ∪ σ ∈ S}, ∀ t ⊆ s, t ∈ {s | s ⊆ W ∧ s ∪ σ ∈ S} :=
      fun s hs t ht => ⟨Subset.trans ht hs.1, hS (union_subset_union_left ht) hs.2⟩
    refine acyc_union R (fun s hs t ht => isLowerSet_induced (isLowerSet_faceDeletion hS) W ht hs)
      hlow (h1 W)
      (acyc_of_insert_mem hstar _) ?_
    rw [h4]
    exact h2 W
  · have h3 : induced S W = induced (faceDeletion S σ) W := by
      ext s
      exact ⟨fun h => ⟨⟨h.1, fun h' => hW (h'.trans h.2)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [h3]
    exact h1 W

/-- **Dirac complexes are chordal** (Proposition 6.3 of arXiv:1503.05620). Every `k`-Dirac complex
is decomposition `k`-chordal over every commutative ring. -/
theorem isDecompositionChordal_of_isDirac (R : Type*) [CommRing R] (h : IsDirac k S)
    (hS : IsLowerSet S) : IsDecompositionChordal R k S := by
  induction h with
  | @of_complete k S V h =>
    rw [isDecompositionChordal_iff_cliqueComplex hS, isResolutionChordal_iff]
    intro W
    have h1 : induced (cliqueComplex α k S) W = {s | s ⊆ V ∩ W} := by
      ext s
      change _ ∧ _ ↔ s ⊆ V ∩ W
      rw [subset_inter_iff]
      refine and_congr_left fun _ => ⟨fun hs v hv => ?_, fun hs t ht hk =>
        (h t hk).2 (ht.trans hs)⟩
      exact singleton_subset_iff.1 ((h {v} (by simp)).1
        (hs {v} (singleton_subset_iff.2 hv) (by simp)))
    rw [h1]
    rcases (V ∩ W).eq_empty_or_nonempty with h2 | h2
    · refine acyc_of_card_ne fun s hs hs' => ?_
      have h3 : s ⊆ V ∩ W := hs
      rw [h2, subset_empty] at h3
      rw [h3, card_empty] at hs'
      omega
    · exact acyc_setOf_subset h2 _
  | @of_face k S σ hσ hk hdel _ hclique ih1 ih2 =>
    have h1 := ih1 (isLowerSet_faceDeletion hS)
    have h2 := ih2 (isLowerSet_extendedLink hS)
    rw [isDecompositionChordal_iff_cliqueComplex (isLowerSet_faceDeletion hS),
      cliqueComplex_faceDeletion (by omega)] at h1
    rw [isDecompositionChordal_iff_cliqueComplex (isLowerSet_extendedLink hS), hclique] at h2
    rw [isDecompositionChordal_iff_cliqueComplex hS]
    exact IsResolutionChordal.of_faceDeletion isLowerSet_cliqueComplex
      (hdel.nonempty_of_faceDeletion hS) h1 h2

/-! ### Two-sided cuts -/

section Cuts

/-- The faces `s` and `t` of `S` with `n + 1` vertices are connected by a path of such faces in
which consecutive faces have `n` common vertices and the set of these vertices does not belong to
the cut `C`. For `n = k` these are the paths between faces of dimension `k` that do not pass through
the faces of dimension `k - 1` of `C`. -/
def CutConnected (n : ℕ) (S C : Set (Finset α)) (s t : Finset α) : Prop :=
  Relation.ReflTransGen (fun s t => s ∈ S ∧ t ∈ S ∧ #s = n + 1 ∧ #t = n + 1 ∧ #(s ∩ t) = n ∧
    s ∩ t ∉ C) s t

variable {R : Type*} [CommRing R] {C : Set (Finset α)}

theorem CutConnected.of_erase {n : ℕ} {s t u : Finset α} (hs : s ∈ S) (ht : t ∈ S)
    (hsn : #s = n + 1) (htn : #t = n + 1) (hus : u ⊆ s) (hut : u ⊆ t) (hun : #u = n)
    (hu : u ∉ C) : CutConnected n S C s t := by
  rcases eq_or_ne s t with rfl | hst
  · exact .refl
  have h1 : u = s ∩ t := by
    refine eq_of_subset_of_card_le (subset_inter hus hut) ?_
    by_contra h
    have h2 := eq_of_subset_of_card_le (inter_subset_left (s₁ := s) (s₂ := t)) (by omega)
    have h3 := eq_of_subset_of_card_le (inter_subset_right (s₁ := s) (s₂ := t)) (by omega)
    exact hst (h2.symm.trans h3)
  exact .single ⟨hs, ht, hsn, htn, h1 ▸ hun, h1 ▸ hu⟩

theorem CutConnected.symm {n : ℕ} {s t : Finset α} (h : CutConnected n S C s t) :
    CutConnected n S C t s := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [inter_comm] at h5 h6
    exact .head ⟨h2, h1, h4, h3, h5, h6⟩ ih

/-- The **side** of a face `s` of dimension `n` with respect to the cut `C`: the faces of dimension
`n` that are connected to `s` by a path that does not pass through `C`. -/
def cutSide (n : ℕ) (S C : Set (Finset α)) (s : Finset α) : Set (Finset α) :=
  {t | t ∈ S ∧ CutConnected n S C s t}

variable (R) in
/-- The complex `C` is a **homology cut** on the side `P` of dimension `k + 1`: every `k`-cycle `z`
of `C` is the boundary of a chain of `P` that has no vertices in `C` other than those of `z`. -/
def IsHomologyCutOn (k : ℕ) (C P : Set (Finset α)) : Prop :=
  ∀ z, supp R C (k + 1) z → bd R z = 0 → ∃ c, supp R P (k + 2) c ∧ bd R c = z ∧
    ∀ v ∈ vertexSupport c, {v} ∈ C → v ∈ vertexSupport z

/-- **Reverse propagation** (Theorem 6.10 of arXiv:1503.05620, for resolutions). Let `S` be a
decomposition `(k + 1)`-chordal complex and `C` a family of faces closed under subsets, for instance
the extended link of a face. Suppose that `C` separates the faces `s₁` and `s₂` of dimension `k + 1`
and is a homology cut on both sides. Suppose further that `C` separates the two sides in dimension
`k + 2`: no path of `(k + 1)`-cliques of dimension `k + 2` that avoids `C` leads from a clique with
a face `p ∉ C` on the side of `s₁` to a clique with a face `q ∉ C` on the side of `s₂`. Then `C` is
resolution `k`-chordal. -/
theorem isResolutionChordal_of_twoSided (hS : IsLowerSet S) (hC : IsLowerSet C)
    (h : IsDecompositionChordal R (k + 1) S) {s₁ s₂ : Finset α}
    (hcut : ¬ CutConnected (k + 1) S C s₁ s₂)
    (h1 : IsHomologyCutOn R k C (cutSide (k + 1) S C s₁))
    (h2 : IsHomologyCutOn R k C (cutSide (k + 1) S C s₂))
    (hsep : ∀ s t p q, CutConnected (k + 2) (cliqueComplex α (k + 1) S) C s t →
      p ∈ cutSide (k + 1) S C s₁ → p ∉ C → #p = k + 2 → p ⊆ s →
      q ∈ cutSide (k + 1) S C s₂ → q ∉ C → #q = k + 2 → q ⊆ t → False) :
    IsResolutionChordal R k C := by
  classical
  intro z hz hbz
  obtain ⟨a, ha, haz, hav⟩ := h1 z hz hbz
  obtain ⟨b, hb, hbz', hbv⟩ := h2 z hz hbz
  have hside : ∀ s, cutSide (k + 1) S C s ⊆ S := fun s t ht => ht.1
  have hab := supp_sub R (supp_mono R (hside s₁) ha) (supp_mono R (hside s₂) hb)
  obtain ⟨c, hc, hcz, hcv⟩ := (isDecompositionChordal_iff_cliqueComplex hS).1 h (a - b)
    ((supp_cliqueComplex_iff hS).2 hab) (by rw [map_sub, haz, hbz', sub_self])
  -- the part of the chain `c` on the side of `s₁`
  let G : Finset α → Prop := fun s => ∃ s₀ p, p ∈ cutSide (k + 1) S C s₁ ∧ p ∉ C ∧ #p = k + 2 ∧
    p ⊆ s₀ ∧ CutConnected (k + 2) (cliqueComplex α (k + 1) S) C s₀ s
  have hc₁ : ∀ s, c.filter G s ≠ 0 → G s ∧ c s ≠ 0 := fun s hs => by
    rw [Finsupp.filter_apply] at hs
    exact ite_ne_right_iff.1 hs
  have hc₂ : ∀ s, c.filter (¬ G ·) s ≠ 0 → ¬ G s ∧ c s ≠ 0 := fun s hs => by
    rw [Finsupp.filter_apply] at hs
    exact ite_ne_right_iff.1 hs
  have hcs := (supp_iff R).1 hc
  have hS' : IsLowerSet (cliqueComplex α (k + 1) S) := isLowerSet_cliqueComplex
  have hsupp : supp R S (k + 2) (bd R (c.filter G)) :=
    (supp_cliqueComplex_iff hS).1 (supp_bd R (fun s hs t ht => hS' ht hs)
      ((supp_iff R).2 fun s hs => hcs s (hc₁ s hs).2))
  have hbd : bd R (c.filter G) + bd R (c.filter (¬ G ·)) = a - b := by
    rw [← map_add, Finsupp.filter_add_filter_not, hcz]
  generalize c.filter G = c₁ at hc₁ hsupp hbd
  generalize c.filter (¬ G ·) = c₂ at hc₂ hbd
  -- outside `C` the boundary of this part agrees with the chain `a`
  have key : ∀ t, (a - bd R c₁) t ≠ 0 → t ∈ C := by
    intro t ht
    by_contra htC
    have h4 := DFunLike.congr_fun hbd t
    rw [Finsupp.add_apply, Finsupp.sub_apply] at h4
    rw [Finsupp.sub_apply] at ht
    by_cases h5 : bd R c₂ t = 0
    · rw [h5, add_zero] at h4
      have hbt : b t ≠ 0 := fun h0 => ht (by rw [h4, h0, sub_zero, sub_self])
      obtain ⟨htQ, htk⟩ := (supp_iff R).1 hb t hbt
      by_cases hat : a t = 0
      · obtain ⟨s, hs, v, hv, rfl⟩ := exists_of_bd_ne_zero (c := c₁) (t := t)
          (by rw [h4, hat, zero_sub]; exact neg_ne_zero.2 hbt)
        obtain ⟨⟨s₀, p, hp, hpC, hpk, hps, hconn⟩, -⟩ := hc₁ s hs
        exact hsep s₀ s p _ hconn hp hpC hpk hps htQ htC htk (erase_subset _ _)
      · exact hcut (((supp_iff R).1 ha t hat).1.2.trans htQ.2.symm)
    · obtain ⟨s, hs, v, hv, rfl⟩ := exists_of_bd_ne_zero h5
      obtain ⟨hGs, hs'⟩ := hc₂ s hs
      by_cases h6 : bd R c₁ (s.erase v) = 0
      · have hat : a (s.erase v) ≠ 0 := by rwa [h6, sub_zero] at ht
        obtain ⟨htP, htk⟩ := (supp_iff R).1 ha _ hat
        exact hGs ⟨s, _, htP, htC, htk, erase_subset _ _, .refl⟩
      · obtain ⟨s', hs₁, w, hw, hsw⟩ := exists_of_bd_ne_zero h6
        obtain ⟨⟨s₀, p, hp, hpC, hpk, hps, hconn⟩, hs''⟩ := hc₁ s' hs₁
        obtain ⟨hsS, hsk⟩ := hcs s hs'
        obtain ⟨hsS', hsk'⟩ := hcs s' hs''
        refine hGs ⟨s₀, p, hp, hpC, hpk, hps, hconn.trans (CutConnected.of_erase hsS' hsS hsk' hsk
          (hsw ▸ erase_subset _ _) (erase_subset v s) ?_ htC)⟩
        rw [card_erase_of_mem hv, hsk]
        rfl
  have hbde : bd R (a - bd R c₁) = z := by rw [map_sub, bd_bd, sub_zero, haz]
  have hsupp' := (supp_iff R).1 (supp_sub R (supp_mono R (hside s₁) ha) hsupp)
  refine ⟨a - bd R c₁, (supp_iff R).2 fun s hs => ⟨key s hs, (hsupp' s hs).2⟩, hbde,
    Subset.antisymm (vertexSupport_subset_iff.2 fun s hs v hv => ?_)
      (hbde ▸ vertexSupport_bd_subset _)⟩
  have hvC : {v} ∈ C := hC (singleton_subset_iff.2 hv) (key s hs)
  have hac : ∀ t, c₁ t ≠ 0 → v ∈ t → v ∈ vertexSupport z := fun t ht hvt => by
    have h7 := subset_vertexSupport (hc₁ t ht).2 hvt
    rw [hcv] at h7
    rcases mem_union.1 (vertexSupport_sub_subset a b h7) with h8 | h8
    · exact hav v h8 hvC
    · exact hbv v h8 hvC
  rcases mem_union.1 (vertexSupport_sub_subset a (bd R c₁) (subset_vertexSupport hs hv))
    with h7 | h7
  · exact hav v h7 hvC
  · obtain ⟨t, ht, hvt⟩ := mem_biUnion.1 (vertexSupport_bd_subset c₁ h7)
    exact hac t (Finsupp.mem_support_iff.1 ht) hvt

/-- **Reverse propagation** (Theorem 6.10 of arXiv:1503.05620). Let `S` be a decomposition
`(k + 1)`-chordal complex, and let the extended link `C` of the face `σ` be a cut that separates the
faces `s₁` and `s₂` of dimension `k + 1`, that is a homology cut on both sides, and that separates
the two sides also in dimension `k + 2`. Then the extended link of `σ` is decomposition
`k`-chordal. -/
theorem isDecompositionChordal_extendedLink (hS : IsLowerSet S) {σ : Finset α}
    (h : IsDecompositionChordal R (k + 1) S) {s₁ s₂ : Finset α}
    (hcut : ¬ CutConnected (k + 1) S (extendedLink S σ) s₁ s₂)
    (h1 : IsHomologyCutOn R k (extendedLink S σ) (cutSide (k + 1) S (extendedLink S σ) s₁))
    (h2 : IsHomologyCutOn R k (extendedLink S σ) (cutSide (k + 1) S (extendedLink S σ) s₂))
    (hsep : ∀ s t p q,
      CutConnected (k + 2) (cliqueComplex α (k + 1) S) (extendedLink S σ) s t →
      p ∈ cutSide (k + 1) S (extendedLink S σ) s₁ → p ∉ extendedLink S σ → #p = k + 2 → p ⊆ s →
      q ∈ cutSide (k + 1) S (extendedLink S σ) s₂ → q ∉ extendedLink S σ → #q = k + 2 → q ⊆ t →
      False) :
    IsDecompositionChordal R k (extendedLink S σ) :=
  (isResolutionChordal_of_twoSided hS (isLowerSet_extendedLink hS) h hcut h1 h2
    hsep).isDecompositionChordal (isLowerSet_extendedLink hS)

end Cuts

end TopComb.Leray
