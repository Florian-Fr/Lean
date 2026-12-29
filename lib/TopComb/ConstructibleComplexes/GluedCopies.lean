module

public import TopComb.CohenMacaulay.Purity
public import TopComb.ConstructibleComplexes.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic

/-!
# Copies of a complex that are glued along an induced subcomplex

* `TopComb.isCohenMacaulay_sup`: **the gluing lemma for Cohen–Macaulay complexes**. The union of two
  Cohen–Macaulay complexes of dimension `d` that meet in a Cohen–Macaulay complex of dimension `d`
  or `d - 1` is Cohen–Macaulay.
* `TopComb.inducedSubcomplex X W`: the faces of `X` with all vertices in `W`.
* `TopComb.gluedCopies X W J`: the complex that arises from the disjoint copies of `X` indexed by
  `J` by identification of the copies of the induced subcomplex on `W`.
* `TopComb.isCohenMacaulay_gluedCopies`, `TopComb.isConstructible_gluedCopies`: the glued complex is
  Cohen–Macaulay or constructible if this holds for `X` and for the induced subcomplex, and if the
  dimensions fit.
* `TopComb.faceCount_gluedCopies`: the numbers of faces.

## References

* A. M. Duval, B. Goeckner, C. J. Klivans, J. L. Martin, *A non-partitionable Cohen–Macaulay
  simplicial complex*, Adv. Math. 299 (2016), 381–395, arXiv:1504.04279.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

variable {V J : Type*}

/-! ### The gluing lemma -/

section Gluing

variable [DecidableEq V] {R : Type*} [CommRing R] {K L : PreAbstractSimplicialComplex V} {n : ℕ}

omit [DecidableEq V] in
theorem augFaces_sup_eq_union : augFaces (K ⊔ L) = augFaces K ∪ augFaces L :=
  Set.ext fun _ => or_or_distrib_left

omit [DecidableEq V] in
theorem augFaces_inf : augFaces (K ⊓ L) = augFaces K ∩ augFaces L :=
  Set.ext fun _ => or_and_left

/-- The reduced homology of the links in a Cohen–Macaulay complex whose faces lie in faces with at
least `n` vertices. -/
theorem IsCohenMacaulay.isAcyclicBelow_link (h : IsCohenMacaulay R K)
    (hn : ∀ σ ∈ augFaces K, ∃ τ ∈ augFaces K, σ ⊆ τ ∧ n ≤ #τ) {σ : Finset V}
    (hσ : σ ∈ augFaces K) : IsAcyclicBelow R (PreAbstractSimplicialComplex.link K σ) (n - #σ) := by
  obtain ⟨τ, hτ, hστ, hc⟩ := hn σ hσ
  have h1 := card_sdiff_add_card_eq_card hστ
  rcases (τ \ σ).eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty] at h1
    rw [show n - #σ = 0 by omega]
    exact isAcyclicBelow_zero
  · refine (h σ hσ (τ \ σ) ?_).mono (by omega)
    refine (mem_augFaces_of_nonempty h0).1 ((mem_augFaces_link hσ).2 ⟨sdiff_disjoint, ?_⟩)
    rwa [sdiff_union_of_subset hστ]

/-- **The gluing lemma for Cohen–Macaulay complexes** (Lemma 2.2 of arXiv:1504.04279). Let `K` and
`L` be Cohen–Macaulay complexes with facets with `n` vertices, and let `K ⊓ L` be Cohen–Macaulay
such that every face of `K ⊓ L` lies in a face of `K ⊓ L` with at least `n - 1` vertices. Then the
union of `K` and `L` is Cohen–Macaulay. -/
theorem isCohenMacaulay_sup (hK : IsCohenMacaulay R K) (hL : IsCohenMacaulay R L)
    (hKL : IsCohenMacaulay R (K ⊓ L)) (hKn : ∀ σ ∈ augFaces K, ∃ τ ∈ augFaces K, σ ⊆ τ ∧ n ≤ #τ)
    (hLn : ∀ σ ∈ augFaces L, ∃ τ ∈ augFaces L, σ ⊆ τ ∧ n ≤ #τ)
    (hKLn : ∀ σ ∈ augFaces (K ⊓ L), ∃ τ ∈ augFaces (K ⊓ L), σ ⊆ τ ∧ n - 1 ≤ #τ)
    (hle : ∀ σ ∈ K ⊔ L, #σ ≤ n) : IsCohenMacaulay R (K ⊔ L) := by
  intro σ hσ τ hτ
  have hτn : #τ ≤ n - #σ := by
    obtain ⟨-, h1, h2⟩ := mem_link.1 hτ
    have := hle _ h2
    rw [card_union_of_disjoint h1] at this
    omega
  refine IsAcyclicBelow.mono ?_ hτn
  rw [augFaces_sup_eq_union] at hσ
  -- links of faces in only one of the complexes
  have hone : ∀ {K L : PreAbstractSimplicialComplex V}, σ ∉ augFaces L →
      link (K ⊔ L) σ = link K σ := by
    intro K L h
    refine SetLike.ext fun ρ => ?_
    rw [mem_link_nonempty, mem_link_nonempty]
    refine and_congr_right fun hρ => and_congr_right fun _ => or_iff_left fun h1 => h ?_
    exact augFaces_down _ (.inr h1) _ subset_union_right
  by_cases hσL : σ ∈ augFaces L
  swap
  · rw [hone hσL]
    exact hK.isAcyclicBelow_link hKn (hσ.resolve_right hσL)
  by_cases hσK : σ ∈ augFaces K
  swap
  · rw [sup_comm, hone hσK]
    exact hL.isAcyclicBelow_link hLn hσL
  have hsup : link (K ⊔ L) σ = link K σ ⊔ link L σ := SetLike.ext fun ρ => by
    change _ ↔ ρ ∈ link K σ ∨ ρ ∈ link L σ
    rw [mem_link_nonempty, mem_link_nonempty, mem_link_nonempty, ← and_or_left, ← and_or_left]
    rfl
  have hinf : link (K ⊓ L) σ = link K σ ⊓ link L σ := SetLike.ext fun ρ => by
    change _ ↔ ρ ∈ link K σ ∧ ρ ∈ link L σ
    rw [mem_link_nonempty, mem_link_nonempty, mem_link_nonempty, ← and_and_left, ← and_and_left]
    rfl
  have h1 := hK.isAcyclicBelow_link hKn hσK
  have h2 := hL.isAcyclicBelow_link hLn hσL
  have h3 := hKL.isAcyclicBelow_link hKLn (σ := σ) (by
    rw [augFaces_inf]
    exact ⟨hσK, hσL⟩)
  rw [hsup]
  rw [hinf] at h3
  intro o j hj
  rcases j with _ | j
  · by_cases hR : Nontrivial R
    · obtain ⟨v, hv⟩ := (h1.mono (by omega : 1 ≤ n - #σ)).exists_mem
      exact isAcyclicBelow_one_of_mem (R := R) (K := link K σ ⊔ link L σ) (.inl hv) o 0 one_pos
    · have := not_nontrivial_iff_subsingleton.1 hR
      exact fun _ _ _ => ⟨0, SetChain.supp_zero R _ _, Subsingleton.elim _ _⟩
  · rw [augFaces_sup_eq_union]
    exact SetChain.acyc_union R augFaces_down augFaces_down (h1 o _ hj) (h2 o _ hj)
      (augFaces_inf (K := link K σ) ▸ h3 o j (by omega))

end Gluing

/-! ### Induced subcomplexes and glued copies -/

/-- The induced subcomplex of `X` on the set `W` of vertices: the faces of `X` that are subsets of
`W`. -/
def inducedSubcomplex (X : PreAbstractSimplicialComplex V) (W : Set V) :
    PreAbstractSimplicialComplex V where
  faces := {σ | σ ∈ X ∧ (σ : Set V) ⊆ W}
  isRelLowerSet_faces := fun _ hs => ⟨(X.isRelLowerSet_faces hs.1).1, fun _ ht hne =>
    ⟨(X.isRelLowerSet_faces hs.1).2 ht hne, (coe_subset.2 ht).trans hs.2⟩⟩

theorem mem_inducedSubcomplex {X : PreAbstractSimplicialComplex V} {W : Set V} {σ : Finset V} :
    σ ∈ inducedSubcomplex X W ↔ σ ∈ X ∧ (σ : Set V) ⊆ W := Iff.rfl

theorem mem_augFaces_inducedSubcomplex {X : PreAbstractSimplicialComplex V} {W : Set V}
    {σ : Finset V} : σ ∈ augFaces (inducedSubcomplex X W) ↔ σ ∈ augFaces X ∧ (σ : Set V) ⊆ W := by
  rcases σ.eq_empty_or_nonempty with rfl | h
  · simp [empty_mem_augFaces]
  · rw [mem_augFaces_of_nonempty h, mem_augFaces_of_nonempty h, mem_inducedSubcomplex]

open Classical in
/-- The embedding of the vertices for the copy with the index `j`: a vertex `v ∈ W` is mapped to the
common vertex `(v, none)`, and a vertex `v ∉ W` to the vertex `(v, some j)`. -/
noncomputable def copyEmbedding (W : Set V) (j : J) : V ↪ V × Option J where
  toFun v := (v, if v ∈ W then none else some j)
  inj' _ _ h := congrArg Prod.fst h

theorem copyEmbedding_of_mem {W : Set V} {v : V} (hv : v ∈ W) (j : J) :
    copyEmbedding W j v = (v, none) := Prod.ext rfl (ite_eq_left hv)

theorem copyEmbedding_of_notMem {W : Set V} {v : V} (hv : v ∉ W) (j : J) :
    copyEmbedding W j v = (v, some j) := Prod.ext rfl (ite_eq_right hv)

/-- **Glued copies.** The complex that arises from disjoint copies of `X`, one for each `j` in `J`,
by identification of the copies of the induced subcomplex on `W`. The vertices of this subcomplex
are `(v, none)` with `v ∈ W`, and the further vertices of the copy with the index `j` are
`(v, some j)` with `v ∉ W`. -/
def gluedCopies (X : PreAbstractSimplicialComplex V) (W : Set V) (J : Type*) :
    PreAbstractSimplicialComplex (V × Option J) where
  faces := {s | ∃ (j : J) (t : Finset V), t ∈ X ∧ t.map (copyEmbedding W j) = s}
  isRelLowerSet_faces := by
    rintro _ ⟨j, t, ht, rfl⟩
    refine ⟨(X.isRelLowerSet_faces ht).1.map, fun s hs hne => ?_⟩
    obtain ⟨u, hu, rfl⟩ := subset_map_iff.1 hs
    exact ⟨j, u, (X.isRelLowerSet_faces ht).2 hu (map_nonempty.1 hne), rfl⟩

variable {X : PreAbstractSimplicialComplex V} {W : Set V}

theorem mem_gluedCopies {s : Finset (V × Option J)} :
    s ∈ gluedCopies X W J ↔ ∃ (j : J) (t : Finset V), t ∈ X ∧ t.map (copyEmbedding W j) = s :=
  Iff.rfl

theorem mem_augFaces_gluedCopies [Nonempty J] {s : Finset (V × Option J)} :
    s ∈ augFaces (gluedCopies X W J) ↔
      ∃ (j : J) (t : Finset V), t ∈ augFaces X ∧ t.map (copyEmbedding W j) = s := by
  constructor
  · rintro (rfl | ⟨j, t, ht, rfl⟩)
    · exact ⟨Classical.arbitrary J, ∅, .inl rfl, map_empty _⟩
    · exact ⟨j, t, .inr ht, rfl⟩
  · rintro ⟨j, t, rfl | ht, rfl⟩
    · exact .inl (map_empty _)
    · exact .inr ⟨j, t, ht, rfl⟩

/-- The copies of a face of the induced subcomplex are the same. -/
theorem map_copyEmbedding_eq {t : Finset V} (ht : (t : Set V) ⊆ W) (i j : J) :
    t.map (copyEmbedding W i) = t.map (copyEmbedding W j) := by
  classical
  rw [map_eq_image, map_eq_image]
  exact image_congr fun v hv => by
    rw [copyEmbedding_of_mem (ht hv), copyEmbedding_of_mem (ht hv)]

/-- If a copy of `t` lies in a copy of `s`, then `t ⊆ s`, and the copies have the same index or `t`
is a set of vertices in `W`. -/
theorem map_copyEmbedding_subset_iff {s t : Finset V} {i j : J} :
    t.map (copyEmbedding W i) ⊆ s.map (copyEmbedding W j) ↔ t ⊆ s ∧ (i = j ∨ (t : Set V) ⊆ W) := by
  constructor
  · intro h
    have key : ∀ v ∈ t, v ∈ s ∧ (v ∈ W ∨ i = j) := by
      intro v hv
      obtain ⟨w, hw, hwv⟩ := mem_map.1 (h (mem_map_of_mem _ hv))
      obtain rfl : w = v := congrArg Prod.fst hwv
      refine ⟨hw, or_iff_not_imp_left.2 fun hvW => ?_⟩
      rw [copyEmbedding_of_notMem hvW, copyEmbedding_of_notMem hvW] at hwv
      exact (Option.some.inj (congrArg Prod.snd hwv)).symm
    refine ⟨fun v hv => (key v hv).1, or_iff_not_imp_left.2 fun hij v hv => ?_⟩
    exact (key v (mem_coe.1 hv)).2.resolve_right hij
  · rintro ⟨h, rfl | hW⟩
    · exact map_subset_map.2 h
    · rw [map_copyEmbedding_eq hW i j]
      exact map_subset_map.2 h

theorem map_copyEmbedding_inj {s t : Finset V} {i j : J} (hs : ¬ (s : Set V) ⊆ W) :
    s.map (copyEmbedding W i) = t.map (copyEmbedding W j) ↔ s = t ∧ i = j := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := map_copyEmbedding_subset_iff.1 h.le
    obtain ⟨h3, -⟩ := map_copyEmbedding_subset_iff.1 h.ge
    exact ⟨h1.antisymm h3, h2.resolve_right hs⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **An induction principle.** A property that holds for the copies of `X` and is preserved by
unions of complexes that meet in the copy of the induced subcomplex on `W` holds for the glued
complex. -/
theorem gluedCopies_induction [DecidableEq V] [DecidableEq J] [Finite J] [Nonempty J]
    (P : PreAbstractSimplicialComplex (V × Option J) → Prop)
    (hX : ∀ j : J, P (X.map (copyEmbedding W j)))
    (hsup : ∀ (K : PreAbstractSimplicialComplex (V × Option J)) (j : J), P K →
      K ⊓ X.map (copyEmbedding W j) = (inducedSubcomplex X W).map (copyEmbedding W j) →
      P (K ⊔ X.map (copyEmbedding W j))) : P (gluedCopies X W J) := by
  classical
  have := Fintype.ofFinite J
  have hmap : ∀ (Y : PreAbstractSimplicialComplex V) (j : J) (s : Finset (V × Option J)),
      s ∈ Y.map (copyEmbedding W j) ↔ ∃ t ∈ Y, t.map (copyEmbedding W j) = s := fun Y j s => by
    rw [mem_map_iff]
    simp only [map_eq_image]
  have key : ∀ I : Finset J, I.Nonempty → ∃ K : PreAbstractSimplicialComplex (V × Option J),
      (∀ s, s ∈ K ↔ ∃ j ∈ I, ∃ t ∈ X, t.map (copyEmbedding W j) = s) ∧ P K := by
    intro I hI
    induction hI using Finset.Nonempty.cons_induction with
    | singleton j => exact ⟨_, fun s => by simp [hmap], hX j⟩
    | cons j I hj hI ih =>
      obtain ⟨K, hK, hPK⟩ := ih
      refine ⟨K ⊔ X.map (copyEmbedding W j), fun s => ?_, hsup K j hPK ?_⟩
      · change s ∈ K ∨ s ∈ X.map (copyEmbedding W j) ↔ _
        rw [hK, hmap]
        simp only [mem_cons, exists_eq_or_imp]
        exact or_comm
      · refine SetLike.ext fun s => ?_
        change s ∈ K ∧ s ∈ X.map (copyEmbedding W j) ↔ _
        rw [hK, hmap, hmap]
        constructor
        · rintro ⟨⟨i, hi, t, ht, rfl⟩, u, hu, h⟩
          obtain ⟨h1, h2⟩ := map_copyEmbedding_subset_iff.1 h.le
          have h3 := h2.resolve_left fun h => hj (h ▸ hi)
          exact ⟨u, ⟨hu, h3⟩, h⟩
        · rintro ⟨t, ⟨ht, htW⟩, rfl⟩
          obtain ⟨i, hi⟩ := hI
          exact ⟨⟨i, hi, t, ht, map_copyEmbedding_eq htW i j⟩, t, ht, rfl⟩
  obtain ⟨K, hK, hPK⟩ := key univ univ_nonempty
  convert hPK using 1
  exact SetLike.ext fun s => by simp [hK, mem_gluedCopies]

/-- **Glued copies of constructible complexes.** If `X` is constructible of dimension `n` and the
induced subcomplex on `W` is constructible of dimension `n - 1`, then the glued complex is
constructible of dimension `n`. -/
theorem isConstructible_gluedCopies [DecidableEq V] [Finite J] [Nonempty J] {n : ℕ}
    (hX : IsConstructible X (n + 1)) (hW : IsConstructible (inducedSubcomplex X W) n) :
    IsConstructible (gluedCopies X W J) (n + 1) := by
  classical
  refine gluedCopies_induction (IsConstructible · (n + 1))
    (fun j => (ConstructibleComplexes.isConstructible_map_iff (copyEmbedding W j).injective).2 hX)
    fun K j hK h => .sup hK
      ((ConstructibleComplexes.isConstructible_map_iff (copyEmbedding W j).injective).2 hX) ?_
  rw [h]
  exact (ConstructibleComplexes.isConstructible_map_iff (copyEmbedding W j).injective).2 hW

/-- **Glued copies of Cohen–Macaulay complexes** (Proposition 2.3 of arXiv:1504.04279). Let `X` be a
finite Cohen–Macaulay complex, and let the induced subcomplex on `W` be Cohen–Macaulay of
codimension at most one: the number of vertices of some face in `W` is at least the number of
vertices of every face of `X` minus one. Then the glued complex is Cohen–Macaulay. -/
theorem isCohenMacaulay_gluedCopies [DecidableEq V] [DecidableEq J] [Finite V] [Finite J]
    [Nonempty J] {R : Type*} [CommRing R] (hX : IsCohenMacaulay R X)
    (hW : IsCohenMacaulay R (inducedSubcomplex X W))
    (hdim : ∃ τ ∈ augFaces (inducedSubcomplex X W), ∀ σ ∈ X, #σ ≤ #τ + 1) :
    IsCohenMacaulay R (gluedCopies X W J) := by
  classical
  by_cases hR : Nontrivial R
  swap
  · have := not_nontrivial_iff_subsingleton.1 hR
    exact isCohenMacaulay_of_subsingleton
  -- Cohen–Macaulay complexes are pure
  have hpure : ∀ {Y : PreAbstractSimplicialComplex V}, IsCohenMacaulay R Y → ∀ ρ ∈ augFaces Y,
      ∀ σ ∈ augFaces Y, ∃ τ ∈ augFaces Y, σ ⊆ τ ∧ #ρ ≤ #τ := by
    intro Y hY ρ hρ σ hσ
    obtain ⟨τ, hστ, hτ⟩ := (Set.toFinite (augFaces Y)).exists_le_maximal hσ
    refine ⟨τ, hτ.prop, hστ, ?_⟩
    rcases hρ with rfl | hρ
    · simp
    rcases hτ.prop with h0 | hτY
    · have := hτ.2 (.inr hρ) (h0 ▸ empty_subset _)
      exact card_le_card this
    · exact hY.card_le_of_maximal ⟨hτY, fun ω hω h => hτ.2 (.inr hω) h⟩ hρ
  obtain ⟨ρ, hρX, hρ⟩ := Set.exists_max_image (augFaces X) card (Set.toFinite _)
    ⟨∅, empty_mem_augFaces⟩
  obtain ⟨ω, hω, hωX⟩ := hdim
  have hρω : #ρ - 1 ≤ #ω := by
    rcases hρX with rfl | h
    · simp
    · have := hωX ρ h
      omega
  -- the copies of a pure complex are pure
  have hcopy : ∀ {Y : PreAbstractSimplicialComplex V} {n : ℕ} (j : J),
      (∀ σ ∈ augFaces Y, ∃ τ ∈ augFaces Y, σ ⊆ τ ∧ n ≤ #τ) →
      ∀ σ ∈ augFaces (Y.map (copyEmbedding W j)), ∃ τ ∈ augFaces (Y.map (copyEmbedding W j)),
        σ ⊆ τ ∧ n ≤ #τ := by
    intro Y n j hY σ hσ
    obtain ⟨s, hs, rfl⟩ := mem_augFaces_map_iff.1 hσ
    obtain ⟨t, ht, hst, hn⟩ := hY s hs
    exact ⟨_, mem_augFaces_map_iff.2 ⟨t, ht, rfl⟩, image_subset_image hst,
      by rwa [card_image_of_injective _ (copyEmbedding W j).injective]⟩
  have hmapCM : ∀ {Y : PreAbstractSimplicialComplex V} (j : J), IsCohenMacaulay R Y →
      IsCohenMacaulay R (Y.map (copyEmbedding W j)) := fun j hY =>
    (isCohenMacaulay_map_iff (copyEmbedding W j).injective).2 hY
  have hXcard : ∀ (j : J), ∀ σ ∈ X.map (copyEmbedding W j), #σ ≤ #ρ := by
    intro j σ hσ
    obtain ⟨s, hs, rfl⟩ := mem_map_iff.1 hσ
    exact card_image_le.trans (hρ s (.inr hs))
  refine (gluedCopies_induction (fun K => IsCohenMacaulay R K ∧
    (∀ σ ∈ augFaces K, ∃ τ ∈ augFaces K, σ ⊆ τ ∧ #ρ ≤ #τ) ∧ ∀ σ ∈ K, #σ ≤ #ρ)
    (fun j => ⟨hmapCM j hX, hcopy j (hpure hX ρ hρX), hXcard j⟩) ?_).1
  rintro K j ⟨h1, h2, h3⟩ h
  have h4 : ∀ σ ∈ K ⊔ X.map (copyEmbedding W j), #σ ≤ #ρ := fun σ hσ =>
    hσ.elim (h3 σ) (hXcard j σ)
  refine ⟨isCohenMacaulay_sup h1 (hmapCM j hX) (h ▸ hmapCM j hW) h2
    (hcopy j (hpure hX ρ hρX)) ?_ h4, fun σ hσ => ?_, h4⟩
  · rw [h]
    exact hcopy j fun σ hσ => (hpure hW ω hω σ hσ).imp fun τ hτ =>
      ⟨hτ.1, hτ.2.1, hρω.trans hτ.2.2⟩
  · rw [augFaces_sup_eq_union] at hσ ⊢
    rcases hσ with hσ | hσ
    · obtain ⟨τ, h5, h6⟩ := h2 σ hσ
      exact ⟨τ, .inl h5, h6⟩
    · obtain ⟨τ, h5, h6⟩ := hcopy j (hpure hX ρ hρX) σ hσ
      exact ⟨τ, .inr h5, h6⟩

/-- **The numbers of faces of glued copies.** The glued complex has the faces of the induced
subcomplex and, for every copy, the other faces of `X`. -/
theorem faceCount_gluedCopies [Finite V] [Fintype J] [Nonempty J] (k : ℕ) :
    (gluedCopies X W J).faceCount k = (inducedSubcomplex X W).faceCount k +
      Fintype.card J * {σ | σ ∈ X ∧ ¬ (σ : Set V) ⊆ W ∧ #σ = k + 1}.ncard := by
  classical
  let B : Set (Finset V) := {σ | σ ∈ X ∧ ¬ (σ : Set V) ⊆ W ∧ #σ = k + 1}
  let i₀ : J := Classical.arbitrary J
  have h1 : {s | s ∈ gluedCopies X W J ∧ #s = k + 1} =
      (Finset.map (copyEmbedding W i₀)) '' {σ | σ ∈ inducedSubcomplex X W ∧ #σ = k + 1} ∪
      (fun p : J × Finset V => p.2.map (copyEmbedding W p.1)) '' (Set.univ ×ˢ B) := by
    ext s
    constructor
    · rintro ⟨⟨j, t, ht, rfl⟩, hs⟩
      rw [card_map] at hs
      by_cases htW : (t : Set V) ⊆ W
      · exact .inl ⟨t, ⟨⟨ht, htW⟩, hs⟩, map_copyEmbedding_eq htW _ _⟩
      · exact .inr ⟨(j, t), ⟨Set.mem_univ _, ht, htW, hs⟩, rfl⟩
    · rintro (⟨t, ⟨⟨ht, -⟩, hs⟩, rfl⟩ | ⟨⟨j, t⟩, ⟨-, ht, -, hs⟩, rfl⟩)
      · exact ⟨⟨i₀, t, ht, rfl⟩, by rw [card_map, hs]⟩
      · exact ⟨⟨j, t, ht, rfl⟩, by rw [card_map, hs]⟩
  have hinj : Set.InjOn (fun p : J × Finset V => p.2.map (copyEmbedding W p.1))
      (Set.univ ×ˢ B) := by
    rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ - h
    obtain ⟨rfl, rfl⟩ := (map_copyEmbedding_inj hs.2.1).1 h
    rfl
  rw [faceCount_def, faceCount_def, h1, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (map_injective _), hinj.ncard_image, Set.ncard_prod,
    Set.ncard_univ, Nat.card_eq_fintype_card]
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ⟨⟨-, ht⟩, -⟩, rfl⟩ ⟨⟨j, s⟩, ⟨-, hs⟩, h⟩
    have h2 : s = t := ((map_copyEmbedding_inj hs.2.1).1 h).1
    exact hs.2.1 (h2 ▸ ht)

end TopComb
