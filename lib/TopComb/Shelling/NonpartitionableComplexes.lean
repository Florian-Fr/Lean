module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import TopComb.ConstructibleComplexes.GluedCopies
public import TopComb.Shelling.ColexShelling
public import TopComb.Shelling.Partitionable

/-!
# Cohen–Macaulay complexes that are not partitionable

R. P. Stanley and A. Garsia asked whether every Cohen–Macaulay complex is partitionable. This module
contains the counterexamples of A. M. Duval, B. Goeckner, C. J. Klivans and J. L. Martin. They glue
copies of a complex `X` along an induced subcomplex `A` such that the relative complex `X \ A` is
not partitionable.

* `TopComb.IsPartitionableFamily Φ`: a family of sets, for example the faces of a relative complex,
  is the disjoint union of intervals whose upper ends are the maximal members;
  `TopComb.isPartitionableComplex_iff`: the relation to partitionable complexes.
* `TopComb.not_isPartitionableComplex_gluedCopies`: **if the relative complex is not partitionable
  and there are more copies than faces of the induced subcomplex, then the glued complex is not
  partitionable**.
* `TopComb.relativeFacets`, `TopComb.relativeVertices`: a complex with 10 vertices and 14 facets and
  a set of 7 of its vertices; `TopComb.not_isPartitionableFamily_relative`: the relative complex is
  not partitionable.
* `TopComb.isConstructible_glued`, `TopComb.isCohenMacaulay_glued`,
  `TopComb.not_isPartitionableComplex_glued`: **three or more copies give a constructible, and so
  Cohen–Macaulay, complex that is not partitionable**.
* `TopComb.faceCount_glued_three`, `TopComb.hNumber_glued_three`: the f-vector and the h-vector of
  the complex with three copies.

## References

* A. M. Duval, B. Goeckner, C. J. Klivans, J. L. Martin, *A non-partitionable Cohen–Macaulay
  simplicial complex*, Adv. Math. 299 (2016), 381–395, arXiv:1504.04279.
* G. M. Ziegler, *Shelling polyhedral 3-balls and 4-polytopes*, Discrete Comput. Geom. 19 (1998),
  159–174.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

namespace TopComb

variable {V J : Type*}

/-! ### Partitionable families -/

/-- A family `Φ` of finite sets is **partitionable** (Definition 2.5 of arXiv:1504.04279) if there
is a member `R F ⊆ F` for every maximal member `F` such that `Φ` is the disjoint union of the
intervals `[R F, F]`. This is used for the faces of a complex, with the empty face, and for the
faces of a relative complex. -/
def IsPartitionableFamily (Φ : Set (Finset V)) : Prop :=
  ∃ R : Finset V → Finset V, (∀ F, Maximal (· ∈ Φ) F → R F ∈ Φ ∧ R F ⊆ F) ∧
    ∀ σ ∈ Φ, ∃! F, Maximal (· ∈ Φ) F ∧ R F ⊆ σ ∧ σ ⊆ F

/-- A complex is partitionable, with facets with `d` elements, if and only if it is finite, all
maximal faces have `d` elements, and the family of its faces, with the empty face, is
partitionable. -/
theorem isPartitionableComplex_iff {K : PreAbstractSimplicialComplex V} {d : ℕ} :
    IsPartitionableComplex K d ↔ (augFaces K).Finite ∧
      (∀ F, Maximal (· ∈ augFaces K) F → #F = d) ∧ IsPartitionableFamily (augFaces K) := by
  classical
  constructor
  · rintro ⟨m, F, R, h⟩
    have hmax : ∀ G, Maximal (· ∈ augFaces K) G ↔ ∃ j, F j = G := by
      intro G
      constructor
      · intro hG
        obtain ⟨j, ⟨-, hj⟩, -⟩ := h.existsUnique G hG.prop
        exact ⟨j, (hG.eq_of_le (h.mem j) hj).symm⟩
      · rintro ⟨j, rfl⟩
        refine ⟨h.mem j, fun G hG hle => ?_⟩
        obtain ⟨i, ⟨-, hi⟩, -⟩ := h.existsUnique G hG
        have h1 : F j = F i := eq_of_subset_of_card_le (hle.trans hi)
          (by rw [h.card_eq, h.card_eq])
        exact hi.trans h1.ge
    let R' : Finset V → Finset V := fun G => if hG : ∃ j, F j = G then R hG.choose else ∅
    have hR' : ∀ j, R' (F j) = R j := fun j => by
      have hj : ∃ i, F i = F j := ⟨j, rfl⟩
      simp only [R']
      rw [dite_eq_left hj, h.injective hj.choose_spec]
    refine ⟨?_, fun G hG => ?_, R', fun G hG => ?_, fun σ hσ => ?_⟩
    · refine (univ.biUnion fun j => (F j).powerset).finite_toSet.subset fun σ hσ => ?_
      obtain ⟨j, ⟨-, hj⟩, -⟩ := h.existsUnique σ hσ
      exact mem_coe.2 (mem_biUnion.2 ⟨j, mem_univ _, mem_powerset.2 hj⟩)
    · obtain ⟨j, rfl⟩ := (hmax G).1 hG
      exact h.card_eq j
    · obtain ⟨j, rfl⟩ := (hmax G).1 hG
      rw [hR']
      exact ⟨h.mem_of_subset (h.subset j), h.subset j⟩
    · obtain ⟨j, hj, huniq⟩ := h.existsUnique σ hσ
      refine ⟨F j, ⟨(hmax _).2 ⟨j, rfl⟩, by rw [hR']; exact hj.1, hj.2⟩, ?_⟩
      rintro G ⟨hG, h1, h2⟩
      obtain ⟨i, rfl⟩ := (hmax G).1 hG
      rw [hR'] at h1
      rw [huniq i ⟨h1, h2⟩]
  · rintro ⟨hfin, hcard, R, hR, h⟩
    have hfin' : {F | Maximal (· ∈ augFaces K) F}.Finite := hfin.subset fun F hF => hF.prop
    let e := hfin'.toFinset.equivFin.symm
    have he : ∀ j, Maximal (· ∈ augFaces K) (e j).1 := fun j => hfin'.mem_toFinset.1 (e j).2
    refine ⟨_, fun j => (e j).1, fun j => R (e j).1, fun j => hcard _ (he j), fun j => (he j).prop,
      fun j => (hR _ (he j)).2, fun σ hσ => ?_⟩
    obtain ⟨F, ⟨hF, h1, h2⟩, huniq⟩ := h σ hσ
    have hF' : (e (e.symm ⟨F, hfin'.mem_toFinset.2 hF⟩)).1 = F := by rw [e.apply_symm_apply]
    refine ⟨e.symm ⟨F, hfin'.mem_toFinset.2 hF⟩, ?_, fun j hj => ?_⟩
    · dsimp only
      rw [hF']
      exact ⟨h1, h2⟩
    · rw [Equiv.eq_symm_apply]
      exact Subtype.ext (huniq _ ⟨he j, hj⟩)

/-! ### Partitions of glued copies -/

/-- The faces of `X`, with the empty face, that do not lie in the induced subcomplex on `W`. These
are the faces of the relative complex. -/
def relativeFaces (X : PreAbstractSimplicialComplex V) (W : Set V) : Set (Finset V) :=
  {σ | σ ∈ augFaces X ∧ ¬ (σ : Set V) ⊆ W}

variable {X : PreAbstractSimplicialComplex V} {W : Set V}

theorem maximal_relativeFaces_iff {F : Finset V} :
    Maximal (· ∈ relativeFaces X W) F ↔ Maximal (· ∈ augFaces X) F ∧ ¬ (F : Set V) ⊆ W := by
  constructor
  · intro h
    exact ⟨⟨h.prop.1, fun G hG hle => h.2 ⟨hG, fun hGW => h.prop.2 ((coe_subset.2 hle).trans hGW)⟩
      hle⟩, h.prop.2⟩
  · rintro ⟨h, hW⟩
    exact ⟨⟨h.prop, hW⟩, fun G hG hle => h.2 hG.1 hle⟩

theorem maximal_map_copyEmbedding_iff [Nonempty J] {F : Finset V} (hF : ¬ (F : Set V) ⊆ W) (j : J) :
    Maximal (· ∈ augFaces (gluedCopies X W J)) (F.map (copyEmbedding W j)) ↔
      Maximal (· ∈ relativeFaces X W) F := by
  rw [maximal_relativeFaces_iff, and_iff_left hF]
  constructor
  · intro h
    obtain ⟨i, t, ht, hti⟩ := mem_augFaces_gluedCopies.1 h.prop
    obtain ⟨rfl, rfl⟩ := (map_copyEmbedding_inj hF).1 hti.symm
    exact ⟨ht, fun G hG hle => map_subset_map.1 (h.2 (mem_augFaces_gluedCopies.2 ⟨j, G, hG, rfl⟩)
      (map_subset_map.2 hle))⟩
  · intro h
    refine ⟨mem_augFaces_gluedCopies.2 ⟨j, F, h.prop, rfl⟩, fun G hG hle => ?_⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_augFaces_gluedCopies.1 hG
    obtain ⟨h1, h2⟩ := map_copyEmbedding_subset_iff.1 hle
    obtain rfl := h2.resolve_right hF
    exact map_subset_map.2 (h.2 ht h1)

/-- **A copy that avoids given faces.** Let the glued complex be partitionable, and let `B` be a set
of faces of the induced subcomplex with fewer elements than there are copies. Then the partition
gives, for one of the copies, intervals `[r F, F]` in `X` for the facets `F` that are not in the
induced subcomplex, such that every face of the relative complex lies in exactly one of these
intervals, and no member of `B` lies in one of them. -/
theorem exists_copy_of_isPartitionableFamily [Fintype J] (B : Finset (Finset V))
    (hB : ∀ b ∈ B, b ∈ augFaces X ∧ (b : Set V) ⊆ W) (hc : #B < Fintype.card J)
    (h : IsPartitionableFamily (augFaces (gluedCopies X W J))) : ∃ r : Finset V → Finset V,
      (∀ F, Maximal (· ∈ relativeFaces X W) F → r F ∈ augFaces X ∧ r F ⊆ F ∧
        ∀ b ∈ B, ¬ (r F ⊆ b ∧ b ⊆ F)) ∧
      ∀ σ ∈ relativeFaces X W, ∃! F, Maximal (· ∈ relativeFaces X W) F ∧ r F ⊆ σ ∧ σ ⊆ F := by
  classical
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨R, hR, hun⟩ := h
  -- the lower ends as faces of `X`
  have hr : ∀ (j : J) (F : Finset V), ∃ u, Maximal (· ∈ relativeFaces X W) F →
      u ∈ augFaces X ∧ u ⊆ F ∧ u.map (copyEmbedding W j) = R (F.map (copyEmbedding W j)) := by
    intro j F
    by_cases hF : Maximal (· ∈ relativeFaces X W) F
    · obtain ⟨-, h2⟩ := hR _ ((maximal_map_copyEmbedding_iff hF.prop.2 j).2 hF)
      obtain ⟨u, hu, h3⟩ := subset_map_iff.1 h2
      exact ⟨u, fun _ => ⟨augFaces_down _ hF.prop.1 _ hu, hu, h3.symm⟩⟩
    · exact ⟨∅, fun h => absurd h hF⟩
  choose r hr using hr
  -- a copy that avoids `B`
  obtain ⟨j, hj⟩ : ∃ j, ∀ F, Maximal (· ∈ relativeFaces X W) F →
      ∀ b ∈ B, ¬ (r j F ⊆ b ∧ b ⊆ F) := by
    by_contra! hcon
    choose F hF b hb hrb hbF using hcon
    refine absurd (Fintype.card_le_of_injective (fun j => (⟨b j, hb j⟩ : B)) fun i j hij => ?_)
      (by rw [Fintype.card_coe]; omega)
    have hbij : b i = b j := congrArg Subtype.val hij
    obtain ⟨hbX, hbW⟩ := hB _ (hb i)
    have key : ∀ i₁ j₁ : J, b j₁ = b i₁ → (Maximal (· ∈ augFaces (gluedCopies X W J))
        ((F j₁).map (copyEmbedding W j₁)) ∧ R ((F j₁).map (copyEmbedding W j₁)) ⊆
        (b i₁).map (copyEmbedding W i₁) ∧ (b i₁).map (copyEmbedding W i₁) ⊆
        (F j₁).map (copyEmbedding W j₁)) := by
      intro i₁ j₁ e
      have hW₁ := (hB _ (hb i₁)).2
      refine ⟨(maximal_map_copyEmbedding_iff (hF j₁).prop.2 j₁).2 (hF j₁), ?_, ?_⟩
      · rw [← (hr j₁ _ (hF j₁)).2.2, map_copyEmbedding_eq hW₁ i₁ j₁, ← e]
        exact map_subset_map.2 (hrb j₁)
      · rw [map_copyEmbedding_eq hW₁ i₁ j₁, ← e]
        exact map_subset_map.2 (hbF j₁)
    have h1 := (hun _ (mem_augFaces_gluedCopies.2 ⟨i, _, hbX, rfl⟩)).unique (key i i rfl)
      (key i j hbij.symm)
    exact ((map_copyEmbedding_inj (hF i).prop.2).1 h1).2
  refine ⟨r j, fun F hF => ⟨(hr j F hF).1, (hr j F hF).2.1, hj F hF⟩, fun σ hσ => ?_⟩
  obtain ⟨G, ⟨hG, h1, h2⟩, huniq⟩ := hun _ (mem_augFaces_gluedCopies.2 ⟨j, σ, hσ.1, rfl⟩)
  obtain ⟨i, F, hFX, rfl⟩ := mem_augFaces_gluedCopies.1 hG.prop
  obtain ⟨hσF, h3⟩ := map_copyEmbedding_subset_iff.1 h2
  obtain rfl := h3.resolve_right hσ.2
  have hFW : ¬ (F : Set V) ⊆ W := fun h => hσ.2 ((coe_subset.2 hσF).trans h)
  have hF := (maximal_map_copyEmbedding_iff hFW j).1 hG
  refine ⟨F, ⟨hF, ?_, hσF⟩, fun F' hF' => ?_⟩
  · rw [← (hr j F hF).2.2] at h1
    exact map_subset_map.1 h1
  · obtain ⟨h4, h5, h6⟩ := hF'
    have h7 := huniq (F'.map (copyEmbedding W j))
      ⟨(maximal_map_copyEmbedding_iff h4.prop.2 j).2 h4, by
        rw [← (hr j F' h4).2.2]
        exact map_subset_map.2 h5, map_subset_map.2 h6⟩
    exact ((map_copyEmbedding_inj h4.prop.2).1 h7).1

/-- **Glued copies that are not partitionable** (Theorem 3.1 of arXiv:1504.04279). Let `X` be a
finite complex such that the relative complex of the faces that do not lie in the induced subcomplex
`A` on `W` is not partitionable. If the number of copies is greater than the number of faces of `A`,
with the empty face, then the glued complex is not partitionable. -/
theorem not_isPartitionableComplex_gluedCopies [Finite V] [Fintype J]
    (hc : (augFaces (inducedSubcomplex X W)).ncard < Fintype.card J)
    (h : ¬ IsPartitionableFamily (relativeFaces X W)) (d : ℕ) :
    ¬ IsPartitionableComplex (gluedCopies X W J) d := by
  classical
  intro hP
  let B := (Set.toFinite (augFaces (inducedSubcomplex X W))).toFinset
  have hB : ∀ b, b ∈ B ↔ b ∈ augFaces X ∧ (b : Set V) ⊆ W := fun b =>
    (Set.Finite.mem_toFinset _).trans mem_augFaces_inducedSubcomplex
  obtain ⟨r, hr, h1⟩ := exists_copy_of_isPartitionableFamily B (fun b hb => (hB b).1 hb)
    (by rwa [← Set.ncard_eq_toFinset_card]) (isPartitionableComplex_iff.1 hP).2.2
  refine h ⟨r, fun F hF => ⟨⟨(hr F hF).1, fun hW => ?_⟩, (hr F hF).2.1⟩, h1⟩
  exact (hr F hF).2.2 _ ((hB _).2 ⟨(hr F hF).1, hW⟩) ⟨Subset.rfl, (hr F hF).2.1⟩

/-! ### The relative complex -/

/-- The 14 facets of a shellable complex with 10 vertices (Section 3 of arXiv:1504.04279), in the
order of a shelling. It is a subcomplex of a ball of dimension three constructed by
G. M. Ziegler. -/
def relativeFacets : Fin 14 → Finset (Fin 10) :=
  ![{1, 2, 4, 9}, {1, 2, 6, 9}, {1, 5, 6, 9}, {1, 5, 8, 9}, {1, 4, 8, 9}, {1, 4, 5, 8},
    {1, 4, 5, 7}, {4, 5, 7, 8}, {1, 2, 5, 6}, {0, 1, 2, 5}, {0, 2, 5, 6}, {0, 1, 2, 3},
    {1, 2, 3, 4}, {1, 3, 4, 7}]

/-- The seven vertices of the induced subcomplex along which the copies are glued. -/
def relativeVertices : Finset (Fin 10) := {0, 2, 3, 4, 6, 7, 8}

/-- The five facets of the induced subcomplex, in the order of a shelling. -/
def inducedFacets : Fin 5 → Finset (Fin 10) :=
  ![{0, 2, 6}, {0, 2, 3}, {2, 3, 4}, {3, 4, 7}, {4, 7, 8}]

theorem isShellingOrder_relativeFacets : IsShellingOrder 3 relativeFacets := by
  rw [isShellingOrder_iff_diff_singleton]
  decide +kernel

theorem isShellingOrder_inducedFacets : IsShellingOrder 2 inducedFacets := by
  rw [isShellingOrder_iff_diff_singleton]
  decide +kernel

theorem inducedSubcomplex_relativeFacets :
    inducedSubcomplex (ofFacets relativeFacets) relativeVertices = ofFacets inducedFacets := by
  have h : ∀ σ : Finset (Fin 10), ((∃ i, σ ⊆ relativeFacets i) ∧ σ ⊆ relativeVertices) ↔
      ∃ i, σ ⊆ inducedFacets i := by
    have h1 : ∀ i, ∃ j, relativeFacets i ∩ relativeVertices ⊆ inducedFacets j := by decide +kernel
    have h2 : ∀ j, inducedFacets j ⊆ relativeVertices ∧
        ∃ i, inducedFacets j ⊆ relativeFacets i := by decide +kernel
    intro σ
    constructor
    · rintro ⟨⟨i, hi⟩, hσ⟩
      exact (h1 i).imp fun j hj => (subset_inter hi hσ).trans hj
    · rintro ⟨j, hj⟩
      exact ⟨(h2 j).2.imp fun i hi => hj.trans hi, hj.trans (h2 j).1⟩
  refine SetLike.ext fun σ => ?_
  rw [mem_inducedSubcomplex, mem_ofFacets_iff, mem_ofFacets_iff, coe_subset, and_assoc, h]

theorem mem_relativeFaces_relativeFacets {σ : Finset (Fin 10)} :
    σ ∈ relativeFaces (ofFacets relativeFacets) relativeVertices ↔
      (∃ i, σ ⊆ relativeFacets i) ∧ ¬ σ ⊆ relativeVertices := by
  rw [relativeFaces, Set.mem_ofPred_eq, coe_subset]
  refine and_congr_left fun h => ?_
  have hne : σ.Nonempty := nonempty_iff_ne_empty.2 fun h0 => h (h0 ▸ empty_subset _)
  rw [mem_augFaces_of_nonempty hne, mem_ofFacets_iff, and_iff_right hne]

theorem maximal_relativeFaces_relativeFacets {F : Finset (Fin 10)} :
    Maximal (· ∈ relativeFaces (ofFacets relativeFacets) relativeVertices) F ↔
      ∃ i, relativeFacets i = F := by
  have hc := IsShellingOrder.card_eq isShellingOrder_relativeFacets
  constructor
  · intro h
    obtain ⟨⟨i, hi⟩, hW⟩ := mem_relativeFaces_relativeFacets.1 h.prop
    exact ⟨i, (h.eq_of_le (mem_relativeFaces_relativeFacets.2
      ⟨⟨i, Subset.rfl⟩, fun h => hW (hi.trans h)⟩) hi).symm⟩
  · rintro ⟨i, rfl⟩
    have h : ∀ i, ¬ relativeFacets i ⊆ relativeVertices := by decide
    refine ⟨mem_relativeFaces_relativeFacets.2 ⟨⟨i, Subset.rfl⟩, h i⟩, fun G hG hle => ?_⟩
    obtain ⟨⟨j, hj⟩, -⟩ := mem_relativeFaces_relativeFacets.1 hG
    have h1 : relativeFacets i = relativeFacets j :=
      eq_of_subset_of_card_le (hle.trans hj) (by rw [hc, hc])
    exact hj.trans h1.ge

/-- **The combinatorial argument** (Theorem 3.3 of arXiv:1504.04279). There are no intervals
`[r F, F]` for the facets such that every face of the relative complex lies in exactly one interval,
and such that the edges `{4, 8}` and `{2, 6}` of the induced subcomplex lie in none of them. The
vertex `5` would lie in two intervals. -/
theorem not_exists_intervals (r : Finset (Fin 10) → Finset (Fin 10))
    (hB : ∀ F, Maximal (· ∈ relativeFaces (ofFacets relativeFacets) relativeVertices) F →
      ¬ (r F ⊆ {4, 8} ∧ {4, 8} ⊆ F) ∧ ¬ (r F ⊆ {2, 6} ∧ {2, 6} ⊆ F))
    (h : ∀ σ ∈ relativeFaces (ofFacets relativeFacets) relativeVertices,
      ∃! F, Maximal (· ∈ relativeFaces (ofFacets relativeFacets) relativeVertices) F ∧
        r F ⊆ σ ∧ σ ⊆ F) : False := by
  have hB' : ∀ i, ¬ (r (relativeFacets i) ⊆ {4, 8} ∧ {4, 8} ⊆ relativeFacets i) ∧
      ¬ (r (relativeFacets i) ⊆ {2, 6} ∧ {2, 6} ⊆ relativeFacets i) := fun i =>
    hB _ (maximal_relativeFaces_relativeFacets.2 ⟨i, rfl⟩)
  have hex : ∀ σ : Finset (Fin 10), (∃ i, σ ⊆ relativeFacets i) → ¬ σ ⊆ relativeVertices →
      ∃ i, r (relativeFacets i) ⊆ σ ∧ σ ⊆ relativeFacets i := by
    intro σ h1 h2
    obtain ⟨F, ⟨hF, h3⟩, -⟩ := h σ (mem_relativeFaces_relativeFacets.2 ⟨h1, h2⟩)
    obtain ⟨i, rfl⟩ := maximal_relativeFaces_relativeFacets.1 hF
    exact ⟨i, h3⟩
  have hun : ∀ (σ : Finset (Fin 10)) (i j : Fin 14), ¬ σ ⊆ relativeVertices →
      r (relativeFacets i) ⊆ σ → σ ⊆ relativeFacets i → r (relativeFacets j) ⊆ σ →
      σ ⊆ relativeFacets j → i = j := by
    intro σ i j hσ h1 h2 h3 h4
    refine isShellingOrder_relativeFacets.injective
      ((h σ (mem_relativeFaces_relativeFacets.2 ⟨⟨i, h2⟩, hσ⟩)).unique
        ⟨maximal_relativeFaces_relativeFacets.2 ⟨i, rfl⟩, h1, h2⟩
        ⟨maximal_relativeFaces_relativeFacets.2 ⟨j, rfl⟩, h3, h4⟩)
  -- the argument is used for the edge `{a, c}` equal to `{4, 8}` and to `{2, 6}`
  have key : ∀ (a c e : Fin 10) (i₀ j₀ k₁ k₂ : Fin 14),
      (∀ i, ¬ (r (relativeFacets i) ⊆ {a, c} ∧ {a, c} ⊆ relativeFacets i)) →
      ((∃ i, {a, c, 9} ⊆ relativeFacets i) ∧ (∃ i, {1, a, c} ⊆ relativeFacets i) ∧
        (∃ i, {a, 5} ⊆ relativeFacets i) ∧ (∃ i, {5, e} ⊆ relativeFacets i)) →
      ((∀ i, {a, c, 9} ⊆ relativeFacets i → i = i₀) ∧
        (∀ i, {1, a, c} ⊆ relativeFacets i → i = i₀ ∨ i = j₀) ∧
        (∀ i, {a, 5} ⊆ relativeFacets i → i = j₀ ∨ i = k₁ ∨ i = k₂) ∧
        (∀ i, {5, e} ⊆ relativeFacets i → i = k₁ ∨ i = k₂)) →
      ({a, c} ⊆ relativeFacets i₀ ∧ {a, c} ⊆ relativeFacets j₀ ∧
        ∀ i, i = k₁ ∨ i = k₂ → {a, 5, e} ⊆ relativeFacets i) →
      ({a, c, 9} ∩ {1, a, c} ⊆ ({a, c} : Finset (Fin 10)) ∧
        {a, 5} ∩ {1, a, c} ⊆ ({a, c} : Finset (Fin 10)) ∧
        {a, 5} ∩ {5, e} ⊆ ({5} : Finset (Fin 10))) →
      ∃ i, (i = k₁ ∨ i = k₂) ∧ r (relativeFacets i) ⊆ {5} := by
    rintro a c e i₀ j₀ k₁ k₂ hac ⟨h1, h2, h3, h4⟩ ⟨u1, u2, u3, u4⟩ ⟨w1, w2, w3⟩ ⟨n1, n2, n3⟩
    have hW : ∀ (v : Fin 10) (σ : Finset (Fin 10)), v ∉ relativeVertices → v ∈ σ →
        ¬ σ ⊆ relativeVertices := fun v σ hv hvσ h => hv (h hvσ)
    have h5 : (5 : Fin 10) ∉ relativeVertices := by decide
    have hs : {a, 5} ⊆ ({a, 5, e} : Finset (Fin 10)) ∧ {5, e} ⊆ ({a, 5, e} : Finset (Fin 10)) :=
      ⟨by simp [insert_subset_iff], subset_insert _ _⟩
    obtain ⟨i, hi, hi'⟩ := hex _ h1 (hW 9 _ (by decide) (by simp))
    obtain rfl := u1 i hi'
    obtain ⟨j, hj, hj'⟩ := hex _ h2 (hW 1 _ (by decide) (by simp))
    obtain rfl := (u2 j hj').resolve_left fun h0 => by
      subst h0
      exact hac j ⟨(subset_inter hi hj).trans n1, w1⟩
    obtain ⟨k, hk, hk'⟩ := hex _ h3 (hW 5 _ h5 (by simp))
    have hk₀ := (u3 k hk').resolve_left fun h0 => by
      subst h0
      exact hac k ⟨(subset_inter hk hj).trans n2, w2⟩
    obtain ⟨l, hl, hl'⟩ := hex _ h4 (hW 5 _ h5 (by simp))
    obtain rfl := hun {a, 5, e} k l (hW 5 _ h5 (by simp))
      (hk.trans hs.1) (w3 k hk₀) (hl.trans hs.2) (w3 l (u4 l hl'))
    exact ⟨k, hk₀, (subset_inter hk hl).trans n3⟩
  obtain ⟨i, hi, hi5⟩ := key 4 8 7 4 5 6 7 (fun i => (hB' i).1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨j, hj, hj5⟩ := key 2 6 0 1 8 9 10 (fun i => (hB' i).2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 : ∀ i : Fin 14, i = 6 ∨ i = 7 ∨ i = 9 ∨ i = 10 → {5} ⊆ relativeFacets i := by decide
  have hij := hun {5} i j (by decide) hi5 (h5 i (by tauto)) hj5 (h5 j (by tauto))
  subst hij
  exact absurd ⟨hi, hj⟩ ((by decide : ∀ i : Fin 14, ¬ ((i = 6 ∨ i = 7) ∧ (i = 9 ∨ i = 10))) i)

/-- **The relative complex is not partitionable** (Theorem 3.3 of arXiv:1504.04279). -/
theorem not_isPartitionableFamily_relative :
    ¬ IsPartitionableFamily (relativeFaces (ofFacets relativeFacets) relativeVertices) := by
  rintro ⟨r, hr, h⟩
  refine not_exists_intervals r (fun F hF => ?_) h
  have h1 : ∀ s ⊆ relativeVertices, ¬ r F ⊆ s := fun s hs h2 =>
    (mem_relativeFaces_relativeFacets.1 (hr F hF).1).2 (h2.trans hs)
  exact ⟨fun h2 => h1 _ (by decide) h2.1, fun h2 => h1 _ (by decide) h2.1⟩

/-! ### The glued complexes -/

theorem isShellable_relativeFacets : (ofFacets relativeFacets).IsShellable 3 :=
  isShellable_iff.2 ⟨_, _, isShellingOrder_relativeFacets, rfl⟩

theorem isShellable_inducedFacets :
    (inducedSubcomplex (ofFacets relativeFacets) relativeVertices).IsShellable 2 :=
  isShellable_iff.2 ⟨_, _, isShellingOrder_inducedFacets, inducedSubcomplex_relativeFacets⟩

/-- **The glued complexes are constructible** of dimension three (Remark 3.7 of
arXiv:1504.04279). -/
theorem isConstructible_glued [Finite J] [Nonempty J] :
    IsConstructible (gluedCopies (ofFacets relativeFacets) relativeVertices J) 4 := by
  refine isConstructible_gluedCopies
    (IsShellable.isConstructible isShellable_relativeFacets fun h => ?_)
    (IsShellable.isConstructible isShellable_inducedFacets fun h => ?_)
  · have h1 : {1} ∈ ofFacets relativeFacets := mem_ofFacets_iff.2 ⟨by simp, 0, by decide⟩
    rw [h] at h1
    exact h1
  · rw [inducedSubcomplex_relativeFacets] at h
    have h1 : {0} ∈ ofFacets inducedFacets := mem_ofFacets_iff.2 ⟨by simp, 0, by decide⟩
    rw [h] at h1
    exact h1

/-- **The glued complexes are Cohen–Macaulay** over every commutative ring. -/
theorem isCohenMacaulay_glued [DecidableEq J] [Finite J] [Nonempty J] {R : Type*} [CommRing R] :
    IsCohenMacaulay R (gluedCopies (ofFacets relativeFacets) relativeVertices J) :=
  isConstructible_glued.isCohenMacaulay

/-- **Cohen–Macaulay complexes that are not partitionable** (Theorems 3.4 and 3.5 of
arXiv:1504.04279). The complex that arises from at least three copies of the complex with the facets
`relativeFacets` by identification of the copies of the induced subcomplex on `relativeVertices` is
not partitionable. By `TopComb.isCohenMacaulay_glued` it is Cohen–Macaulay. -/
theorem not_isPartitionableComplex_glued [Fintype J] (hJ : 3 ≤ Fintype.card J) (d : ℕ) :
    ¬ IsPartitionableComplex (gluedCopies (ofFacets relativeFacets) relativeVertices J) d := by
  intro h
  have h2 : ∀ b ∈ ({{4, 8}, {2, 6}} : Finset (Finset (Fin 10))), b.Nonempty ∧
      (∃ i, b ⊆ relativeFacets i) ∧ b ⊆ relativeVertices := by decide +kernel
  obtain ⟨r, hr, h1⟩ := exists_copy_of_isPartitionableFamily {{4, 8}, {2, 6}}
    (fun b hb => ⟨.inr (mem_ofFacets_iff.2 ⟨(h2 b hb).1, (h2 b hb).2.1⟩),
      coe_subset.2 (h2 b hb).2.2⟩)
    (lt_of_le_of_lt card_le_two hJ) (isPartitionableComplex_iff.1 h).2.2
  exact not_exists_intervals r (fun F hF => ⟨(hr F hF).2.2 _ (by simp),
    (hr F hF).2.2 _ (by simp)⟩) h1

/-- **Constructible complexes need not be partitionable**, and so Cohen–Macaulay complexes need not
be partitionable. -/
theorem exists_isConstructible_not_isPartitionableComplex :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (K : PreAbstractSimplicialComplex V),
      IsConstructible K 4 ∧ (∀ (R : Type) [CommRing R], IsCohenMacaulay R K) ∧
        ∀ d, ¬ IsPartitionableComplex K d :=
  ⟨Fin 10 × Option (Fin 3), inferInstance, inferInstance,
    gluedCopies (ofFacets relativeFacets) relativeVertices (Fin 3), isConstructible_glued,
    fun _ _ => isCohenMacaulay_glued, not_isPartitionableComplex_glued (by simp)⟩

/-- The numbers of faces of the glued complexes: with `N` copies there are `7 + 3 N` vertices,
`11 + 20 N` edges, `5 + 31 N` triangles and `14 N` facets. -/
theorem faceCount_glued [Fintype J] [Nonempty J] :
    let C := gluedCopies (ofFacets relativeFacets) relativeVertices J
    C.faceCount 0 = 7 + Fintype.card J * 3 ∧ C.faceCount 1 = 11 + Fintype.card J * 20 ∧
      C.faceCount 2 = 5 + Fintype.card J * 31 ∧ C.faceCount 3 = Fintype.card J * 14 := by
  have hA : ∀ k, (inducedSubcomplex (ofFacets relativeFacets) relativeVertices).faceCount k =
      #{σ ∈ (univ : Finset (Fin 10)).powersetCard (k + 1) | ∃ i, σ ⊆ inducedFacets i} := by
    intro k
    rw [inducedSubcomplex_relativeFacets, faceCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext σ
    rw [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_powersetCard_univ, mem_ofFacets_iff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨card_pos.1 (by omega), h.2⟩, h.1⟩⟩
  have hB : ∀ k, {σ | σ ∈ ofFacets relativeFacets ∧ ¬ (σ : Set (Fin 10)) ⊆ relativeVertices ∧
      #σ = k + 1}.ncard = #{σ ∈ (univ : Finset (Fin 10)).powersetCard (k + 1) |
        (∃ i, σ ⊆ relativeFacets i) ∧ ¬ σ ⊆ relativeVertices} := by
    intro k
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    rw [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_powersetCard_univ, mem_ofFacets_iff, coe_subset]
    exact ⟨fun h => ⟨h.2.2, h.1.2, h.2.1⟩, fun h => ⟨⟨card_pos.1 (by omega), h.2.1⟩, h.2.2, h.1⟩⟩
  intro C
  have h : ∀ k, C.faceCount k = _ := fun k => faceCount_gluedCopies k
  simp only [h, hA, hB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact congrArg₂ (· + ·) (by decide +kernel) (congrArg _ (by decide +kernel))
  · exact congrArg₂ (· + ·) (by decide +kernel) (congrArg _ (by decide +kernel))
  · exact congrArg₂ (· + ·) (by decide +kernel) (congrArg _ (by decide +kernel))
  · exact (congrArg₂ (· + ·) (by decide +kernel) (congrArg _ (by decide +kernel))).trans
      (zero_add _)

/-- **The f-vector** of the complex with three copies is `(1, 16, 71, 98, 42)`. -/
theorem faceCount_glued_three :
    let C := gluedCopies (ofFacets relativeFacets) relativeVertices (Fin 3)
    C.faceCount 0 = 16 ∧ C.faceCount 1 = 71 ∧ C.faceCount 2 = 98 ∧ C.faceCount 3 = 42 := by
  simpa using faceCount_glued (J := Fin 3)

/-- **The h-vector** of the complex with three copies is `(1, 12, 29, 0, 0)`. -/
theorem hNumber_glued_three :
    let C := gluedCopies (ofFacets relativeFacets) relativeVertices (Fin 3)
    C.hNumber 4 0 = 1 ∧ C.hNumber 4 1 = 12 ∧ C.hNumber 4 2 = 29 ∧ C.hNumber 4 3 = 0 ∧
      C.hNumber 4 4 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := faceCount_glued_three
  intro C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hNumber_eq_sum (by omega)]
    simp only [sum_range_succ, range_zero, sum_empty, augFaceCount_succ, augFaceCount_zero, C, h0,
      h1, h2, h3]
    norm_num [Nat.choose]

end TopComb
