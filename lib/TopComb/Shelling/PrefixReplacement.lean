module

public import TopComb.Combinatorics.Pseudomanifold.Basic
public import TopComb.ComplexClasses.ConnectedLinks
public import TopComb.Shelling.RestrictionFaces

/-!
# Replacement of an initial segment of a shelling

Let `K` be a pure simplicial complex of dimension `d` with connected links in which every ridge lies
in at most two facets, for example a triangulated ball or sphere.

* `TopComb.Shelling.mem_pseudomanifoldBoundary_of_subset`: **a face of a subcomplex `L` of the same
  dimension that is also contained in a facet of `K` outside `L` belongs to the boundary of `L`.**
* `TopComb.Shelling.IsShellingOrder.replace_prefix`: **an initial segment of a shelling can be
  replaced by a shelling of another complex with the same boundary**, if the complex that arises is
  again of this kind.
* `TopComb.Shelling.isShellingOrder_zero_iff`: shellings in dimension zero.

## References

* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Lemma A.1.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.ComplexClasses

namespace TopComb.Shelling

variable {ι : Type*} [DecidableEq ι] {d : ℕ}

/-- **Faces in two parts of a complex.** Let `K` be a complex with connected links in which every
ridge lies in at most two facets, and let `L` be a pure subcomplex of the same dimension. A face of
`L` that is contained in a facet of `K` outside `L` belongs to the boundary of `L`. -/
theorem mem_pseudomanifoldBoundary_of_subset {K L : PreAbstractSimplicialComplex ι}
    (hK : K.IsWeakPseudomanifold d) (hlink : HasConnectedLinks K) (hL : L.IsPure d) (hLK : L ≤ K)
    {σ A : Finset ι} (hσ : σ ∈ L) (hA : A ∈ K) (hAd : A.card = d + 1) (hAL : A ∉ L)
    (hσA : σ ⊆ A) : σ ∈ L.pseudomanifoldBoundary d := by
  have hσne : σ.Nonempty := (L.isRelLowerSet_faces hσ).1
  obtain ⟨B, hB, hσB, hBd⟩ := hL.exists_coface hσ
  have hσd : σ.card ≤ d := by
    have h1 := card_le_card hσA
    rw [hAd] at h1
    refine Nat.lt_succ_iff.1 (lt_of_le_of_ne h1 fun h => hAL ?_)
    exact eq_of_subset_of_card_le hσA (by omega) ▸ hσ
  have hcard : ∀ {C : Finset ι}, σ ⊆ C → C.card = d + 1 → (C \ σ).card = d - σ.card + 1 :=
    fun h h' => by rw [card_sdiff_of_subset h, h']; omega
  have hmem : ∀ {C : Finset ι}, C ∈ K → σ ⊆ C → C.card = d + 1 → C \ σ ∈ link K σ :=
    fun h h1 h2 => by
      refine mem_link.2 ⟨(K.isRelLowerSet_faces h).2 sdiff_subset
        (card_pos.1 (by rw [hcard h1 h2]; omega)), sdiff_disjoint, ?_⟩
      rwa [sdiff_union_of_subset h1]
  have hpath := (hlink.link σ).facet_reachable (hK.isPure.link (σ := σ))
    (hmem (hLK hB) hσB hBd) (hmem hA hσA hAd) (hcard hσB hBd) (hcard hσA hAd)
  obtain ⟨s, t, ⟨hs, ht, hsd, htd, hst⟩, h1, h2⟩ :=
    TopComb.Pseudomanifold.exists_step_of_reflTransGen (p := fun s => s ∪ σ ∈ L) hpath
      (by rwa [sdiff_union_of_subset hσB]) (by rwa [sdiff_union_of_subset hσA])
  obtain ⟨-, hsσ, hsK⟩ := mem_link.1 hs
  obtain ⟨-, htσ, htK⟩ := mem_link.1 ht
  have hsc : (s ∪ σ).card = d + 1 := by rw [card_union_of_disjoint hsσ, hsd]; omega
  have htc : (t ∪ σ).card = d + 1 := by rw [card_union_of_disjoint htσ, htd]; omega
  have hne : s ∪ σ ≠ t ∪ σ := fun h => h2 (h ▸ h1)
  -- the common ridge of the two facets
  have hρc : ((s ∪ σ) ∩ (t ∪ σ)).card = d := by
    refine le_antisymm (Nat.lt_succ_iff.1 ?_) ?_
    · rw [Nat.succ_eq_add_one, ← hsc]
      refine card_lt_card (inter_subset_left.ssubset_of_ne fun h => hne ?_)
      exact eq_of_subset_of_card_le (inter_eq_left.1 h) (by rw [hsc, htc])
    · rw [← inter_union_distrib_right,
        card_union_of_disjoint (hsσ.mono_left inter_subset_left)]
      omega
  have hσρ : σ ⊆ (s ∪ σ) ∩ (t ∪ σ) := subset_inter subset_union_right subset_union_right
  have hρL : (s ∪ σ) ∩ (t ∪ σ) ∈ L :=
    (L.isRelLowerSet_faces h1).2 inter_subset_left (hσne.mono hσρ)
  refine mem_pseudomanifoldBoundary_iff.2 ⟨hσne, _, isBoundaryRidge_iff_existsUnique.2
    ⟨isRidge_iff.2 ⟨hρL, hρc⟩, s ∪ σ, mem_incidentFacets_iff.2 ⟨h1, inter_subset_left, hsc⟩,
      fun C hC => ?_⟩, hσρ⟩
  obtain ⟨hC, hC1, hC2⟩ := mem_incidentFacets_iff.1 hC
  by_contra hCs
  have h3 : ({C, s ∪ σ, t ∪ σ} : Set (Finset ι)) ⊆
      K.incidentFacets d ((s ∪ σ) ∩ (t ∪ σ)) := by
    rintro _ (rfl | rfl | rfl)
    exacts [mem_incidentFacets_iff.2 ⟨hLK hC, hC1, hC2⟩,
      mem_incidentFacets_iff.2 ⟨hsK, inter_subset_left, hsc⟩,
      mem_incidentFacets_iff.2 ⟨htK, inter_subset_right, htc⟩]
  have h4 : ({C, s ∪ σ, t ∪ σ} : Set (Finset ι)).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_pair hne]
    · norm_num
    · rintro (h | h)
      exacts [hCs h, h2 ((show C = t ∪ σ from h) ▸ hC)]
  have h5 := (Set.encard_mono h3).trans
    (hK.encard_incidentFacets_bounds (isRidge_iff.2 ⟨hLK hρL, hρc⟩)).2
  rw [h4] at h5
  exact absurd h5 (by decide)

/-- **Shellings in dimension zero** are the sequences of distinct points. -/
theorem isShellingOrder_zero_iff {m : ℕ} {F : Fin m → Finset ι} :
    IsShellingOrder 0 F ↔ (∀ i, (F i).card = 1) ∧ Function.Injective F := by
  refine ⟨fun h => ⟨(isShellingOrder_iff.1 h).1, h.injective⟩, fun h => isShellingOrder_iff_finset.2
    ⟨h.1, fun i j hij => ?_⟩⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 (h.1 i)
  obtain ⟨b, hb⟩ := card_eq_one.1 (h.1 j)
  have hab : a ≠ b := fun e => hij.ne (h.2 (by rw [ha, hb, e]))
  refine ⟨i, b, hij, by rw [hb]; exact mem_singleton_self b, Subset.rfl, ?_⟩
  rw [ha, hb, erase_singleton]
  exact disjoint_iff_inter_eq_empty.1 (disjoint_singleton.2 hab)

/-- **Replacement of an initial segment of a shelling.** Let `F` be a shelling order with `m + n`
facets, `m ≥ 1`, and let `G` be a shelling order. Suppose that the complexes generated by the first
`m` facets of `F` and by `G` have the same boundary, that no `G i` is one of the last `n` facets
of `F`, and that the complexes generated by `F` and by `G` with the last `n` facets of `F` have
connected links and at most two facets at every ridge. Then `G` followed by the last `n` facets of
`F` is a shelling order. -/
theorem IsShellingOrder.replace_prefix {m n r : ℕ} {F : Fin (m + n) → Finset ι}
    {G : Fin r → Finset ι} (hF : IsShellingOrder d F) (hG : IsShellingOrder d G) (hm : 0 < m)
    (hK : (ofFacets F).IsWeakPseudomanifold d) (hK1 : HasConnectedLinks (ofFacets F))
    (hK' : (ofFacets (Fin.append G (F ∘ Fin.natAdd m))).IsWeakPseudomanifold d)
    (hK1' : HasConnectedLinks (ofFacets (Fin.append G (F ∘ Fin.natAdd m))))
    (hne : ∀ i j, G i ≠ F (Fin.natAdd m j))
    (hbd : (ofFacets G).pseudomanifoldBoundary d =
      (ofFacets (F ∘ Fin.castAdd n)).pseudomanifoldBoundary d) :
    IsShellingOrder d (Fin.append G (F ∘ Fin.natAdd m)) := by
  have hFc := (isShellingOrder_iff.1 hF).1
  have hGc := (isShellingOrder_iff.1 hG).1
  have hcard : ∀ j, (Fin.append G (F ∘ Fin.natAdd m) j).card = d + 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, hGc]
    · rw [Fin.append_right, Function.comp_apply, hFc]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine isShellingOrder_zero_iff.2 ⟨hcard, Fin.append_injective_iff.2
      ⟨hG.injective, hF.injective.comp (Fin.natAdd_injective _ _), fun i j => hne i j⟩⟩
  refine (isShellingOrder_iff_forall_exists_isRestrictionFace hcard).2 fun j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · -- the facets of `G`
    obtain ⟨X, hX⟩ := (isShellingOrder_iff_forall_exists_isRestrictionFace hGc).1 hG j
    refine ⟨X, by rw [Fin.append_left]; exact hX.subset, fun x hx => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, h⟩ := hX.exists_lt x hx
      exact ⟨Fin.castAdd n i, hi, by rwa [Fin.append_left, Fin.append_left]⟩
    · have hir : i.1 < r := lt_trans (Fin.lt_def.1 hi) j.2
      have : i = Fin.castAdd n ⟨i.1, hir⟩ := Fin.ext rfl
      rw [this, Fin.append_left]
      exact hX.not_subset _ hi
  · -- the remaining facets of `F`
    obtain ⟨X, hX⟩ := (isShellingOrder_iff_forall_exists_isRestrictionFace hFc).1 hF
      (Fin.natAdd m j)
    have hXne : X.Nonempty := by
      rw [hX.eq_restrictionSet]
      exact hF.restrictionSet_nonempty (by rw [Fin.val_natAdd]; omega)
    have hpos : ∀ k, (F k).Nonempty := fun k => card_pos.1 (by rw [hFc]; omega)
    have hpos' : ∀ k, (G k).Nonempty := fun k => card_pos.1 (by rw [hGc]; omega)
    refine ⟨X, by rw [Fin.append_right]; exact hX.subset, fun x hx => ?_, fun i => ?_⟩
    · obtain ⟨i, hi, h⟩ := hX.exists_lt x hx
      rw [Fin.append_right, Function.comp_apply]
      revert hi h
      refine Fin.addCases (fun i hi h => ?_) (fun i hi h => ?_) i
      · have h0 : ((F (Fin.natAdd m j)).erase x).Nonempty :=
          card_pos.1 (by rw [card_erase_of_mem (hX.subset hx), hFc]; omega)
        have h1 := mem_pseudomanifoldBoundary_of_subset hK hK1
          (isPure_ofFacets (F := F ∘ Fin.castAdd n) fun _ => hFc _)
          (fun σ hσ => by
            obtain ⟨h1, k, h2⟩ := mem_ofFacets_iff.1 hσ
            exact mem_ofFacets_iff.2 ⟨h1, _, h2⟩)
          (mem_ofFacets_iff.2 ⟨h0, i, h⟩)
          (mem_ofFacets_iff.2 ⟨hpos _, Fin.natAdd m j, Subset.rfl⟩) (hFc _)
          (fun h2 => by
            obtain ⟨-, k, h3⟩ := mem_ofFacets_iff.1 h2
            have := hF.injective (eq_of_subset_of_card_le h3 (by
              rw [hFc]; exact (hFc _).ge))
            have := congrArg Fin.val this
            simp only [Fin.val_natAdd, Fin.val_castAdd] at this
            omega)
          (erase_subset _ _)
        rw [← hbd] at h1
        obtain ⟨-, k, h2⟩ := mem_ofFacets_iff.1 (pseudomanifoldBoundary_le _ _ h1)
        refine ⟨Fin.castAdd n k, ?_, by rwa [Fin.append_left]⟩
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
      · refine ⟨Fin.natAdd r i, ?_, by rwa [Fin.append_right]⟩
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hi ⊢
        omega
    · refine Fin.addCases (fun i _ => ?_) (fun i hi => ?_) i
      · rw [Fin.append_left]
        intro h
        have h1 := mem_pseudomanifoldBoundary_of_subset hK' hK1' (isPure_ofFacets hGc)
          (fun σ hσ => by
            obtain ⟨h1, k, h2⟩ := mem_ofFacets_iff.1 hσ
            exact mem_ofFacets_iff.2 ⟨h1, Fin.castAdd n k, by rwa [Fin.append_left]⟩)
          (mem_ofFacets_iff.2 ⟨hXne, i, h⟩)
          (mem_ofFacets_iff.2 ⟨hpos (Fin.natAdd m j), Fin.natAdd r j, by
            rw [Fin.append_right]; exact Subset.rfl⟩) (hFc _)
          (fun h2 => by
            obtain ⟨-, k, h3⟩ := mem_ofFacets_iff.1 h2
            exact hne k j (eq_of_subset_of_card_le h3 (by rw [hGc, hFc])).symm)
          hX.subset
        rw [hbd] at h1
        obtain ⟨-, k, h2⟩ := mem_ofFacets_iff.1 (pseudomanifoldBoundary_le _ _ h1)
        refine hX.not_subset (Fin.castAdd n k) ?_ h2
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
      · rw [Fin.append_right]
        refine hX.not_subset _ ?_
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hi ⊢
        omega

end TopComb.Shelling
