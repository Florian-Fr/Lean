module

public import TopComb.SqueezedComplexes.RelativeBalls

/-!
# Face numbers of relative squeezed balls

Let `D` be an initial set of tuples of length `t`, and let `E ⊆ lowered D` be an initial set.

* `TopComb.Squeezed.card_ballFace_le`, `TopComb.Squeezed.card_ballFace_lt`: the restriction face of
  `facet a` has at most `t` elements, and less than `t` elements if `a ∉ lowered D`.
* `TopComb.Squeezed.hNumber_relativeBall_eq_zero`: the `h`-numbers `h_i` of the complex of `D ∖ E`
  are zero for `i > t`; `TopComb.Squeezed.hNumber_lowered_eq_zero`: they are zero for `i ≥ t` if
  `E = lowered D`.
* `TopComb.Squeezed.mem_boundary_of_card_lt`: **the complex of `D ∖ E` is `t`-stacked**: the faces
  with less than `t` elements belong to the boundary.
* `TopComb.Squeezed.mem_boundary_of_card_le`: the complex of `D ∖ lowered D` is `(t - 1)`-stacked:
  the faces with at most `t` elements belong to the boundary.

## References

* I. Novik and H. Zheng, *Many neighborly spheres*, Math. Ann. 388 (2024), 969–984, Lemma 3.11.
* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Remark 4.15.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.Squeezed

variable {t : ℕ} {D E : Finset (Fin t → ℕ)} {a : Fin t → ℕ} {σ : Finset ℕ}

/-! ### The sizes of the restriction faces -/

/-- The set `upperFace D a` contains at most one element of each pair of `a`. -/
theorem upperFace_subset_image (hD : IsInitialSet D) (ha : a ∈ D) :
    upperFace D a ⊆ (univ.filter fun p : Fin t =>
      raiseFrom p a ∈ D ∨ raiseFrom (p + 1) a ∉ D).image
        fun p : Fin t => if raiseFrom p a ∈ D then a p else a p + 1 := by
  intro v hv
  rcases mem_upperFace.1 hv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · refine mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ p, .inr hp⟩, ite_eq_right fun h => hp ?_⟩
    exact hD.mem_raiseFrom_mono (hD.isAdmissible a ha) (Nat.le_succ _) h
  · exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ p, .inl hp⟩, ite_eq_left hp⟩

theorem card_ballFace_le (hD : IsInitialSet D) (ha : a ∈ D) : (ballFace t D a).card ≤ t :=
  (card_le_card ((ballFace_subset_upperFace hD ha).trans (upperFace_subset_image hD ha))).trans
    (card_image_le.trans ((card_filter_le _ _).trans_eq (by simp)))

theorem card_ballFace_lt (hD : IsInitialSet D) (ha : a ∈ D) (haL : a ∉ lowered D) :
    (ballFace t D a).card < t := by
  classical
  have h1 : ∃ i, raiseFrom i a ∈ D := ⟨t, by rwa [raiseFrom_of_le le_rfl]⟩
  have h2 := Nat.find_spec h1
  have h3 : Nat.find h1 ≠ 0 := fun h => haL ((hD.mem_lowered_iff (hD.isAdmissible a ha)).2 (h ▸ h2))
  have h4 : Nat.find h1 ≤ t := Nat.find_min' h1 (by rwa [raiseFrom_of_le le_rfl])
  have h5 : raiseFrom (Nat.find h1 - 1) a ∉ D := Nat.find_min h1 (by omega)
  refine (card_le_card ((ballFace_subset_upperFace hD ha).trans
    (upperFace_subset_image hD ha))).trans_lt (card_image_le.trans_lt ?_)
  refine (card_lt_card (ssubset_univ_iff.2 fun h => ?_)).trans_eq
    (by simp : (univ : Finset (Fin t)).card = t)
  rcases (mem_filter.1 (h.symm ▸ mem_univ (⟨Nat.find h1 - 1, by omega⟩ : Fin t))).2 with h6 | h6
  · exact h5 h6
  · exact h6 (by rwa [show ((⟨Nat.find h1 - 1, by omega⟩ : Fin t) : ℕ) + 1 = Nat.find h1 by
      simp only; omega])

/-! ### The `h`-numbers -/

theorem hNumber_eq_zero (hD : IsInitialSet D) (hE : IsInitialSet E) (hED : E ⊆ lowered D)
    (ht : 1 ≤ t) (hne : D.Nonempty) {k : ℕ} (hk : ∀ a ∈ D \ E, (ballFace t D a).card ≠ k) :
    (ofFacetFinset ((D \ E).image facet)).hNumber (2 * t) k = 0 := by
  obtain ⟨e, he, hlt⟩ := Shelling.exists_enumeration (D \ E) _
    (isStrictTotalOrder_ballLT hD (isCompatible_revLex hD) sdiff_subset)
  obtain ⟨h1, h2⟩ := isShellingOrder_facet hD (isCompatible_revLex hD) hED
    (fun b hb a ha hle => hE.mem_of_le b hb a (hD.isAdmissible a ha) hle) ht he hlt
  have hpos : 0 < (D \ E).card := by
    obtain ⟨a, ha, haL, -⟩ := hD.exists_forall_pushRight_notMem hne ht
    exact card_pos.2 ⟨a, mem_sdiff.2 ⟨ha, fun h => haL (hED h)⟩⟩
  rw [relativeBall_eq_ofFacets he, show 2 * t = 2 * t - 1 + 1 by omega, h1.hNumber_ofFacets hpos,
    Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro j _
  rw [h2 j]
  exact hk _ (mem_coe.1 (he ▸ Set.mem_range_self j))

/-- The numbers `h_i` of a relative squeezed ball of dimension `2 * t - 1` are zero for `i > t`. -/
theorem hNumber_relativeBall_eq_zero (hD : IsInitialSet D) (hE : IsInitialSet E)
    (hED : E ⊆ lowered D) (ht : 1 ≤ t) (hne : D.Nonempty) {k : ℕ} (hk : t < k) :
    (ofFacetFinset ((D \ E).image facet)).hNumber (2 * t) k = 0 :=
  hNumber_eq_zero hD hE hED ht hne fun _ ha =>
    ((card_ballFace_le hD (mem_sdiff.1 ha).1).trans_lt hk).ne

/-- If `E = lowered D`, the numbers `h_i` are zero for `i ≥ t`. -/
theorem hNumber_lowered_eq_zero (hD : IsInitialSet D) (ht : 1 ≤ t) (hne : D.Nonempty) {k : ℕ}
    (hk : t ≤ k) : (ofFacetFinset ((D \ lowered D).image facet)).hNumber (2 * t) k = 0 :=
  hNumber_eq_zero hD hD.lowered Subset.rfl ht hne fun _ ha =>
    ((card_ballFace_lt hD (mem_sdiff.1 ha).1 (mem_sdiff.1 ha).2).trans_le hk).ne

/-! ### Stackedness -/

/-- If `facet a` contains `σ` and `a` has the greatest sum of entries among the tuples of `D ∖ E`
with this property, then `σ` contains all `a i`, or `σ` belongs to the boundary. -/
private theorem left_mem_of_max (hD : IsInitialSet D) (ht : 1 ≤ t)
    (hne : σ.Nonempty) (ha : a ∈ D \ E) (hσ : σ ⊆ facet a)
    (hmax : ∀ b ∈ D \ E, σ ⊆ facet b → ∑ i, b i ≤ ∑ i, a i)
    (hnb : σ ∉ (ofFacetFinset ((D \ E).image facet)).pseudomanifoldBoundary (2 * t - 1))
    (i : Fin t) : a i ∈ σ := by
  by_contra hi
  have hadm := hD.isAdmissible a (mem_sdiff.1 ha).1
  have h1 : σ ⊆ (facet a).erase (a i) := subset_erase.2 ⟨hσ, hi⟩
  rw [pseudomanifoldBoundary_complex hD.mem_of_mem_sdiff ht] at hnb
  refine hnb (mem_ofFacetFinset_iff.2 ⟨hne, _, mem_image_of_mem ridge
    (mem_boundaryRidges_false.2 ⟨ha, fun h => ?_⟩ : (a, i, false) ∈ _), h1⟩)
  refine (hmax _ h (h1.trans (erase_subset_facet_pushRight hadm.isSpaced i))).not_gt
    (sum_lt_sum (fun p _ => le_pushRight a i p) ⟨i, mem_univ i, ?_⟩)
  rw [pushRight_self]
  exact Nat.lt_succ_self _

/-- If `facet a` contains `σ` and `a` has the least sum of entries among the tuples of `D ∖ E`
with this property, then `σ` contains all `a i + 1`, or `σ` belongs to the boundary. -/
private theorem right_mem_of_min (hD : IsInitialSet D) (ht : 1 ≤ t)
    (hne : σ.Nonempty) (ha : a ∈ D \ E) (hσ : σ ⊆ facet a)
    (hmin : ∀ b ∈ D \ E, σ ⊆ facet b → ∑ i, a i ≤ ∑ i, b i)
    (hnb : σ ∉ (ofFacetFinset ((D \ E).image facet)).pseudomanifoldBoundary (2 * t - 1))
    (i : Fin t) : a i + 1 ∈ σ := by
  by_contra hi
  have hadm := hD.isAdmissible a (mem_sdiff.1 ha).1
  have h1 : σ ⊆ (facet a).erase (a i + 1) := subset_erase.2 ⟨hσ, hi⟩
  rw [pseudomanifoldBoundary_complex hD.mem_of_mem_sdiff ht] at hnb
  refine hnb (mem_ofFacetFinset_iff.2 ⟨hne, _, mem_image_of_mem ridge
    (mem_boundaryRidges.2 ⟨ha, fun h => ?_⟩ : (a, i, true) ∈ _), h1⟩)
  refine (hmin _ h (h1.trans (erase_subset_facet_pushLeft hadm.isSpaced hadm.one_le i))).not_gt
    (sum_lt_sum (fun p _ => pushLeft_le a i p) ⟨i, mem_univ i, ?_⟩)
  rw [show neighbor (a, i, true) = pushLeft a i from rfl, pushLeft_self]
  exact Nat.sub_lt (hadm.one_le i) Nat.one_pos

private theorem exists_max_sum (hσ : σ ∈ ofFacetFinset ((D \ E).image facet)) :
    ∃ a ∈ D \ E, σ ⊆ facet a ∧ ∀ b ∈ D \ E, σ ⊆ facet b → ∑ i, b i ≤ ∑ i, a i := by
  obtain ⟨-, φ, hφ, hle⟩ := mem_ofFacetFinset_iff.1 hσ
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hφ
  obtain ⟨a, ha, h⟩ := ((D \ E).filter fun a => σ ⊆ facet a).exists_max_image
    (fun a => ∑ i, a i) ⟨b, mem_filter.2 ⟨hb, hle⟩⟩
  exact ⟨a, (mem_filter.1 ha).1, (mem_filter.1 ha).2, fun c hc hc' => h c (mem_filter.2 ⟨hc, hc'⟩)⟩

private theorem exists_min_sum (hσ : σ ∈ ofFacetFinset ((D \ E).image facet)) :
    ∃ a ∈ D \ E, σ ⊆ facet a ∧ ∀ b ∈ D \ E, σ ⊆ facet b → ∑ i, a i ≤ ∑ i, b i := by
  obtain ⟨-, φ, hφ, hle⟩ := mem_ofFacetFinset_iff.1 hσ
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hφ
  obtain ⟨a, ha, h⟩ := ((D \ E).filter fun a => σ ⊆ facet a).exists_min_image
    (fun a => ∑ i, a i) ⟨b, mem_filter.2 ⟨hb, hle⟩⟩
  exact ⟨a, (mem_filter.1 ha).1, (mem_filter.1 ha).2, fun c hc hc' => h c (mem_filter.2 ⟨hc, hc'⟩)⟩

private theorem card_image_eq {f : Fin t → ℕ} (hf : Function.Injective f) :
    (univ.image f).card = t := by
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]

/-- **Relative squeezed balls of dimension `2 * t - 1` are `t`-stacked**: the faces with less than
`t` elements belong to the boundary. This holds for every set `E`. -/
theorem mem_boundary_of_card_lt (hD : IsInitialSet D) (ht : 1 ≤ t)
    (hσ : σ ∈ ofFacetFinset ((D \ E).image facet)) (hc : σ.card < t) :
    σ ∈ (ofFacetFinset ((D \ E).image facet)).pseudomanifoldBoundary (2 * t - 1) := by
  by_contra hnb
  obtain ⟨a, ha, hσa, hmax⟩ := exists_max_sum hσ
  have h1 : univ.image a ⊆ σ := image_subset_iff.2 fun i _ =>
    left_mem_of_max hD ht (mem_ofFacetFinset_iff.1 hσ).1 ha hσa hmax hnb i
  have h2 := card_le_card h1
  rw [card_image_eq (hD.isAdmissible a (mem_sdiff.1 ha).1).isSpaced.strictMono.injective] at h2
  omega

/-- The complex of `D ∖ lowered D` is `(t - 1)`-stacked: the faces with at most `t` elements belong
to the boundary. -/
theorem mem_boundary_of_card_le (hD : IsInitialSet D) (ht : 1 ≤ t)
    (hσ : σ ∈ ofFacetFinset ((D \ lowered D).image facet)) (hc : σ.card ≤ t) :
    σ ∈ (ofFacetFinset ((D \ lowered D).image facet)).pseudomanifoldBoundary (2 * t - 1) := by
  by_contra hnb
  have hne := (mem_ofFacetFinset_iff.1 hσ).1
  obtain ⟨a, ha, hσa, hmax⟩ := exists_max_sum hσ
  obtain ⟨b, hb, hσb, hmin⟩ := exists_min_sum hσ
  have hsa := (hD.isAdmissible a (mem_sdiff.1 ha).1).isSpaced
  have hsb := hD.isAdmissible b (mem_sdiff.1 hb).1
  have h1 : univ.image a ⊆ σ := image_subset_iff.2 fun i _ =>
    left_mem_of_max hD ht hne ha hσa hmax hnb i
  have h2 : univ.image (fun i => b i + 1) ⊆ σ := image_subset_iff.2 fun i _ =>
    right_mem_of_min hD ht hne hb hσb hmin hnb i
  have h3 : univ.image a = σ :=
    eq_of_subset_of_card_le h1 (by rwa [card_image_eq hsa.strictMono.injective])
  have h4 : univ.image (fun i => b i + 1) = σ := eq_of_subset_of_card_le h2 (by
    rwa [card_image_eq fun i j h => hsb.isSpaced.strictMono.injective (Nat.succ.inj h)])
  have h5 : a = fun i => b i + 1 := StrictMono.range_inj_of_wellFoundedLT hsa.strictMono
    (fun i j h => Nat.succ_lt_succ (hsb.isSpaced.strictMono h)) |>.1 (by
      have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) (h3.trans h4.symm)
      simpa only [coe_image, coe_univ, Set.image_univ] using this)
  refine (mem_sdiff.1 hb).2 ((hD.mem_lowered_iff hsb).2 ?_)
  rw [raiseFrom_zero, ← h5]
  exact (mem_sdiff.1 ha).1

end TopComb.Squeezed
