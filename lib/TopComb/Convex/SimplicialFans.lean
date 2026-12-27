module

public import TopComb.Convex.PolyhedralFans

/-!
# Simplicial fans

* `TopComb.PolyhedralFan.ofSeparated`: a finite simplicial complex `K` on a set of vectors gives a
  fan if any two of its faces `S`, `T` are separated by a linear functional that is nonnegative on
  `S`, nonpositive on `T`, and positive on the vectors of `S` that are not in `T`. The fan is
  simplicial (`TopComb.PolyhedralFan.isSimplicial_ofSeparated`).
* `TopComb.isSimplicial_of_salient_of_finrank_le_two`: in a space of dimension at most two every
  finitely generated cone without lines is simplicial. So **a pointed fan in the plane is
  simplicial** (`TopComb.PolyhedralFan.IsPointed.isSimplicial_of_finrank_le_two`).

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Definition 7.1 and Example 7.5.
-/

@[expose] public section

open Set Module

namespace TopComb

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

theorem mem_hull_image_finset {r : ι → E} {S : Finset ι} {x : E} :
    x ∈ PointedCone.hull ℝ (r '' S) ↔
      ∃ a : ι → ℝ, (∀ i ∈ S, 0 ≤ a i) ∧ ∑ i ∈ S, a i • r i = x := by
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 hx
    exact ⟨fun i => c i, fun i _ => (c i).2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact Submodule.sum_mem _ fun i hi =>
      PointedCone.smul_mem _ (ha i hi) (PointedCone.subset_hull ⟨i, hi, rfl⟩)

namespace PolyhedralFan

/-- **The fan of a simplicial complex of vectors.** The set `K` of finite index sets is closed under
subsets, and any two members are separated by a linear functional. -/
def ofSeparated (r : ι → E) (K : Set (Finset ι)) (hK : K.Finite)
    (hdown : ∀ S ∈ K, ∀ T ⊆ S, T ∈ K)
    (hsep : ∀ S ∈ K, ∀ T ∈ K, ∃ ψ : Dual ℝ E, (∀ i ∈ S, 0 ≤ ψ (r i)) ∧ (∀ i ∈ T, ψ (r i) ≤ 0) ∧
      ∀ i ∈ S, ψ (r i) = 0 → i ∈ T) : PolyhedralFan E :=
  .ofInnerPoints ((fun S : Finset ι => PointedCone.hull ℝ (r '' S)) '' K) (hK.image _)
    (by
      classical
      rintro _ ⟨S, -, rfl⟩
      exact ⟨S.image r, by rw [Finset.coe_image]⟩)
    (by
      classical
      rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
      obtain ⟨ψ, hψS, hψT, h0⟩ := hsep S hS T hT
      have hnn : ∀ x ∈ PointedCone.hull ℝ (r '' S), 0 ≤ ψ x := fun x hx => by
        obtain ⟨a, ha, rfl⟩ := mem_hull_image_finset.1 hx
        rw [map_sum]
        exact Finset.sum_nonneg fun i hi => by
          rw [map_smul]; exact mul_nonneg (ha i hi) (hψS i hi)
      refine .of_mem_of_add_mem_left inf_le_left fun {x y} hx hy hxy => ⟨hx, ?_⟩
      have h1 : ψ (x + y) ≤ 0 := by
        obtain ⟨a, ha, h⟩ := mem_hull_image_finset.1 hxy.2
        rw [← h, map_sum]
        exact Finset.sum_nonpos fun i hi => by
          rw [map_smul]; exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) (hψT i hi)
      rw [map_add] at h1
      have h2 : ψ x = 0 := le_antisymm (by linarith [hnn y hy]) (hnn x hx)
      obtain ⟨a, ha, rfl⟩ := mem_hull_image_finset.1 hx
      rw [map_sum, Finset.sum_eq_zero_iff_of_nonneg fun i hi => by
        rw [map_smul]; exact mul_nonneg (ha i hi) (hψS i hi)] at h2
      refine Submodule.sum_mem _ fun i hi => ?_
      rcases mul_eq_zero.1 ((map_smul ψ (a i) (r i)).symm.trans (h2 i hi)) with h3 | h3
      · rw [h3, zero_smul]
        exact zero_mem _
      · exact PointedCone.smul_mem _ (ha i hi) (PointedCone.subset_hull ⟨i, h0 i hi h3, rfl⟩))
    (by
      classical
      rintro _ ⟨S, hS, rfl⟩ x hx
      obtain ⟨a, ha, rfl⟩ := mem_hull_image_finset.1 hx
      refine ⟨_, ⟨S.filter fun i => 0 < a i, hdown S hS _ (Finset.filter_subset _ _), rfl⟩, ?_⟩
      have h1 := isInnerPoint_sum (fun i : S.filter fun i => 0 < a i => r i)
        (c := fun i => a i) fun i => (Finset.mem_filter.1 i.2).2
      have h2 : range (fun i : S.filter fun i => 0 < a i => r i) =
          r '' (S.filter fun i => 0 < a i : Finset ι) := by
        rw [image_eq_range]
        rfl
      rw [h2] at h1
      convert h1 using 1
      rw [Finset.sum_coe_sort (S.filter fun i => 0 < a i) fun i => a i • r i, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs with h
      · rfl
      · rw [le_antisymm (not_lt.1 h) (ha i hi), zero_smul])

variable {r : ι → E} {K : Set (Finset ι)} {hK : K.Finite}
  {hdown : ∀ S ∈ K, ∀ T ⊆ S, T ∈ K}
  {hsep : ∀ S ∈ K, ∀ T ∈ K, ∃ ψ : Dual ℝ E, (∀ i ∈ S, 0 ≤ ψ (r i)) ∧ (∀ i ∈ T, ψ (r i) ≤ 0) ∧
      ∀ i ∈ S, ψ (r i) = 0 → i ∈ T}

theorem mem_cones_ofSeparated {C : PointedCone ℝ E} :
    C ∈ (ofSeparated r K hK hdown hsep).cones ↔ ∃ S ∈ K, PointedCone.hull ℝ (r '' S) = C := Iff.rfl

/-- The fan of a simplicial complex of vectors is simplicial. -/
theorem isSimplicial_ofSeparated : (ofSeparated r K hK hdown hsep).IsSimplicial := by
  classical
  rintro _ ⟨S, hS, rfl⟩
  refine ⟨_, S.finite_toSet.image r, ?_, rfl⟩
  refine LinearIndepOn.id_image ?_
  rw [linearIndepOn_finset_iff]
  intro g hg i hi
  obtain ⟨ψ, h1, h2, h3⟩ := hsep S hS _ (hdown S hS _ (Finset.erase_subset i S))
  have h4 : ψ (r i) ≠ 0 := fun h => Finset.notMem_erase i S (h3 i hi h)
  have h5 := congrArg ψ hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi fun j hj hji => by
    rw [map_smul, le_antisymm (h2 j (Finset.mem_erase.2 ⟨hji, hj⟩)) (h1 j hj), smul_zero],
    map_smul] at h5
  exact (mul_eq_zero.1 h5).resolve_right h4

end PolyhedralFan

/-! ### Cones and fans in the plane -/

private theorem exists_mem_hull_erase_of_relation {S : Finset E}
    (hs : (PointedCone.hull ℝ (S : Set E) : ConvexCone ℝ E).Salient) [DecidableEq E]
    {t : Finset E} (htS : t ⊆ S) {g : E → ℝ} (hg : ∑ i ∈ t, g i • i = 0) (hne : ∃ i ∈ t, g i ≠ 0)
    (hcard : (t.filter fun i => 0 < g i).card ≤ 1) :
    ∃ i ∈ S, i ∈ PointedCone.hull ℝ (S.erase i : Set E) := by
  have key : ∀ i ∈ t, (∀ j ∈ t, j ≠ i → g j ≤ 0) →
      g i • i ∈ PointedCone.hull ℝ (S.erase i : Set E) := fun i hi h => by
    rw [← Finset.add_sum_erase t _ hi] at hg
    rw [eq_neg_of_add_eq_zero_left hg, ← Finset.sum_neg_distrib]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_erase] at hj
    rw [← neg_smul]
    exact PointedCone.smul_mem _ (neg_nonneg.2 (h j hj.2 hj.1))
      (PointedCone.subset_hull (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hj.1, htS hj.2⟩)))
  by_cases h : ∃ i ∈ t, 0 < g i
  · obtain ⟨i, hi, hgi⟩ := h
    refine ⟨i, htS hi, ?_⟩
    have h1 := key i hi fun j hj hji => by
      by_contra! hgj
      exact hji (Finset.card_le_one.1 hcard j (Finset.mem_filter.2 ⟨hj, hgj⟩) i
        (Finset.mem_filter.2 ⟨hi, hgi⟩))
    simpa [smul_smul, inv_mul_cancel₀ hgi.ne'] using
      PointedCone.smul_mem _ (inv_nonneg.2 hgi.le) h1
  · push Not at h
    obtain ⟨i, hi, hgi⟩ := hne
    refine ⟨i, htS hi, ?_⟩
    have h1 := key i hi fun j hj _ => h j hj
    rcases eq_or_ne i 0 with rfl | hi0
    · exact zero_mem _
    · have h2 : (-g i) • i ∈ PointedCone.hull ℝ (S : Set E) :=
        PointedCone.smul_mem _ (neg_nonneg.2 (h i hi)) (PointedCone.subset_hull (htS hi))
      refine absurd ?_ (hs _ h2 (smul_ne_zero (neg_ne_zero.2 hgi) hi0))
      rw [neg_smul, neg_neg]
      exact Submodule.span_mono (Finset.coe_subset.2 (Finset.erase_subset i S)) h1

/-- **In a space of dimension at most two a finitely generated cone without lines is
simplicial.** -/
theorem isSimplicial_of_salient_of_finrank_le_two [FiniteDimensional ℝ E] (h2 : finrank ℝ E ≤ 2)
    {C : PointedCone ℝ E} (hC : C.FG) (hs : (C : ConvexCone ℝ E).Salient) : C.IsSimplicial := by
  classical
  obtain ⟨S, rfl⟩ := hC
  change (PointedCone.hull ℝ (S : Set E)).IsSimplicial
  change (PointedCone.hull ℝ (S : Set E) : ConvexCone ℝ E).Salient at hs
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases hli : LinearIndepOn ℝ id (S : Set E)
  · exact ⟨S, S.finite_toSet, hli, rfl⟩
  obtain ⟨t, htS, ht3, g, hg, hne⟩ : ∃ t ⊆ S, t.card ≤ 3 ∧ ∃ g : E → ℝ, ∑ i ∈ t, g i • i = 0 ∧
      ∃ i ∈ t, g i ≠ 0 := by
    by_cases h3 : 3 ≤ S.card
    · obtain ⟨t, htS, ht⟩ := Finset.exists_subset_card_eq h3
      exact ⟨t, htS, ht.le, Module.exists_nontrivial_relation_of_finrank_lt_card (by omega)⟩
    · refine ⟨S, Subset.rfl, by omega, ?_⟩
      simpa [linearIndepOn_finset_iff] using hli
  have hcard : (t.filter fun i => 0 < g i).card + (t.filter fun i => 0 < -g i).card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint]
    · exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans ht3
    · refine Finset.disjoint_filter.2 fun i _ h h' => ?_
      linarith
  obtain ⟨i, hiS, hi⟩ : ∃ i ∈ S, i ∈ PointedCone.hull ℝ (S.erase i : Set E) := by
    by_cases h1 : (t.filter fun i => 0 < g i).card ≤ 1
    · exact exists_mem_hull_erase_of_relation hs htS hg hne h1
    · refine exists_mem_hull_erase_of_relation hs htS (g := -g) ?_ ?_ ?_
      · simpa [neg_smul] using hg
      · simpa using hne
      · simp only [Pi.neg_apply]
        omega
  have h4 : PointedCone.hull ℝ (S.erase i : Set E) = PointedCone.hull ℝ (S : Set E) := by
    refine le_antisymm (Submodule.span_mono (Finset.coe_subset.2 (Finset.erase_subset i S)))
      (Submodule.span_le.2 fun j hj => ?_)
    rcases eq_or_ne j i with rfl | hji
    · exact hi
    · exact PointedCone.subset_hull (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hji, hj⟩))
  rw [← h4] at hs ⊢
  exact ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hiS) _ hs rfl

/-- **A pointed fan in a space of dimension at most two is simplicial.** -/
theorem PolyhedralFan.IsPointed.isSimplicial_of_finrank_le_two [FiniteDimensional ℝ E]
    (h2 : finrank ℝ E ≤ 2) {Φ : PolyhedralFan E} (h : Φ.IsPointed) : Φ.IsSimplicial :=
  fun C hC => isSimplicial_of_salient_of_finrank_le_two h2 (Φ.fg C hC) (by
    have h1 := (PolyhedralFan.isPointed_iff_lineal_eq_bot hC).1 h
    intro x hx hx0 hx'
    have h3 : x ∈ C.lineal := by
      rw [PointedCone.mem_lineal]
      exact ⟨hx, hx'⟩
    rw [h1] at h3
    exact hx0 (by simpa using h3))

end TopComb
