module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import TopComb.Shelling.Partitionable
public import TopComb.Shelling.RestrictionFaces
public import TopComb.Shelling.ReversedRestrictionSets

/-!
# Reversal of partitions and shellings of spheres

Let `K` be an Eulerian sphere, for example a triangulated sphere.

* `TopComb.IsFacePartition.complement`: **if the intervals `[R j, F j]` form a partition of the
  faces of `K`, then so do the intervals `[F j ∖ R j, F j]`.** By the Euler characteristic of the
  link, every face lies in exactly one of them.
* `TopComb.Shelling.IsShellingOrder.comp_rev`: **the reverse of a shelling order of `K` is a
  shelling order.**
* `TopComb.Shelling.IsShellingOrder.comp_natAdd_rev`,
  `TopComb.Shelling.pseudomanifoldBoundary_eq_of_isClosedWeakPseudomanifold`: a final segment of a
  shelling of `K` in the reverse order is a shelling order, and it has the same boundary as the
  complementary initial segment.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Lemma 8.10.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {J : Type*} {K : PreAbstractSimplicialComplex ι} {D : ℕ}
  {F R : J → Finset ι}

/-- The signed number of the sets of an interval `[R, F]` that contain a set `σ`. -/
theorem sum_Icc_filter_neg_one_pow (σ R F : Finset ι) (hR : R ⊆ F) :
    ∑ τ ∈ (Icc R F).filter (σ ⊆ ·), (-1 : ℤ) ^ (τ.card - σ.card) =
      if F \ R ⊆ σ ∧ σ ⊆ F then (-1) ^ (F.card - σ.card) else 0 := by
  by_cases h1 : σ ⊆ F
  swap
  · rw [ite_eq_right fun h => h1 h.2]
    refine sum_eq_zero fun τ hτ => absurd ?_ h1
    obtain ⟨h2, h3⟩ := mem_filter.1 hτ
    exact h3.trans (mem_Icc.1 h2).2
  by_cases h2 : F \ R ⊆ σ
  · rw [ite_eq_left ⟨h2, h1⟩, show (Icc R F).filter (σ ⊆ ·) = {F} from ?_, sum_singleton]
    ext τ
    simp only [mem_filter, mem_Icc, mem_singleton]
    refine ⟨fun ⟨⟨h3, h4⟩, h5⟩ => h4.antisymm fun x hx => ?_, fun h => ?_⟩
    swap
    · subst h
      exact ⟨⟨hR, Subset.rfl⟩, h1⟩
    by_cases hxR : x ∈ R
    · exact h3 hxR
    · exact h5 (h2 (mem_sdiff.2 ⟨hx, hxR⟩))
  · rw [ite_eq_right fun h => h2 h.1]
    obtain ⟨x, hx, hxσ⟩ := not_subset.1 h2
    obtain ⟨hxF, hxR⟩ := mem_sdiff.1 hx
    refine sum_involution (fun τ _ => if x ∈ τ then τ.erase x else insert x τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨-, h3⟩ := mem_filter.1 hτ
      have h4 := card_le_card h3
      split_ifs with h
      · have h5 : σ.card ≤ (τ.erase x).card :=
          card_le_card fun y hy => mem_erase.2 ⟨fun e => hxσ (e ▸ hy), h3 hy⟩
        have h6 := card_erase_add_one h
        rw [show τ.card - σ.card = (τ.erase x).card - σ.card + 1 by omega, pow_succ]
        ring
      · rw [card_insert_of_notMem h,
          show τ.card + 1 - σ.card = τ.card - σ.card + 1 by omega, pow_succ]
        ring
    · intro τ _ _ h
      split_ifs at h with h'
      · exact erase_eq_self.1 h h'
      · exact h' (insert_eq_self.1 h)
    · intro τ hτ
      obtain ⟨h3, h4⟩ := mem_filter.1 hτ
      obtain ⟨h3, h5⟩ := mem_Icc.1 h3
      split_ifs with h
      · exact mem_filter.2 ⟨mem_Icc.2 ⟨fun y hy => mem_erase.2 ⟨fun e => hxR (e ▸ hy), h3 hy⟩,
          (erase_subset _ _).trans h5⟩, fun y hy => mem_erase.2 ⟨fun e => hxσ (e ▸ hy), h4 hy⟩⟩
      · exact mem_filter.2 ⟨mem_Icc.2 ⟨h3.trans (subset_insert _ _), insert_subset hxF h5⟩,
          h4.trans (subset_insert _ _)⟩
    · intro τ _
      by_cases h : x ∈ τ
      · simp [h, insert_erase h]
      · simp [h, erase_insert h]

/-- **Complementary partitions.** If the intervals `[R j, F j]` form a partition of the faces of an
Eulerian sphere, then the intervals `[F j ∖ R j, F j]` form a partition as well. -/
theorem IsFacePartition.complement [Finite J] (h : IsFacePartition K D F R)
    (hK : K.IsEulerianSphere D) : IsFacePartition K D F fun j => F j \ R j := by
  classical
  have := Fintype.ofFinite J
  refine ⟨h.card_eq, h.mem, fun j => sdiff_subset, fun σ hσ => ?_⟩
  obtain ⟨hfin, -, hχ, hlk⟩ := (isEulerianSphere_def K D).1 hK
  have hsum := sum_cofaces_neg_one_pow_eq_one_sub_eulerChar_link hfin hσ
  have hr : 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (D - σ.card) := by
    rcases hσ with rfl | hσ
    · rw [link_empty, hχ, card_empty, Nat.sub_zero]
    · exact hlk hσ
  have hU : insert ∅ hfin.toFinset = univ.biUnion fun j => Icc (R j) (F j) := by
    ext τ
    simp only [mem_insert, mem_biUnion, mem_univ, true_and, Set.Finite.mem_toFinset, mem_Icc]
    exact ⟨fun hτ => (h.existsUnique τ hτ).exists, fun ⟨j, hj⟩ => h.mem_of_subset hj.2⟩
  rw [hr, hU, filter_biUnion, sum_biUnion fun i _ j _ hij => disjoint_left.2 fun τ h1 h2 => hij
    ((h.existsUnique τ (h.mem_of_subset (mem_Icc.1 (mem_filter.1 h1).1).2)).unique
      (mem_Icc.1 (mem_filter.1 h1).1) (mem_Icc.1 (mem_filter.1 h2).1)),
    sum_congr rfl fun j _ => by
      rw [sum_Icc_filter_neg_one_pow σ (R j) (F j) (h.subset j), h.card_eq],
    ← sum_filter, sum_const, nsmul_eq_mul] at hsum
  have hone := mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (hsum.trans (one_mul _).symm)
  obtain ⟨j, hj⟩ := card_eq_one.1 (Nat.cast_eq_one.1 hone)
  have hmem : ∀ i, (F i \ R i ⊆ σ ∧ σ ⊆ F i) ↔ i = j := fun i => by
    rw [← mem_singleton, ← hj, mem_filter]
    exact (and_iff_right (mem_univ i)).symm
  exact ⟨j, (hmem j).2 rfl, fun i hi => (hmem i).1 hi⟩

namespace Shelling

variable {d m : ℕ}

/-- **Reversal of shellings of spheres.** If `F 0, …, F (m - 1)` is a shelling order of an Eulerian
sphere, for example of a triangulated sphere, then so is `F (m - 1), …, F 0`. -/
theorem IsShellingOrder.comp_rev {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (hK : (ofFacets F).IsEulerianSphere (d + 1)) : IsShellingOrder d (F ∘ Fin.rev) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact isShellingOrder_iff.2 ⟨fun j => j.elim0, fun i => i.elim0⟩
  have hFc := (isShellingOrder_iff.1 hF).1
  have hP : IsFacePartition (ofFacets F) (d + 1) F (restrictionSet F) :=
    ⟨hFc, fun j => .inr (mem_ofFacets_iff.2 ⟨card_pos.1 (by rw [hFc]; omega), j, Subset.rfl⟩),
      restrictionSet_subset F, fun σ hσ => hF.existsUnique_restrictionSet_subset hm hσ⟩
  have hQ := hP.complement hK
  -- a ridge that does not lie in an earlier facet lies in a later one
  have key : ∀ j, ∀ x ∈ F j \ restrictionSet F j, ∃ i, j < i ∧ (F j).erase x ⊆ F i := by
    intro j x hx
    obtain ⟨hxF, hxR⟩ := mem_sdiff.1 hx
    obtain ⟨i, ⟨h1, h2⟩, -⟩ := hQ.existsUnique _ (hP.mem_of_subset (erase_subset x (F j)))
    have hR : restrictionSet F j ⊆ (F j).erase x := fun y hy =>
      mem_erase.2 ⟨fun e => hxR (e ▸ hy), restrictionSet_subset F j hy⟩
    refine ⟨i, lt_of_le_of_ne (not_lt.1 fun hij => ?_) fun e => ?_, h2⟩
    · exact (hF.exists_lt_subset_iff (erase_subset x (F j))).1 ⟨i, hij, h2⟩ hR
    · subst e
      exact notMem_erase x _ (h1 hx)
  refine (isShellingOrder_iff_forall_exists_isRestrictionFace fun j => hFc _).2 fun j => ?_
  refine ⟨F j.rev \ restrictionSet F j.rev, sdiff_subset, fun x hx => ?_, fun i hi h => ?_⟩
  · obtain ⟨i, hi, hle⟩ := key _ x hx
    exact ⟨i.rev, Fin.rev_lt_iff.2 hi, by
      rw [Fin.rev_rev]
      exact hle⟩
  · -- the last facet that contains the complement of the restriction set
    let S := univ.filter fun p => F j.rev \ restrictionSet F j.rev ⊆ F p
    have hS : i.rev ∈ S := mem_filter.2 ⟨mem_univ _, h⟩
    obtain ⟨p, hp, hmax⟩ := S.exists_max_image id ⟨_, hS⟩
    have hpF := (mem_filter.1 hp).2
    have h3 : F p \ restrictionSet F p ⊆ F j.rev \ restrictionSet F j.rev := by
      intro x hx
      by_contra hxσ
      obtain ⟨q, hq, hle⟩ := key p x hx
      refine (hmax q (mem_filter.2 ⟨mem_univ _, fun y hy => ?_⟩)).not_gt hq
      exact hle (mem_erase.2 ⟨fun e => hxσ (e ▸ hy), hpF hy⟩)
    have h4 := (hQ.existsUnique _ (hP.mem_of_subset (sdiff_subset (s := F j.rev)
      (t := restrictionSet F j.rev)))).unique ⟨h3, hpF⟩ ⟨Subset.rfl, sdiff_subset⟩
    have h5 : i.rev ≤ p := hmax _ hS
    rw [h4, Fin.rev_le_rev] at h5
    exact h5.not_gt hi

/-- **Initial segments of shellings.** If `f` is strictly monotone and its range is an initial
segment, then `F ∘ f` is a shelling order. -/
theorem IsShellingOrder.comp_strictMono {n : ℕ} {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    {f : Fin n → Fin m} (hf : StrictMono f) (hr : ∀ j, ∀ k < f j, k ∈ Set.range f) :
    IsShellingOrder d (F ∘ f) := by
  rw [isShellingOrder_iff_finset] at hF ⊢
  refine ⟨fun j => hF.1 _, fun i j hij => ?_⟩
  obtain ⟨k, x, hk, h⟩ := hF.2 (f i) (f j) (hf hij)
  obtain ⟨l, rfl⟩ := hr j k hk
  exact ⟨l, x, hf.lt_iff_lt.1 hk, h⟩

/-- **The two parts of a shelling of a sphere.** Let `F 0, …, F (m + n - 1)` be a shelling order of
an Eulerian sphere. Then the last `n` facets in the reverse order form a shelling order. -/
theorem IsShellingOrder.comp_natAdd_rev {n : ℕ} {F : Fin (m + n) → Finset ι}
    (hF : IsShellingOrder d F) (hK : (ofFacets F).IsEulerianSphere (d + 1)) :
    IsShellingOrder d (F ∘ Fin.natAdd m ∘ Fin.rev) := by
  have h := IsShellingOrder.comp_strictMono (IsShellingOrder.comp_rev hF hK)
    (f := fun j : Fin n => (Fin.natAdd m j.rev).rev)
    (fun i j hij => by
      rw [Fin.rev_lt_rev, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
      exact Nat.add_lt_add_left (Fin.lt_def.1 (Fin.rev_lt_rev.2 hij)) m)
    fun j k hk => by
      have h1 := Fin.lt_def.1 hk
      simp only [Fin.val_rev, Fin.val_natAdd] at h1
      have h2 := j.2
      refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
      simp only [Fin.val_rev, Fin.val_natAdd]
      omega
  refine (congrArg (IsShellingOrder d) (funext fun j => ?_)).mp h
  simp [Function.comp_apply]

omit [DecidableEq ι] in
/-- **The boundaries of two complementary parts of a closed pseudomanifold agree.** -/
theorem pseudomanifoldBoundary_eq_of_isClosedWeakPseudomanifold {n : ℕ}
    {F : Fin (m + n) → Finset ι} (hF : ∀ j, (F j).card = d + 1) (hinj : Function.Injective F)
    (hK : (ofFacets F).IsClosedWeakPseudomanifold d) :
    (ofFacets (F ∘ Fin.natAdd m)).pseudomanifoldBoundary d =
      (ofFacets (F ∘ Fin.castAdd n)).pseudomanifoldBoundary d := by
  have hinc : ∀ {k : ℕ} (G : Fin k → Finset ι), (∀ j, (G j).card = d + 1) → ∀ ρ σ,
      σ ∈ (ofFacets G).incidentFacets d ρ ↔ ∃ j, G j = σ ∧ ρ ⊆ σ := fun G hG ρ σ => by
    rw [mem_incidentFacets_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.1 h1
      exact ⟨j, (eq_of_subset_of_card_le hj (by rw [hG, h3])).symm, h2⟩
    · rintro ⟨j, rfl, h1⟩
      exact ⟨mem_ofFacets_iff.2 ⟨card_pos.1 (by rw [hG]; omega), j, Subset.rfl⟩, h1, hG j⟩
  -- a ridge of one part that lies in one facet there lies in one facet of the other part
  have key : ∀ {k l : ℕ} (G : Fin k → Finset ι) (H : Fin l → Finset ι), (∀ j, (G j).card = d + 1) →
      (∀ j, (H j).card = d + 1) → (∀ i j, G i ≠ H j) →
      (∀ σ, (∃ j, F j = σ) ↔ (∃ j, G j = σ) ∨ ∃ j, H j = σ) → ∀ ρ,
      (ofFacets G).IsBoundaryRidge d ρ → (ofFacets H).IsBoundaryRidge d ρ := by
    intro k l G H hG hH hGH hFGH ρ hρ
    obtain ⟨hρ, σ, hσ, huniq⟩ := isBoundaryRidge_iff_existsUnique.1 hρ
    obtain ⟨hρG, hρd⟩ := isRidge_iff.1 hρ
    have hne : ρ.Nonempty := ((ofFacets G).isRelLowerSet_faces hρG).1
    obtain ⟨i, rfl, hi⟩ := (hinc G hG ρ σ).1 hσ
    obtain ⟨a, ha⟩ := (hFGH (G i)).2 (.inl ⟨i, rfl⟩)
    have hρF : (ofFacets F).IsRidge d ρ :=
      isRidge_iff.2 ⟨mem_ofFacets_iff.2 ⟨hne, a, by rwa [ha]⟩, hρd⟩
    obtain ⟨-, σ₁, σ₂, hσ12, hst⟩ := isInteriorRidge_iff_exists_pair.1
      (Pseudomanifold.isInteriorRidge_of_closed (isClosedWeakPseudomanifold_iff.1 hK).1
        (isClosedWeakPseudomanifold_iff.1 hK).2 hρF)
    have hmem : ∀ σ, σ = σ₁ ∨ σ = σ₂ ↔ ((∃ j, G j = σ) ∨ ∃ j, H j = σ) ∧ ρ ⊆ σ := fun σ => by
      have h1 := hinc F hF ρ σ
      rw [hst, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rw [h1, ← hFGH σ, exists_and_right]
    -- the facet of the other part
    obtain ⟨τ, hτ, hτ1⟩ : ∃ τ, τ ≠ G i ∧ ∀ σ, σ = σ₁ ∨ σ = σ₂ ↔ σ = G i ∨ σ = τ := by
      rcases (hmem (G i)).2 ⟨.inl ⟨i, rfl⟩, hi⟩ with h1 | h1
      · exact ⟨σ₂, fun e => hσ12 (h1.symm.trans e.symm), fun σ => by rw [h1]⟩
      · exact ⟨σ₁, fun e => hσ12 (e.trans h1), fun σ => by rw [h1, or_comm]⟩
    obtain ⟨h1, h2⟩ := (hmem τ).1 ((hτ1 τ).2 (.inr rfl))
    have h3 : ∃ j, H j = τ := h1.resolve_left fun ⟨j, hj⟩ =>
      hτ (huniq τ ((hinc G hG ρ τ).2 ⟨j, hj, h2⟩))
    obtain ⟨b, rfl⟩ := h3
    refine isBoundaryRidge_iff_existsUnique.2 ⟨isRidge_iff.2 ⟨mem_ofFacets_iff.2 ⟨hne, b, h2⟩,
      hρd⟩, H b, (hinc H hH ρ _).2 ⟨b, rfl, h2⟩, fun σ hσ => ?_⟩
    obtain ⟨c, rfl, hc⟩ := (hinc H hH ρ σ).1 hσ
    exact ((hτ1 _).1 ((hmem _).2 ⟨.inr ⟨c, rfl⟩, hc⟩)).resolve_left fun e => hGH i c e.symm
  have hne : ∀ i j, (F ∘ Fin.natAdd m) i ≠ (F ∘ Fin.castAdd n) j := fun i j h => by
    have := congrArg Fin.val (hinj h)
    rw [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hor : ∀ σ, (∃ j, F j = σ) ↔ (∃ j, (F ∘ Fin.natAdd m) j = σ) ∨
      ∃ j, (F ∘ Fin.castAdd n) j = σ := fun σ => by
    constructor
    · rintro ⟨j, rfl⟩
      exact Fin.addCases (fun i => .inr ⟨i, rfl⟩) (fun i => .inl ⟨i, rfl⟩) j
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  refine SetLike.ext fun τ => ?_
  rw [mem_pseudomanifoldBoundary_iff, mem_pseudomanifoldBoundary_iff]
  refine and_congr_right fun _ => exists_congr fun ρ => and_congr_left fun _ => ⟨?_, ?_⟩
  · exact key _ _ (fun _ => hF _) (fun _ => hF _) hne hor ρ
  · exact key _ _ (fun _ => hF _) (fun _ => hF _) (fun i j => (hne j i).symm)
      (fun σ => (hor σ).trans or_comm) ρ

end Shelling

end TopComb
