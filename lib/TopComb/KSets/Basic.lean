module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# k-sets and k-facets

Let `p i`, `i : ι`, be finitely many points of a real vector space `V` of dimension `d`. A `k`-set
is a set of `k` of the points that is cut off by an open half-space. A `k`-facet consists of `d` of
the points and of one of the two open half-spaces that are bounded by the hyperplane through them,
the positive side, such that exactly `k` of the points lie on the positive side. The choice of the
side is the orientation of the simplex that is spanned by the `d` points. A halving facet consists
of `d` points such that the hyperplane through them has the same number of points on both sides; it
has no orientation.

The points are given as a family, and the sets of points are sets of indices. For a finite set `X`
of points the family is the inclusion of `X`.

## Main definitions

* `TopComb.KSets.kSets p k`: **the `k`-sets**.
* `TopComb.KSets.IsSide A H`: `H` is an open half-space bounded by a hyperplane that contains `A`.
* `TopComb.KSets.kFacets p k`: **the `k`-facets**, pairs of a set of `d` indices and a side.
* `TopComb.KSets.halvingFacets p`: **the halving facets**.

## Main results

* `TopComb.KSets.kSets_affineEquiv`, `TopComb.KSets.ncard_kFacets_affineEquiv`: affine isomorphisms
  preserve `k`-sets and the numbers of `k`-facets.
* `TopComb.KSets.ncard_kSets_coe`, `TopComb.KSets.ncard_kFacets_coe`: the notions for a finite set
  of points.
* `TopComb.KSets.mem_kSets_iff_exists_nonneg`: closed half-spaces give the same `k`-sets.

Points in general position are treated in `TopComb.KSets.Counting`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1.
-/

@[expose] public section

open Module Finset

namespace TopComb.KSets

/-! ### Definitions -/

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **An open half-space**: the points where an affine form that is not constant is positive. -/
def IsOpenHalfspace (H : Set V) : Prop := ∃ f : V →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ H = {x | 0 < f x}

/-- **A side of a set `A` of points**: an open half-space whose bounding hyperplane contains `A`. If
`A` consists of `d` affinely independent points of a space of dimension `d`, then there are exactly
two sides. -/
def IsSide (A H : Set V) : Prop :=
  ∃ f : V →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ (∀ x ∈ A, f x = 0) ∧ H = {x | 0 < f x}

/-- **The `k`-sets** of a family of points `p i`: the sets of `k` indices such that some open
half-space contains exactly the points with these indices. -/
def kSets (p : ι → V) (k : ℕ) : Set (Finset ι) :=
  {S | #S = k ∧ ∃ H, IsOpenHalfspace H ∧ ∀ i, i ∈ S ↔ p i ∈ H}

/-- **The `k`-facets** of a family of points `p i` of a space of dimension `d`: the pairs of a set
`T` of `d` indices and a side `H` of the points with these indices, the positive side, such that
exactly `k` of the points lie in `H`. The side `H` is the orientation of the simplex with the
vertices `p i`, `i ∈ T`. The notion is used for points in general position. -/
def kFacets (p : ι → V) (k : ℕ) : Set (Finset ι × Set V) :=
  {F | #F.1 = finrank ℝ V ∧ IsSide (p '' F.1) F.2 ∧ {i | p i ∈ F.2}.ncard = k}

/-- **The halving facets** of a family of points `p i` of a space of dimension `d`: the sets of `d`
indices such that a hyperplane through the points with these indices has the same number of points
on both sides. The notion is used for points in general position. -/
def halvingFacets (p : ι → V) : Set (Finset ι) :=
  {T | #T = finrank ℝ V ∧ ∃ f : V →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ (∀ i ∈ T, f (p i) = 0) ∧
    {i | 0 < f (p i)}.ncard = {i | f (p i) < 0}.ncard}

theorem IsSide.isOpenHalfspace {A H : Set V} (h : IsSide A H) : IsOpenHalfspace H := by
  obtain ⟨f, h1, -, h2⟩ := h
  exact ⟨f, h1, h2⟩

theorem mem_kSets_iff {p : ι → V} {k : ℕ} {S : Finset ι} : S ∈ kSets p k ↔
    #S = k ∧ ∃ f : V →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ ∀ i, i ∈ S ↔ 0 < f (p i) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨f, h1, rfl⟩, h2⟩
    exact ⟨f, h1, h2⟩
  · rintro ⟨f, h1, h2⟩
    exact ⟨_, ⟨f, h1, rfl⟩, h2⟩

/-! ### Changes of the family -/

variable {κ W : Type*} [AddCommGroup W] [Module ℝ W]

private theorem linear_comp_ne_zero {f : V →ᵃ[ℝ] ℝ} (e : W ≃ᵃ[ℝ] V) (h : f.linear ≠ 0) :
    (f.comp (e : W →ᵃ[ℝ] V)).linear ≠ 0 := by
  intro h1
  refine h (LinearMap.ext fun v => ?_)
  simpa using LinearMap.congr_fun h1 (e.linear.symm v)

/-- **The `k`-sets do not change under affine isomorphisms.** -/
theorem kSets_affineEquiv (e : V ≃ᵃ[ℝ] W) (p : ι → V) (k : ℕ) :
    kSets (fun i => e (p i)) k = kSets p k := by
  ext S
  rw [mem_kSets_iff, mem_kSets_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨f, h1, h2⟩
    exact ⟨f.comp (e : V →ᵃ[ℝ] W), linear_comp_ne_zero e h1, h2⟩
  · rintro ⟨f, h1, h2⟩
    exact ⟨f.comp (e.symm : W →ᵃ[ℝ] V), linear_comp_ne_zero e.symm h1, by simpa using h2⟩

private theorem mem_kFacets_of_affineEquiv (e : V ≃ᵃ[ℝ] W) {p : ι → V} {k : ℕ}
    {F : Finset ι × Set V} (hF : F ∈ kFacets p k) :
    (F.1, e '' F.2) ∈ kFacets (fun i => e (p i)) k := by
  obtain ⟨T, H⟩ := F
  obtain ⟨h1, ⟨f, h2, h3, rfl⟩, h4⟩ := hF
  refine ⟨h1.trans e.linear.finrank_eq, ⟨f.comp (e.symm : W →ᵃ[ℝ] V),
    linear_comp_ne_zero e.symm h2, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    simpa using h3 _ (Set.mem_image_of_mem _ hi)
  · ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp
  · simpa using h4

/-- **The numbers of `k`-facets do not change under affine isomorphisms.** -/
theorem ncard_kFacets_affineEquiv (e : V ≃ᵃ[ℝ] W) (p : ι → V) (k : ℕ) :
    (kFacets (fun i => e (p i)) k).ncard = (kFacets p k).ncard := by
  symm
  refine Set.ncard_congr (fun F _ => (F.1, e '' F.2)) (fun F hF => mem_kFacets_of_affineEquiv e hF)
    (fun F G _ _ h => ?_) fun F hF => ?_
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (e.injective.image_injective h2)
  · refine ⟨(F.1, e.symm '' F.2), ?_, ?_⟩
    · simpa using mem_kFacets_of_affineEquiv e.symm hF
    · refine Prod.ext rfl ?_
      simp only [Set.image_image, AffineEquiv.apply_symm_apply, Set.image_id']

/-- The `k`-facets after a change of the indices. -/
theorem ncard_kFacets_comp_equiv (e : κ ≃ ι) (p : ι → V) (k : ℕ) :
    (kFacets (p ∘ e) k).ncard = (kFacets p k).ncard := by
  have hcard : ∀ H : Set V, {i | p (e i) ∈ H}.ncard = {i | p i ∈ H}.ncard := fun H => by
    rw [← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp
  refine Set.ncard_congr (fun F _ => (F.1.map e.toEmbedding, F.2)) (fun F hF => ?_)
    (fun F G _ _ h => ?_) fun F hF => ?_
  · refine ⟨(card_map _).trans hF.1, ?_, (hcard _).symm.trans hF.2.2⟩
    have := hF.2.1
    rw [Set.image_comp] at this
    simpa using this
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (map_injective _ h1) h2
  · refine ⟨(F.1.map e.symm.toEmbedding, F.2), ⟨(card_map _).trans hF.1, ?_, ?_⟩, ?_⟩
    · have := hF.2.1
      have h1 : p ∘ e '' ↑(F.1.map e.symm.toEmbedding) = p '' F.1 := by
        rw [coe_map, Set.image_image]
        simp
      rwa [h1]
    · exact (hcard _).trans hF.2.2
    · refine Prod.ext ?_ rfl
      ext i
      simp

/-- The `k`-sets after a change of the indices. -/
theorem ncard_kSets_comp_equiv (e : κ ≃ ι) (p : ι → V) (k : ℕ) :
    (kSets (p ∘ e) k).ncard = (kSets p k).ncard := by
  refine Set.ncard_congr (fun S _ => S.map e.toEmbedding) (fun S hS => ?_)
    (fun S T _ _ h => map_injective _ h) fun S hS => ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
  · obtain ⟨h1, H, hH, h2⟩ := hS
    refine ⟨(card_map _).trans h1, H, hH, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    simpa using h2 j
  · obtain ⟨h1, H, hH, h2⟩ := hS
    exact ⟨(card_map _).trans h1, H, hH, fun i => by simpa using h2 (e i)⟩
  · ext i
    simp

/-- The halving facets after a change of the indices. -/
theorem ncard_halvingFacets_comp_equiv (e : κ ≃ ι) (p : ι → V) :
    (halvingFacets (p ∘ e)).ncard = (halvingFacets p).ncard := by
  have hcard : ∀ P : V → Prop, {i | P (p (e i))}.ncard = {i | P (p i)}.ncard := fun H => by
    rw [← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp
  refine Set.ncard_congr (fun S _ => S.map e.toEmbedding) (fun S hS => ?_)
    (fun S T _ _ h => map_injective _ h) fun S hS => ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
  · obtain ⟨h1, f, hf, h2, h3⟩ := hS
    refine ⟨(card_map _).trans h1, f, hf, fun i hi => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact h2 j hj
    rw [← hcard fun x => 0 < f x, ← hcard fun x => f x < 0]
    exact h3
  · obtain ⟨h1, f, hf, h2, h3⟩ := hS
    refine ⟨(card_map _).trans h1, f, hf, fun i hi => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      simpa using h2 j hj
    exact ((hcard fun x => 0 < f x).trans h3).trans (hcard fun x => f x < 0).symm
  · ext i
    simp

/-! ### Finite sets of points -/

variable {X : Finset V}

omit [AddCommGroup V] [Module ℝ V] in
private theorem ncard_subtype (H : Set V) :
    {i : X | (i : V) ∈ H}.ncard = {x | x ∈ X ∧ x ∈ H}.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  simp [and_comm]

omit [AddCommGroup V] [Module ℝ V] in
private theorem exists_map_subtype {S : Finset V} (hS : S ⊆ X) :
    ∃ T : Finset X, T.map (Function.Embedding.subtype _) = S := by
  classical
  refine ⟨univ.filter fun x : X => (x : V) ∈ S, ?_⟩
  ext x
  simp only [mem_map, mem_filter_univ, Function.Embedding.subtype_apply, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right]
  exact ⟨fun h => h.1, fun h => ⟨h, hS h⟩⟩

/-- **The `k`-sets of a finite set `X`** of points are the subsets with `k` elements of the form
`X ∩ H` for an open half-space `H`. -/
theorem ncard_kSets_coe (X : Finset V) (k : ℕ) : (kSets ((↑) : X → V) k).ncard =
    {S : Finset V | #S = k ∧ ∃ H, IsOpenHalfspace H ∧ (S : Set V) = ↑X ∩ H}.ncard := by
  refine Set.ncard_congr (fun S _ => S.map (Function.Embedding.subtype _)) (fun S hS => ?_)
    (fun S T _ _ h => map_injective _ h) fun S hS => ?_
  · obtain ⟨h1, H, hH, h2⟩ := hS
    refine ⟨(card_map _).trans h1, H, hH, ?_⟩
    ext x
    simp only [coe_map, Function.Embedding.subtype_apply, Set.mem_image, SetLike.mem_coe,
      Subtype.exists, exists_and_right, exists_eq_right, Set.mem_inter_iff]
    exact ⟨fun ⟨h3, h4⟩ => ⟨h3, (h2 _).1 h4⟩, fun ⟨h3, h4⟩ => ⟨h3, (h2 ⟨x, h3⟩).2 h4⟩⟩
  · obtain ⟨h1, H, hH, h2⟩ := hS
    obtain ⟨T, rfl⟩ := exists_map_subtype (X := X) (S := S) fun x hx => by
      have : x ∈ (S : Set V) := hx
      rw [h2] at this
      exact this.1
    refine ⟨T, ⟨(card_map _).symm.trans h1, H, hH, fun i => ?_⟩, rfl⟩
    have h3 := Set.ext_iff.1 h2 i
    simpa using h3

/-- **The `k`-facets of a finite set `X`** of points are the pairs of a subset `T` of `X` with `d`
elements and a side of `T` that contains exactly `k` points of `X`. -/
theorem ncard_kFacets_coe (X : Finset V) (k : ℕ) : (kFacets ((↑) : X → V) k).ncard =
    {F : Finset V × Set V | F.1 ⊆ X ∧ #F.1 = finrank ℝ V ∧ IsSide (F.1 : Set V) F.2 ∧
      {x | x ∈ X ∧ x ∈ F.2}.ncard = k}.ncard := by
  refine Set.ncard_congr (fun F _ => (F.1.map (Function.Embedding.subtype _), F.2))
    (fun F hF => ?_) (fun F G _ _ h => ?_) fun F hF => ?_
  · obtain ⟨h1, h2, h3⟩ := hF
    refine ⟨fun x hx => ?_, (card_map _).trans h1, ?_, (ncard_subtype _).symm.trans h3⟩
    · obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    · rw [coe_map]
      exact h2
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (map_injective _ h1) h2
  · obtain ⟨S, H⟩ := F
    obtain ⟨h0, h1, h2, h3⟩ := hF
    obtain ⟨T, rfl⟩ := exists_map_subtype h0
    refine ⟨(T, H), ⟨(card_map _).symm.trans h1, ?_, (ncard_subtype _).trans h3⟩, rfl⟩
    rw [coe_map] at h2
    exact h2

/-! ### Hyperplanes that contain none of the points -/

/-- Finitely many points and a vector `v ≠ 0`: every affine form can be replaced by a form that has
the same positive points, is negative at the other points, and is not constant in the direction
`v`. -/
theorem exists_strict_form [Finite ι] (p : ι → V) (f : V →ᵃ[ℝ] ℝ) {v : V} (hv : v ≠ 0) :
    ∃ g : V →ᵃ[ℝ] ℝ, g.linear v ≠ 0 ∧
      ∀ i, (0 < f (p i) → 0 < g (p i)) ∧ (f (p i) ≤ 0 → g (p i) < 0) := by
  have := Fintype.ofFinite ι
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ V, φ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℝ v).1 h)
  obtain ⟨η, hη, h1⟩ : ∃ η > (0 : ℝ), ∀ i, 0 < f (p i) → η ≤ f (p i) := by
    rcases (univ.filter fun i => 0 < f (p i)).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun i hi => ?_⟩
      have h2 : i ∈ univ.filter fun i => 0 < f (p i) := (mem_filter_univ i).2 hi
      rw [h] at h2
      exact absurd h2 (notMem_empty i)
    · obtain ⟨j, hj, h2⟩ := exists_min_image _ (fun i => f (p i)) h
      exact ⟨_, (mem_filter_univ j).1 hj, fun i hi => h2 i ((mem_filter_univ i).2 hi)⟩
  obtain ⟨M, hM, h2⟩ : ∃ M > (0 : ℝ), ∀ i, |φ (p i)| < M := by
    refine ⟨∑ i, |φ (p i)| + 1, ?_, fun i => ?_⟩
    · have := sum_nonneg fun (i : ι) (_ : i ∈ univ) => abs_nonneg (φ (p i))
      linarith
    · have := single_le_sum (f := fun i => |φ (p i)|) (fun _ _ => abs_nonneg _) (mem_univ i)
      linarith
  obtain ⟨t, ht, h3, h4⟩ : ∃ t > (0 : ℝ), t * M ≤ η / 2 ∧ f.linear v + t * φ v ≠ 0 := by
    have hpos : 0 < η / 2 / M := by positivity
    have hmul : η / 2 / M * M = η / 2 := div_mul_cancel₀ _ hM.ne'
    by_cases h : f.linear v + η / 2 / M * φ v = 0
    · refine ⟨η / 2 / M / 2, by positivity, by linarith, fun h' => hφ ?_⟩
      have h5 : η / 2 / M / 2 * φ v = 0 := by linarith
      exact (mul_eq_zero.1 h5).resolve_left (by positivity)
    · exact ⟨_, hpos, hmul.le, h⟩
  refine ⟨f + (t • φ).toAffineMap - AffineMap.const ℝ V (η / 2), ?_, fun i => ?_⟩
  · simpa using h4
  · have h5 := abs_lt.1 (h2 i)
    have h6 : (f + (t • φ).toAffineMap - AffineMap.const ℝ V (η / 2)) (p i) =
        f (p i) + t * φ (p i) - η / 2 := by simp
    rw [h6]
    have h7 := mul_lt_mul_of_pos_left h5.1 ht
    have h8 := mul_lt_mul_of_pos_left h5.2 ht
    exact ⟨fun h => by linarith [h1 i h], fun h => by linarith⟩

/-- For finitely many points in dimension at least one, constant forms can be admitted in the
definition of `k`-sets: the empty set and the set of all points are also cut off by half-spaces. -/
theorem mem_kSets_iff_exists [Finite ι] [Nontrivial V] {p : ι → V} {k : ℕ} {S : Finset ι} :
    S ∈ kSets p k ↔ #S = k ∧ ∃ f : V →ᵃ[ℝ] ℝ, ∀ i, i ∈ S ↔ 0 < f (p i) := by
  rw [mem_kSets_iff]
  refine and_congr_right fun _ => ⟨fun ⟨f, _, h⟩ => ⟨f, h⟩, fun ⟨f, h⟩ => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨g, hg, h1⟩ := exists_strict_form p f hv
  refine ⟨g, fun h0 => hg (by rw [h0, LinearMap.zero_apply]), fun i => (h i).trans ⟨(h1 i).1, ?_⟩⟩
  intro h2
  by_contra h3
  exact h2.asymm ((h1 i).2 (not_lt.1 h3))

/-- **Closed half-spaces** cut off the same sets of points as open half-spaces. -/
theorem mem_kSets_iff_exists_nonneg [Finite ι] [Nontrivial V] {p : ι → V} {k : ℕ} {S : Finset ι} :
    S ∈ kSets p k ↔ #S = k ∧ ∃ f : V →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ ∀ i, i ∈ S ↔ 0 ≤ f (p i) := by
  rw [mem_kSets_iff]
  refine and_congr_right fun _ => ⟨fun ⟨f, _, h⟩ => ?_, fun ⟨f, _, h⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨g, hg, h1⟩ := exists_strict_form p f hv
    refine ⟨g, fun h0 => hg (by rw [h0, LinearMap.zero_apply]), fun i => (h i).trans
      ⟨fun h2 => ((h1 i).1 h2).le, fun h2 => ?_⟩⟩
    by_contra h3
    exact absurd ((h1 i).2 (not_lt.1 h3)) (not_lt.2 h2)
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨g, hg, h1⟩ := exists_strict_form p (-f) hv
    refine ⟨-g, fun h0 => hg (by simpa using LinearMap.congr_fun h0 v), fun i =>
      (h i).trans ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
    · simpa using (h1 i).2 (by simpa using h2)
    · by_contra h3
      have h4 := (h1 i).1 (by simpa using h3)
      simp only [neg_apply, Left.neg_pos_iff] at h2
      exact h2.asymm h4

end TopComb.KSets
