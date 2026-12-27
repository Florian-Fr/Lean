module

public import TopComb.Polytopes.ConvexSequences

/-!
# The faces of a lifted pile of cubes

Let `z i ≥ 1` be natural numbers and let `f i` be functions that are strictly convex on the natural
numbers. The lifted pile is the convex hull of the points `(m, ∑ f i (m i))`, where `m` runs through
the integer points of the box `∏ [0, z i]`.

* `TopComb.Polytopes.liftedPile z f`: the polytope.
* `TopComb.Polytopes.isFace_liftedPile_iff`: **the nonempty faces are the convex hulls of the points
  in the boxes `∏ A i`**, where either all sets `A i` have the form `{k}` or `{k, k + 1}`, or all
  have the form `{0}`, `{z i}` or `{0, z i}`, or all have the form `{0}`, `{z i}` or
  `{0, …, z i}` (`TopComb.Polytopes.IsPileLabel`).
* `TopComb.Polytopes.liftedPileOrderIso`: the face lattice in terms of these sets.
* `TopComb.Polytopes.nonempty_orderIso_liftedPile`: **the combinatorial type depends on the numbers
  `z i` only.**

## References

* G. M. Ziegler, *Lectures on Polytopes*, Examples 5.4 and 5.5.
-/

@[expose] public section

open Set Convex TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι] {z : ι → ℕ} {f : ι → ℝ → ℝ}

/-- The point `(m, ∑ f i (m i))`. -/
def pilePoint (f : ι → ℝ → ℝ) (m : ι → ℕ) : (ι → ℝ) × ℝ := (fun i => (m i : ℝ), ∑ i, f i (m i))

theorem pilePoint_injective (f : ι → ℝ → ℝ) : Function.Injective (pilePoint f) := fun _ _ h =>
  funext fun i => Nat.cast_injective (R := ℝ) (congrFun (congrArg Prod.fst h) i)

/-- **The lifted pile of cubes**: the convex hull of the points `(m, ∑ f i (m i))` for the integer
points `m` of the box `∏ [0, z i]`. -/
def liftedPile (z : ι → ℕ) (f : ι → ℝ → ℝ) : Set ((ι → ℝ) × ℝ) :=
  convexHull ℝ (pilePoint f '' {m | ∀ i, m i ≤ z i})

omit [Fintype ι] in
theorem finite_box [Finite ι] (z : ι → ℕ) : {m : ι → ℕ | ∀ i, m i ≤ z i}.Finite := by
  have := Set.Finite.pi (fun i : ι => finite_Iic (z i))
  refine this.subset fun m hm i _ => hm i

theorem isPolytope_liftedPile (z : ι → ℕ) (f : ι → ℝ → ℝ) : IsPolytope (liftedPile z f) :=
  ⟨((finite_box z).image _).toFinset, by rw [Finite.coe_toFinset]; rfl⟩

/-- The lifted pile is the polytope over the vertices of the pile of cubes. -/
theorem liftedPile_eq_liftedPolytope (hz : ∀ i, 1 ≤ z i) (f : ι → ℝ → ℝ) :
    liftedPile z f = liftedPolytope (pileOfCubes z).vertices fun x => ∑ i, f i (x i) := by
  rw [liftedPile, liftedPolytope, vertices_pileOfCubes hz]
  congr 1
  ext p
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨fun i => m i, fun i => ⟨m i, hm i, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    choose m hm hxm using hx
    refine ⟨m, hm, ?_⟩
    obtain rfl : x = fun i => (m i : ℝ) := funext hxm
    rfl

theorem pilePoint_mem {m : ι → ℕ} (hm : ∀ i, m i ≤ z i) : pilePoint f m ∈ liftedPile z f :=
  subset_convexHull ℝ _ ⟨m, hm, rfl⟩

/-! ### Labels -/

omit [Fintype ι] in
/-- The integer points with coordinates in the sets `A i`. -/
def labelBox (A : ι → Finset ℕ) : Set (ι → ℕ) := {m | ∀ i, m i ∈ A i}

omit [Fintype ι] in
/-- **The labels of the nonempty faces of a lifted pile.** -/
def IsPileLabel (z : ι → ℕ) (A : ι → Finset ℕ) : Prop :=
  (∀ i, IsLowerLabel (z i) (A i)) ∨ (∀ i, IsUpperLabel (z i) (A i)) ∨ ∀ i, IsSideLabel (z i) (A i)

theorem IsLowerLabel.nonempty {n : ℕ} {A : Finset ℕ} (h : IsLowerLabel n A) : A.Nonempty := by
  rcases h with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ <;> simp

theorem IsLowerLabel.le {n : ℕ} {A : Finset ℕ} (h : IsLowerLabel n A) {m : ℕ} (hm : m ∈ A) :
    m ≤ n := by
  rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> omega

theorem IsUpperLabel.nonempty {n : ℕ} {A : Finset ℕ} (h : IsUpperLabel n A) : A.Nonempty := by
  rcases h with rfl | rfl | rfl <;> simp

theorem IsUpperLabel.le {n : ℕ} {A : Finset ℕ} (h : IsUpperLabel n A) {m : ℕ} (hm : m ∈ A) :
    m ≤ n := by
  rcases h with rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;> omega

theorem IsSideLabel.nonempty {n : ℕ} {A : Finset ℕ} (h : IsSideLabel n A) : A.Nonempty := by
  rcases h with rfl | rfl | rfl <;> simp

theorem IsSideLabel.le {n : ℕ} {A : Finset ℕ} (h : IsSideLabel n A) {m : ℕ} (hm : m ∈ A) :
    m ≤ n := by
  rcases h with rfl | rfl | rfl <;>
    simp only [Finset.mem_singleton, Finset.mem_range] at hm <;> omega

omit [Fintype ι] in
theorem IsPileLabel.nonempty {A : ι → Finset ℕ} (h : IsPileLabel z A) (i : ι) : (A i).Nonempty := by
  rcases h with h | h | h
  exacts [(h i).nonempty, (h i).nonempty, (h i).nonempty]

omit [Fintype ι] in
theorem IsPileLabel.le {A : ι → Finset ℕ} (h : IsPileLabel z A) {m : ι → ℕ} (hm : m ∈ labelBox A)
    (i : ι) : m i ≤ z i := by
  rcases h with h | h | h
  exacts [(h i).le (hm i), (h i).le (hm i), (h i).le (hm i)]

omit [Fintype ι] in
theorem labelBox_nonempty {A : ι → Finset ℕ} (h : ∀ i, (A i).Nonempty) : (labelBox A).Nonempty :=
  ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

omit [Fintype ι] in
theorem labelBox_subset_iff [DecidableEq ι] {A B : ι → Finset ℕ} (h : ∀ i, (A i).Nonempty) :
    labelBox A ⊆ labelBox B ↔ ∀ i, A i ⊆ B i := by
  refine ⟨fun hAB i k hk => ?_, fun hAB m hm i => hAB i (hm i)⟩
  obtain ⟨m, hm⟩ := labelBox_nonempty h
  have h1 : Function.update m i k ∈ labelBox A := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hm j
  have h2 := hAB h1 i
  rwa [Function.update_self] at h2

omit [Fintype ι] in
theorem labelBox_injective {A B : ι → Finset ℕ} (hA : ∀ i, (A i).Nonempty)
    (hB : ∀ i, (B i).Nonempty) (h : labelBox A = labelBox B) : A = B := by
  classical
  exact funext fun i => Finset.Subset.antisymm ((labelBox_subset_iff hA).1 h.subset i)
    ((labelBox_subset_iff hB).1 h.symm.subset i)

/-! ### The faces of the lifted pile -/

/-- The linear function `(x, t) ↦ ∑ c i * x i + s * t`. -/
noncomputable def pileFunctional (c : ι → ℝ) (s : ℝ) : StrongDual ℝ ((ι → ℝ) × ℝ) :=
  ∑ i, c i • ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)) + s • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ

theorem pileFunctional_apply (c : ι → ℝ) (s : ℝ) (p : (ι → ℝ) × ℝ) :
    pileFunctional c s p = ∑ i, c i * p.1 i + s * p.2 := by
  simp [pileFunctional]

theorem pileFunctional_pilePoint (c : ι → ℝ) (s : ℝ) (m : ι → ℕ) :
    pileFunctional c s (pilePoint f m) = ∑ i, (c i * m i + s * f i (m i)) := by
  rw [pileFunctional_apply, Finset.sum_add_distrib, pilePoint, Finset.mul_sum]

/-- Every linear function has this form. -/
theorem exists_eq_pileFunctional (l : StrongDual ℝ ((ι → ℝ) × ℝ)) :
    ∃ c s, l = pileFunctional c s := by
  classical
  refine ⟨fun i => l (Pi.single i 1, 0), l (0, 1), ContinuousLinearMap.ext fun p => ?_⟩
  obtain ⟨x, t⟩ := p
  rw [pileFunctional_apply]
  have h1 : (x, t) =
      ∑ i, x i • ((Pi.single i 1, 0) : (ι → ℝ) × ℝ) + t • ((0, 1) : (ι → ℝ) × ℝ) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      exact (pi_eq_sum_univ' x)
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one,
        Finset.sum_const_zero, zero_add]
  conv_lhs => rw [h1]
  rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm t]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- **The face of the lifted pile on which a linear function is maximal** contains the points with
labels in the product of the sets of maximum points. -/
theorem setOf_max_eq_convexHull (c : ι → ℝ) (s : ℝ) {A : ι → Finset ℕ}
    (hA : ∀ i, maxSet (fun m => c i * m + s * f i m) (z i) = A i) :
    {x ∈ liftedPile z f | ∀ y ∈ liftedPile z f, pileFunctional c s y ≤ pileFunctional c s x} =
        convexHull ℝ (pilePoint f '' labelBox A) ∧
      ∀ m : ι → ℕ, (∀ i, m i ≤ z i) →
        (pilePoint f m ∈ convexHull ℝ (pilePoint f '' labelBox A) ↔ m ∈ labelBox A) := by
  have hmem : ∀ m : ι → ℕ, (∀ i, m i ≤ z i) → (pilePoint f m ∈ {x ∈ liftedPile z f |
      ∀ y ∈ liftedPile z f, pileFunctional c s y ≤ pileFunctional c s x} ↔ m ∈ labelBox A) := by
    intro m hm
    have h1 : m ∈ labelBox A ↔ ∀ i, m i ∈ maxSet (fun m => c i * m + s * f i m) (z i) :=
      forall_congr' fun i => by rw [hA i]
    rw [h1, ← forall_sum_le_iff (g := fun i m => c i * m + s * f i m) hm]
    constructor
    · intro h m' hm'
      have := h.2 _ (pilePoint_mem hm')
      rwa [pileFunctional_pilePoint, pileFunctional_pilePoint] at this
    · refine fun h => ⟨pilePoint_mem hm, fun y hy => ?_⟩
      have h2 : liftedPile z f ⊆
          {y | pileFunctional c s y ≤ pileFunctional c s (pilePoint f m)} := by
        refine convexHull_min ?_ (convex_halfSpace_le (pileFunctional c s).isLinear _)
        rintro _ ⟨m', hm', rfl⟩
        change pileFunctional c s _ ≤ _
        rw [pileFunctional_pilePoint, pileFunctional_pilePoint]
        exact h m' hm'
      exact h2 hy
  have hF : IsFace (liftedPile z f) {x ∈ liftedPile z f |
      ∀ y ∈ liftedPile z f, pileFunctional c s y ≤ pileFunctional c s x} := fun _ => ⟨_, rfl⟩
  have key : {x ∈ liftedPile z f | ∀ y ∈ liftedPile z f,
      pileFunctional c s y ≤ pileFunctional c s x} = convexHull ℝ (pilePoint f '' labelBox A) := by
    refine Subset.antisymm ?_ (convexHull_min ?_ (hF.convex (convex_convexHull ℝ _)))
    · conv_lhs => rw [hF.eq_convexHull_extremePoints (isPolytope_liftedPile z f)]
      refine convexHull_mono fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := extremePoints_convexHull_subset hx.1
      exact ⟨m, (hmem m hm).1 hx.2, rfl⟩
    · rintro _ ⟨m, hm, rfl⟩
      refine (hmem m fun i => ?_).2 hm
      have := hm i
      rw [← hA i, mem_maxSet] at this
      exact this.1
  exact ⟨key, fun m hm => key ▸ hmem m hm⟩

variable (hz : ∀ i, 1 ≤ z i) (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))
include hz hf

omit [Fintype ι] in
/-- The labels of the faces are the products of sets of maximum points. -/
theorem isPileLabel_iff_exists {A : ι → Finset ℕ} : IsPileLabel z A ↔
    ∃ (c : ι → ℝ) (s : ℝ), ∀ i, maxSet (fun m => c i * m + s * f i m) (z i) = A i := by
  constructor
  · rintro (h | h | h)
    · choose c hc using fun i => exists_maxSet_eq_of_isLowerLabel (hz i) (hf i) (h i)
      exact ⟨c, -1, hc⟩
    · choose c hc using fun i => exists_maxSet_eq_of_isUpperLabel (hz i) (hf i) (h i)
      exact ⟨c, 1, hc⟩
    · choose c hc using fun i => exists_maxSet_eq_of_isSideLabel (f i) (h i)
      exact ⟨c, 0, hc⟩
  · rintro ⟨c, s, h⟩
    have h1 := fun i => maxSet_label (hf i) (c i) s (z i)
    simp only [h] at h1
    rcases lt_trichotomy s 0 with hs | hs | hs
    · exact .inl fun i => (h1 i).1 hs
    · exact .inr (.inr fun i => (h1 i).2.2 hs)
    · exact .inr (.inl fun i => (h1 i).2.1 hs)

/-- **The points of a face of the lifted pile.** -/
theorem pilePoint_mem_iff {A : ι → Finset ℕ} (hA : IsPileLabel z A) {m : ι → ℕ}
    (hm : ∀ i, m i ≤ z i) :
    pilePoint f m ∈ convexHull ℝ (pilePoint f '' labelBox A) ↔ m ∈ labelBox A := by
  obtain ⟨c, s, h⟩ := (isPileLabel_iff_exists hz hf).1 hA
  exact (setOf_max_eq_convexHull c s h).2 m hm

/-- **The nonempty faces of the lifted pile** are the convex hulls of the points with the labels in
the boxes `∏ A i`, where the sets `A i` are all of the form `{k}`, `{k, k + 1}`, or all of the form
`{0}`, `{z i}`, `{0, z i}`, or all of the form `{0}`, `{z i}`, `{0, …, z i}`. -/
theorem isFace_liftedPile_iff {F : Set ((ι → ℝ) × ℝ)} : IsFace (liftedPile z f) F ∧ F.Nonempty ↔
    ∃ A, IsPileLabel z A ∧ F = convexHull ℝ (pilePoint f '' labelBox A) := by
  constructor
  · rintro ⟨hF, hne⟩
    obtain ⟨l, hl⟩ := hF hne
    obtain ⟨c, s, rfl⟩ := exists_eq_pileFunctional l
    exact ⟨_, (isPileLabel_iff_exists hz hf).2 ⟨c, s, fun i => rfl⟩,
      hl.trans (setOf_max_eq_convexHull c s fun i => rfl).1⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨c, s, h⟩ := (isPileLabel_iff_exists hz hf).1 hA
    refine ⟨?_, ((labelBox_nonempty hA.nonempty).image _).convexHull⟩
    rw [← (setOf_max_eq_convexHull c s h).1]
    exact fun _ => ⟨_, rfl⟩

/-- **The vertices of the lifted pile** are the points `(m, ∑ f i (m i))`. -/
theorem extremePoints_liftedPile :
    (liftedPile z f).extremePoints ℝ = pilePoint f '' {m | ∀ i, m i ≤ z i} := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨m, hm, rfl⟩
  rw [← isFace_singleton_iff (isPolytope_liftedPile z f)]
  have h1 : labelBox (fun i => {m i}) = {m} := by
    ext m'
    simp [labelBox, funext_iff]
  have h2 := (isFace_liftedPile_iff hz hf).2 ⟨fun i => {m i}, .inl fun i => .inl ⟨m i, hm i, rfl⟩,
    rfl⟩
  rw [h1, image_singleton, convexHull_singleton] at h2
  exact h2.1

omit hz hf in
/-- **The poset of the labels of the faces of a lifted pile**: the empty set and the boxes. -/
abbrev PileLabels (z : ι → ℕ) : Type _ :=
  {S : Set (ι → ℕ) // S = ∅ ∨ ∃ A, IsPileLabel z A ∧ S = labelBox A}

/-- **The face lattice of a lifted pile**: a face corresponds to the set of the integer points `m`
of the box such that the face contains `(m, ∑ f i (m i))`. -/
noncomputable def liftedPileOrderIso : PileLabels z ≃o FaceLattice (liftedPile z f) :=
  have hle : ∀ S : PileLabels z, ∀ m ∈ S.1, ∀ i, m i ≤ z i := by
    rintro ⟨S, rfl | ⟨A, hA, rfl⟩⟩ m hm i
    · exact hm.elim
    · exact hA.le hm i
  have hface : ∀ S : PileLabels z,
      IsFace (liftedPile z f) (convexHull ℝ (pilePoint f '' S.1)) := by
    rintro ⟨S, rfl | ⟨A, hA, rfl⟩⟩
    · rw [image_empty, convexHull_empty]
      exact isFace_empty _
    · exact ((isFace_liftedPile_iff hz hf).2 ⟨A, hA, rfl⟩).1
  have hmem : ∀ S : PileLabels z, ∀ m : ι → ℕ, (∀ i, m i ≤ z i) →
      (pilePoint f m ∈ convexHull ℝ (pilePoint f '' S.1) ↔ m ∈ S.1) := by
    rintro ⟨S, rfl | ⟨A, hA, rfl⟩⟩ m hm
    · simp
    · exact pilePoint_mem_iff hz hf hA hm
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun S : PileLabels z => (⟨_, hface S⟩ : FaceLattice (liftedPile z f))) fun S T =>
      ⟨fun h m hm => (hmem T m (hle S m hm)).1 (h (subset_convexHull ℝ _ ⟨m, hm, rfl⟩)),
        fun h => convexHull_mono (image_mono h)⟩) fun F => by
    rcases F.1.eq_empty_or_nonempty with h0 | hne
    · refine ⟨⟨∅, .inl rfl⟩, Subtype.ext ?_⟩
      change convexHull ℝ (pilePoint f '' ∅) = F.1
      rw [image_empty, convexHull_empty, h0]
    · obtain ⟨A, hA, hF⟩ := (isFace_liftedPile_iff hz hf).1 ⟨F.2, hne⟩
      exact ⟨⟨_, .inr ⟨A, hA, rfl⟩⟩, Subtype.ext hF.symm⟩

@[simp] theorem coe_liftedPileOrderIso (S : PileLabels z) :
    (liftedPileOrderIso hz hf S).1 = convexHull ℝ (pilePoint f '' S.1) := rfl

/-- **The combinatorial type of a lifted pile depends on the numbers `z i` only.** -/
theorem nonempty_orderIso_liftedPile {f' : ι → ℝ → ℝ}
    (hf' : ∀ i, ∀ k : ℕ, 2 * f' i (k + 1) < f' i k + f' i (k + 2)) :
    ∃ e : FaceLattice (liftedPile z f) ≃o FaceLattice (liftedPile z f'),
      ∀ A, IsPileLabel z A → ∀ F, F.1 = convexHull ℝ (pilePoint f '' labelBox A) →
        (e F).1 = convexHull ℝ (pilePoint f' '' labelBox A) := by
  refine ⟨(liftedPileOrderIso hz hf).symm.trans (liftedPileOrderIso hz hf'), fun A hA F hF => ?_⟩
  have h1 : F = liftedPileOrderIso hz hf ⟨labelBox A, .inr ⟨A, hA, rfl⟩⟩ := Subtype.ext hF
  rw [h1, OrderIso.trans_apply, OrderIso.symm_apply_apply]
  rfl

end TopComb.Polytopes
