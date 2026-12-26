module

public import Mathlib.Data.Set.Card.Arithmetic
public import TopComb.Arrangement.Zaslavsky.Basic

/-!
# Zaslavsky's theorem on the number of regions

Let `f i : V →ᵃ[K] K` be a finite family of affine forms on a finite-dimensional vector space over
an ordered field `K`. A region of the arrangement is given by the signs of the forms at a point at
which no form vanishes. For `K = ℝ` the regions are the connected components of the complement of
the hyperplanes, see `TopComb.Arrangement.Zaslavsky.Topology`.

A region is *relatively bounded* if every direction in which it is infinite is a direction in which
all forms are constant. If the arrangement is essential, this means that there is no direction in
which the region is infinite; for `K = ℝ` these are the bounded regions.

## Main definitions

* `AffineArrangement.regions f`: the sign vectors of the regions;
* `AffineArrangement.boundedRegions f`: the sign vectors of the relatively bounded regions;
* `AffineArrangement.lineality f`: the subspace of the directions in which all forms are constant;
  the arrangement is essential if it is `⊥`.

`regionsOn f E s`, `boundedRegionsOn f E s` and `linealityOn f E s` are the versions for the forms
`f i`, `i ∈ s`, restricted to an affine subspace `E`.

## Main results

* `AffineArrangement.ncard_regions`: **the number of regions is `(-1) ^ dim V * χ(-1)`**.
* `AffineArrangement.ncard_boundedRegions`: **the number of relatively bounded regions is
  `(-1) ^ (dim V - dim L) * χ(1)`**, where `L` is the lineality space.
* `AffineArrangement.ncard_regionsOn_insert`, `AffineArrangement.ncard_boundedRegionsOn_insert`: the
  numbers of regions under deletion and restriction.

## References

* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 1 (1975), no. 154.
-/

@[expose] public section

open Module Polynomial

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

/-! ### Signs -/

/-- The sign of a number does not change under small changes of the number. -/
theorem exists_pos_sign_add {a : K} (ha : a ≠ 0) (b : K) :
    ∃ ε > 0, ∀ c, |c| ≤ ε → SignType.sign (a + c * b) = SignType.sign a := by
  have hb : 0 < |b| + 1 := by positivity
  have ha' := abs_pos.2 ha
  refine ⟨|a| / 2 / (|b| + 1), by positivity, fun c hc => ?_⟩
  have h1 : |c * b| < |a| := by
    rw [abs_mul]
    calc |c| * |b| ≤ |a| / 2 / (|b| + 1) * (|b| + 1) :=
          mul_le_mul hc (by linarith) (abs_nonneg b) (by positivity)
      _ = |a| / 2 := div_mul_cancel₀ _ hb.ne'
      _ < |a| := by linarith
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at h1
    rw [sign_neg h, sign_neg (by linarith [le_abs_self (c * b)])]
  · rw [abs_of_pos h] at h1
    rw [sign_pos h, sign_pos (by linarith [neg_abs_le (c * b)])]

/-- Numbers between two numbers of the same sign have this sign. -/
theorem sign_add_mul_sub {a b t : K} (h : SignType.sign a = SignType.sign b) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : SignType.sign (a + t * (b - a)) = SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb : b < 0 := by rwa [sign_neg ha, eq_comm, sign_eq_neg_one_iff] at h
    rw [sign_neg ha, sign_neg]
    rcases h0.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_neg_of_pos_of_neg h0 hb, mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 ha.le)]
  · have hb : b = 0 := by rwa [sign_zero, eq_comm, sign_eq_zero_iff] at h
    simp [hb]
  · have hb : 0 < b := by rwa [sign_pos ha, eq_comm, sign_eq_one_iff] at h
    rw [sign_pos ha, sign_pos]
    rcases h0.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_pos h0 hb, mul_nonneg (sub_nonneg.2 h1) ha.le]

/-- A number keeps its sign if a number is added that does not have the opposite sign. -/
theorem sign_add_of_mul_nonneg {a b : K} (ha : a ≠ 0) (h : 0 ≤ (SignType.sign a : K) * b) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h' | h'
  · rw [sign_neg h'] at h ⊢
    rw [sign_neg]
    simp only [SignType.coe_neg_one, neg_mul, one_mul] at h
    linarith
  · rw [sign_pos h'] at h ⊢
    rw [sign_pos]
    simp only [SignType.coe_one, one_mul] at h
    linarith

open scoped Classical in
/-- The signs of the forms `f i`, `i ∈ s`, at a point; the value is `0` for `i ∉ s`. -/
noncomputable def signsOn (f : ι → V →ᵃ[K] K) (s : Finset ι) (x : V) : ι → SignType :=
  fun i => if i ∈ s then SignType.sign (f i x) else 0

variable {f : ι → V →ᵃ[K] K} {E : AffineSubspace K V} {s : Finset ι} {x y v : V} {i : ι}
  {σ : ι → SignType}

omit [IsStrictOrderedRing K] in
theorem signsOn_of_mem (hi : i ∈ s) : signsOn f s x i = SignType.sign (f i x) := ite_eq_left hi

omit [IsStrictOrderedRing K] in
theorem signsOn_of_notMem (hi : i ∉ s) : signsOn f s x i = 0 := ite_eq_right hi

omit [IsStrictOrderedRing K] in
theorem signsOn_eq_iff :
    signsOn f s x = signsOn f s y ↔ ∀ i ∈ s, SignType.sign (f i x) = SignType.sign (f i y) := by
  refine ⟨fun h i hi => ?_, fun h => funext fun i => ?_⟩
  · rw [← signsOn_of_mem hi, h, signsOn_of_mem hi]
  · by_cases hi : i ∈ s
    · rw [signsOn_of_mem hi, signsOn_of_mem hi, h i hi]
    · rw [signsOn_of_notMem hi, signsOn_of_notMem hi]

omit [IsStrictOrderedRing K] in
theorem signsOn_insert [DecidableEq ι] :
    signsOn f (insert i s) x = Function.update (signsOn f s x) i (SignType.sign (f i x)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, signsOn_of_mem (Finset.mem_insert_self _ _)]
  · rw [Function.update_of_ne hj]
    simp [signsOn, hj]

omit [IsStrictOrderedRing K] in
theorem signsOn_univ [Fintype ι] : signsOn f Finset.univ x = fun i => SignType.sign (f i x) :=
  funext fun i => signsOn_of_mem (Finset.mem_univ i)

/-- The points with given signs form a convex set. -/
theorem signsOn_add_smul_sub (h : signsOn f s x = signsOn f s y) {t : K} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : signsOn f s (x + t • (y - x)) = signsOn f s x := by
  rw [signsOn_eq_iff] at h ⊢
  intro i hi
  rw [map_add_smul, linear_sub]
  exact sign_add_mul_sub (h i hi) h0 h1

/-- If no form vanishes at `x`, then the signs at the points `x + c • v` are the same for small
`c`. -/
theorem exists_pos_signsOn (hx : ∀ i ∈ s, f i x ≠ 0) (v : V) :
    ∃ ε > (0 : K), ∀ c, |c| ≤ ε → signsOn f s (x + c • v) = signsOn f s x := by
  classical
  simp only [signsOn_eq_iff]
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  | insert i s hi ih =>
    obtain ⟨ε, hε, h⟩ := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    obtain ⟨δ, hδ, h'⟩ := exists_pos_sign_add (hx i (Finset.mem_insert_self i s)) ((f i).linear v)
    refine ⟨min ε δ, lt_min hε hδ, fun c hc j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [map_add_smul]
      exact h' c (hc.trans (min_le_right _ _))
    · exact h c (hc.trans (min_le_left _ _)) j hj

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem add_smul_mem (hx : x ∈ E) (hv : v ∈ E.direction) (c : K) : x + c • v ∈ E := by
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (E.direction.smul_mem c hv) hx

/-! ### Regions -/

/-- The regions of the arrangement of the forms `f i`, `i ∈ s`, in the affine subspace `E`: the sign
vectors of the points of `E` at which none of the forms vanishes. -/
def regionsOn (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) : Set (ι → SignType) :=
  {σ | ∃ x ∈ E, (∀ i ∈ s, f i x ≠ 0) ∧ signsOn f s x = σ}

/-- **The regions of an affine arrangement**, given by their sign vectors. -/
def regions (f : ι → V →ᵃ[K] K) : Set (ι → SignType) :=
  {σ | ∃ x, (∀ i, f i x ≠ 0) ∧ (fun i => SignType.sign (f i x)) = σ}

omit [IsStrictOrderedRing K] in
theorem regionsOn_top_univ [Fintype ι] : regionsOn f ⊤ Finset.univ = regions f := by
  simp [regionsOn, regions, signsOn_univ]

omit [IsStrictOrderedRing K] in
theorem finite_regionsOn : (regionsOn f E s).Finite := by
  classical
  refine (Set.finite_range fun (τ : s → SignType) i => if h : i ∈ s then τ ⟨i, h⟩ else 0).subset ?_
  rintro _ ⟨x, _, _, rfl⟩
  refine ⟨fun i => SignType.sign (f i x), funext fun i => ?_⟩
  by_cases hi : i ∈ s
  · simp only [hi, dite_true, signsOn_of_mem]
  · simp only [hi, dite_false, signsOn_of_notMem, not_false_eq_true]

omit [IsStrictOrderedRing K] in
theorem regionsOn_bot : regionsOn f ⊥ s = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, _⟩ => AffineSubspace.notMem_bot K V x hx

/-- The sign vectors of the regions for `s` that contain points at which `f i` has the sign `ε`. -/
def sideRegions (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) (i : ι)
    (ε : SignType) : Set (ι → SignType) :=
  {σ | ∃ x ∈ E, (∀ j ∈ s, f j x ≠ 0) ∧ signsOn f s x = σ ∧ SignType.sign (f i x) = ε}

omit [IsStrictOrderedRing K] in
theorem sideRegions_subset {ε : SignType} : sideRegions f E s i ε ⊆ regionsOn f E s :=
  fun _ ⟨x, hx, h, h', _⟩ => ⟨x, hx, h, h'⟩

/-- Every region has points on one of the sides of a hyperplane that does not contain `E`. -/
theorem union_sideRegions (hE : ¬E ≤ hyperplane (f i)) :
    sideRegions f E s i 1 ∪ sideRegions f E s i (-1) = regionsOn f E s := by
  refine Set.Subset.antisymm (Set.union_subset sideRegions_subset sideRegions_subset) ?_
  rintro σ ⟨x, hx, h, rfl⟩
  rcases lt_trichotomy (f i x) 0 with h0 | h0 | h0
  · exact Or.inr ⟨x, hx, h, rfl, sign_neg h0⟩
  · obtain ⟨v, hv, hl⟩ := exists_linear_ne_zero (x := x)
      ((AffineSubspace.mem_inf_iff _ _ _).2 ⟨hx, mem_hyperplane.2 h0⟩) hE
    obtain ⟨ε, hε, h'⟩ := exists_pos_signsOn h v
    have h2 := h' ε (abs_of_pos hε).le
    have h3 : f i (x + ε • v) ≠ 0 := by
      rw [map_add_smul, h0, zero_add]
      exact mul_ne_zero hε.ne' hl
    have h4 : ∀ j ∈ s, f j (x + ε • v) ≠ 0 := fun j hj h5 => h j hj (by
      rw [← sign_eq_zero_iff, ← signsOn_eq_iff.1 h2 j hj, h5, sign_zero])
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · exact Or.inr ⟨_, add_smul_mem hx hv ε, h4, h2, sign_neg h3⟩
    · exact Or.inl ⟨_, add_smul_mem hx hv ε, h4, h2, sign_pos h3⟩
  · exact Or.inl ⟨x, hx, h, rfl, sign_pos h0⟩

/-- The regions with points on both sides of a hyperplane correspond to the regions of the
restriction of the arrangement to this hyperplane. -/
theorem inter_sideRegions (hE : ¬E ≤ hyperplane (f i)) :
    sideRegions f E s i 1 ∩ sideRegions f E s i (-1) = regionsOn f (E ⊓ hyperplane (f i)) s := by
  ext σ
  constructor
  · rintro ⟨⟨x, hx, h, rfl, hxi⟩, y, hy, h', hxy, hyi⟩
    rw [sign_eq_one_iff] at hxi
    rw [sign_eq_neg_one_iff] at hyi
    have hd : 0 < f i x - f i y := by linarith
    have h2 := signsOn_add_smul_sub hxy.symm (t := f i x / (f i x - f i y)) (by positivity)
      ((div_le_one hd).2 (by linarith))
    refine ⟨x + (f i x / (f i x - f i y)) • (y - x), (AffineSubspace.mem_inf_iff _ _ _).2
      ⟨add_smul_mem hx (AffineSubspace.vsub_mem_direction hy hx) _, mem_hyperplane.2 ?_⟩,
        fun j hj h5 => h j hj ?_,
      h2⟩
    · rw [map_add_smul, linear_sub]
      field_simp
      ring
    · rw [← sign_eq_zero_iff, ← signsOn_eq_iff.1 h2 j hj, h5, sign_zero]
  · rintro ⟨x, hx, h, rfl⟩
    obtain ⟨v, hv, hl⟩ := exists_linear_ne_zero hx hE
    obtain ⟨hx, h0⟩ := (AffineSubspace.mem_inf_iff _ _ _).1 hx
    rw [mem_hyperplane] at h0
    obtain ⟨ε, hε, h'⟩ := exists_pos_signsOn h v
    have h4 : ∀ c : K, |c| ≤ ε → ∀ j ∈ s, f j (x + c • v) ≠ 0 := fun c hc j hj h5 => h j hj (by
      rw [← sign_eq_zero_iff, ← signsOn_eq_iff.1 (h' c hc) j hj, h5, sign_zero])
    have h5 : ∀ c : K, f i (x + c • v) = c * (f i).linear v := fun c => by
      rw [map_add_smul, h0, zero_add]
    have h6 : |ε| ≤ ε := (abs_of_pos hε).le
    have h7 : |-ε| ≤ ε := by rwa [abs_neg]
    rcases lt_or_gt_of_ne hl with hl | hl
    · exact ⟨⟨_, add_smul_mem hx hv (-ε), h4 _ h7, h' _ h7, by
        rw [h5, sign_pos (by nlinarith)]⟩, _, add_smul_mem hx hv ε, h4 _ h6, h' _ h6, by
        rw [h5, sign_neg (by nlinarith)]⟩
    · exact ⟨⟨_, add_smul_mem hx hv ε, h4 _ h6, h' _ h6, by
        rw [h5, sign_pos (by nlinarith)]⟩, _, add_smul_mem hx hv (-ε), h4 _ h7, h' _ h7, by
        rw [h5, sign_neg (by nlinarith)]⟩

omit [IsStrictOrderedRing K] in
/-- The regions for `insert i s` are the regions for `s` with an additional sign. -/
theorem regionsOn_insert [DecidableEq ι] : regionsOn f E (insert i s) =
    (fun σ => Function.update σ i 1) '' sideRegions f E s i 1 ∪
      (fun σ => Function.update σ i (-1)) '' sideRegions f E s i (-1) := by
  ext σ
  constructor
  · rintro ⟨x, hx, h, rfl⟩
    rw [Finset.forall_mem_insert] at h
    rw [signsOn_insert]
    rcases lt_or_gt_of_ne h.1 with h0 | h0
    · exact Or.inr ⟨_, ⟨x, hx, h.2, rfl, sign_neg h0⟩, by rw [sign_neg h0]⟩
    · exact Or.inl ⟨_, ⟨x, hx, h.2, rfl, sign_pos h0⟩, by rw [sign_pos h0]⟩
  · rintro (⟨_, ⟨x, hx, h, rfl, h0⟩, rfl⟩ | ⟨_, ⟨x, hx, h, rfl, h0⟩, rfl⟩)
    all_goals
      refine ⟨x, hx, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun h1 => ?_, h⟩, ?_⟩
      · simp [h1] at h0
      · rw [signsOn_insert, h0]

/-- The number of the elements of a set of sign vectors that is given by an additional sign. -/
theorem ncard_update_union [DecidableEq ι] {A B : Set (ι → SignType)} (hA : A.Finite)
    (hB : B.Finite) (h : ∀ σ ∈ A ∪ B, σ i = 0) :
    ((fun σ => Function.update σ i 1) '' A ∪ (fun σ => Function.update σ i (-1)) '' B).ncard =
      (A ∪ B).ncard + (A ∩ B).ncard := by
  have inj : ∀ ε : SignType, Set.InjOn (fun σ : ι → SignType => Function.update σ i ε) (A ∪ B) := by
    intro ε σ hσ τ hτ hστ
    funext j
    by_cases hj : j = i
    · rw [hj, h σ hσ, h τ hτ]
    · simpa [Function.update_of_ne hj] using congrFun hστ j
  rw [Set.ncard_union_eq _ (hA.image _) (hB.image _),
    Set.InjOn.ncard_image ((inj 1).mono Set.subset_union_left),
    Set.InjOn.ncard_image ((inj (-1)).mono Set.subset_union_right),
    Set.ncard_union_add_ncard_inter _ _ hA hB]
  rw [Set.disjoint_left]
  rintro _ ⟨σ, _, rfl⟩ ⟨τ, _, h2⟩
  simpa using congrFun h2 i

omit [IsStrictOrderedRing K] in
theorem apply_eq_zero_of_mem_regionsOn (hi : i ∉ s) (h : σ ∈ regionsOn f E s) : σ i = 0 := by
  obtain ⟨x, _, _, rfl⟩ := h
  exact signsOn_of_notMem hi

/-- **Deletion and restriction for the number of regions.** -/
theorem ncard_regionsOn_insert [DecidableEq ι] (hi : i ∉ s) (hE : ¬E ≤ hyperplane (f i)) :
    (regionsOn f E (insert i s)).ncard =
      (regionsOn f E s).ncard + (regionsOn f (E ⊓ hyperplane (f i)) s).ncard := by
  rw [regionsOn_insert, ncard_update_union (finite_regionsOn.subset sideRegions_subset)
    (finite_regionsOn.subset sideRegions_subset), union_sideRegions hE, inter_sideRegions hE]
  rw [union_sideRegions hE]
  exact fun σ => apply_eq_zero_of_mem_regionsOn hi

omit [IsStrictOrderedRing K] in
/-- If one of the forms vanishes on `E`, then there are no regions. -/
theorem regionsOn_eq_empty (hi : i ∈ s) (hE : E ≤ hyperplane (f i)) : regionsOn f E s = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hx, h, _⟩ => h i hi (mem_hyperplane.1 (hE hx))

omit [IsStrictOrderedRing K] in
theorem regionsOn_empty (hE : (E : Set V).Nonempty) : regionsOn f E ∅ = {0} := by
  obtain ⟨x, hx⟩ := hE
  ext σ
  constructor
  · rintro ⟨x, _, _, rfl⟩
    exact funext fun i => signsOn_of_notMem (Finset.notMem_empty i)
  · rintro rfl
    exact ⟨x, hx, fun i hi => absurd hi (Finset.notMem_empty i),
      funext fun i => signsOn_of_notMem (Finset.notMem_empty i)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem coe_nonempty_of_ne_bot (h : E ≠ ⊥) : (E : Set V).Nonempty :=
  (AffineSubspace.nonempty_iff_ne_bot E).2 h

/-- **Zaslavsky's theorem on the number of regions**, for the restriction of an arrangement to an
affine subspace. -/
theorem ncard_regionsOn [FiniteDimensional K V] (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V)
    (s : Finset ι) : ((regionsOn f E s).ncard : ℤ) =
      (-1) ^ finrank K E.direction * (charPolyOn f E s).eval (-1) := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty =>
    by_cases hE : E = ⊥
    · rw [hE, regionsOn_bot, charPolyOn_bot]
      simp
    · have hE := coe_nonempty_of_ne_bot hE
      rw [regionsOn_empty hE, charPolyOn_empty hE, eval_pow, eval_X, ← mul_pow]
      simp
  | insert i s hi ih =>
    by_cases hE : E ≤ hyperplane (f i)
    · rw [regionsOn_eq_empty (Finset.mem_insert_self i s) hE,
        charPolyOn_eq_zero (Finset.mem_insert_self i s) hE]
      simp
    · rw [ncard_regionsOn_insert hi hE, charPolyOn_insert hi, Nat.cast_add, ih, ih, eval_sub]
      by_cases h0 : E ⊓ hyperplane (f i) = ⊥
      · rw [h0, charPolyOn_bot]
        simp
      · obtain ⟨x, hx⟩ := coe_nonempty_of_ne_bot h0
        rw [← finrank_direction_inf_hyperplane hx hE]
        ring

/-- **Zaslavsky's theorem on the number of regions** (T. Zaslavsky, *Facing up to arrangements*,
1975): a finite arrangement of affine hyperplanes in a vector space `V` of dimension `n` over an
ordered field has `(-1) ^ n * χ(-1)` regions, where `χ` is the characteristic polynomial. -/
theorem ncard_regions [Fintype ι] [FiniteDimensional K V] (f : ι → V →ᵃ[K] K) :
    ((regions f).ncard : ℤ) = (-1) ^ finrank K V * (charPoly f).eval (-1) := by
  rw [← regionsOn_top_univ, ncard_regionsOn, AffineSubspace.direction_top, finrank_top, charPoly]

/-- The number of regions is the absolute value of `χ(-1)`. -/
theorem ncard_regions_eq_natAbs [Fintype ι] [FiniteDimensional K V] (f : ι → V →ᵃ[K] K) :
    (regions f).ncard = ((charPoly f).eval (-1)).natAbs := by
  have h := congrArg Int.natAbs (ncard_regions f)
  rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast] at h

/-! ### Relatively bounded regions -/

/-- The directions of `E` in which the forms `f i`, `i ∈ s`, are constant. -/
def linealityOn (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) : Submodule K V :=
  E.direction ⊓ ⨅ i ∈ s, LinearMap.ker (f i).linear

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_linealityOn :
    v ∈ linealityOn f E s ↔ v ∈ E.direction ∧ ∀ i ∈ s, (f i).linear v = 0 := by
  simp [linealityOn, Submodule.mem_iInf]

/-- The directions in which all forms are constant. The arrangement is essential if this subspace is
`⊥`. -/
def lineality (f : ι → V →ᵃ[K] K) : Submodule K V := ⨅ i, LinearMap.ker (f i).linear

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_lineality : v ∈ lineality f ↔ ∀ i, (f i).linear v = 0 := by
  simp [lineality, Submodule.mem_iInf]

/-- A vector `v` is a direction in which the region with the sign vector `σ` is infinite if no form
moves along `v` in the direction opposite to its sign. The region is relatively bounded if all forms
are constant along all these vectors. -/
def IsRelBounded (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) (σ : ι → SignType) :
    Prop :=
  ∀ v ∈ E.direction, (∀ i ∈ s, 0 ≤ (σ i : K) * (f i).linear v) → ∀ i ∈ s, (f i).linear v = 0

/-- The relatively bounded regions of the arrangement of the forms `f i`, `i ∈ s`, in `E`. -/
def boundedRegionsOn (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) :
    Set (ι → SignType) := {σ ∈ regionsOn f E s | IsRelBounded f E s σ}

/-- **The relatively bounded regions of an affine arrangement**: the regions such that all forms are
constant along the directions in which the region is infinite. For an essential arrangement there
are no such directions except `0`. -/
def boundedRegions (f : ι → V →ᵃ[K] K) : Set (ι → SignType) :=
  {σ ∈ regions f | ∀ v, (∀ i, 0 ≤ (σ i : K) * (f i).linear v) → ∀ i, (f i).linear v = 0}

omit [IsStrictOrderedRing K] in
theorem boundedRegionsOn_top_univ [Fintype ι] :
    boundedRegionsOn f ⊤ Finset.univ = boundedRegions f := by
  simp [boundedRegionsOn, boundedRegions, regionsOn_top_univ, IsRelBounded]

omit [IsStrictOrderedRing K] in
theorem boundedRegionsOn_subset : boundedRegionsOn f E s ⊆ regionsOn f E s := fun _ h => h.1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_linealityOn_inf (hx : x ∈ E ⊓ hyperplane (f i)) :
    v ∈ linealityOn f (E ⊓ hyperplane (f i)) s ↔ v ∈ linealityOn f E s ∧ (f i).linear v = 0 := by
  rw [mem_linealityOn, mem_linealityOn, mem_direction_inf_hyperplane hx, and_right_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_linealityOn_insert [DecidableEq ι] :
    v ∈ linealityOn f E (insert i s) ↔ v ∈ linealityOn f E s ∧ (f i).linear v = 0 := by
  rw [mem_linealityOn, mem_linealityOn, Finset.forall_mem_insert, and_comm (a := _ = _), and_assoc]

/-- The condition that decides whether a part of a region on one side of a hyperplane is relatively
bounded. -/
def sideBounded (f : ι → V →ᵃ[K] K) (E : AffineSubspace K V) (s : Finset ι) (i : ι)
    (ε : SignType) : Set (ι → SignType) :=
  {σ ∈ sideRegions f E s i ε | ∀ v ∈ E.direction, (∀ j ∈ s, 0 ≤ (σ j : K) * (f j).linear v) →
    0 ≤ (ε : K) * (f i).linear v → ∀ j ∈ s, (f j).linear v = 0}

theorem coe_ne_zero_of_mem_regionsOn {j : ι} (hj : j ∈ s) (h : σ ∈ regionsOn f E s) :
    (σ j : K) ≠ 0 := by
  obtain ⟨x, _, h, rfl⟩ := h
  rw [signsOn_of_mem hj]
  rcases lt_or_gt_of_ne (h j hj) with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

theorem inter_sideBounded (hE : ¬E ≤ hyperplane (f i)) :
    sideBounded f E s i 1 ∩ sideBounded f E s i (-1) =
      boundedRegionsOn f E s ∩ boundedRegionsOn f (E ⊓ hyperplane (f i)) s := by
  ext σ
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have h0 : σ ∈ regionsOn f (E ⊓ hyperplane (f i)) s := inter_sideRegions hE ▸ ⟨h1, h3⟩
    have key : IsRelBounded f E s σ := fun v hv h => by
      rcases le_total 0 ((f i).linear v) with h5 | h5
      · exact h2 v hv h (by simpa using h5)
      · exact h4 v hv h (by simpa using h5)
    exact ⟨⟨sideRegions_subset h1, key⟩, h0, fun v hv =>
      key v (AffineSubspace.direction_le inf_le_left hv)⟩
  · rintro ⟨⟨_, h2⟩, h3, _⟩
    rw [← inter_sideRegions hE] at h3
    exact ⟨⟨h3.1, fun v hv h _ => h2 v hv h⟩, h3.2, fun v hv h _ => h2 v hv h⟩

/-- A relatively bounded part of a region on one side of a hyperplane belongs to a relatively
bounded region, or its face in the hyperplane is relatively bounded. -/
theorem sideBounded_subset (hE : ¬E ≤ hyperplane (f i)) {ε : SignType} (hε : ε = 1 ∨ ε = -1) :
    sideBounded f E s i ε ⊆
      boundedRegionsOn f E s ∪ boundedRegionsOn f (E ⊓ hyperplane (f i)) s := by
  rintro σ ⟨h1, h2⟩
  by_cases h3 : σ ∈ sideRegions f E s i (-ε)
  · have h0 : σ ∈ regionsOn f (E ⊓ hyperplane (f i)) s := by
      rw [← inter_sideRegions hE]
      rcases hε with rfl | rfl
      · exact ⟨h1, h3⟩
      · exact ⟨by simpa using h3, h1⟩
    obtain ⟨x, hx, _⟩ := id h0
    refine Or.inr ⟨h0, fun v hv h => ?_⟩
    rw [mem_direction_inf_hyperplane hx] at hv
    exact h2 v hv.1 h (by rw [hv.2, mul_zero])
  · refine Or.inl ⟨sideRegions_subset h1, fun v hv h => h2 v hv h ?_⟩
    by_contra! h4
    obtain ⟨x, hx, h5, rfl, h6⟩ := h1
    have hεε : (ε : K) * ε = 1 := by rcases hε with rfl | rfl <;> simp
    have h7 : 0 < (ε : K) * f i x := by
      have : f i x ≠ 0 := fun h => by rcases hε with rfl | rfl <;> simp [h] at h6
      rcases hε with rfl | rfl
      · simpa using sign_eq_one_iff.1 h6
      · simpa using sign_eq_neg_one_iff.1 h6
    -- Walk in the direction `v` until the sign of `f i` changes.
    have hd : 0 < -((ε : K) * (f i).linear v) := by linarith
    obtain ⟨t, ht, ht'⟩ : ∃ t : K, 0 < t ∧ (ε : K) * f i x + t * ((ε : K) * (f i).linear v) < 0 :=
      ⟨(ε * f i x + 1) / -((ε : K) * (f i).linear v), by positivity, by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ (by linarith)]
        linarith⟩
    have h8 : signsOn f s (x + t • v) = signsOn f s x := signsOn_eq_iff.2 fun j hj => by
      rw [map_add_smul]
      refine sign_add_of_mul_nonneg (h5 j hj) ?_
      have := h j hj
      rw [signsOn_of_mem hj] at this
      rw [mul_left_comm]
      exact mul_nonneg ht.le this
    refine h3 ⟨x + t • v, add_smul_mem hx hv t, fun j hj h9 => h5 j hj ?_, h8, ?_⟩
    · rw [← sign_eq_zero_iff, ← signsOn_eq_iff.1 h8 j hj, h9, sign_zero]
    · rw [map_add_smul]
      rcases hε with rfl | rfl
      · rw [sign_neg]
        simpa using ht'
      · rw [neg_neg, sign_pos]
        simp only [SignType.coe_neg_one] at ht'
        linarith

theorem union_sideBounded (hE : ¬E ≤ hyperplane (f i)) :
    sideBounded f E s i 1 ∪ sideBounded f E s i (-1) =
      boundedRegionsOn f E s ∪ boundedRegionsOn f (E ⊓ hyperplane (f i)) s := by
  refine Set.Subset.antisymm (Set.union_subset (sideBounded_subset hE (Or.inl rfl))
    (sideBounded_subset hE (Or.inr rfl))) ?_
  rintro σ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rw [← union_sideRegions hE] at h1
    exact h1.imp (fun h => ⟨h, fun v hv h' _ => h2 v hv h'⟩)
      fun h => ⟨h, fun v hv h' _ => h2 v hv h'⟩
  · obtain ⟨x, hx, _⟩ := id h1
    rw [← inter_sideRegions hE] at h1
    by_contra hn
    rw [Set.mem_union, not_or] at hn
    have h3 : ∀ ε : SignType, (ε : K) ≠ 0 → σ ∈ sideRegions f E s i ε → σ ∉ sideBounded f E s i ε →
        ∃ v ∈ E.direction, (∀ j ∈ s, 0 ≤ (σ j : K) * (f j).linear v) ∧
          0 < (ε : K) * (f i).linear v ∧ ∃ j ∈ s, (f j).linear v ≠ 0 := by
      intro ε hε0 hσ hn
      by_contra! h4
      refine hn ⟨hσ, fun v hv h h5 j hj => ?_⟩
      rcases h5.eq_or_lt with h5 | h5
      · refine h2 v ((mem_direction_inf_hyperplane hx).2 ⟨hv, ?_⟩) h j hj
        by_contra h6
        have hε : (ε : K) = 0 := (mul_eq_zero.1 h5.symm).resolve_right h6
        exact hε0 hε
      · exact h4 v hv h h5 j hj
    obtain ⟨v, hv, h4, h5, j, hj, h6⟩ := h3 1 (by simp) h1.1 hn.1
    obtain ⟨u, hu, h7, h8, -⟩ := h3 (-1) (by simp) h1.2 hn.2
    simp only [SignType.coe_one, one_mul, SignType.coe_neg_one, neg_mul] at h5 h8
    have h9 := h2 (-(f i).linear u • v + (f i).linear v • u)
      ((mem_direction_inf_hyperplane hx).2 ⟨E.direction.add_mem (E.direction.smul_mem _ hv)
        (E.direction.smul_mem _ hu), by simp only [map_add, map_smul, smul_eq_mul]; ring⟩)
      (fun k hk => by
        have h10 := mul_nonneg h8.le (h4 k hk)
        have h11 := mul_nonneg h5.le (h7 k hk)
        simp only [map_add, map_smul, smul_eq_mul]
        linarith) j hj
    simp only [map_add, map_smul, smul_eq_mul] at h9
    have h10 := mul_nonneg h8.le (h4 j hj)
    have h11 := mul_nonneg h5.le (h7 j hj)
    have h12 : -(f i).linear u * ((σ j : K) * (f j).linear v) = 0 := by
      have : (σ j : K) *
          (-(f i).linear u * (f j).linear v + (f i).linear v * (f j).linear u) = 0 := by
        rw [h9, mul_zero]
      linarith
    exact mul_ne_zero h8.ne' (mul_ne_zero (coe_ne_zero_of_mem_regionsOn hj
      (sideRegions_subset h1.1)) h6) h12

omit [IsStrictOrderedRing K] in
/-- The relatively bounded regions for `insert i s`, if `f i` is constant in the directions in which
the other forms are constant. -/
theorem boundedRegionsOn_insert [DecidableEq ι] (hi : i ∉ s)
    (hl : ∀ v ∈ linealityOn f E s, (f i).linear v = 0) : boundedRegionsOn f E (insert i s) =
    (fun σ => Function.update σ i 1) '' sideBounded f E s i 1 ∪
      (fun σ => Function.update σ i (-1)) '' sideBounded f E s i (-1) := by
  have key : ∀ (σ : ι → SignType) (ε : SignType),
      IsRelBounded f E (insert i s) (Function.update σ i ε) ↔
        ∀ v ∈ E.direction, (∀ j ∈ s, 0 ≤ (σ j : K) * (f j).linear v) →
          0 ≤ (ε : K) * (f i).linear v → ∀ j ∈ s, (f j).linear v = 0 := by
    intro σ ε
    have h1 : ∀ v, (∀ j ∈ s, 0 ≤ ((Function.update σ i ε j : SignType) : K) * (f j).linear v) ↔
        ∀ j ∈ s, 0 ≤ (σ j : K) * (f j).linear v := fun v => forall₂_congr fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    refine forall₂_congr fun v hv => ?_
    simp only [Finset.forall_mem_insert, Function.update_self, h1, and_imp]
    refine ⟨fun h h2 h3 => (h h3 h2).2, fun h h2 h3 => ?_⟩
    exact ⟨hl v (mem_linealityOn.2 ⟨hv, h h3 h2⟩), h h3 h2⟩
  ext σ
  rw [boundedRegionsOn, Set.mem_sep_iff, regionsOn_insert]
  constructor
  · rintro ⟨⟨τ, h1, rfl⟩ | ⟨τ, h1, rfl⟩, h2⟩
    · exact Or.inl ⟨τ, ⟨h1, (key _ _).1 h2⟩, rfl⟩
    · exact Or.inr ⟨τ, ⟨h1, (key _ _).1 h2⟩, rfl⟩
  · rintro (⟨τ, h1, rfl⟩ | ⟨τ, h1, rfl⟩)
    · exact ⟨Or.inl ⟨τ, h1.1, rfl⟩, (key _ _).2 h1.2⟩
    · exact ⟨Or.inr ⟨τ, h1.1, rfl⟩, (key _ _).2 h1.2⟩

/-- **Deletion and restriction for the number of relatively bounded regions**, for a form that is
constant in the directions in which the other forms are constant. -/
theorem ncard_boundedRegionsOn_insert [DecidableEq ι] (hi : i ∉ s) (hE : ¬E ≤ hyperplane (f i))
    (hl : ∀ v ∈ linealityOn f E s, (f i).linear v = 0) :
    (boundedRegionsOn f E (insert i s)).ncard =
      (boundedRegionsOn f E s).ncard + (boundedRegionsOn f (E ⊓ hyperplane (f i)) s).ncard := by
  have h : ∀ ε, sideBounded f E s i ε ⊆ regionsOn f E s := fun ε _ hσ => sideRegions_subset hσ.1
  rw [boundedRegionsOn_insert hi hl, ncard_update_union (finite_regionsOn.subset (h 1))
    (finite_regionsOn.subset (h (-1))), union_sideBounded hE, inter_sideBounded hE,
    Set.ncard_union_add_ncard_inter _ _ (finite_regionsOn.subset boundedRegionsOn_subset)
      (finite_regionsOn.subset boundedRegionsOn_subset)]
  rintro σ (hσ | hσ)
  exacts [apply_eq_zero_of_mem_regionsOn hi (h 1 hσ), apply_eq_zero_of_mem_regionsOn hi (h _ hσ)]

/-- If `f i` is not constant in some direction in which the other forms are constant, then there are
no relatively bounded regions. -/
theorem boundedRegionsOn_insert_eq_empty [DecidableEq ι] {w : V} (hw : w ∈ linealityOn f E s)
    (hl : (f i).linear w ≠ 0) : boundedRegionsOn f E (insert i s) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun σ hσ => hl ?_
  rw [mem_linealityOn] at hw
  have h : ∀ c : K, 0 ≤ c * ((σ i : K) * (f i).linear w) → c * (f i).linear w = 0 := fun c hc => by
    have := hσ.2 (c • w) (E.direction.smul_mem c hw.1) (fun j hj => by
      rw [map_smul, smul_eq_mul, mul_left_comm]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hc
      · rw [hw.2 j hj, mul_zero, mul_zero]) i (Finset.mem_insert_self i s)
    rwa [map_smul, smul_eq_mul] at this
  rcases le_total 0 ((σ i : K) * (f i).linear w) with h1 | h1
  · simpa using h 1 (by simpa using h1)
  · simpa using h (-1) (by simpa using h1)

omit [IsStrictOrderedRing K] in
/-- If `f i` is not constant in some direction in which the other forms are constant, then every
region for `s` meets the hyperplane of `f i`. -/
theorem boundedRegionsOn_inf_eq {w : V} (hw : w ∈ linealityOn f E s) (hl : (f i).linear w ≠ 0)
    {x₀ : V} (hx₀ : x₀ ∈ E ⊓ hyperplane (f i)) :
    boundedRegionsOn f (E ⊓ hyperplane (f i)) s = boundedRegionsOn f E s := by
  rw [mem_linealityOn] at hw
  have h0 : ∀ j ∈ s, ∀ (x : V) (c : K), f j (x + c • w) = f j x := fun j hj x c => by
    rw [map_add_smul, hw.2 j hj, mul_zero, add_zero]
  ext σ
  constructor
  · rintro ⟨⟨x, hx, h, rfl⟩, h2⟩
    refine ⟨⟨x, hx.1, h, rfl⟩, fun v hv h3 j hj => ?_⟩
    have h4 : ∀ k ∈ s, (f k).linear (v + (-(f i).linear v / (f i).linear w) • w) =
        (f k).linear v := fun k hk => by
      rw [map_add, map_smul, hw.2 k hk, smul_zero, add_zero]
    rw [← h4 j hj]
    refine h2 _ ((mem_direction_inf_hyperplane hx₀).2 ⟨E.direction.add_mem hv
      (E.direction.smul_mem _ hw.1), ?_⟩) (fun k hk => by rw [h4 k hk]; exact h3 k hk) j hj
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl, add_neg_cancel]
  · rintro ⟨⟨x, hx, h, rfl⟩, h2⟩
    refine ⟨⟨x + (-f i x / (f i).linear w) • w, (AffineSubspace.mem_inf_iff _ _ _).2
      ⟨add_smul_mem hx hw.1 _, ?_⟩, fun j hj => by rw [h0 j hj]; exact h j hj,
      signsOn_eq_iff.2 fun j hj => by rw [h0 j hj]⟩,
      fun v hv => h2 v (AffineSubspace.direction_le inf_le_left hv)⟩
    rw [mem_hyperplane, map_add_smul, div_mul_cancel₀ _ hl, add_neg_cancel]

/-- **Zaslavsky's theorem on the number of relatively bounded regions**, for the restriction of an
arrangement to an affine subspace. -/
theorem ncard_boundedRegionsOn [FiniteDimensional K V] (f : ι → V →ᵃ[K] K)
    (E : AffineSubspace K V) (s : Finset ι) : ((boundedRegionsOn f E s).ncard : ℤ) =
      (-1) ^ (finrank K E.direction + finrank K (linealityOn f E s)) *
        (charPolyOn f E s).eval 1 := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty =>
    by_cases hE : E = ⊥
    · rw [hE, Set.subset_empty_iff.1 (boundedRegionsOn_subset.trans regionsOn_bot.subset),
        charPolyOn_bot]
      simp
    · have hE := coe_nonempty_of_ne_bot hE
      have h1 : boundedRegionsOn f E ∅ = {0} := by
        rw [← regionsOn_empty hE]
        exact Set.Subset.antisymm boundedRegionsOn_subset fun σ hσ =>
          ⟨hσ, fun v _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
      have h2 : linealityOn f E ∅ = E.direction := by
        ext v
        simp [mem_linealityOn]
      rw [h1, h2, charPolyOn_empty hE, eval_pow, eval_X, one_pow, mul_one, ← two_mul, pow_mul]
      simp
  | insert i s hi ih =>
    by_cases hE : E ≤ hyperplane (f i)
    · rw [Set.subset_empty_iff.1 (boundedRegionsOn_subset.trans
        (regionsOn_eq_empty (Finset.mem_insert_self i s) hE).subset),
        charPolyOn_eq_zero (Finset.mem_insert_self i s) hE]
      simp
    by_cases h0 : E ⊓ hyperplane (f i) = ⊥
    · have hl : ∀ v ∈ E.direction, (f i).linear v = 0 := by
        by_contra! h
        obtain ⟨v, hv, h⟩ := h
        obtain ⟨x, hx⟩ : (E : Set V).Nonempty := coe_nonempty_of_ne_bot fun h => hE (h ▸ bot_le)
        refine AffineSubspace.notMem_bot K V (x + (-f i x / (f i).linear v) • v) (h0 ▸
          (AffineSubspace.mem_inf_iff _ _ _).2 ⟨add_smul_mem hx hv _, ?_⟩)
        rw [mem_hyperplane, map_add_smul, div_mul_cancel₀ _ h, add_neg_cancel]
      have h2 : linealityOn f E (insert i s) = linealityOn f E s := by
        ext v
        rw [mem_linealityOn_insert, and_iff_left_iff_imp]
        exact fun hv => hl v (mem_linealityOn.1 hv).1
      rw [ncard_boundedRegionsOn_insert hi hE fun v hv => hl v (mem_linealityOn.1 hv).1, h0,
        Set.subset_empty_iff.1 (boundedRegionsOn_subset.trans regionsOn_bot.subset),
        Set.ncard_empty, add_zero, ih, h2, charPolyOn_insert_of_disjoint hi h0]
    obtain ⟨x, hx⟩ := coe_nonempty_of_ne_bot h0
    have h1 := finrank_direction_inf_hyperplane hx hE
    have h2 : linealityOn f (E ⊓ hyperplane (f i)) s = linealityOn f E (insert i s) := by
      ext v
      rw [mem_linealityOn_insert, mem_linealityOn_inf hx]
    by_cases hl : ∀ v ∈ linealityOn f E s, (f i).linear v = 0
    · have h3 : linealityOn f E (insert i s) = linealityOn f E s := by
        ext v
        rw [mem_linealityOn_insert, and_iff_left_iff_imp]
        exact hl v
      rw [ncard_boundedRegionsOn_insert hi hE hl, Nat.cast_add, ih, ih, h2, h3, ← h1,
        charPolyOn_insert hi, eval_sub]
      ring
    · push Not at hl
      obtain ⟨w, hw, hl⟩ := hl
      have h3 := finrank_add_one_of_linear (W := linealityOn f E s)
        (W' := linealityOn f E (insert i s)) (f i).linear (fun v => mem_linealityOn_insert)
        ⟨w, hw, hl⟩
      have h4 := ih E
      rw [← boundedRegionsOn_inf_eq hw hl hx, ih, h2, ← h1, ← h3] at h4
      rw [boundedRegionsOn_insert_eq_empty hw hl, charPolyOn_insert hi, eval_sub, Set.ncard_empty,
        Nat.cast_zero, eq_comm, mul_eq_zero]
      refine Or.inr (sub_eq_zero.2 (mul_left_cancel₀ (pow_ne_zero (finrank K
        (E ⊓ hyperplane (f i)).direction + finrank K (linealityOn f E (insert i s)))
          (neg_ne_zero.2 one_ne_zero)) (Eq.trans ?_ h4.symm)))
      ring

/-- **Zaslavsky's theorem on the number of bounded regions** (T. Zaslavsky, *Facing up to
arrangements*, 1975): a finite arrangement of affine hyperplanes in a vector space `V` over an
ordered field has `(-1) ^ (dim V - dim L) * χ(1)` relatively bounded regions, where `χ` is the
characteristic polynomial and `L` is the lineality space. -/
theorem ncard_boundedRegions [Fintype ι] [FiniteDimensional K V] (f : ι → V →ᵃ[K] K) :
    ((boundedRegions f).ncard : ℤ) =
      (-1) ^ (finrank K V - finrank K (lineality f)) * (charPoly f).eval 1 := by
  have h : linealityOn f ⊤ Finset.univ = lineality f := by
    simp [linealityOn, lineality]
  have h1 := (lineality f).finrank_le
  rw [← boundedRegionsOn_top_univ, ncard_boundedRegionsOn, AffineSubspace.direction_top,
    finrank_top, charPoly, h]
  congr 1
  rw [show finrank K V + finrank K (lineality f) = (finrank K V - finrank K (lineality f)) +
    2 * finrank K (lineality f) by omega, pow_add, pow_mul]
  simp

/-- The number of relatively bounded regions is the absolute value of `χ(1)`. -/
theorem ncard_boundedRegions_eq_natAbs [Fintype ι] [FiniteDimensional K V] (f : ι → V →ᵃ[K] K) :
    (boundedRegions f).ncard = ((charPoly f).eval 1).natAbs := by
  have h := congrArg Int.natAbs (ncard_boundedRegions f)
  rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast] at h

end TopComb.AffineArrangement
