module

public import TopComb.Polytopes.GalePyramids
public import TopComb.Polytopes.LawrenceRealizations
public import TopComb.Polytopes.SimplicialForms

/-!
# Polytopes with two vertices more than their dimension

The points of a family with `d + 2` members and affine hull of dimension `d` have, up to a factor,
one affine dependence. So the family has a Gale diagram `g` that consists of real numbers.

* `TopComb.Polytopes.IsGaleDiagram.isFaceSet_iff_real`: **the faces**: a set of indices belongs to a
  face if and only if the numbers `g i` at the other indices are all zero or have both signs.
* `TopComb.Polytopes.IsGaleDiagram.labelledEquivalent_iff_real`: **two such families are
  equivalent with their labels if and only if the signs in the diagrams are equal or opposite.**
* `TopComb.Polytopes.IsGaleDiagram.isSimplicial_iff_real`: **the convex hull is simplicial if and
  only if no `g i` is zero.**
* `TopComb.Polytopes.exists_real_isGaleDiagram`: a polytope of dimension `d` with `d + 2` vertices
  has a diagram of this kind, with at least two positive and at least two negative numbers.
* `TopComb.Polytopes.exists_convexIndependent_real`: all numbers of positive and of negative
  elements that are at least two occur.
* `TopComb.Polytopes.nonempty_orderIso_iff_ncard_real`: **the combinatorial type is given by the
  unordered pair of these two numbers.**
* `TopComb.Polytopes.exists_isIteratedPyramid_isSimplicial`: every such polytope is an iterated
  pyramid over a simplicial polytope that has again two vertices more than its dimension.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 6.5.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.Polytopes

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Positive dependences of real numbers -/

/-- Real numbers with the indices outside `J` have a dependence with positive coefficients if and
only if they are all zero or have both signs. -/
theorem exists_pos_sum_mul_eq_zero_iff {g : ι → ℝ} {J : Set ι} :
    (∃ c : ι → ℝ, (∀ i ∈ J, c i = 0) ∧ (∀ i ∉ J, 0 < c i) ∧ ∑ i, c i • g i = 0) ↔
      (∀ i ∉ J, g i = 0) ∨ (∃ i ∉ J, 0 < g i) ∧ ∃ i ∉ J, g i < 0 := by
  classical
  constructor
  · rintro ⟨c, h0, hpos, hsum⟩
    have key : ∀ s : ℝ, (∀ i ∉ J, 0 ≤ s * g i) → ∀ i ∉ J, s * g i = 0 := by
      intro s hs i hi
      have h1 : ∀ j ∈ Finset.univ, 0 ≤ c j * (s * g j) := fun j _ => by
        by_cases hj : j ∈ J
        · rw [h0 j hj, zero_mul]
        · exact mul_nonneg (hpos j hj).le (hs j hj)
      have h2 : ∑ j, c j * (s * g j) = 0 := by
        rw [← mul_zero s, ← hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul]; ring
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 h2 i (Finset.mem_univ i)
      exact (mul_eq_zero.1 h3).resolve_left (hpos i hi).ne'
    by_cases ha : ∃ i ∉ J, 0 < g i
    · by_cases hb : ∃ i ∉ J, g i < 0
      · exact .inr ⟨ha, hb⟩
      · push Not at hb
        exact .inl fun i hi => by
          simpa using key 1 (fun j hj => by simpa using hb j hj) i hi
    · push Not at ha
      exact .inl fun i hi => by
        simpa using key (-1) (fun j hj => by simpa using ha j hj) i hi
  · rintro (h | ⟨⟨a, ha, hga⟩, b, hb, hgb⟩)
    · refine ⟨fun i => if i ∈ J then 0 else 1, fun i hi => ite_eq_left hi, fun i hi => ?_, ?_⟩
      · exact one_pos.trans_eq (ite_eq_right hi).symm
      · refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ J
        · exact (congrArg (· • g i) (ite_eq_left hi)).trans (zero_smul ℝ _)
        · rw [h i hi, smul_zero]
    · -- the constant coefficients are changed at one index
      let u : ι → ℝ := fun i => if i ∈ J then 0 else 1
      let S : ℝ := ∑ i, u i * g i
      have main : ∀ e ∉ J, 0 ≤ -(S / g e) → g e ≠ 0 →
          ∃ c : ι → ℝ, (∀ i ∈ J, c i = 0) ∧ (∀ i ∉ J, 0 < c i) ∧ ∑ i, c i • g i = 0 := by
        intro e he hS hge
        refine ⟨fun i => u i + if i = e then -(S / g e) else 0, fun i hi => ?_, fun i hi => ?_, ?_⟩
        · have : i ≠ e := fun h => he (h ▸ hi)
          simp [u, hi, this]
        · have h1 : u i = 1 := ite_eq_right hi
          change 0 < u i + _
          rw [h1]
          split_ifs <;> linarith
        · simp only [smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          change S + _ = 0
          field_simp
          ring
      rcases le_total 0 S with hS | hS
      · exact main b hb (neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos hS hgb.le)) hgb.ne
      · exact main a ha (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hS hga.le)) hga.ne'

/-! ### Faces and equivalence -/

section Faces

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {x : ι → E} {y : ι → E'} {g h : ι → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The faces for a Gale diagram of real numbers**: the numbers at the indices that do not belong
to the face are all zero or have both signs. -/
theorem IsGaleDiagram.isFaceSet_iff_real (hg : IsGaleDiagram x g) {J : Set ι} :
    (pointMatroid x).IsFaceSet J ↔
      (∀ i ∉ J, g i = 0) ∨ (∃ i ∉ J, 0 < g i) ∧ ∃ i ∉ J, g i < 0 :=
  hg.isFaceSet_iff_exists_pos.trans exists_pos_sum_mul_eq_zero_iff

omit [FiniteDimensional ℝ E] in
theorem IsGaleDiagram.isFaceSet_compl_singleton_iff_real (hg : IsGaleDiagram x g) (i : ι) :
    (pointMatroid x).IsFaceSet {i}ᶜ ↔ g i = 0 := by
  rw [hg.isFaceSet_iff_real]
  simp only [mem_compl_iff, mem_singleton_iff, not_not, forall_eq, exists_eq_left]
  exact or_iff_left fun h => lt_asymm h.1 h.2

omit [FiniteDimensional ℝ E] in
theorem IsGaleDiagram.isFaceSet_compl_pair_iff_real (hg : IsGaleDiagram x g) {i j : ι}
    (hi : g i ≠ 0) : (pointMatroid x).IsFaceSet {i, j}ᶜ ↔ g i * g j < 0 := by
  rw [hg.isFaceSet_iff_real, mul_neg_iff]
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, hi, false_and, false_or]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd h1 (lt_asymm h2)
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h2, h1⟩
    · exact absurd h1 (lt_asymm h2)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨.inl h1, .inr h2⟩
    · exact ⟨.inr h2, .inl h1⟩

/-- **Equivalence for Gale diagrams of real numbers**: two families of points are equivalent with
their labels if and only if the signs of the numbers in the diagrams are equal at all indices or
opposite at all indices. -/
theorem IsGaleDiagram.labelledEquivalent_iff_real (hg : IsGaleDiagram x g)
    (hh : IsGaleDiagram y h) : LabelledEquivalent x y ↔
      (∀ i, SignType.sign (g i) = SignType.sign (h i)) ∨
        ∀ i, SignType.sign (g i) = -SignType.sign (h i) := by
  rw [labelledEquivalent_iff]
  constructor
  · intro H
    have h0 : ∀ i, g i = 0 ↔ h i = 0 := fun i => by
      rw [← hg.isFaceSet_compl_singleton_iff_real, H, hh.isFaceSet_compl_singleton_iff_real]
    by_cases hall : ∀ i, g i = 0
    · exact .inl fun i => by rw [hall i, (h0 i).1 (hall i)]
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hi' : h i ≠ 0 := fun h' => hi ((h0 i).2 h')
    have h2 : ∀ j, g i * g j < 0 ↔ h i * h j < 0 := fun j => by
      rw [← hg.isFaceSet_compl_pair_iff_real hi, H, hh.isFaceSet_compl_pair_iff_real hi']
    have h3 : ∀ j, SignType.sign (g i * g j) = SignType.sign (h i * h j) := fun j => by
      rcases lt_trichotomy (g i * g j) 0 with h4 | h4 | h4
      · rw [sign_neg h4, sign_neg ((h2 j).1 h4)]
      · have h5 := (h0 j).1 ((mul_eq_zero.1 h4).resolve_left hi)
        rw [h4, h5, mul_zero]
      · have h5 : h j ≠ 0 := fun h' => by simp [(h0 j).2 h'] at h4
        have h6 : ¬ h i * h j < 0 := fun h' => lt_asymm h4 ((h2 j).2 h')
        rw [sign_pos h4, sign_pos (lt_of_le_of_ne (not_lt.1 h6) (mul_ne_zero hi' h5).symm)]
    simp only [sign_mul] at h3
    rcases lt_or_gt_of_ne hi with h4 | h4 <;> rcases lt_or_gt_of_ne hi' with h5 | h5 <;>
      simp only [sign_neg, sign_pos, h4, h5, neg_mul, one_mul, neg_inj] at h3
    · exact .inl h3
    · exact .inr fun j => by rw [← h3 j, neg_neg]
    · exact .inr h3
    · exact .inl h3
  · intro H J
    rw [hg.isFaceSet_iff_real, hh.isFaceSet_iff_real]
    rcases H with H | H
    · have h1 : ∀ i, (g i = 0 ↔ h i = 0) ∧ (0 < g i ↔ 0 < h i) ∧ (g i < 0 ↔ h i < 0) := fun i => by
        rw [← sign_eq_zero_iff, H i, sign_eq_zero_iff, ← sign_eq_one_iff, H i, sign_eq_one_iff,
          ← sign_eq_neg_one_iff, H i, sign_eq_neg_one_iff]
        exact ⟨.rfl, .rfl, .rfl⟩
      simp only [(h1 _).1, (h1 _).2.1, (h1 _).2.2]
    · have h1 : ∀ i, (g i = 0 ↔ h i = 0) ∧ (0 < g i ↔ h i < 0) ∧ (g i < 0 ↔ 0 < h i) := fun i => by
        have h2 : ∀ s : SignType, (-s = 0 ↔ s = 0) ∧ (-s = 1 ↔ s = -1) ∧ (-s = -1 ↔ s = 1) := by
          decide
        refine ⟨?_, ?_, ?_⟩
        · rw [← sign_eq_zero_iff, H i, (h2 _).1, sign_eq_zero_iff]
        · rw [← sign_eq_one_iff, H i, (h2 _).2.1, sign_eq_neg_one_iff]
        · rw [← sign_eq_neg_one_iff, H i, (h2 _).2.2, sign_eq_one_iff]
      simp only [(h1 _).1, (h1 _).2.1, (h1 _).2.2]
      exact or_congr_right and_comm

omit [FiniteDimensional ℝ E] in
/-- **Convex position for a Gale diagram of real numbers**: at least two numbers are positive and at
least two are negative. -/
theorem IsGaleDiagram.convexIndependent_of_real (hg : IsGaleDiagram x g)
    (hp : 2 ≤ {i | 0 < g i}.ncard) (hn : 2 ≤ {i | g i < 0}.ncard) : ConvexIndependent ℝ x := by
  rw [convexIndependent_iff_isFaceSet_singleton]
  refine fun i => hg.isFaceSet_iff_real.2 (.inr ⟨?_, ?_⟩)
  · obtain ⟨j, hj, hji⟩ := exists_ne_of_one_lt_ncard (lt_of_lt_of_le one_lt_two hp) i
    exact ⟨j, hji, hj⟩
  · obtain ⟨j, hj, hji⟩ := exists_ne_of_one_lt_ncard (lt_of_lt_of_le one_lt_two hn) i
    exact ⟨j, hji, hj⟩

omit [FiniteDimensional ℝ E] in
/-- The converse: for points in convex position a Gale diagram of real numbers that are not all zero
has at least two positive and at least two negative numbers. -/
theorem IsGaleDiagram.two_le_ncard_real (hg : IsGaleDiagram x g) (hx : ConvexIndependent ℝ x)
    (h0 : ∃ i, g i ≠ 0) : 2 ≤ {i | 0 < g i}.ncard ∧ 2 ≤ {i | g i < 0}.ncard := by
  rw [convexIndependent_iff_isFaceSet_singleton] at hx
  obtain ⟨i₀, hi₀⟩ := h0
  have h1 : (pointMatroid x).IsFaceSet ∅ := isFaceSet_empty_iff.2 (isAcyclic_pointMatroid x)
  obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := (hg.isFaceSet_iff_real.1 h1).resolve_left fun h =>
    hi₀ (h i₀ (notMem_empty _))
  have hab : a ≠ b := fun h => lt_asymm ha (h ▸ hb)
  obtain ⟨⟨a', ha', hga'⟩, -⟩ := (hg.isFaceSet_iff_real.1 (hx a)).resolve_left fun h =>
    hb.ne (h b fun h' => hab h'.symm)
  obtain ⟨-, b', hb', hgb'⟩ := (hg.isFaceSet_iff_real.1 (hx b)).resolve_left fun h =>
    ha.ne' (h a hab)
  exact ⟨(one_lt_ncard (toFinite _)).2 ⟨a, ha, a', hga', fun h => ha' h.symm⟩,
    (one_lt_ncard (toFinite _)).2 ⟨b, hb, b', hgb', fun h => hb' h.symm⟩⟩

/-! ### Simplicial polytopes -/

/-- **Simplicial polytopes**: a polytope with two vertices more than its dimension is simplicial if
and only if no number in its Gale diagram is zero. -/
theorem IsGaleDiagram.isSimplicial_iff_real (hg : IsGaleDiagram x g) (hx : ConvexIndependent ℝ x)
    (h0 : ∃ i, g i ≠ 0) : IsSimplicial (convexHull ℝ (range x)) ↔ ∀ i, g i ≠ 0 := by
  classical
  have hP := isPolytope_convexHull_range x
  obtain ⟨hinj, hext⟩ := convexIndependent_iff_extremePoints.1 hx
  obtain ⟨i₀, hi₀⟩ := h0
  have : Nonempty ι := ⟨i₀⟩
  have hdim := hg.finrank_span_add
  have hr : finrank ℝ (Submodule.span ℝ (range g)) = 1 := by
    have h1 : Submodule.span ℝ (range g) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Submodule.subset_span ⟨i₀, rfl⟩) (IsUnit.mk0 _ hi₀)
    rw [h1, finrank_top, finrank_self]
  have hvert : ∀ {F : Set E}, IsFace (convexHull ℝ (range x)) F →
      F.extremePoints ℝ = x '' (x ⁻¹' F) := fun {F} hF => by
    rw [IsFace.extremePoints_eq hF, hext, image_preimage_eq_range_inter]
  rw [isSimplicial_iff_isSimplex hP]
  constructor
  · intro h i hi
    obtain ⟨F, hF, hFi⟩ := isFaceSet_pointMatroid_iff.1
      ((hg.isFaceSet_compl_singleton_iff_real i).2 hi)
    have hFP : F ≠ convexHull ℝ (range x) := fun h' => by
      have h1 : i ∈ x ⁻¹' F := h' ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
      rw [hFi] at h1
      exact h1 rfl
    have h1 := (isSimplex_iff_ncard_extremePoints (hP.of_isFace hF)).1 (h F hF hFP)
    rw [hvert hF, hFi, ncard_image_of_injective _ hinj, ncard_compl, ncard_singleton,
      Nat.card_eq_fintype_card] at h1
    have h2 : faceRank F < faceRank (convexHull ℝ (range x)) :=
      faceRank_lt hP (F := ⟨F, hF⟩) (G := ⊤) (lt_top_iff_ne_top.2 fun h' =>
        hFP (congrArg Subtype.val h'))
    rw [faceRank_of_nonempty (range_nonempty x).convexHull] at h2
    omega
  · intro h F hF hFP
    -- a dependence of the vertices of the face vanishes at another vertex, so it is zero
    obtain ⟨a, ha⟩ : ∃ a, x a ∉ F := by
      by_contra! hall
      refine hFP (hF.subset.antisymm (convexHull_min ?_ (hP.of_isFace hF).convex))
      rintro _ ⟨i, rfl⟩
      exact hall i
    refine ⟨hP.of_isFace hF, ?_⟩
    have h1 : AffineIndependent ℝ fun i : (x ⁻¹' F : Set ι) => x i := by
      rw [affineIndependent_iff]
      intro s w hw0 hw1
      obtain ⟨c, hc, hval⟩ := hg
      let w' : ι → ℝ := fun i => ∑ j ∈ s, if j.1 = i then w j else 0
      have h2 : w' ∈ dependences ℝ fun i => ((1 : ℝ), x i) := by
        rw [mem_dependences_one_prod]
        constructor
        · rw [Finset.sum_comm]
          simpa using hw0
        · simp only [w', Finset.sum_smul, ite_smul, zero_smul]
          rw [Finset.sum_comm]
          simpa using hw1
      rw [← hval] at h2
      obtain ⟨f, hf⟩ := mem_values.1 h2
      have h3 : ∀ i, w' i = c i * g i * f 1 := fun i => by
        rw [← hf, ← mul_one (c i • g i), ← smul_eq_mul (c i • g i), map_smul]
        rfl
      have h4 : w' a = 0 := Finset.sum_eq_zero fun j _ =>
        ite_eq_right fun h' : j.1 = a => ha (h' ▸ j.2)
      have h5 : f 1 = 0 := by
        rw [h3] at h4
        exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (hc a).ne' (h a))
      intro i hi
      have h6 : w' i = w i := by
        simp only [w', Subtype.val_inj, Finset.sum_ite_eq', hi, ite_true]
      rw [← h6, h3, h5, mul_zero]
    have h2 := h1.range
    rw [hvert hF]
    rwa [show range (fun i : (x ⁻¹' F : Set ι) => x i) = x '' (x ⁻¹' F) by
      rw [image_eq_range]] at h2

/-! ### The combinatorial types -/

private theorem card_sign_eq (f : ι → ℝ) :
    Nat.card {i // SignType.sign (f i) = 1} = {i | 0 < f i}.ncard ∧
      Nat.card {i // SignType.sign (f i) = -1} = {i | f i < 0}.ncard ∧
      Nat.card {i // SignType.sign (f i) = 0} + {i | 0 < f i}.ncard + {i | f i < 0}.ncard =
        Fintype.card ι := by
  have h2 : {i | SignType.sign (f i) = 1} = {i | 0 < f i} := ext fun i => sign_eq_one_iff
  have h3 : {i | SignType.sign (f i) = -1} = {i | f i < 0} := ext fun i => sign_eq_neg_one_iff
  refine ⟨(Nat.card_coe_set_eq _).trans (congrArg ncard h2),
    (Nat.card_coe_set_eq _).trans (congrArg ncard h3), ?_⟩
  have h5 : {i | SignType.sign (f i) = 0} = {i | f i = 0} := ext fun i => sign_eq_zero_iff
  have h4 : Nat.card {i // SignType.sign (f i) = 0} = {i | f i = 0}.ncard :=
    (Nat.card_coe_set_eq _).trans (congrArg ncard h5)
  rw [h4, ← ncard_union_eq (disjoint_left.2 fun i (hi : f i = 0) (hi' : 0 < f i) => hi'.ne' hi),
    ← ncard_union_eq (disjoint_left.2 ?_), ← Nat.card_eq_fintype_card, ← ncard_univ]
  · congr 1
    ext i
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy (f i) 0 with h5 | h5 | h5 <;> simp [h5]
  · rintro i (hi | hi) (hi' : f i < 0)
    · exact hi'.ne hi
    · exact lt_asymm hi hi'

/-- A bijection that respects the signs of two families of real numbers exists if the families have
equally many positive and equally many negative members, and equally many members. -/
theorem exists_equiv_sign_eq {g : ι → ℝ} {h : κ → ℝ} (hc : Fintype.card ι = Fintype.card κ)
    (hp : {i | 0 < g i}.ncard = {i | 0 < h i}.ncard)
    (hn : {i | g i < 0}.ncard = {i | h i < 0}.ncard) :
    ∃ π : ι ≃ κ, ∀ i, SignType.sign (h (π i)) = SignType.sign (g i) := by
  have h2 := card_sign_eq g
  have h3 := card_sign_eq h
  have h4 : ∀ s : SignType, Nonempty ({i // SignType.sign (g i) = s} ≃
      {i // SignType.sign (h i) = s}) := by
    intro s
    rw [← Finite.card_eq]
    rcases SignType.trichotomy s with rfl | rfl | rfl
    · rw [h2.2.1, h3.2.1, hn]
    · omega
    · rw [h2.1, h3.1, hp]
  exact ⟨Equiv.ofFiberEquiv (f := fun i => SignType.sign (g i)) (g := fun i => SignType.sign (h i))
    fun s => (h4 s).some, fun i => Equiv.ofFiberEquiv_map (f := fun i => SignType.sign (g i))
      (g := fun i => SignType.sign (h i)) _ i⟩

/-- **The combinatorial type** of a polytope with two vertices more than its dimension is given by
the unordered pair of the numbers of positive and of negative elements of its Gale diagram. -/
theorem nonempty_orderIso_iff_ncard_real {x : ι → E} {y : κ → E'} {g : ι → ℝ} {h : κ → ℝ}
    (hg : IsGaleDiagram x g) (hh : IsGaleDiagram y h) (hx : ConvexIndependent ℝ x)
    (hy : ConvexIndependent ℝ y) (hc : Fintype.card ι = Fintype.card κ) :
    Nonempty (FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice (convexHull ℝ (range y))) ↔
      ({i | 0 < g i}.ncard = {i | 0 < h i}.ncard ∧ {i | g i < 0}.ncard = {i | h i < 0}.ncard) ∨
        ({i | 0 < g i}.ncard = {i | h i < 0}.ncard ∧
          {i | g i < 0}.ncard = {i | 0 < h i}.ncard) := by
  rw [nonempty_orderIso_iff_exists_labelledEquivalent hx hy]
  have hiff : ∀ π : ι ≃ κ, _ := fun π => hg.labelledEquivalent_iff_real (hh.comp_equiv π)
  have hcard : ∀ (π : ι ≃ κ) (p : κ → Prop), {i | p (π i)}.ncard = {i | p i}.ncard := fun π p =>
    ncard_preimage_of_injective_subset_range (s := {i | p i}) π.injective
      (by rw [π.surjective.range_eq]; exact subset_univ _)
  have hs : ∀ (a b : ℝ), SignType.sign a = SignType.sign b → (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0) :=
    fun a b h' => ⟨by rw [← sign_eq_one_iff, h', sign_eq_one_iff],
      by rw [← sign_eq_neg_one_iff, h', sign_eq_neg_one_iff]⟩
  have hs' : ∀ (a b : ℝ), SignType.sign a = -SignType.sign b → (0 < a ↔ b < 0) ∧ (a < 0 ↔ 0 < b) :=
    fun a b h' => by
      rw [← Left.sign_neg] at h'
      simpa using hs a (-b) h'
  constructor
  · rintro ⟨π, hπ⟩
    rcases (hiff π).1 hπ with h1 | h1
    · refine .inl ⟨?_, ?_⟩
      · rw [← hcard π fun j => 0 < h j]
        exact congrArg ncard (ext fun i => (hs _ _ (h1 i)).1)
      · rw [← hcard π fun j => h j < 0]
        exact congrArg ncard (ext fun i => (hs _ _ (h1 i)).2)
    · refine .inr ⟨?_, ?_⟩
      · rw [← hcard π fun j => h j < 0]
        exact congrArg ncard (ext fun i => (hs' _ _ (h1 i)).1)
      · rw [← hcard π fun j => 0 < h j]
        exact congrArg ncard (ext fun i => (hs' _ _ (h1 i)).2)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨π, hπ⟩ := exists_equiv_sign_eq hc h1 h2
      exact ⟨π, (hiff π).2 (.inl fun i => (hπ i).symm)⟩
    · obtain ⟨π, hπ⟩ := exists_equiv_sign_eq (h := fun i => -h i) hc (by simpa using h1)
        (by simpa using h2)
      refine ⟨π, (hiff π).2 (.inr fun i => ?_)⟩
      rw [← hπ i, Left.sign_neg]
      rfl

omit [FiniteDimensional ℝ E] in
/-- **Gale diagrams of real numbers exist**: a polytope of dimension `d` with `d + 2` vertices has a
numbering of its vertices and a Gale diagram of real numbers, at least two of them positive and at
least two negative. -/
theorem exists_real_isGaleDiagram {P : Set E} (hP : IsPolytope P)
    (hn : (P.extremePoints ℝ).ncard = affineDim P + 2) :
    ∃ (x : Fin (affineDim P + 2) → E) (g : Fin (affineDim P + 2) → ℝ), ConvexIndependent ℝ x ∧
      convexHull ℝ (range x) = P ∧ IsGaleDiagram x g ∧ 2 ≤ {i | 0 < g i}.ncard ∧
        2 ≤ {i | g i < 0}.ncard := by
  have hfin : (P.extremePoints ℝ).Finite := finite_of_ncard_pos (by omega)
  have := hfin.to_subtype
  obtain ⟨hv, hv'⟩ := hP.vertices
  let e : Fin (affineDim P + 2) ≃ P.extremePoints ℝ :=
    (Finite.card_eq.1 (by rw [Nat.card_fin, Nat.card_coe_set_eq, hn])).some
  let x : Fin (affineDim P + 2) → E := fun i => e i
  have hx : ConvexIndependent ℝ x := hv.comp_embedding e.toEmbedding
  have hxP : convexHull ℝ (range x) = P := by
    rw [show range x = range ((↑) : P.extremePoints ℝ → E) from e.surjective.range_comp _, hv']
  have h1 := finrank_dependences_one_prod_add x
  rw [hxP, Fintype.card_fin] at h1
  have hrank : finrank ℝ (Dual ℝ (dependences ℝ fun i => ((1 : ℝ), x i))) = finrank ℝ ℝ := by
    rw [Subspace.dual_finrank_eq, finrank_self]
    omega
  let L := LinearEquiv.ofFinrankEq _ _ hrank
  have hg : IsGaleDiagram x (L.toLinearMap ∘ galeTransform x) :=
    (isGaleDiagram_comp_iff L.injective).2 (isGaleDiagram_galeTransform x)
  refine ⟨x, _, hx, hxP, hg, hg.two_le_ncard_real hx ?_⟩
  by_contra! h0
  have h2 : ∀ i, galeTransform x i = 0 := fun i => L.map_eq_zero_iff.1 (h0 i)
  have h3 := span_galeTransform x
  rw [show galeTransform x = 0 from funext h2] at h3
  have h4 : (⊤ : Submodule ℝ (Dual ℝ (dependences ℝ fun i => ((1 : ℝ), x i)))) = ⊥ := by
    rw [← h3, Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    rfl
  have h5 : finrank ℝ (Dual ℝ (dependences ℝ fun i => ((1 : ℝ), x i))) = 0 := by
    rw [← finrank_top, h4, finrank_bot]
  rw [hrank, finrank_self] at h5
  exact one_ne_zero h5

/-- **Every sign pattern occurs**: real numbers with `d + 2` indices, at least two of them positive
and at least two negative, are a Gale diagram of the vertices of a polytope of dimension `d`. -/
theorem exists_convexIndependent_real {d : ℕ} {g : ι → ℝ} (hd : Fintype.card ι = d + 2)
    (hp : 2 ≤ {i | 0 < g i}.ncard) (hn : 2 ≤ {i | g i < 0}.ncard) :
    ∃ x : ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧
      IsGaleDiagram x g := by
  obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (s := {i | 0 < g i}) (by omega)
  obtain ⟨b, hb⟩ := nonempty_of_ncard_ne_zero (s := {i | g i < 0}) (by omega)
  obtain ⟨c, -, hc, h0⟩ := exists_pos_sum_mul_eq_zero_iff.2
    (.inr ⟨⟨a, notMem_empty a, ha⟩, b, notMem_empty b, hb⟩)
  have h1 : Submodule.span ℝ (range g) = ⊤ := Ideal.eq_top_of_isUnit_mem _
    (Submodule.subset_span ⟨a, rfl⟩) (IsUnit.mk0 _ (ne_of_gt ha))
  obtain ⟨x, hx, hg⟩ := exists_isGaleDiagram_of_pos (d := d)
    (by rw [h1, finrank_top, finrank_self, hd]; ring) (fun i => hc i (notMem_empty i)) h0
  exact ⟨x, hg.convexIndependent_of_real hp hn, hx, hg⟩

/-! ### Pyramids -/

/-- **Pyramids over simplicial polytopes**: the vertices of a polytope with two vertices more than
its dimension are the vertices of a simplicial polytope, again with two vertices more than its
dimension, and the apices of an iterated pyramid over it. There are no apices if and only if the
polytope is simplicial. -/
theorem exists_isIteratedPyramid_isSimplicial {P : Set E} (hP : IsPolytope P)
    (hn : (P.extremePoints ℝ).ncard = affineDim P + 2) :
    ∃ (k m : ℕ) (y : Fin m ⊕ Fin k → E), ConvexIndependent ℝ y ∧ convexHull ℝ (range y) = P ∧
      IsIteratedPyramid y ∧ IsSimplicial (convexHull ℝ (range (y ∘ Sum.inl))) ∧
      affineDim (convexHull ℝ (range (y ∘ Sum.inl))) + 2 = m ∧
      affineDim (convexHull ℝ (range (y ∘ Sum.inl))) + k = affineDim P ∧
      (k = 0 ↔ IsSimplicial P) := by
  classical
  obtain ⟨x, g, hx, hxP, hg, hp, -⟩ := exists_real_isGaleDiagram hP hn
  let e₁ := (Fintype.equivFin {i // g i ≠ 0}).symm
  let e₂ := (Fintype.equivFin {i // ¬ g i ≠ 0}).symm
  let π : Fin _ ⊕ Fin _ ≃ Fin (affineDim P + 2) :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl fun i => g i ≠ 0)
  have hgy : IsGaleDiagram (x ∘ π) (Sum.elim (fun j => g (e₁ j)) 0) := by
    have h1 : g ∘ π = Sum.elim (fun j => g (e₁ j)) 0 := by
      funext s
      rcases s with j | j
      · rfl
      · exact not_not.1 (e₂ j).2
    rw [← h1]
    exact hg.comp_equiv π
  obtain ⟨hpyr, hbase⟩ := isGaleDiagram_sumElim_zero_iff.1 hgy
  obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (s := {i | 0 < g i}) (by omega)
  have ha0 : g a ≠ 0 := ne_of_gt ha
  have hy : ConvexIndependent ℝ (x ∘ π) := hx.comp_embedding π.toEmbedding
  have hy' : ConvexIndependent ℝ ((x ∘ π) ∘ Sum.inl) := hy.comp_embedding ⟨_, Sum.inl_injective⟩
  let j₀ := e₁.symm ⟨a, ha0⟩
  have : Nonempty (Fin (Fintype.card {i // g i ≠ 0})) := ⟨j₀⟩
  have hj₀ : ∀ j, g (e₁ j) ≠ 0 := fun j => (e₁ j).2
  have hdim := hbase.finrank_span_add
  have hspan : Submodule.span ℝ (range fun j => g (e₁ j)) = ⊤ := Ideal.eq_top_of_isUnit_mem _
    (Submodule.subset_span ⟨j₀, rfl⟩) (IsUnit.mk0 _ (hj₀ j₀))
  rw [hspan, finrank_top, finrank_self, Fintype.card_fin] at hdim
  have hcard : Fintype.card {i // g i ≠ 0} + Fintype.card {i // ¬ g i ≠ 0} = affineDim P + 2 := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl fun i => g i ≠ 0), Fintype.card_fin]
  refine ⟨_, _, x ∘ π, hy, ?_, hpyr, (hbase.isSimplicial_iff_real hy' ⟨j₀, hj₀ j₀⟩).2 hj₀, by omega,
    by omega, ?_⟩
  · rw [π.surjective.range_comp, hxP]
  · have h1 := hg.isSimplicial_iff_real hx ⟨a, ha0⟩
    rw [hxP] at h1
    rw [h1, Fintype.card_eq_zero_iff, isEmpty_subtype]
    simp only [not_not]

end Faces

end TopComb.Polytopes
