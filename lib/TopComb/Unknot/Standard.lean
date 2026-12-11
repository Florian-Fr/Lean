module

public import TopComb.Unknot.Model
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# Standard pairs: the Alexander trick, cone pairs, gluing

This file proves the facts about standard pairs (A3–A5) that do not depend on collapsing, in the
cross-polytope model of `TopComb.Unknot.Pair`.

## Main results

* `TopComb.PLEquiv.exists_union`: two PL homeomorphisms of compact polyhedra that agree on the overlap,
  and whose images meet only in the image of the overlap, glue to a PL homeomorphism of the
  unions.
* `TopComb.PLEquiv.restrictPair`: the restriction of a pair map to the subsets.
* `TopComb.IsStdBallPair.isProperBallPair`, `TopComb.IsStdSpherePair.isSpherePair`: standard pairs
  are proper ball pairs, respectively sphere pairs; `TopComb.isStdBallPair_model`,
  `TopComb.isStdSpherePair_model`.
* `TopComb.exists_coneExtension_model`: a pair map of the model sphere onto `(S, T)` cones to a pair
  map of the model ball onto `(a * S, a * T)` (`PLEquiv.exists_coneExtension_pair`).
* **A3** `TopComb.exists_extend_crossSphere` (Alexander trick for pairs): a PL homeomorphism of the
  standard sphere pair extends to one of the standard ball pair.
* **A4** `TopComb.IsStdSpherePair.isStdBallPair_coneSet` (cone pairs): the cone on a standard
  `(q, n)` sphere pair from a cone-injective apex is a standard `(q+1, n+1)` ball pair.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV, Lemma 18 and corollary.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 1, 3.
-/

noncomputable section

open Set TauCeti

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Gluing and restricting PL homeomorphisms -/

/-- A compact polyhedron is a finite union of convex polyhedra. -/
theorem IsCompactPolyhedron.isPolyhedron {X : Set E} (hX : IsCompactPolyhedron X) :
    TopComb.IsPolyhedron X := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  have : Finite S := hSf.to_subtype
  rw [sUnion_eq_iUnion]
  exact TopComb.isPolyhedron_iUnion_of_isConvexPolyhedron fun C => (hS C C.2).1

/-- **Gluing PL homeomorphisms.** Let `e₁ : X₁ ≅ Y₁` and `e₂ : X₂ ≅ Y₂` be PL homeomorphisms of
compact polyhedra that agree on `X₁ ∩ X₂`, and suppose `Y₁ ∩ Y₂` is the image of `X₁ ∩ X₂`. Then
they glue to a PL homeomorphism `X₁ ∪ X₂ ≅ Y₁ ∪ Y₂`. -/
theorem PLEquiv.exists_union {X₁ X₂ : Set E} {Y₁ Y₂ : Set F} (hX₁ : IsCompactPolyhedron X₁)
    (hX₂ : IsCompactPolyhedron X₂) (e₁ : PLEquiv X₁ Y₁) (e₂ : PLEquiv X₂ Y₂)
    (hagree : ∀ x (h₁ : x ∈ X₁) (h₂ : x ∈ X₂),
      (e₁.toHomeomorph ⟨x, h₁⟩ : F) = e₂.toHomeomorph ⟨x, h₂⟩)
    (hY : ∀ y ∈ Y₁ ∩ Y₂, ∃ x, ∃ h₁ : x ∈ X₁, x ∈ X₂ ∧ y = e₁.toHomeomorph ⟨x, h₁⟩) :
    ∃ e : PLEquiv (X₁ ∪ X₂) (Y₁ ∪ Y₂),
      (∀ x (h : x ∈ X₁), (e.toHomeomorph ⟨x, Or.inl h⟩ : F) = e₁.toHomeomorph ⟨x, h⟩) ∧
      ∀ x (h : x ∈ X₂), (e.toHomeomorph ⟨x, Or.inr h⟩ : F) = e₂.toHomeomorph ⟨x, h⟩ := by
  classical
  obtain ⟨f₁, -, hf₁, -, hfe₁, -⟩ := e₁.exists_maps
  obtain ⟨f₂, -, hf₂, -, hfe₂, -⟩ := e₂.exists_maps
  set f : E → F := X₁.piecewise f₁ f₂ with hf
  have hf₁' := hf₁.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hX₁.isCompact
  have hf₂' := hf₂.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hX₂.isCompact
  have hfX₁ : ∀ x (h : x ∈ X₁), f x = e₁.toHomeomorph ⟨x, h⟩ := fun x h => by
    rw [hf, Set.piecewise_eq_of_mem _ _ _ h, hfe₁ ⟨x, h⟩]
  have hfX₂ : ∀ x (h : x ∈ X₂), f x = e₂.toHomeomorph ⟨x, h⟩ := fun x h => by
    by_cases h₁ : x ∈ X₁
    · rw [hfX₁ x h₁, hagree x h₁ h]
    · rw [hf, Set.piecewise_eq_of_notMem _ _ _ h₁, hfe₂ ⟨x, h⟩]
  have hpl : TauCeti.IsPLOn f (X₁ ∪ X₂) :=
    (hf₁'.piecewise hX₁.isPolyhedron hX₂.isPolyhedron hf₂' fun x hx => by
      rw [hfe₁ ⟨x, hx.1⟩, hfe₂ ⟨x, hx.2⟩, hagree x hx.1 hx.2]).isPLOn
  have hinj₁ : ∀ x (h : x ∈ X₁) x' (h' : x' ∈ X₁), f x = f x' → x = x' := fun x h x' h' hxx => by
    rw [hfX₁ x h, hfX₁ x' h'] at hxx
    exact congrArg Subtype.val (e₁.toHomeomorph.injective (Subtype.ext hxx))
  have hinj₂ : ∀ x (h : x ∈ X₂) x' (h' : x' ∈ X₂), f x = f x' → x = x' := fun x h x' h' hxx => by
    rw [hfX₂ x h, hfX₂ x' h'] at hxx
    exact congrArg Subtype.val (e₂.toHomeomorph.injective (Subtype.ext hxx))
  have hmix : ∀ x (h : x ∈ X₁) x' (h' : x' ∈ X₂), f x = f x' → x = x' := fun x h x' h' hxx => by
    obtain ⟨z, hz₁, hz₂, hz⟩ := hY (f x) ⟨by rw [hfX₁ x h]; exact Subtype.coe_prop _,
      by rw [hxx, hfX₂ x' h']; exact Subtype.coe_prop _⟩
    rw [← hfX₁ z hz₁] at hz
    have h1 := hinj₁ x h z hz₁ hz
    have h2 := hinj₂ x' h' z hz₂ (hxx ▸ hz)
    rw [h1, h2]
  have hinj : InjOn f (X₁ ∪ X₂) := by
    rintro x (hx | hx) x' (hx' | hx') hxx
    · exact hinj₁ x hx x' hx' hxx
    · exact hmix x hx x' hx' hxx
    · exact (hmix x' hx' x hx hxx.symm).symm
    · exact hinj₂ x hx x' hx' hxx
  have himg : f '' (X₁ ∪ X₂) = Y₁ ∪ Y₂ := by
    ext y
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl (by rw [hfX₁ x hx]; exact Subtype.coe_prop _)
      · exact Or.inr (by rw [hfX₂ x hx]; exact Subtype.coe_prop _)
    · rintro (hy | hy)
      · refine ⟨_, Or.inl (e₁.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
        rw [hfX₁ _ (e₁.toHomeomorph.symm ⟨y, hy⟩).2]
        simp
      · refine ⟨_, Or.inr (e₂.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
        rw [hfX₂ _ (e₂.toHomeomorph.symm ⟨y, hy⟩).2]
        simp
  refine ⟨PLEquiv.ofInjOn' (hX₁.union hX₂) hpl hinj himg, fun x h => ?_, fun x h => ?_⟩
  · rw [PLEquiv.ofInjOn'_apply, hfX₁ x h]
  · rw [PLEquiv.ofInjOn'_apply, hfX₂ x h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The **restriction of a pair map** to the subsets, when they lie in the domain and target. -/
def PLEquiv.restrictPair {X : Set E} {Y : Set F} (e : PLEquiv X Y) {A : Set E} {B : Set F}
    (hA : A ⊆ X) (hB : B ⊆ Y) (he : e.MapsPair A B) : PLEquiv A B :=
  PLEquiv.ofInverse (Classical.choose e.exists_maps)
    (Classical.choose (Classical.choose_spec e.exists_maps))
    ((Classical.choose_spec (Classical.choose_spec e.exists_maps)).1.mono hA)
    ((Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.1.mono hB)
    (fun x hx => by
      rw [(Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.2.1 ⟨x, hA hx⟩]
      exact (he ⟨x, hA hx⟩).2 hx)
    (fun y hy => by
      rw [(Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.2.2 ⟨y, hB hy⟩]
      have := (he.symm ⟨y, hB hy⟩).2 hy
      exact this)
    (fun x hx => by
      have h1 := (Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.2.1 ⟨x, hA hx⟩
      have h2 := (Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.2.2
        (e.toHomeomorph ⟨x, hA hx⟩)
      simp only at h1
      rw [h1, h2, Homeomorph.symm_apply_apply])
    (fun y hy => by
      have h1 := (Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.2.2 ⟨y, hB hy⟩
      have h2 := (Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.2.1
        (e.toHomeomorph.symm ⟨y, hB hy⟩)
      simp only at h1
      rw [h1, h2, Homeomorph.apply_symm_apply])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem PLEquiv.restrictPair_apply {X : Set E} {Y : Set F} (e : PLEquiv X Y) {A : Set E}
    {B : Set F} (hA : A ⊆ X) (hB : B ⊆ Y) (he : e.MapsPair A B) (x : A) :
    ((e.restrictPair hA hB he).toHomeomorph x : F) = e.toHomeomorph ⟨x, hA x.2⟩ :=
  (Classical.choose_spec (Classical.choose_spec e.exists_maps)).2.2.1 ⟨x, hA x.2⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A pair map restricted to a subset `A' ⊆ A` of the first set carries it onto its image. -/
theorem PLEquiv.MapsPair.inter {X : Set E} {Y : Set F} {e : PLEquiv X Y} {A A' : Set E}
    {B B' : Set F} (h : e.MapsPair A B) (h' : e.MapsPair A' B') :
    e.MapsPair (A ∩ A') (B ∩ B') := fun x => and_congr (h x) (h' x)

/-! ### Standard pairs are ball pairs and sphere pairs -/

omit [FiniteDimensional ℝ E] in
omit [FiniteDimensional ℝ F] in
/-- The image of the model sub-ball: a standard pair is the image of the model pair. -/
theorem PLEquiv.MapsPair.eq_image {X : Set E} {Y : Set F} {e : PLEquiv X Y} {A : Set E}
    {B : Set F} (h : e.MapsPair A B) (hBY : B ⊆ Y) :
    B = {y | ∃ x : X, (x : E) ∈ A ∧ y = (e.toHomeomorph x : F)} := by
  ext y
  constructor
  · intro hy
    exact ⟨e.toHomeomorph.symm ⟨y, hBY hy⟩, (h _).1 (by simpa using hy), by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h x).2 hx

omit [FiniteDimensional ℝ E] in
/-- **Standard ball pairs are proper ball pairs.** -/
theorem IsStdBallPair.isProperBallPair {q n : ℕ} {B D : Set E} (h : IsStdBallPair q n B D) :
    IsProperBallPair q n B D := by
  obtain ⟨hnq, hDB, e, he⟩ := h
  have hsub : crossBall q ∩ coordSub q n ⊆ crossBall q := inter_subset_left
  have he' : e.MapsPair (crossBall q ∩ coordSub q n) D := fun x => by
    rw [he x]
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  let eD := e.restrictPair hsub hDB he'
  have hballD : IsPLBallE n D := (isPLBall_crossBall_inter hnq).of_plEquiv eD
  refine ⟨⟨(isPLBall_crossBall q).of_plEquiv e, hballD, hDB⟩, ?_⟩
  rw [e.plBoundary_target (isPLBall_crossBall q), eD.plBoundary_target (isPLBall_crossBall_inter hnq),
    plBoundary_crossBall, plBoundary_crossBall_inter hnq]
  ext y
  constructor
  · rintro ⟨hyD, x, hx, rfl⟩
    have hxL : (x : Fin q → ℝ) ∈ coordSub q n := (he x).1 hyD
    refine ⟨⟨x, x.2, hxL⟩, ⟨hx, hxL⟩, ?_⟩
    rw [PLEquiv.restrictPair_apply]
  · rintro ⟨x, hx, rfl⟩
    rw [PLEquiv.restrictPair_apply]
    exact ⟨(he _).2 x.2.2, ⟨x, hsub x.2⟩, hx.1, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **Standard sphere pairs are sphere pairs.** -/
theorem IsStdSpherePair.isSpherePair {q n : ℕ} {S T : Set E} (h : IsStdSpherePair q n S T) :
    IsSpherePair q n S T := by
  obtain ⟨hnq, hTS, e, he⟩ := h
  have hsub : crossSphere (q + 1) ∩ coordSub (q + 1) (n + 1) ⊆ crossSphere (q + 1) :=
    inter_subset_left
  have he' : e.MapsPair (crossSphere (q + 1) ∩ coordSub (q + 1) (n + 1)) T := fun x => by
    rw [he x]
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  exact ⟨(isPLSphere_crossSphere q).of_plEquiv e,
    (isPLSphere_crossSphere_inter hnq).of_plEquiv (e.restrictPair hsub hTS he'), hTS⟩

/-- The model pair is standard. -/
theorem isStdBallPair_model {q n : ℕ} (h : n ≤ q) :
    IsStdBallPair q n (crossBall q) (crossBall q ∩ coordSub q n) :=
  ⟨h, inter_subset_left, PLEquiv.refl _, fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩⟩

/-- The model sphere pair is standard. -/
theorem isStdSpherePair_model {q n : ℕ} (h : n ≤ q) :
    IsStdSpherePair q n (crossSphere (q + 1)) (crossSphere (q + 1) ∩ coordSub (q + 1) (n + 1)) :=
  ⟨h, inter_subset_left, PLEquiv.refl _, fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Standardness is invariant under PL homeomorphisms of pairs. -/
theorem IsStdBallPair.of_pairPLHomeomorphic {q n : ℕ} {B D : Set E} {B' D' : Set F}
    (h : IsStdBallPair q n B D) (hD' : D' ⊆ B') (h' : PairPLHomeomorphic B D B' D') :
    IsStdBallPair q n B' D' :=
  ⟨h.1, hD', h.2.2.trans h'⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Standardness is invariant under PL homeomorphisms of pairs. -/
theorem IsStdSpherePair.of_pairPLHomeomorphic {q n : ℕ} {S T : Set E} {S' T' : Set F}
    (h : IsStdSpherePair q n S T) (hT' : T' ⊆ S') (h' : PairPLHomeomorphic S T S' T') :
    IsStdSpherePair q n S' T' :=
  ⟨h.1, hT', h.2.2.trans h'⟩

/-! ### Coning (A3, A4) -/

/-- **Coning a pair map of the model sphere.** A PL homeomorphism `φ` of the model sphere
`crossSphere (m+1)` onto `S`, carrying the subsphere `coordSub (m+1) k` (`k ≥ 1`) onto `T ⊆ S`,
extends to a PL homeomorphism `Φ` of the model ball onto the cone `a * S` from a cone-injective
apex, carrying the sub-ball onto `a * T`, equal to `φ` on the sphere and sending `0` to `a`. -/
theorem exists_coneExtension_model {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m + 1) {S T : Set F}
    (hTS : T ⊆ S) (φ : PLEquiv (crossSphere (m + 1)) S)
    (hφ : φ.MapsPair (coordSub (m + 1) k) T) {a : F} (ha : IsConeInjective a S) :
    ∃ Φ : PLEquiv (crossBall (m + 1)) (coneSet a S),
      Φ.MapsPair (coordSub (m + 1) k) (coneSet a T) ∧
      (∀ y (hy : y ∈ crossSphere (m + 1)),
        (Φ.toHomeomorph ⟨y, crossSphere_subset_crossBall hy⟩ : F) = φ.toHomeomorph ⟨y, hy⟩) ∧
      (Φ.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : F) = a := by
  obtain ⟨Φ₀, hΦ₀, hpair⟩ := φ.exists_coneExtension_pair (isPLSphere_crossSphere m)
    (isConeInjective_zero_crossSphere (m + 1)) ha (T := crossSphere (m + 1) ∩ coordSub (m + 1) k)
    inter_subset_left hTS (fun y hy => by rw [hφ ⟨y, hy⟩]; exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩)
  have hX := coneSet_zero_crossSphere (q := m + 1) (Nat.succ_pos m)
  have hXL := coneSet_zero_crossSphere_coordSub hk hkm
  refine ⟨Φ₀.cast hX rfl, fun x => ?_, fun y hy => ?_, ?_⟩
  · rw [PLEquiv.cast_apply, hpair, hXL]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  · rw [PLEquiv.cast_apply]
    have hy1 : (1 : ℝ) • y + (1 - (1 : ℝ)) • (0 : Fin (m + 1) → ℝ) ∈ coneSet 0 (crossSphere (m + 1)) :=
      ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have := hΦ₀ y hy 1 ⟨zero_le_one, le_rfl⟩ hy1
    simp only [one_smul, sub_self, zero_smul, add_zero] at this hy1
    exact this
  · rw [PLEquiv.cast_apply]
    obtain ⟨y, hy⟩ := crossSphere_nonempty (q := m + 1) (Nat.succ_pos m)
    have hy0 : (0 : ℝ) • y + (1 - (0 : ℝ)) • (0 : Fin (m + 1) → ℝ) ∈ coneSet 0 (crossSphere (m + 1)) :=
      ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have := hΦ₀ y hy 0 ⟨le_rfl, zero_le_one⟩ hy0
    simp only [zero_smul, sub_zero, one_smul, zero_add] at this hy0
    exact this

/-- **Coning a map of the model sphere, sub-dimension `0`.** A PL homeomorphism `φ` of the model
sphere onto `S` extends to a PL homeomorphism `Φ` of the model ball onto the cone `a * S`, equal to
`φ` on the sphere, carrying `coordSub (m+1) 0 = {0}` onto the apex. -/
theorem exists_coneExtension_model_zero {m : ℕ} {S : Set F}
    (φ : PLEquiv (crossSphere (m + 1)) S) {a : F} (ha : IsConeInjective a S) :
    ∃ Φ : PLEquiv (crossBall (m + 1)) (coneSet a S),
      Φ.MapsPair (coordSub (m + 1) 0) {a} ∧
      (∀ y (hy : y ∈ crossSphere (m + 1)),
        (Φ.toHomeomorph ⟨y, crossSphere_subset_crossBall hy⟩ : F) = φ.toHomeomorph ⟨y, hy⟩) ∧
      (Φ.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : F) = a := by
  obtain ⟨Φ₀, hΦ₀⟩ := φ.exists_coneExtension (isPLSphere_crossSphere m)
    (isConeInjective_zero_crossSphere (m + 1)) ha
  have hX := coneSet_zero_crossSphere (q := m + 1) (Nat.succ_pos m)
  have hapex : ((Φ₀.cast hX rfl).toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : F) =
      a := by
    rw [PLEquiv.cast_apply]
    obtain ⟨y, hy⟩ := crossSphere_nonempty (q := m + 1) (Nat.succ_pos m)
    have hy0 : (0 : ℝ) • y + (1 - (0 : ℝ)) • (0 : Fin (m + 1) → ℝ) ∈
        coneSet 0 (crossSphere (m + 1)) := ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have := hΦ₀ y hy 0 ⟨le_rfl, zero_le_one⟩ hy0
    simp only [zero_smul, sub_zero, one_smul, zero_add] at this hy0
    exact this
  refine ⟨Φ₀.cast hX rfl, fun x => ?_, fun y hy => ?_, hapex⟩
  · rw [coordSub_zero, mem_singleton_iff, mem_singleton_iff]
    constructor
    · intro h
      exact congrArg Subtype.val ((Φ₀.cast hX rfl).toHomeomorph.injective
        (Subtype.ext (h.trans hapex.symm)))
    · intro h
      have : x = ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ := Subtype.ext h
      rw [this, hapex]
  · rw [PLEquiv.cast_apply]
    have hy1 : (1 : ℝ) • y + (1 - (1 : ℝ)) • (0 : Fin (m + 1) → ℝ) ∈
        coneSet 0 (crossSphere (m + 1)) := ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have := hΦ₀ y hy 1 ⟨zero_le_one, le_rfl⟩ hy1
    simp only [one_smul, sub_self, zero_smul, add_zero] at this hy1
    exact this

/-- **A3, the Alexander trick for pairs** (Zeeman Lemma 18). A PL homeomorphism `h` of the model
sphere `crossSphere (m+1)` preserving the subsphere `coordSub (m+1) k` extends to a PL
homeomorphism of the model ball preserving the sub-ball (for `k = 0`: fixing the centre). -/
theorem exists_extend_crossSphere {m k : ℕ} (hkm : k ≤ m + 1)
    (h : PLEquiv (crossSphere (m + 1)) (crossSphere (m + 1)))
    (hh : h.MapsPair (coordSub (m + 1) k) (coordSub (m + 1) k)) :
    ∃ H : PLEquiv (crossBall (m + 1)) (crossBall (m + 1)),
      H.MapsPair (coordSub (m + 1) k) (coordSub (m + 1) k) ∧
      ∀ y (hy : y ∈ crossSphere (m + 1)),
        (H.toHomeomorph ⟨y, crossSphere_subset_crossBall hy⟩ : Fin (m + 1) → ℝ) =
          h.toHomeomorph ⟨y, hy⟩ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨Φ, hΦ, hΦb, -⟩ := exists_coneExtension_model_zero h
      (isConeInjective_zero_crossSphere (m + 1))
    have hX := coneSet_zero_crossSphere (q := m + 1) (Nat.succ_pos m)
    refine ⟨Φ.cast rfl hX, fun x => ?_, fun y hy => ?_⟩
    · rw [PLEquiv.cast_apply, ← hΦ x, coordSub_zero]
    · rw [PLEquiv.cast_apply]
      exact hΦb y hy
  have hh' : h.MapsPair (coordSub (m + 1) k) (crossSphere (m + 1) ∩ coordSub (m + 1) k) :=
    fun x => by rw [← hh x]; exact ⟨fun h => h.2, fun hx => ⟨(h.toHomeomorph x).2, hx⟩⟩
  obtain ⟨Φ, hΦ, hΦb, -⟩ := exists_coneExtension_model hk hkm inter_subset_left h hh'
    (isConeInjective_zero_crossSphere (m + 1))
  have hX := coneSet_zero_crossSphere (q := m + 1) (Nat.succ_pos m)
  have hXL := coneSet_zero_crossSphere_coordSub hk hkm
  refine ⟨Φ.cast rfl hX, fun x => ?_, fun y hy => ?_⟩
  · rw [PLEquiv.cast_apply, ← hΦ x, hXL]
    exact ⟨fun h => ⟨hX.subset (Subtype.coe_prop _), h⟩, fun h => h.2⟩
  · rw [PLEquiv.cast_apply]
    exact hΦb y hy

/-- **A4, cone pairs.** The cone on a standard `(m, j)` sphere pair `(S, T)` from a cone-injective
apex is a standard `(m+1, j+1)` ball pair. -/
theorem IsStdSpherePair.isStdBallPair_coneSet {m j : ℕ} {S T : Set F}
    (h : IsStdSpherePair m j S T) {a : F} (ha : IsConeInjective a S) :
    IsStdBallPair (m + 1) (j + 1) (coneSet a S) (coneSet a T) := by
  obtain ⟨hjm, hTS, φ, hφ⟩ := h
  obtain ⟨Φ, hΦ, -, -⟩ := exists_coneExtension_model (Nat.succ_pos j) (Nat.succ_le_succ hjm) hTS
    φ hφ ha
  refine ⟨Nat.succ_le_succ hjm, ?_, Φ, hΦ⟩
  rintro _ ⟨y, hy, t, ht, rfl⟩
  exact ⟨y, hTS hy, t, ht, rfl⟩

end TopComb
