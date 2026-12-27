module

public import TopComb.SegmentDivision.PseudoDegreeZero

/-!
# Preferences without an envy-free division

If `n ≥ 2` is not a prime power, then there are preferences for the division of a segment into `n`
parts, where empty parts may be preferred, such that `n` persons with these preferences have no
envy-free division. For odd `n` the preferences can be chosen equivariant on the boundary of the
simplex for all permutations of the parts.

* `exists_extension_of_nullhomotopic`: a null-homotopic self-map of the boundary of the simplex
  extends to a map of the simplex to its boundary;
* `exists_isPseudoEquivariantOn_ne_barycenter`, `exists_isBoundaryEquivariantOn_ne_barycenter`:
  self-maps of the simplex that omit the center;
* `argmaxSet f i`: the points of the simplex where the coordinate `i` of `f` is maximal, and
  `not_hasEnvyFreeDivision_argmaxSet`;
* `exists_isSegmentPreference_not_hasEnvyFreeDivision`,
  `exists_isBoundaryEquivariantPreference_not_hasEnvyFreeDivision`: the preferences.

The results are the consequences of Theorems 4.2 and 4.3 of S. Avvakumov, R. Karasev, *Envy-free
division using mapping degree*, arXiv:1907.11183, that are described at the beginning of the
subsection on counterexamples in Section 4 of that paper.
-/

@[expose] public section

noncomputable section

open Finset Metric

namespace TopComb.SegmentDivision

open CenteredSpace FairDivision

variable {n : ℕ}

/-! ## Extension to the simplex -/

/-- A null-homotopic self-map of the boundary of the simplex extends to a map of the simplex to its
boundary. -/
theorem exists_extension_of_nullhomotopic [NeZero n] {f : C(simplexBoundary n, simplexBoundary n)}
    (hf : f.Nullhomotopic) :
    ∃ g : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn g (simplex (Fin n)) ∧
      Set.MapsTo g (simplex (Fin n)) (simplexBoundary n) ∧
      ∀ x : simplexBoundary n, g x = f x := by
  classical
  obtain ⟨z, ⟨H⟩⟩ := hf
  let s : (Fin n → ℝ) → unitInterval := fun x =>
    Set.projIcc 0 1 zero_le_one (2 * n * minCoord x)
  let g : (Fin n → ℝ) → Fin n → ℝ := fun x =>
    if h : centered x ≠ 0 then H (s x, ⟨exitPoint (centered x), exitPoint_mem h⟩) else z
  have hs : Continuous s := continuous_projIcc.comp (continuous_const.mul continuous_minCoord)
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨g, fun x hx => ContinuousAt.continuousWithinAt ?_, fun x _ => ?_, fun x => ?_⟩
  · by_cases h : centered x ≠ 0
    · have hU : IsOpen {x : Fin n → ℝ | centered x ≠ 0} :=
        isOpen_ne.preimage continuous_centered
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun y : {x : Fin n → ℝ | centered x ≠ 0} =>
          (⟨exitPoint (centered y.1), exitPoint_mem y.2⟩ : simplexBoundary n) :=
        Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y =>
          (continuousAt_exitPoint y.2).comp
            (continuous_centered.comp continuous_subtype_val).continuousAt) _
      refine (continuous_subtype_val.comp (H.continuous.comp
        ((hs.comp continuous_subtype_val).prodMk hc))).congr fun y => ?_
      have hy : centered y.1 ≠ 0 := y.2
      change _ = g y.1
      simp only [g, dite_eq_left hy]
      rfl
    · push Not at h
      have hxb : x = barycenter (Fin n) := (centered_eq_zero_iff hx).1 h
      have hmin : minCoord x = (n : ℝ)⁻¹ := by
        obtain ⟨i, hi⟩ := exists_eq_minCoord x
        rw [← hi, hxb]
        simp [barycenter]
      have hev : ∀ᶠ y in nhds x, 1 ≤ 2 * n * minCoord y := by
        refine ((continuous_const.mul continuous_minCoord).continuousAt.eventually
          (lt_mem_nhds ?_)).mono fun y hy => le_of_lt hy
        change 1 < 2 * (n : ℝ) * minCoord x
        rw [hmin, mul_assoc, mul_inv_cancel₀ hn.ne']
        norm_num
      have hg : g =ᶠ[nhds x] fun _ => (z : Fin n → ℝ) := by
        filter_upwards [hev] with y hy
        by_cases hy₀ : centered y ≠ 0
        · have h₁ : s y = 1 := Set.projIcc_of_right_le _ hy
          simp only [g, dite_eq_left hy₀, h₁]
          exact congrArg Subtype.val (H.apply_one _)
        · exact dite_eq_right hy₀
      exact continuousAt_const.congr hg.symm
  · by_cases h : centered x ≠ 0
    · simp only [g, dite_eq_left h]
      exact Subtype.coe_prop _
    · simp only [g, dite_eq_right h]
      exact z.2
  · have h : centered x.1 ≠ 0 := centered_ne_zero x.2
    have hmin : minCoord x.1 = 0 := by
      apply le_antisymm
      · obtain ⟨i, hi⟩ := x.2.2
        exact hi ▸ minCoord_le x.1 i
      · obtain ⟨i, hi⟩ := exists_eq_minCoord x.1
        exact hi ▸ x.2.1.1 i
    have h₁ : s x.1 = 0 := Set.projIcc_of_le_left _ (by rw [hmin, mul_zero])
    have h₂ : (⟨exitPoint (centered x.1), exitPoint_mem h⟩ : simplexBoundary n) = x :=
      Subtype.ext (exitPoint_centered x.2)
    simp only [g, dite_eq_left h, h₁, h₂]
    exact congrArg Subtype.val (H.apply_zero _)

/-- The relations of pseudo-equivariance concern only the boundary of the simplex: for a point
without zero coordinates they are required only for the identity permutation. -/
theorem isPseudoEquivariantOn_simplex_of_boundary {g : (Fin n → ℝ) → Fin n → ℝ}
    (hg : IsPseudoEquivariantOn g (simplexBoundary n)) :
    IsPseudoEquivariantOn g (simplex (Fin n)) := by
  intro π x hx hπ
  by_cases h : ∃ i, x i = 0
  · exact hg π x ⟨hx, h⟩ hπ
  · push Not at h
    have h₁ : π = 1 := perm_eq_one_of_strictMono fun i j hij => hπ (h i) (h j) hij
    subst h₁
    rfl

/-- **Pseudo-equivariant maps that omit the center.** If `n ≥ 2` is not a prime power, then there is
a continuous pseudo-equivariant self-map of the simplex `Δ^{n-1}` that does not take the center as a
value (Theorem 4.3 of arXiv:1907.11183 and the extension described before it). -/
theorem exists_isPseudoEquivariantOn_ne_barycenter (hn : 2 ≤ n) (hnp : ¬ IsPrimePow n) :
    ∃ f : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn f (simplex (Fin n)) ∧
      Set.MapsTo f (simplex (Fin n)) (simplex (Fin n)) ∧
      IsPseudoEquivariantOn f (simplex (Fin n)) ∧
      ∀ x ∈ simplex (Fin n), f x ≠ barycenter (Fin n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hf, h⟩ := exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map hn hnp
  obtain ⟨g, hg, hmaps, hgf⟩ := exists_extension_of_nullhomotopic hf
  refine ⟨g, hg, fun x hx => (hmaps hx).1, isPseudoEquivariantOn_simplex_of_boundary ?_,
    fun x hx hxb => barycenter_notMem_simplexBoundary (hxb ▸ hmaps hx)⟩
  intro π x hx hπ
  have hx' := permute_mem_simplexBoundary π hx
  exact (hgf ⟨_, hx'⟩).trans ((h π ⟨x, hx⟩ hx' hπ).trans
    (congrArg (fun y : Fin n → ℝ => y ∘ π.symm) (hgf ⟨x, hx⟩).symm))

/-- **Maps that are equivariant on the boundary and omit the center.** If `n ≥ 2` is odd and not a
prime power, then there is a continuous self-map of the simplex `Δ^{n-1}` that is equivariant on the
boundary for all permutations of the coordinates and does not take the center as a value (Theorem
4.2 of arXiv:1907.11183 and the extension described before it). -/
theorem exists_isBoundaryEquivariantOn_ne_barycenter (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ f : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn f (simplex (Fin n)) ∧
      Set.MapsTo f (simplex (Fin n)) (simplex (Fin n)) ∧
      IsBoundaryEquivariantOn f (simplex (Fin n)) ∧
      ∀ x ∈ simplex (Fin n), f x ≠ barycenter (Fin n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hf, h⟩ := exists_nullhomotopic_equivariant_simplexBoundary_map hn hodd hnp
  obtain ⟨g, hg, hmaps, hgf⟩ := exists_extension_of_nullhomotopic hf
  refine ⟨g, hg, fun x hx => (hmaps hx).1, fun π x hx hx₀ => ?_,
    fun x hx hxb => barycenter_notMem_simplexBoundary (hxb ▸ hmaps hx)⟩
  have hx' := permute_mem_simplexBoundary π ⟨hx, hx₀⟩
  exact (hgf ⟨_, hx'⟩).trans ((h π ⟨x, hx, hx₀⟩ hx').trans
    (congrArg (fun y : Fin n → ℝ => y ∘ π.symm) (hgf ⟨x, hx, hx₀⟩).symm))

/-! ## Preferences -/

/-- The points of the simplex where the coordinate `i` of the map `f` is maximal. -/
def argmaxSet (f : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | x ∈ simplex (Fin n) ∧ ∀ j, f x j ≤ f x i}

theorem isClosed_argmaxSet {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ContinuousOn f (simplex (Fin n)))
    (i : Fin n) : IsClosed (argmaxSet f i) := by
  have h : IsClosed {y : Fin n → ℝ | ∀ j, y j ≤ y i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j) (continuous_apply i)
  exact hf.preimage_isClosed_of_isClosed (closed_simplex _) h

theorem exists_mem_argmaxSet [NeZero n] (f : (Fin n → ℝ) → Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ simplex (Fin n)) : ∃ i, x ∈ argmaxSet f i := by
  obtain ⟨i, hi⟩ := Finite.exists_max (f x)
  exact ⟨i, hx, hi⟩

theorem comp_symm_mem_argmaxSet {f : (Fin n → ℝ) → Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    {x : Fin n → ℝ} (h : f (x ∘ π.symm) = f x ∘ π.symm) {i : Fin n} (hx : x ∈ argmaxSet f i) :
    x ∘ π.symm ∈ argmaxSet f (π i) := by
  refine ⟨permute_mem_simplex π hx.1, fun j => ?_⟩
  rw [h]
  simpa using hx.2 (π.symm j)

/-- If a self-map of the simplex omits the center, then persons with the preferences `argmaxSet f`
have no envy-free division. -/
theorem not_hasEnvyFreeDivision_argmaxSet {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : Set.MapsTo f (simplex (Fin n)) (simplex (Fin n)))
    (h : ∀ x ∈ simplex (Fin n), f x ≠ barycenter (Fin n)) :
    ¬ HasEnvyFreeDivision fun _ : Fin n => argmaxSet f := by
  rintro ⟨x, hx, σ, hσ⟩
  refine h x hx (funext fun i => ?_)
  have h₁ (j : Fin n) : f x j = f x i := by
    refine le_antisymm ?_ ?_
    · simpa using (hσ (σ.symm i)).2 j
    · simpa using (hσ (σ.symm j)).2 i
  have h₂ := (hf hx).2
  simp only [h₁, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  simp only [barycenter, Fintype.card_fin]
  exact eq_inv_of_mul_eq_one_right h₂

/-- **Preferences without an envy-free division.** If `n ≥ 2` is not a prime power, then there are
closed preference sets for the division of a segment into `n` parts, where empty parts may be
preferred, such that `n` persons with these preferences have no envy-free division. This is the
consequence of Theorem 4.3 of S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*,
arXiv:1907.11183, that is described in Section 4 of that paper. -/
theorem exists_isSegmentPreference_not_hasEnvyFreeDivision (hn : 2 ≤ n) (hnp : ¬ IsPrimePow n) :
    ∃ A : Fin n → Set (Fin n → ℝ), IsSegmentPreference A ∧
      ¬ HasEnvyFreeDivision fun _ : Fin n => A := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hc, hmaps, hf, h⟩ := exists_isPseudoEquivariantOn_ne_barycenter hn hnp
  exact ⟨argmaxSet f, ⟨isClosed_argmaxSet hc, fun x hx => exists_mem_argmaxSet f hx,
    fun π x hx hπ i hi => comp_symm_mem_argmaxSet (hf π x hx hπ) hi⟩,
    not_hasEnvyFreeDivision_argmaxSet hmaps h⟩

/-- **Preferences that are equivariant on the boundary, without an envy-free division.** If `n ≥ 2`
is odd and not a prime power, then there are closed preference sets that are equivariant on the
boundary of the simplex for all permutations of the parts, such that `n` persons with these
preferences have no envy-free division. This is the consequence of Theorem 4.2 of S. Avvakumov, R.
Karasev, *Envy-free division using mapping degree*, arXiv:1907.11183. -/
theorem exists_isBoundaryEquivariantPreference_not_hasEnvyFreeDivision (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ A : Fin n → Set (Fin n → ℝ), IsBoundaryEquivariantPreference A ∧
      ¬ HasEnvyFreeDivision fun _ : Fin n => A := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hc, hmaps, hf, h⟩ := exists_isBoundaryEquivariantOn_ne_barycenter hn hodd hnp
  exact ⟨argmaxSet f, ⟨isClosed_argmaxSet hc, fun x hx => exists_mem_argmaxSet f hx,
    fun π x hx hπ i hi => comp_symm_mem_argmaxSet (hf π x hx hπ) hi⟩,
    not_hasEnvyFreeDivision_argmaxSet hmaps h⟩

end TopComb.SegmentDivision
