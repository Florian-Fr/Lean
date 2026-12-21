module

public import TopComb.Unknot.Lemma19
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.BallComplement
public import TopComb.PLMfd.BallAlexander

@[expose] public section

/-!
# Gluing two PL balls along a common face

* `plBoundary_halfCrossBall`: the boundary of the half cross-polytope `crossBall ∩ {x₀ ≥ 0}` is
  the equatorial disc together with the upper hemisphere.
* `exists_halfChart`: a PL `(m+2)`-ball `B` with an `(m+1)`-ball `F` in its boundary is PL
  homeomorphic to the half cross-polytope by a map that is a given PL homeomorphism of the
  equatorial disc onto `F` and carries the hemisphere onto `cl (∂B ∖ F)` (`BallComplementStmt`
  and Alexander's extension of boundary homeomorphisms).
* `IsPLBallE.union_of_face`: **two PL `(m+2)`-balls meeting in a common `(m+1)`-ball face of
  their boundaries form a PL `(m+2)`-ball**, whose boundary is the union of the closures of the
  two boundaries minus the face.

Used for Weber's ball `J = E ∪ κ ((Δ * B) × [0, η])` of Lemma 5 (W4 of row 77).
-/

noncomputable section

open Set Metric

namespace TopComb

/-! ### The half cross-polytopes -/

section Model

variable {q : ℕ}

/-- The lower half cross-polytope `crossBall (q+1) ∩ {x₀ ≤ 0}`. -/
def halfCrossBallNeg (q : ℕ) : Set (Fin (q + 1) → ℝ) :=
  crossBall (q + 1) ∩ {x | x 0 ≤ 0}

/-- The reflection `x₀ ↦ -x₀`. -/
def reflectZero (q : ℕ) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin (q + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun i => if i = 0 then -LinearMap.proj i else LinearMap.proj i)

theorem reflectZero_apply (x : Fin (q + 1) → ℝ) (i : Fin (q + 1)) :
    reflectZero q x i = if i = 0 then -x i else x i := by
  simp only [reflectZero, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs <;> simp

theorem reflectZero_apply_zero (x : Fin (q + 1) → ℝ) : reflectZero q x 0 = -x 0 := by
  simp [reflectZero_apply]

theorem reflectZero_reflectZero (x : Fin (q + 1) → ℝ) : reflectZero q (reflectZero q x) = x := by
  funext i; simp only [reflectZero_apply]; split_ifs <;> simp

theorem l1Norm_reflectZero (x : Fin (q + 1) → ℝ) : l1Norm (reflectZero q x) = l1Norm x := by
  simp only [l1Norm, reflectZero_apply]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem reflectZero_eq_of_zero {x : Fin (q + 1) → ℝ} (hx : x 0 = 0) : reflectZero q x = x := by
  funext i; rw [reflectZero_apply]; split_ifs with h
  · subst h; rw [hx, neg_zero]
  · rfl

theorem mem_halfCrossBallNeg_reflect {x : Fin (q + 1) → ℝ} :
    reflectZero q x ∈ halfCrossBallNeg q ↔ x ∈ halfCrossBall q := by
  show (l1Norm (reflectZero q x) ≤ 1 ∧ reflectZero q x 0 ≤ 0) ↔ (l1Norm x ≤ 1 ∧ 0 ≤ x 0)
  rw [l1Norm_reflectZero, reflectZero_apply_zero, neg_nonpos]

theorem mem_hemisphere_reflect {x : Fin (q + 1) → ℝ} :
    reflectZero q x ∈ hemisphere q (-1) ↔ x ∈ hemisphere q 1 := by
  show (l1Norm (reflectZero q x) = 1 ∧ 0 ≤ -1 * reflectZero q x 0) ↔
    (l1Norm x = 1 ∧ 0 ≤ 1 * x 0)
  rw [l1Norm_reflectZero, reflectZero_apply_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem equatorDisc_subset_half : equatorDisc q ⊆ halfCrossBall q := fun _ hx =>
  ⟨hx.1, le_of_eq hx.2.symm⟩

theorem hemisphere_subset_half : hemisphere q 1 ⊆ halfCrossBall q := fun x hx =>
  ⟨le_of_eq hx.1, by have : 0 ≤ 1 * x 0 := hx.2; show 0 ≤ x 0; linarith⟩

theorem isPLBall_halfCrossBall : IsPLBallE (q + 1) (halfCrossBall q) := by
  obtain ⟨e, -⟩ := exists_plEquiv_crossBall_half q
  exact (isPLBall_crossBall (q + 1)).of_plEquiv e

theorem isClosed_halfCrossBall : IsClosed (halfCrossBall q) :=
  (isClosed_crossBall (q + 1)).inter (isClosed_le continuous_const (continuous_apply 0))

theorem interior_halfCrossBall :
    interior (halfCrossBall q) = {x | l1Norm x < 1 ∧ 0 < x 0} := by
  rw [halfCrossBall, interior_inter, interior_crossBall]
  have h0 : interior {x : Fin (q + 1) → ℝ | 0 ≤ x 0} = {x | 0 < x 0} := by
    apply Subset.antisymm
    · intro x hx
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
      obtain ⟨ε, hε, hball⟩ := hx
      by_contra hlt
      have hx0 : x 0 ≤ 0 := not_lt.1 hlt
      have hmem : x - (ε / 2) • Pi.single 0 1 ∈ ball x ε := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), Pi.norm_single, norm_one, mul_one]
        linarith
      have := hball hmem
      simp only [mem_ofPred_eq, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at this
      linarith
    · exact interior_maximal (fun x (hx : 0 < x 0) => hx.le)
        (isOpen_lt continuous_const (continuous_apply 0))
  rw [h0]
  rfl

/-- **The boundary of the half cross-polytope** is the equatorial disc and the upper hemisphere. -/
theorem plBoundary_halfCrossBall :
    plBoundary (q + 1) (halfCrossBall q) = equatorDisc q ∪ hemisphere q 1 := by
  rw [plBoundary_eq_frontier isPLBall_halfCrossBall isClosed_halfCrossBall, frontier,
    isClosed_halfCrossBall.closure_eq, interior_halfCrossBall]
  ext x
  simp only [halfCrossBall, equatorDisc, hemisphere, crossSphere, crossBall, mem_sdiff,
    mem_inter_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt, one_mul, l1Norm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact Or.inr ⟨le_antisymm h1 h3, h2⟩
    · exact Or.inl ⟨h1, le_antisymm h3 h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, h2.ge⟩, Or.inr h2.le⟩
    · exact ⟨⟨h1.le, h2⟩, Or.inl h1.ge⟩

/-- The boundary of the equatorial disc is the equator. -/
theorem plBoundary_equatorDisc :
    plBoundary q (equatorDisc q) = equator q := by
  rw [(plEquivEquatorDisc q).plBoundary_target (isPLBall_crossBall q), plBoundary_crossBall]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [plEquivEquatorDisc_apply]
    exact ⟨by show l1Norm _ = 1; rw [l1Norm_consZero]; exact hx,
      consZero_apply_zero (x : Fin q → ℝ)⟩
  · intro hy
    have hyD : y ∈ equatorDisc q := ⟨le_of_eq hy.1, hy.2⟩
    refine ⟨(plEquivEquatorDisc q).toHomeomorph.symm ⟨y, hyD⟩, ?_, by simp⟩
    have h1 := ((plEquivEquatorDisc q).toHomeomorph.apply_symm_apply ⟨y, hyD⟩)
    have h2 : consZero q ((plEquivEquatorDisc q).toHomeomorph.symm ⟨y, hyD⟩) = y := by
      rw [← plEquivEquatorDisc_apply, h1]
    show l1Norm _ = 1
    rw [← l1Norm_consZero, h2]
    exact hy.1

theorem equator_subset_equatorDisc : equator q ⊆ equatorDisc q := fun _ hx =>
  ⟨le_of_eq hx.1, hx.2⟩

theorem equatorDisc_inter_hemisphere : equatorDisc q ∩ hemisphere q 1 = equator q := by
  ext x
  exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨equator_subset_equatorDisc h, equator_subset_hemisphere 1 h⟩⟩

end Model

/-! ### Charts of balls with a face -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A ball with a face in its boundary is a half cross-polytope**: for a PL `(m+2)`-ball `B`, a
PL `(m+1)`-ball `F ⊆ ∂B` and a PL homeomorphism `φ` of the equatorial disc onto `F`, some PL
homeomorphism of the half cross-polytope onto `B` extends `φ` and carries the upper hemisphere
onto `cl (∂B ∖ F)`. -/
theorem exists_halfChart {m : ℕ} {B F : Set E} (hB : IsPLBallE (m + 2) B)
    (hF : IsPLBallE (m + 1) F) (hFB : F ⊆ plBoundary (m + 2) B)
    (φ : PLEquiv (equatorDisc (m + 1)) F) :
    ∃ e : PLEquiv (halfCrossBall (m + 1)) B,
      (∀ x (hx : x ∈ equatorDisc (m + 1)),
        (e.toHomeomorph ⟨x, equatorDisc_subset_half hx⟩ : E) = φ.toHomeomorph ⟨x, hx⟩) ∧
      e.MapsPair (hemisphere (m + 1) 1) (closure (plBoundary (m + 2) B \ F)) := by
  classical
  have hS := hB.isPLSphere_plBoundary
  obtain ⟨hF', hbF', hIF'⟩ := UKCollar.ballComplementStmt (m + 1) E _ F hS hF hFB
  set F' := closure (plBoundary (m + 2) B \ F) with hF'_def
  have hD := (isPLBall_crossBall (m + 1)).of_plEquiv (plEquivEquatorDisc (m + 1))
  -- `φ` on the boundaries
  have hφb : φ.MapsPair (plBoundary (m + 1) (equatorDisc (m + 1))) (plBoundary (m + 1) F) :=
    fun x => φ.image_plBoundary hD x
  let ψ₀ := (φ.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _) hφb).cast
    (by rw [plBoundary_equatorDisc, ← Lemma19.plBoundary_hemisphere (m := m) (s := 1) (by norm_num)])
    hbF'.symm
  obtain ⟨ψ, hψ⟩ := PLEquiv.exists_extend_plBoundary (Lemma19.isPLBall_hemisphere (m := m) (s := 1)
    (by norm_num)) hF' ψ₀
  have hψφ : ∀ x (h₁ : x ∈ equatorDisc (m + 1)) (h₂ : x ∈ hemisphere (m + 1) 1),
      (φ.toHomeomorph ⟨x, h₁⟩ : E) = ψ.toHomeomorph ⟨x, h₂⟩ := by
    intro x h₁ h₂
    have hxe : x ∈ equator (m + 1) := equatorDisc_inter_hemisphere.subset ⟨h₁, h₂⟩
    have hxb : x ∈ plBoundary (m + 1) (hemisphere (m + 1) 1) := by
      rw [Lemma19.plBoundary_hemisphere (by norm_num)]; exact hxe
    rw [hψ x hxb, PLEquiv.cast_apply, PLEquiv.restrictPair_apply]
  have hYu : ∀ y ∈ F ∩ F', ∃ x, ∃ h₁ : x ∈ equatorDisc (m + 1),
      x ∈ hemisphere (m + 1) 1 ∧ y = φ.toHomeomorph ⟨x, h₁⟩ := by
    rintro y ⟨hyF, hyF'⟩
    have hyb : y ∈ plBoundary (m + 1) F := hIF' ▸ ⟨hyF', hyF⟩
    set x := φ.toHomeomorph.symm ⟨y, hyF⟩
    have hxb : (x : Fin (m + 2) → ℝ) ∈ plBoundary (m + 1) (equatorDisc (m + 1)) := by
      rw [← φ.image_plBoundary hD x]; simpa [x] using hyb
    rw [plBoundary_equatorDisc] at hxb
    exact ⟨x, x.2, equator_subset_hemisphere 1 hxb, by simp [x]⟩
  obtain ⟨u, hu₁, hu₂⟩ := PLEquiv.exists_union hD.isCompactPolyhedron'
    (Lemma19.isCompactPolyhedron_hemisphere (m := m) (s := 1) (by norm_num)) φ ψ hψφ hYu
  have hFF' : F ∪ F' = plBoundary (m + 2) B := by
    apply Subset.antisymm (union_subset hFB ?_)
    · intro y hy
      by_cases hyF : y ∈ F
      · exact Or.inl hyF
      · exact Or.inr (subset_closure ⟨hy, hyF⟩)
    · exact closure_minimal sdiff_subset hS.isPLManifold.1.isCompact.isClosed
  let u' := u.cast plBoundary_halfCrossBall.symm hFF'
  obtain ⟨e, he⟩ := PLEquiv.exists_extend_plBoundary (m := m + 1) isPLBall_halfCrossBall hB u'
  have heu : ∀ x (hx : x ∈ plBoundary (m + 2) (halfCrossBall (m + 1))),
      (e.toHomeomorph ⟨x, plBoundary_subset _ _ hx⟩ : E) =
        u.toHomeomorph ⟨x, plBoundary_halfCrossBall ▸ hx⟩ := fun x hx => by
    rw [he x hx, PLEquiv.cast_apply]
  refine ⟨e, fun x hx => ?_, fun ⟨x, hxH⟩ => ?_⟩
  · have hxb : x ∈ plBoundary (m + 2) (halfCrossBall (m + 1)) := by
      rw [plBoundary_halfCrossBall]; exact Or.inl hx
    rw [heu x hxb]
    exact (hu₁ x hx)
  · constructor
    · intro hx
      have hb : (e.toHomeomorph ⟨x, hxH⟩ : E) ∈ plBoundary (m + 2) B :=
        closure_minimal sdiff_subset hS.isPLManifold.1.isCompact.isClosed hx
      have hxb := (e.image_plBoundary isPLBall_halfCrossBall ⟨x, hxH⟩).1 hb
      have hxb' := hxb
      rw [plBoundary_halfCrossBall] at hxb'
      rcases hxb' with hD₀ | hH
      · have h1 : (e.toHomeomorph ⟨x, hxH⟩ : E) = φ.toHomeomorph ⟨x, hD₀⟩ :=
          (heu x hxb).trans (hu₁ x hD₀)
        have hyb : (e.toHomeomorph ⟨x, hxH⟩ : E) ∈ plBoundary (m + 1) F :=
          hIF' ▸ ⟨hx, h1 ▸ (φ.toHomeomorph ⟨x, hD₀⟩).2⟩
        rw [h1, φ.image_plBoundary hD, plBoundary_equatorDisc] at hyb
        exact equator_subset_hemisphere 1 hyb
      · exact hH
    · intro hx
      have hxb : x ∈ plBoundary (m + 2) (halfCrossBall (m + 1)) := by
        rw [plBoundary_halfCrossBall]; exact Or.inr hx
      have h2 : (e.toHomeomorph ⟨x, hxH⟩ : E) = ψ.toHomeomorph ⟨x, hx⟩ :=
        (heu x hxb).trans (hu₂ x hx)
      rw [h2]
      exact (ψ.toHomeomorph ⟨x, hx⟩).2

/-- **Gluing two PL balls along a common face.** Two PL `(m+2)`-balls `B₁`, `B₂` meeting in a
PL `(m+1)`-ball `F` that lies in both boundaries form a PL `(m+2)`-ball, whose boundary is
`cl (∂B₁ ∖ F) ∪ cl (∂B₂ ∖ F)`. -/
theorem IsPLBallE.union_of_face {m : ℕ} {B₁ B₂ F : Set E} (h₁ : IsPLBallE (m + 2) B₁)
    (h₂ : IsPLBallE (m + 2) B₂) (hF : IsPLBallE (m + 1) F) (hI : B₁ ∩ B₂ = F)
    (hF₁ : F ⊆ plBoundary (m + 2) B₁) (hF₂ : F ⊆ plBoundary (m + 2) B₂) :
    IsPLBallE (m + 2) (B₁ ∪ B₂) ∧
      plBoundary (m + 2) (B₁ ∪ B₂) =
        closure (plBoundary (m + 2) B₁ \ F) ∪ closure (plBoundary (m + 2) B₂ \ F) := by
  classical
  obtain ⟨eF, -⟩ := exists_crossChart hF
  let φ : PLEquiv (equatorDisc (m + 1)) F := (plEquivEquatorDisc (m + 1)).symm.trans eF
  obtain ⟨e₁, he₁φ, he₁H⟩ := exists_halfChart h₁ hF hF₁ φ
  obtain ⟨e₂', he₂φ, he₂H⟩ := exists_halfChart h₂ hF hF₂ φ
  have hHp : IsCompactPolyhedron (halfCrossBall (m + 1)) :=
    isPLBall_halfCrossBall.isCompactPolyhedron'
  have hRim : reflectZero (m + 1) '' halfCrossBall (m + 1) = halfCrossBallNeg (m + 1) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mem_halfCrossBallNeg_reflect.2 hx
    · intro hy
      refine ⟨reflectZero (m + 1) y, ?_, reflectZero_reflectZero y⟩
      rw [← mem_halfCrossBallNeg_reflect, reflectZero_reflectZero]; exact hy
  have hRpl : TauCeti.IsPLOn (reflectZero (m + 1) : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
      (halfCrossBall (m + 1)) :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (reflectZero (m + 1)).toContinuousAffineMap _).isPLOn
  let R : PLEquiv (halfCrossBall (m + 1)) (halfCrossBallNeg (m + 1)) :=
    PLEquiv.ofInjOn' hHp hRpl
      (fun x _ y _ h => by
        have := congrArg (reflectZero (m + 1)) h
        rwa [reflectZero_reflectZero, reflectZero_reflectZero] at this) hRim
  have hR : ∀ x : halfCrossBall (m + 1), (R.toHomeomorph x : Fin (m + 2) → ℝ) =
      reflectZero (m + 1) x := fun x => PLEquiv.ofInjOn'_apply _ _ _ _ _
  have hNp : IsCompactPolyhedron (halfCrossBallNeg (m + 1)) := R.isCompactPolyhedron hHp
  let e₂ := R.symm.trans e₂'
  have hRs : ∀ x : halfCrossBallNeg (m + 1), (R.toHomeomorph.symm x : Fin (m + 2) → ℝ) =
      reflectZero (m + 1) x := fun x => by
    have h := hR (R.toHomeomorph.symm x)
    rw [Homeomorph.apply_symm_apply] at h
    rw [← reflectZero_reflectZero (R.toHomeomorph.symm x : Fin (m + 2) → ℝ), ← h]
  have he₂ : ∀ x (hx : x ∈ halfCrossBallNeg (m + 1)), (e₂.toHomeomorph ⟨x, hx⟩ : E) =
      e₂'.toHomeomorph ⟨reflectZero (m + 1) x,
        mem_halfCrossBallNeg_reflect.1 (by rw [reflectZero_reflectZero]; exact hx)⟩ := by
    intro x hx
    show (e₂'.toHomeomorph (R.toHomeomorph.symm ⟨x, hx⟩) : E) = _
    congr 2
    exact Subtype.ext (hRs ⟨x, hx⟩)
  obtain ⟨u, hu₁, hu₂⟩ := PLEquiv.exists_union hHp hNp e₁ e₂ (fun x h₁ h₂ => by
      have hx0 : x 0 = 0 := le_antisymm h₂.2 h₁.2
      have hxD : x ∈ equatorDisc (m + 1) := ⟨h₁.1, hx0⟩
      rw [he₁φ x hxD, he₂ x h₂]
      have hrx : reflectZero (m + 1) x = x := reflectZero_eq_of_zero hx0
      have := he₂φ x hxD
      rw [← this]
      congr 2
      exact Subtype.ext hrx.symm)
    (fun y hy => by
      rw [hI] at hy
      set x := φ.toHomeomorph.symm ⟨y, hy⟩
      have hx0 : (x : Fin (m + 2) → ℝ) 0 = 0 := x.2.2
      refine ⟨x, equatorDisc_subset_half x.2, ⟨x.2.1, le_of_eq hx0⟩, ?_⟩
      rw [he₁φ x x.2]
      simp [x])
  have hU : halfCrossBall (m + 1) ∪ halfCrossBallNeg (m + 1) = crossBall (m + 2) := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      rcases le_total 0 (x 0) with h0 | h0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h0⟩
  let e := u.cast hU rfl
  have he : ∀ x : crossBall (m + 2), ∀ hx : (x : Fin (m + 2) → ℝ) ∈
      halfCrossBall (m + 1) ∪ halfCrossBallNeg (m + 1),
      (e.toHomeomorph x : E) = u.toHomeomorph ⟨x, hx⟩ := fun x _ => PLEquiv.cast_apply _ _ _ _
  have hball : IsPLBallE (m + 2) (B₁ ∪ B₂) := (isPLBall_crossBall (m + 2)).of_plEquiv e
  refine ⟨hball, ?_⟩
  rw [e.plBoundary_target (isPLBall_crossBall (m + 2)), plBoundary_crossBall]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases le_total 0 ((x : Fin (m + 2) → ℝ) 0) with h0 | h0
    · have hxH : (x : Fin (m + 2) → ℝ) ∈ halfCrossBall (m + 1) := ⟨x.2, h0⟩
      rw [he x (Or.inl hxH), hu₁ x hxH]
      exact Or.inl ((he₁H ⟨x, hxH⟩).2 ⟨hx, by show 0 ≤ 1 * (x : Fin (m + 2) → ℝ) 0; linarith⟩)
    · have hxN : (x : Fin (m + 2) → ℝ) ∈ halfCrossBallNeg (m + 1) := ⟨x.2, h0⟩
      rw [he x (Or.inr hxN), hu₂ x hxN, he₂ x hxN]
      refine Or.inr ((he₂H _).2 ?_)
      rw [← mem_hemisphere_reflect, reflectZero_reflectZero]
      exact ⟨hx, by show 0 ≤ -1 * (x : Fin (m + 2) → ℝ) 0; linarith⟩
  · rintro (hy | hy)
    · have hyB : y ∈ B₁ := plBoundary_subset _ _
        (closure_minimal sdiff_subset h₁.isPLSphere_plBoundary.isPLManifold.1.isCompact.isClosed hy)
      set x := e₁.toHomeomorph.symm ⟨y, hyB⟩
      have hxH : (x : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1 :=
        (he₁H x).1 (by simpa [x] using hy)
      refine ⟨⟨x, x.2.1⟩, hxH.1, ?_⟩
      rw [he _ (Or.inl x.2), hu₁ x x.2]
      simp [x]
    · have hyB : y ∈ B₂ := plBoundary_subset _ _
        (closure_minimal sdiff_subset h₂.isPLSphere_plBoundary.isPLManifold.1.isCompact.isClosed hy)
      set x' := e₂'.toHomeomorph.symm ⟨y, hyB⟩
      have hx'H : (x' : Fin (m + 2) → ℝ) ∈ hemisphere (m + 1) 1 :=
        (he₂H x').1 (by simpa [x'] using hy)
      set x := reflectZero (m + 1) (x' : Fin (m + 2) → ℝ)
      have hxN : x ∈ halfCrossBallNeg (m + 1) := mem_halfCrossBallNeg_reflect.2 x'.2
      have hxS : x ∈ crossSphere (m + 2) := (mem_hemisphere_reflect.2 hx'H).1
      refine ⟨⟨x, hxN.1⟩, hxS, ?_⟩
      rw [he _ (Or.inr hxN), hu₂ x hxN, he₂ x hxN]
      have hxx : (⟨reflectZero (m + 1) x, mem_halfCrossBallNeg_reflect.1
          (by rw [reflectZero_reflectZero]; exact hxN)⟩ : halfCrossBall (m + 1)) = x' :=
        Subtype.ext (reflectZero_reflectZero _)
      rw [hxx]
      simp [x']

end Glue

end TopComb
