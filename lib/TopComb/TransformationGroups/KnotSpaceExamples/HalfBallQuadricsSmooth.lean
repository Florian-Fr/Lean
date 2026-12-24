module

public import TopComb.TransformationGroups.KnotSpaceExamples.HalfBallQuadrics
public import TopComb.TransformationGroups.PlumbingOneTangent
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Local smoothness of the affine quadrics over a half ball

Let `{f(z₀) + z₁² + ⋯ + zₙ² = 0, ‖z‖² ≤ b(z₀)}` be an `O(n)`-space over the half ball as in
`TopComb.IsDiskRegion`. If `f` has finitely many zeros in the region and is injective near each of
them, then the space is locally smooth; its fixed points correspond to the zeros of `f`, and its
boundary `{‖z‖² = b(z₀)}` is `Σ_δ^{2n-1}`, where `±δ` is the winding number of `f` on the boundary
of the region (`TopComb.IsDiskRegion.exists_spaceOver`).

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 286.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Metric Module TauCeti

namespace TopComb

open AlexanderDuality BoundaryCollar HalfBall

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- **A coordinate given by an injective function**: near an interior zero `y₀` of a map
`g : D² → ℂ` which is injective near `y₀` there is a coordinate `ζ` with `g = c ζ`, `c > 0`. -/
theorem exists_disk_coordinate {g : C(closedBall (0 : ℂ) 1, ℂ)} {y₀ : closedBall (0 : ℂ) 1}
    (hy : ‖(y₀ : ℂ)‖ < 1) (h₀ : g y₀ = 0) {U : Set (closedBall (0 : ℂ) 1)} (hU : U ∈ 𝓝 y₀)
    (hinj : InjOn g U) : ∃ E : C(ℂ, closedBall (0 : ℂ) 1), Injective E ∧ E 0 = y₀ ∧
      (∀ ζ, ‖(E ζ : ℂ)‖ < 1) ∧ ∀ ζ, ∃ c : ℝ, 0 < c ∧ g (E ζ) = c * ζ := by
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1 hU
  let r := min r₁ (1 - ‖(y₀ : ℂ)‖)
  have hr : 0 < r := lt_min hr₁ (sub_pos.2 hy)
  let χ := OpenPartialHomeomorph.univBall (y₀ : ℂ) r
  have hχ (w) : χ w ∈ ball (y₀ : ℂ) r := by
    rw [← OpenPartialHomeomorph.univBall_target (y₀ : ℂ) hr]
    exact χ.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have hχc : Continuous χ := OpenPartialHomeomorph.continuous_univBall _ _
  have hχi : Injective χ := fun w w' h => χ.injOn
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial) h
  have hχ₁ (w) : ‖χ w‖ < 1 := by
    have h₂ := norm_sub_norm_le (χ w) (y₀ : ℂ)
    have h₃ := mem_ball_iff_norm.1 (hχ w)
    linarith [min_le_right r₁ (1 - ‖(y₀ : ℂ)‖)]
  let σ : C(ℂ, closedBall (0 : ℂ) 1) :=
    ⟨fun w => ⟨χ w, mem_closedBall_zero_iff.2 (hχ₁ w).le⟩, hχc.subtype_mk _⟩
  have hσU (w) : σ w ∈ U := h₁ (ball_subset_ball (min_le_left _ _) (hχ w))
  have hσi : Injective σ := fun w w' h => hχi (congrArg Subtype.val h)
  have hσ₀ : σ 0 = y₀ := Subtype.ext (OpenPartialHomeomorph.univBall_apply_zero _ _)
  have hGc : Continuous (g ∘ σ) := g.continuous.comp σ.continuous
  have hG : IsOpenEmbedding (g ∘ σ) := hGc.isOpenEmbedding_of_injective (E := ℂ) (F := ℂ)
    (fun w w' h => hσi (hinj (hσU w) (hσU w') h)) rfl
  have hG₀ : (g ∘ σ) 0 = 0 := (congrArg g hσ₀).trans h₀
  obtain ⟨ε, hε, h₂⟩ := Metric.mem_nhds_iff.1 (hG.isOpen_range.mem_nhds ⟨0, hG₀⟩)
  let φ : C(ℂ, ℂ) := ⟨fun ζ => ((ε * (√(1 + ‖ζ‖ ^ 2))⁻¹ : ℝ) : ℂ) * ζ, by
    have (ζ : ℂ) : √(1 + ‖ζ‖ ^ 2) ≠ 0 := by positivity
    fun_prop (disch := assumption)⟩
  have hs (ζ : ℂ) : 0 < √(1 + ‖ζ‖ ^ 2) := by positivity
  have hc (ζ : ℂ) : 0 < ε * (√(1 + ‖ζ‖ ^ 2))⁻¹ := mul_pos hε (inv_pos.2 (hs ζ))
  have hφ (ζ) : φ ζ ∈ range (g ∘ σ) := by
    refine h₂ (mem_ball_zero_iff.2 ?_)
    change ‖((ε * (√(1 + ‖ζ‖ ^ 2))⁻¹ : ℝ) : ℂ) * ζ‖ < ε
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc ζ).le, mul_assoc]
    refine mul_lt_of_lt_one_right hε ?_
    rw [inv_mul_lt_one₀ (hs ζ)]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hφi : Injective φ := by
    intro ζ ξ h
    have h₃ : (√(1 + ‖ζ‖ ^ 2))⁻¹ • ζ = (√(1 + ‖ξ‖ ^ 2))⁻¹ • ξ := by
      have h₄ : ((ε * (√(1 + ‖ζ‖ ^ 2))⁻¹ : ℝ) : ℂ) * ζ = ((ε * (√(1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * ξ := h
      rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc] at h₄
      simpa only [Complex.real_smul] using
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') h₄
    rw [← OpenPartialHomeomorph.univUnitBall_apply, ← OpenPartialHomeomorph.univUnitBall_apply]
      at h₃
    exact OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) h₃
  let H := hG.isEmbedding.toHomeomorph
  let E : C(ℂ, closedBall (0 : ℂ) 1) := σ.comp ⟨fun ζ => H.symm ⟨φ ζ, hφ ζ⟩,
    H.symm.continuous.comp (φ.continuous.subtype_mk _)⟩
  have hE (ζ) : g (E ζ) = φ ζ := congrArg Subtype.val (H.apply_symm_apply ⟨φ ζ, hφ ζ⟩)
  refine ⟨E, fun ζ ξ h => hφi ?_, ?_, fun ζ => hχ₁ _, fun ζ => ⟨_, hc ζ, hE ζ⟩⟩
  · rw [← hE, ← hE, h]
  · refine (hinj (hσU _) (hσ₀ ▸ hσU 0) ?_)
    rw [h₀]
    exact (hE 0).trans (mul_zero _)

namespace IsDiskRegion

variable {f : C(ℂ, ℂ)} {b : C(ℂ, ℝ)} {ψ : C(closedBall (0 : ℂ) 1, ℂ)} (h : IsDiskRegion f b ψ)

/-! ### The fixed points -/

/-- **The points of the half ball over which `z = 0`** are the zeros of `f` in the region. -/
theorem bijOn_zeros : BijOn (fun p => ψ (toDisk p)) h.zeros {z | f z = 0 ∧ 0 ≤ b z} := by
  refine ⟨fun p hp => ⟨hp.2, (norm_nonneg _).trans (h.norm_le _)⟩, fun p hp q hq hpq => ?_, ?_⟩
  · refine h.eq_of_radius_eq hpq ?_
    rw [← (h.radius_eq_norm_iff p).2 hp.1, ← (h.radius_eq_norm_iff q).2 hq.1, hp.2, hq.2]
  · rintro z ⟨hz, hb⟩
    obtain ⟨p, hp, hr⟩ := h.exists_radius_eq (z := z) (r := 0) (by rw [hz, norm_zero]) hb
    refine ⟨p, ⟨(h.radius_eq_norm_iff p).1 ?_, by rw [hp, hz]⟩, hp⟩
    rw [hr, hp, hz, norm_zero]

theorem finite_zeros (hf : {z | f z = 0 ∧ 0 ≤ b z}.Finite) : h.zeros.Finite :=
  h.bijOn_zeros.finite_iff_finite.2 hf

theorem ncard_zeros : h.zeros.ncard = {z | f z = 0 ∧ 0 ≤ b z}.ncard :=
  h.bijOn_zeros.ncard_eq

/-! ### The invariants -/

/-- The angle over a point of the spherical part of the boundary. -/
theorem gramAngle_eq (p : ↥(cap \ h.zeros)) {c : ℝ} (hc : 0 < c) {w : Circle}
    (hw : f (ψ (toDisk p)) = c * w) : (gramAngle h.isGramFamily p : ℂ) = -w := by
  have h₁ : h.radius p = c := by
    rw [← (h.radius_eq_norm_iff p).2 p.2.1, hw, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, Circle.norm_coe, mul_one]
  rw [coe_gramAngle]
  change -f (ψ (toDisk p)) / (h.radius p : ℂ) = -w
  rw [hw, h₁, neg_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]

variable (hA : IsClosed (plus h.zeros)) [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus h.zeros)]
  (oS : HomologicalOrientation S2 (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2))
  (oA : HomologicalOrientation (plus h.zeros) (EuclideanSpace ℝ (Fin 0)) 0)

/-- **The invariants at the zeros of `f` are `±1`** when `f` is injective near its zeros. -/
theorem isUnit_inv (hf : ∀ z, f z = 0 → ∃ U ∈ 𝓝 z, InjOn f U) (a : lift h.zeros) :
    IsUnit (inv hA (fun _ => h.snd_pos_of_mem_zeros) oS oA (gramAngle h.isGramFamily)
      (liftPt a)) := by
  obtain ⟨q, p, hp, hq⟩ := a
  have hp₁ : ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 = 1 := hp.1
  have hp₂ := h.snd_pos_of_mem_zeros hp
  obtain ⟨U, hU, hUi⟩ := hf _ hp.2
  obtain ⟨E, hEi, hE₀, hE₁, hE⟩ := exists_disk_coordinate (g := f.comp ψ) (y₀ := toDisk p)
    ((pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (by change ‖p.1.1‖ ^ 2 < 1; nlinarith)) hp.2
    (ψ.continuous.continuousAt.preimage_mem_nhds hU)
    fun y hy y' hy' hyy' => h.injective (hUi hy hy' hyy')
  have hs (ζ) : 0 < 1 - ‖(E ζ : ℂ)‖ ^ 2 :=
    sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (hE₁ ζ) two_ne_zero)
  have hv (ζ) : sqNorm ((E ζ : ℂ), √(1 - ‖(E ζ : ℂ)‖ ^ 2)) = 1 := by
    rw [sqNorm, Real.sq_sqrt (hs ζ).le]
    ring
  let e : C(EuclideanSpace ℝ (Fin 0) × ℂ, S2) :=
    ⟨fun p => ofCoord _ (hv p.2), continuous_ofCoord
      (f := fun p : EuclideanSpace ℝ (Fin 0) × ℂ => ((E p.2 : ℂ), √(1 - ‖(E p.2 : ℂ)‖ ^ 2)))
      (by fun_prop) fun p => hv p.2⟩
  have hpr (p) : pr (e p) = ((E p.2 : ℂ), √(1 - ‖(E p.2 : ℂ)‖ ^ 2)) :=
    pr_ofCoord _ (hv p.2)
  have heo : IsOpenEmbedding e := by
    refine e.continuous.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin 0) × ℂ)
      (F := EuclideanSpace ℝ (Fin 2)) (fun p q h => Prod.ext (Subsingleton.elim _ _) ?_) (by simp)
    have h₁ := congrArg pr h
    rw [hpr, hpr] at h₁
    exact hEi (Subtype.ext (congrArg Prod.fst h₁))
  let P (ζ : ℂ) : HalfBall := ⟨((E ζ : ℂ), √(1 - ‖(E ζ : ℂ)‖ ^ 2)), (hv ζ).le, Real.sqrt_nonneg _⟩
  have hP (ζ) : P ζ ∈ h.zeros ↔ ζ = 0 := by
    obtain ⟨c, hc, h₁⟩ := hE ζ
    change _ ∧ f (ψ (E ζ)) = 0 ↔ _
    rw [show f (ψ (E ζ)) = c * ζ from h₁, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.2 hc.ne')]
    exact and_iff_right (hv ζ)
  have he (x) : e x ∈ plus h.zeros ↔ x.2 = 0 := by
    rw [← hP]
    constructor
    · rintro (h₁ | ⟨p', hp', h₁⟩)
      · have h₂ := congrArg (fun q => (pr q).2) h₁
        simp only [hpr, pr_south] at h₂
        linarith [Real.sqrt_nonneg (1 - ‖(E x.2 : ℂ)‖ ^ 2)]
      · rwa [show P x.2 = p' from Subtype.ext ((hpr x).symm.trans h₁)]
    · exact fun h₁ => .inr ⟨_, h₁, hpr x⟩
  have hqe : q = e (0, 0) := by
    refine pr_injective (hq.trans ?_)
    rw [hpr, hE₀]
    refine Prod.ext rfl ?_
    change p.1.2 = √(1 - ‖p.1.1‖ ^ 2)
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by nlinarith) hp₂.le]
    linarith
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨g, hg, hgm⟩ := exists_meridian_eq oS finrank_euclideanSpace_fin hA oA
    finrank_euclideanSpace_fin rfl heo he 0 (a := liftPt ⟨q, p, hp, hq⟩) hqe
  obtain ⟨u, hu⟩ := exists_circlePairing_generator hg
  have h₁ : inv hA (fun _ => h.snd_pos_of_mem_zeros) oS oA (gramAngle h.isGramFamily)
      (liftPt ⟨q, p, hp, hq⟩) = u * 1 := by
    refine (congrArg (circlePairing _) hgm).trans ((circlePairing_map _ _ _).trans
      ((hu _).trans (congrArg _ ?_)))
    refine Eq.trans (congrArg _ (ContinuousMap.ext fun z => Circle.ext ?_))
      ((ContinuousMap.circleDegree_mul_left (-1) (ContinuousMap.id _)).trans
        ContinuousMap.circleDegree_id)
    obtain ⟨c, hc, h₁⟩ := hE z
    have h₂ : ((capMap hA (fun _ => h.snd_pos_of_mem_zeros) (linkingCircle hA e he 0 z) :
        ↥(cap \ h.zeros)) : HalfBall) = P z := by
      refine Subtype.ext ?_
      change pr (capHom hA _ (1, _)) = (P z).1
      rw [pr_capHom]
      change unit (raise 1 (pr (e (0, (z : ℂ))))) = _
      rw [hpr, raise_of_nonneg _ (Real.sqrt_nonneg _), unit_of_sqNorm_eq_one (hv _)]
    refine (h.gramAngle_eq _ hc (w := z) ?_).trans ?_
    · rw [h₂]
      exact h₁
    · change -(z : ℂ) = ((-1 * z : Circle) : ℂ)
      simp
  rw [h₁, mul_one]
  exact u.isUnit

/-- **The invariant at the south pole** is, up to a sign, the winding number of `f` on the boundary
of the region. -/
theorem natAbs_inv_south {ω : C(Circle, Circle)}
    (hω : ∀ z : Circle, ∃ c : ℝ, 0 < c ∧
      f (ψ ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩) = c * ω z) :
    (inv hA (fun _ => h.snd_pos_of_mem_zeros) oS oA (gramAngle h.isGramFamily) southPt).natAbs =
      ω.circleDegree.natAbs := by
  obtain ⟨u, hu⟩ := exists_inv_south hA (fun _ => h.snd_pos_of_mem_zeros) oS oA
  rw [southPt, hu, Int.natAbs_mul, Int.units_natAbs, one_mul]
  refine congrArg Int.natAbs (Eq.trans (congrArg _ (ContinuousMap.ext fun z => Circle.ext ?_))
    (ContinuousMap.circleDegree_mul_left (-1) ω))
  obtain ⟨c, hc, h₁⟩ := hω z
  refine (h.gramAngle_eq (equator (fun _ => h.snd_pos_of_mem_zeros) z) hc (w := ω z) h₁).trans ?_
  change -(ω z : ℂ) = ((-1 * ω z : Circle) : ℂ)
  simp

end IsDiskRegion

/-! ### The theorem -/

/-- **Affine quadrics as locally smooth `O(n)`-spaces over the half ball.** Let `n ≥ 2` and let
`f : ℂ → ℂ`, `b : ℂ → ℝ` be maps such that `{|f| ≤ b}` is a disk with boundary `{|f| = b}`. Suppose
that `f` has finitely many zeros in this disk, is injective near each of them, and has the winding
number `±δ` on the boundary. Then `{f(z₀) + z₁² + ⋯ + zₙ² = 0, ‖z‖² ≤ b(z₀)}` is an `O(n)`-space
over the half ball `D³₊`, with the orbit types `O(n)` on the finite set of zeros of `f`, `O(n - 1)`
on the rest of the spherical part of the boundary and `O(n - 2)` elsewhere. It is locally smooth
with boundary `{‖z‖² = b(z₀)}`, and the boundary is `Σ_δ^{2n-1}`. -/
theorem IsDiskRegion.exists_spaceOver {f : C(ℂ, ℂ)} {b : C(ℂ, ℝ)}
    {ψ : C(closedBall (0 : ℂ) 1, ℂ)} (h : IsDiskRegion f b ψ) {n : ℕ} (hn : 2 ≤ n)
    (hf : ∀ z, f z = 0 → ∃ U ∈ 𝓝 z, InjOn f U)
    (hfin : {z | f z = 0 ∧ 0 ≤ b z}.Finite) {ω : C(Circle, Circle)}
    (hω : ∀ z : Circle, ∃ c : ℝ, 0 < c ∧
      f (ψ ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩) = c * ω z) :
    ∃ (A : Set HalfBall) (s : SpaceOver (knotStructure n cap A) (QuadricSpace n f b)),
      A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = {z | f z = 0 ∧ 0 ≤ b z}.ncard ∧
      s.proj ⁻¹' flat = {w | ‖w.1.2‖ ^ 2 = b w.1.1} ∧
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) (QuadricSpace n f b)
        (s.proj ⁻¹' flat) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n ω.circleDegree.natAbs)) := by
  have hfin' := h.finite_zeros hfin
  obtain ⟨_, ⟨oS⟩, ⟨oA⟩⟩ := exists_orientations hfin'
  have hA := (finite_plus hfin').isClosed
  let s₀ := gramSpaceOver hn h.family (h.isGramFamily.knotStructure_eq (n := n))
  let s := s₀.comap (h.quadricHomeo hn).symm
  refine ⟨h.zeros, s, fun p hp => hp.1, fun _ => h.snd_pos_of_mem_zeros, hfin',
    h.ncard_zeros, ?_, ?_⟩
  · ext w
    obtain ⟨q, rfl⟩ := (h.bijective_quadricMap hn).2 w
    have h₁ : s.proj (h.quadricMap hn q) = Pullback.fst _ q :=
      congrArg (Pullback.fst _) ((h.quadricHomeo hn).symm_apply_apply q)
    change s.proj _ ∈ flat ↔ ‖(h.quadricMap hn q).1.2‖ ^ 2 = b (h.quadricMap hn q).1.1
    rw [h₁, h.norm_sq_quadricMap hn]
    exact (h.radius_eq_iff _).symm
  · exact (locallySmooth_iff hn hA (fun _ => h.snd_pos_of_mem_zeros) oS oA hfin'
      (fun p hp => hp.1) h.isGramFamily s (s₀.comap_equivalent _) _).2
      ⟨h.isUnit_inv hA oS oA hf, h.natAbs_inv_south hA oS oA hω⟩

end TopComb
