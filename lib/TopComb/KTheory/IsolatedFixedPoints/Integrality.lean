module

public import TopComb.KTheory.IsolatedFixedPoints.CharacterEmbedding
public import TopComb.KTheory.IsolatedFixedPoints.StableFrames
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Isolated fixed points of actions of the group of order 3

Let the group `G` of order 3 act smoothly on a closed connected manifold `M` of dimension `2m` with
isolated fixed points, and suppose that `TM ⊕ ℂ` has a continuous frame. Then there are signs `ε(x)`
for the fixed points `x` such that `3ᵐ` divides `(∑ ε(x))²`
(`TopComb.StableFrame.exists_signs_isolated_fixedPoints`). In particular, if the number `N` of the
fixed points is odd, then `3ᵐ ≤ N²` (`TopComb.StableFrame.three_pow_le_sq_card_fixedPoints`).

The proof uses an equivariant embedding of `M` in `ℂ × V`, where `V` is a multiple of a nontrivial
character, and the class of the tangential Clifford module in the equivariant K-theory of the
normal tube (`TopComb.TubeDatum.exists_sum_trace_eq`).
-/

@[expose] public section

noncomputable section

open Topology Manifold Matrix Complex Module Metric MulAction TauCeti TopComb.EquivHopf
open scoped ContDiff Kronecker InnerProductSpace ComplexConjugate

namespace TopComb

open Clifford

/-! ### Integrality -/

/-- The values of virtual characters of finite groups are algebraic integers. -/
theorem isIntegral_repRingCharacter {G : Type*} [Group G] [Finite G] (x : repRing ℂ G) (g : G) :
    IsIntegral ℤ (repRingCharacter ℂ G x g) := by
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  simp only [map_sub, Pi.sub_apply, repRingCharacter_of]
  exact (Representation.isIntegral_character V.ρ g).sub (Representation.isIntegral_character W.ρ g)

theorem three_pow_dvd_sq {ζ : ℂ} (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) {n : ℤ} {m : ℕ} {r : ℂ}
    (hr : IsIntegral ℤ r) (h : n * (1 + ζ) ^ m = (1 - ζ) ^ m * r) : (3 : ℤ) ^ m ∣ n ^ 2 := by
  have h0 : 1 + ζ + ζ ^ 2 = 0 := by
    have h4 : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h1)
  have hc : conj ζ = ζ ^ 2 := by
    have h4 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one h3 (by norm_num)
    have h5 : ζ * conj ζ = 1 := by rw [mul_conj, normSq_eq_norm_sq, h4, one_pow, ofReal_one]
    have h6 : ζ ≠ 0 := left_ne_zero_of_mul_eq_one h5
    exact mul_left_cancel₀ h6 (h5.trans (by rw [← h3]; ring))
  have h4 : (n : ℂ) * (1 + ζ ^ 2) ^ m = (1 - ζ ^ 2) ^ m * conj r := by
    have h5 := congrArg conj h
    simpa only [map_mul, map_pow, map_add, map_sub, map_one, hc, map_intCast] using h5
  have h5 : (n : ℂ) ^ 2 = 3 ^ m * (r * conj r) := by
    have h6 : (1 + ζ) * (1 + ζ ^ 2) = 1 := by linear_combination h0 + h3
    have h7 : (1 - ζ) * (1 - ζ ^ 2) = 3 := by linear_combination h3 - h0
    calc (n : ℂ) ^ 2 = (n * (1 + ζ) ^ m) * (n * (1 + ζ ^ 2) ^ m) := by
          rw [mul_mul_mul_comm, ← mul_pow, h6, one_pow, mul_one, sq]
      _ = ((1 - ζ) * (1 - ζ ^ 2)) ^ m * (r * conj r) := by rw [h, h4, mul_pow]; ring
      _ = _ := by rw [h7]
  have h6 : IsIntegral ℤ (r * conj r) := hr.mul (hr.map (starRingEnd ℂ).toIntAlgHom)
  have h7 : r * conj r = algebraMap ℚ ℂ ((n : ℚ) ^ 2 / 3 ^ m) := by
    rw [eq_ratCast]
    push_cast
    rw [h5, mul_div_cancel_left₀ _ (pow_ne_zero _ three_ne_zero)]
  rw [h7, _root_.isIntegral_algebraMap_iff] at h6
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 h6
  refine ⟨k, ?_⟩
  rw [eq_div_iff (by positivity)] at hk
  have h8 : ((k * 3 ^ m : ℤ) : ℚ) = ((n ^ 2 : ℤ) : ℚ) := by
    push_cast
    exact hk
  rw [mul_comm]
  exact (Int.cast_injective h8).symm

/-! ### The tangent spaces at the fixed points -/

variable {G : Type*} [Group G] {χ : G →* ℂ} {A : ℕ}

theorem eq_consVec_of_wtVec_eq {g : G} (hg : χ g ≠ 1) {u : EuclideanSpace ℂ (Fin (A + 1))}
    (h : wtVec χ g u = u) : u = consVec (u 0) 0 := by
  refine PiLp.ext fun i ↦ Fin.cases rfl (fun i ↦ ?_) i
  have h1 : χ g * u i.succ = u i.succ := congrArg (fun u : EuclideanSpace ℂ (Fin _) ↦ u i.succ) h
  have h2 : (χ g - 1) * u i.succ = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hg)

theorem wtVec_consVec_zero (g : G) (z : ℂ) :
    wtVec χ g (consVec z (0 : EuclideanSpace ℂ (Fin A))) = consVec z 0 := by
  rw [wtVec_consVec, smul_zero]

/-- The vectors `v` with `(0, v) ∈ T`, for a real subspace `T` of `ℂ × ℂᴬ` which is invariant
under an element with a nonreal character value. They form a complex subspace. -/
def complexPart (T : Submodule ℝ (EuclideanSpace ℂ (Fin (A + 1)))) {g : G}
    (hT : ∀ u ∈ T, wtVec χ g u ∈ T) (hg : (χ g).im ≠ 0) :
    Submodule ℂ (EuclideanSpace ℂ (Fin A)) where
  carrier := {v | consVec 0 v ∈ T}
  add_mem' {v w} hv hw := by
    have h := T.add_mem hv hw
    rwa [← consVec_add, add_zero] at h
  zero_mem' := by
    have h : consVec 0 0 = (0 : EuclideanSpace ℂ (Fin (A + 1))) :=
      PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    change consVec 0 0 ∈ T
    exact h.symm ▸ T.zero_mem
  smul_mem' c v hv := by
    have h1 := hT _ hv
    rw [wtVec_consVec] at h1
    have h2 := T.add_mem (T.smul_mem (c.re - c.im / (χ g).im * (χ g).re) hv)
      (T.smul_mem (c.im / (χ g).im) h1)
    rw [← consVec_real_smul, ← consVec_real_smul, ← consVec_add, smul_zero, smul_zero,
      add_zero] at h2
    have h3 : ((c.re - c.im / (χ g).im * (χ g).re : ℝ) : ℂ) + ((c.im / (χ g).im : ℝ) : ℂ) * χ g =
        c := by
      refine Complex.ext ?_ ?_
      · simp
      · simp [hg]
    have h4 : (c.re - c.im / (χ g).im * (χ g).re) • v + (c.im / (χ g).im) • χ g • v = c • v := by
      conv_rhs => rw [← h3, add_smul, mul_smul]
      rfl
    rwa [h4] at h2

variable {T : Submodule ℝ (EuclideanSpace ℂ (Fin (A + 1)))} {g : G}
  {hT : ∀ u ∈ T, wtVec χ g u ∈ T} {hg : (χ g).im ≠ 0}

/-- If `T` contains no nonzero invariant vector, then `T` is contained in `0 × ℂᴬ`. -/
theorem exists_eq_consVec (hinv : ∀ z : ℂ, consVec z 0 ∈ T → z = 0)
    {u : EuclideanSpace ℂ (Fin (A + 1))} (hu : u ∈ T) :
    ∃ v ∈ complexPart T hT hg, u = consVec 0 v := by
  let v : EuclideanSpace ℂ (Fin A) := WithLp.toLp 2 fun i ↦ u i.succ
  have h1 : u = consVec (u 0) v := PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  have h2 : consVec 0 ((χ g - 1) • v) ∈ T := by
    have h3 := T.sub_mem (hT u hu) hu
    have h4 : wtVec χ g u - u = consVec 0 ((χ g - 1) • v) := by
      rw [sub_eq_iff_eq_add]
      conv_rhs => rw [h1]
      conv_lhs => rw [h1]
      rw [wtVec_consVec, ← consVec_add, zero_add, sub_smul, one_smul, sub_add_cancel]
    rwa [h4] at h3
  have h3 : χ g - 1 ≠ 0 := fun h ↦ hg (by rw [sub_eq_zero.1 h, one_im])
  have h4 : v ∈ complexPart T hT hg := by
    have h5 := (complexPart T hT hg).smul_mem (χ g - 1)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ h3, one_smul] at h5
  have h5 : consVec (u 0) 0 ∈ T := by
    have h6 := T.sub_mem hu h4
    have h7 : u - consVec 0 v = consVec (u 0) 0 := by
      rw [sub_eq_iff_eq_add, ← consVec_add, add_zero, zero_add]
      exact h1
    rwa [h7] at h6
  refine ⟨v, h4, ?_⟩
  rwa [hinv _ h5] at h1

theorem finrank_complexPart (hinv : ∀ z : ℂ, consVec z 0 ∈ T → z = 0) :
    finrank ℝ T = 2 * finrank ℂ (complexPart T hT hg) := by
  rw [← finrank_real_of_complex]
  let L : complexPart T hT hg →ₗ[ℝ] T :=
    { toFun := fun v ↦ ⟨consVec 0 v, v.2⟩
      map_add' := fun v w ↦ Subtype.ext (by
        change consVec 0 _ = consVec 0 _ + consVec 0 _
        rw [← consVec_add, add_zero]
        rfl)
      map_smul' := fun r v ↦ Subtype.ext (by
        change consVec 0 _ = r • consVec 0 _
        rw [← consVec_real_smul, smul_zero]
        rfl) }
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective L ⟨fun v w h ↦ ?_, fun u ↦ ?_⟩)).symm
  · exact Subtype.ext (consVec_injective (congrArg Subtype.val h)).2
  · obtain ⟨v, hv, h⟩ := exists_eq_consVec (hT := hT) (hg := hg) hinv u.2
    exact ⟨⟨v, hv⟩, Subtype.ext h.symm⟩

include hT hg in
theorem consVec_mem_orthogonal (hinv : ∀ z : ℂ, consVec z 0 ∈ T → z = 0) (z : ℂ) :
    consVec z 0 ∈ Tᗮ := by
  intro u hu
  obtain ⟨v, -, rfl⟩ := exists_eq_consVec (hT := hT) (hg := hg) hinv hu
  rw [inner_consVec, inner_zero_left, inner_zero_right, add_zero]

/-- The grading at a fixed point. -/
theorem exists_grading_complexPart (hinv : ∀ z : ℂ, consVec z 0 ∈ T → z = 0)
    {Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ} (hΩ : IsGrading T Ω) :
    ∃ Ω₀ : Matrix (Index A) (Index A) ℂ,
      Ω = (Ω₀ ⊗ₖ sigma : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ) ∧
        IsGrading ((complexPart T hT hg).restrictScalars ℝ) Ω₀ := by
  refine hΩ.exists_eq_kronecker_sigma (consVec_mem_orthogonal (hT := hT) (hg := hg) hinv)
    (fun v hv ↦ hv) fun v hv u hu ↦ ?_
  obtain ⟨w, hw, rfl⟩ := exists_eq_consVec (hT := hT) (hg := hg) hinv hu
  rw [inner_consVec, inner_zero_left, zero_add]
  exact hv w hw

theorem spinRep_mul_of_tubeRep {Ω₀ : Matrix (Index A) (Index A) ℂ}
    {Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ}
    (hΩ : Ω = (Ω₀ ⊗ₖ sigma : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ)) {g : G}
    (h : tubeRep χ A g * Ω = Ω * tubeRep χ A g) :
    spinRep A (fun _ ↦ χ) g * Ω₀ = Ω₀ * spinRep A (fun _ ↦ χ) g := by
  subst hΩ
  rw [tubeRep_apply] at h
  have h1 : (spinRep A (fun _ ↦ χ) g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Ω₀ ⊗ₖ sigma) =
      (Ω₀ ⊗ₖ sigma) * (spinRep A (fun _ ↦ χ) g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := h
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h1
  exact kronecker_left_cancel h1

/-! ### The normal tube -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MulAction G M]

/-- The action on `ℂ × ℂᴬ` by continuous linear equivalences. -/
def wtRepresentation (hχ : ∀ g, ‖χ g‖ = 1) (A : ℕ) :
    G →* (EuclideanSpace ℂ (Fin (A + 1)) ≃L[ℝ] EuclideanSpace ℂ (Fin (A + 1))) where
  toFun g := ContinuousLinearEquiv.equivOfInverse (wtIsometry hχ g).toContinuousLinearMap
    (wtIsometry hχ g⁻¹).toContinuousLinearMap
    (fun u ↦ (TubeDatum.wtVec_wtVec g⁻¹ g u).trans (by
      rw [inv_mul_cancel, TubeDatum.wtVec_one]))
    (wtVec_inv g)
  map_one' := ContinuousLinearEquiv.ext (funext TubeDatum.wtVec_one)
  map_mul' g h := ContinuousLinearEquiv.ext (funext fun u ↦ (TubeDatum.wtVec_wtVec g h u).symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M] in
theorem isCompact_smallTube {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {j : M → V} (hj : Continuous j) {δ δ' : ℝ} (h0 : 0 ≤ δ') (hδ : δ' < δ)
 {r : V → M} (hr : IsNearestRetraction I j δ r) :
    IsCompact {u | u ∈ thickening δ (Set.range j) ∧ ‖u - j (r u)‖ ≤ δ'} := by
  have hc : IsCompact (Set.range j) := isCompact_range hj
  convert hc.cthickening (r := δ') using 1
  ext u
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine mem_cthickening_of_dist_le u _ _ _ (Set.mem_range_self (r u)) ?_
    rw [dist_eq_norm]
    exact h.2
  · refine ⟨cthickening_subset_thickening' hr.pos hδ _ h, ?_⟩
    rw [hc.cthickening_eq_biUnion_closedBall h0] at h
    simp only [Set.mem_iUnion] at h
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := h
    rw [← dist_eq_norm]
    exact (hr.nearest u x).trans h

section FixedPoints

variable {j : M → EuclideanSpace ℂ (Fin (A + 1))}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] in
theorem wtVec_mem_tangentRange (hχ : ∀ g, ‖χ g‖ = 1) (hs : ∀ g : G, ContMDiff I I ∞ (g • · : M → M))
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) ∞ j)
    (heq : ∀ (g : G) x, j (g • x) = wtVec χ g (j x)) (x : fixedPoints G M) (g : G) :
    ∀ u ∈ tangentRange I j x.1, wtVec χ g u ∈ tangentRange I j x.1 := by
  rintro _ ⟨v, rfl⟩
  have h := wtVec_mfderiv hχ hj (hs g) (heq g) x.1 v
  have h1 : tangentRange I j (g • x.1) = tangentRange I j x.1 :=
    congrArg (tangentRange I j) (x.2 g)
  exact h1 ▸ (⟨_, h.symm⟩ : _ ∈ tangentRange I j (g • x.1))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] in
theorem eq_zero_of_consVec_mem_tangentRange (hχ : ∀ g, ‖χ g‖ = 1)
    (hs : ∀ g : G, ContMDiff I I ∞ (g • · : M → M))
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) ∞ j)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) j x))
    (heq : ∀ (g : G) x, j (g • x) = wtVec χ g (j x)) (x : fixedPoints G M)
    (hT : ∀ v : TangentSpace I x.1,
      (∀ g : G, (mfderiv I I (g • · : M → M) x.1 v : E) = (v : E)) → v = 0) (z : ℂ)
    (hz : consVec z 0 ∈ tangentRange I j x.1) : z = 0 := by
  obtain ⟨v, hv⟩ := hz
  have h1 : (v : E) = 0 := by
    refine hT v fun g ↦ hinj x.1 ?_
    have h2 := wtVec_mfderiv hχ hj (hs g) (heq g) x.1 v
    have h3 : ∀ y, y = x.1 → ∀ w : E, (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) j y :
        E →L[ℝ] EuclideanSpace ℂ (Fin (A + 1))) w =
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) j x.1 : E →L[ℝ] _) w := by
      rintro _ rfl _
      rfl
    refine ((h3 _ (x.2 g) _).symm.trans h2.symm).trans ?_
    refine (congrArg (wtVec χ g) hv).trans ((wtVec_consVec_zero g z).trans hv.symm)
  subst h1
  have h2 : consVec z 0 = (0 : EuclideanSpace ℂ (Fin (A + 1))) := hv.symm.trans (map_zero _)
  exact congrArg (fun u : EuclideanSpace ℂ (Fin (A + 1)) ↦ u 0) h2

end FixedPoints

/-- **The equivariant normal tube** of an embedded manifold with isolated fixed points. -/
theorem exists_tubeDatum {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [Nonempty M] [MulAction G M] {g₀ : G} (hg : (χ g₀).im ≠ 0)
    (hχ : ∀ g, ‖χ g‖ = 1) (hs : ∀ g : G, ContMDiff I I ∞ (g • · : M → M))
    (hT : ∀ x ∈ fixedPoints G M, ∀ v : TangentSpace I x,
      (∀ g : G, (mfderiv I I (g • · : M → M) x v : E) = (v : E)) → v = 0)
    {j : M → EuclideanSpace ℂ (Fin (A + 1))}
    (hj : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) ∞ j)
    (heq : ∀ (g : G) x, j (g • x) = wtVec χ g (j x))
    {Ω : M → Matrix (Index (A + 1)) (Index (A + 1)) ℂ} (hΩc : Continuous Ω)
    (hΩ : ∀ x, IsGrading (tangentRange I j x) (Ω x))
    (hΩg : ∀ g x, tubeRep χ A g * Ω x = Ω (g • x) * tubeRep χ A g) :
    ∃ D : TubeDatum χ A (fixedPoints G M), ∀ x : fixedPoints G M,
      IsGrading ((complexPart (tangentRange I j x.1)
        (wtVec_mem_tangentRange hχ hs hj.contMDiff heq x g₀) hg).restrictScalars ℝ) (D.«ω» x) := by
  have hinj := hj.isImmersion.mfderiv_injective (by simp)
  have hinv (x : fixedPoints G M) := eq_zero_of_consVec_mem_tangentRange hχ hs hj.contMDiff hinj heq
    x (hT x.1 x.2)
  choose Ω₀ hΩ₀ hΩ₀' using fun x : fixedPoints G M ↦ exists_grading_complexPart
    (hT := wtVec_mem_tangentRange hχ hs hj.contMDiff heq x g₀) (hg := hg) (hinv x) (hΩ x.1)
  obtain ⟨δ, r, hr, hU, hreq⟩ := exists_equivariant_smooth_nearest_retraction (I := I)
    (toPermHom G M) (wtRepresentation hχ A) (fun g ↦ norm_wtVec hχ g) hj heq
  have hreq' (g : G) (z) (hz : z ∈ thickening δ (Set.range j)) : r (wtVec χ g z) = g • r z :=
    hreq g z hz
  have hrc := hr.smooth.continuousOn
  have hjx (x : fixedPoints G M) : j x.1 = consVec (j x.1 0) 0 := by
    refine eq_consVec_of_wtVec_eq (χ := χ) (g := g₀) (fun h ↦ hg (by rw [h, one_im])) ?_
    exact (heq g₀ x.1).symm.trans (congrArg j (x.2 g₀))
  have hsub (z z' : ℂ) : consVec z 0 - consVec z' (0 : EuclideanSpace ℂ (Fin A)) =
      consVec (z - z') 0 := by
    rw [sub_eq_iff_eq_add, ← consVec_add, sub_add_cancel, add_zero]
  refine ⟨{
    U := thickening δ (Set.range j)
    b := fun u ↦ u - j (r u)
    Ω := fun u ↦ Ω (r u)
    δ := δ
    δ' := δ / 2
    z := fun x ↦ j x.1 0
    «ω» := Ω₀
    norm_char := hχ
    isOpen := isOpen_thickening
    continuousOn_b := continuousOn_id.sub (hj.contMDiff.continuous.comp_continuousOn hrc)
    continuousOn_Ω := hΩc.comp_continuousOn hrc
    pos := half_pos hr.pos
    lt := half_lt_self hr.pos
    isCompact := isCompact_smallTube hj.contMDiff.continuous (half_pos hr.pos).le
      (half_lt_self hr.pos) hr
    smul_mem := fun g u hu ↦ hU g hu
    b_smul := fun g u hu ↦ ?_
    Ω_smul := fun g u hu ↦ ?_
    Ω_mul_self := fun u _ ↦ (hΩ _).mul_self
    Ω_mul_cl := fun u _ ↦ (hΩ _).mul_cl_orthogonal _ (hr.normal u)
    injective := fun x y h ↦ ?_
    ball := fun x w hw ↦ ?_
    exists_ball := fun w hw ↦ ?_
    ω_mul_self := fun x ↦ (hΩ₀' x).mul_self
    ω_smul := fun x g ↦ ?_ }, hΩ₀'⟩
  · rw [hreq' g u hu, heq]
    exact ((wtIsometry hχ g).map_sub u (j (r u))).symm
  · rw [hreq' g u hu, hΩg]
  · refine Subtype.ext (hj.isEmbedding.injective ?_)
    rw [hjx x, hjx y]
    exact congrArg (consVec · 0) h
  · have h1 : consVec w 0 = j x.1 + consVec (w - j x.1 0) 0 := by
      conv_rhs => rw [hjx x]
      rw [← consVec_add, add_zero]
      congr 1
      exact (add_sub_cancel _ _).symm
    have h2 : r (consVec w 0) = x.1 := by
      rw [h1]
      refine hr.normal_add _ _ ?_ (by rwa [norm_consVec_zero])
      exact consVec_mem_orthogonal (hT := wtVec_mem_tangentRange hχ hs hj.contMDiff heq x g₀)
        (hg := hg) (hinv x) _
    refine ⟨mem_thickening_iff.2 ⟨_, Set.mem_range_self x.1, ?_⟩, ?_, ?_⟩
    · rw [dist_eq_norm, h1, add_sub_cancel_left, norm_consVec_zero]
      exact hw
    · rw [h2]
      conv_lhs => rw [hjx x]
      exact hsub _ _
    · rw [h2]
      exact hΩ₀ x
  · have h1 : r (consVec w 0) ∈ fixedPoints G M := fun g ↦ by
      rw [← hreq' g _ hw, wtVec_consVec_zero]
    refine ⟨⟨_, h1⟩, ?_⟩
    have h2 := (hr.mem_iff _).1 hw
    rw [hjx ⟨_, h1⟩, hsub, norm_consVec_zero] at h2
    exact h2
  · refine spinRep_mul_of_tubeRep (hΩ₀ x) ?_
    have h1 : Ω (g • x.1) = Ω x.1 := congrArg Ω (x.2 g)
    rw [hΩg, h1]

/-! ### The theorem -/

/-- **Isolated fixed points of actions of the group of order 3.** Let the group `G` of order 3 act
smoothly on the closed connected manifold `M` of dimension `2m`. Suppose that `TM ⊕ ℂ` has a
continuous frame, that the fixed point set is finite and that no nonzero tangent vector at a fixed
point is invariant. Then there are signs `ε(x)` for the fixed points `x` such that `3ᵐ` divides
`(∑ ε(x))²`. -/
theorem StableFrame.exists_signs_isolated_fixedPoints {G : Type} [Group G] (h3 : Nat.card G = 3)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MulAction G M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : StableFrame (M := M) I F) (hs : ∀ g : G, ContMDiff I I ∞ (g • · : M → M))
    [Fintype (fixedPoints G M)] (hT : ∀ x ∈ fixedPoints G M, ∀ v : TangentSpace I x,
      (∀ g : G, (mfderiv I I (g • · : M → M) x v : E) = (v : E)) → v = 0)
    {m : ℕ} (hm : finrank ℝ E = 2 * m) :
    ∃ ε : fixedPoints G M → ℤ, (∀ x, ε x = 1 ∨ ε x = -1) ∧ (3 : ℤ) ^ m ∣ (∑ x, ε x) ^ 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h3]; norm_num)
  let _ := Fintype.ofFinite G
  have : IsCyclic G := isCyclic_of_prime_card (p := 3) h3
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let e : G ≃* Multiplicative (ZMod (Nat.card G)) := (zmodCyclicMulEquiv ‹_›).symm
  obtain ⟨χ, hχi⟩ : ∃ χ : G →* ℂ, Function.Injective χ :=
    ⟨Circle.coeHom.comp ((ZMod.toCircle (N := Nat.card G)).toMonoidHom.comp e.toMonoidHom),
      Subtype.val_injective.comp (ZMod.injective_toCircle.comp e.injective)⟩
  have hone (g : G) : χ g ^ 3 = 1 := by rw [← map_pow, ← h3, pow_card_eq_one', map_one]
  have hχ (g : G) : ‖χ g‖ = 1 := norm_eq_one_of_pow_eq_one (hone g) (by norm_num)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by rw [h3]; norm_num)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have h1 : χ g₀ ≠ 1 := fun h ↦ hg₀ (hχi (h.trans (map_one χ).symm))
  have h0 : 1 + χ g₀ + χ g₀ ^ 2 = 0 := by
    have h4 : (χ g₀ - 1) * (1 + χ g₀ + χ g₀ ^ 2) = 0 := by linear_combination hone g₀
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h1)
  have hg : (χ g₀).im ≠ 0 := by
    intro h
    have h5 := congrArg re h0
    simp only [add_re, one_re, sq, mul_re, h, zero_re] at h5
    nlinarith [sq_nonneg ((χ g₀).re + 1), sq_nonneg (χ g₀).re]
  obtain ⟨A, j, hj, heq⟩ := exists_characterEmbedding h3 hχi hs hT
  have hinj := hj.isImmersion.mfderiv_injective (by simp)
  obtain ⟨Ω, hΩc, hΩ, hΩg⟩ := Φ.exists_equivariant_isGrading h3 hχ hs (hm ▸ even_two_mul m)
    hj.contMDiff hinj heq
  obtain ⟨D, hD⟩ := exists_tubeDatum hg hχ hs hT hj heq hΩc hΩ hΩg
  obtain ⟨ρ, hρ⟩ := D.exists_sum_trace_eq
  let S (x : fixedPoints G M) := complexPart (tangentRange I j x.1)
    (wtVec_mem_tangentRange hχ hs hj.contMDiff heq x g₀) hg
  have hS (x : fixedPoints G M) : finrank ℂ (S x) = m := by
    have h4 := finrank_complexPart (hT := wtVec_mem_tangentRange hχ hs hj.contMDiff heq x g₀)
      (hg := hg) (eq_zero_of_consVec_mem_tangentRange hχ hs hj.contMDiff hinj heq x (hT x.1 x.2))
    have h5 : finrank ℝ (tangentRange I j x.1) = finrank ℝ E :=
      LinearMap.finrank_range_of_inj (f := (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) j x.1 :
        E →L[ℝ] EuclideanSpace ℂ (Fin (A + 1))).toLinearMap) (hinj x.1)
    rw [h5, hm] at h4
    exact (Nat.eq_of_mul_eq_mul_left two_pos h4).symm
  have hk (x : fixedPoints G M) : m + finrank ℂ (S x)ᗮ = A := by
    rw [← hS x, Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hζ : 1 + χ g₀ ≠ 0 := fun h ↦ by
    rw [h, zero_add] at h0
    exact (pow_ne_zero 2 (fun h' ↦ hg (by rw [h', zero_im]))) h0
  choose ε hε hε' using fun x : fixedPoints G M ↦ (hD x).exists_trace_eq (hχ g₀) hζ
    (D := spinRep A (fun _ ↦ χ) g₀)
    (fun v ↦ spinRep_mul_cl _ g₀ (fun _ ↦ hχ g₀) fun _ ↦ rfl) (k := A - m)
    (by have := hk x; change finrank ℂ (S x)ᗮ = _; omega)
  refine ⟨ε, hε, ?_⟩
  by_cases hemp : IsEmpty (fixedPoints G M)
  · simp
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hemp
  have hkA : A = m + (A - m) := by have := hk x₀; omega
  generalize A - m = k at hkA hε'
  have hpow (y : ℂ) : y ^ A = y ^ m * y ^ k := by rw [← pow_add, ← hkA]
  have h5 (x : fixedPoints G M) : (spinRep A (fun _ ↦ χ) g₀ * D.«ω» x).trace =
      ε x * ((χ g₀ - 1) ^ k * (1 + χ g₀) ^ m) := by
    have h6 := hε' x
    rw [trace_spinRep, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow] at h6
    refine mul_left_cancel₀ (pow_ne_zero k hζ) (h6.trans ?_)
    ring
  have h6 := hρ g₀
  simp only [h5] at h6
  rw [← Finset.sum_mul, hpow] at h6
  refine three_pow_dvd_sq (hone g₀) h1 (r := (-1) ^ k * repRingCharacter ℂ G ρ g₀)
    ((isIntegral_one.neg.pow k).mul (isIntegral_repRingCharacter ρ g₀)) ?_
  refine mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.2 h1)) ?_
  have h7 : (χ g₀ - 1) ^ k * (-1) ^ k = (1 - χ g₀) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  push_cast
  calc (χ g₀ - 1) ^ k * ((∑ x, (ε x : ℂ)) * (1 + χ g₀) ^ m) =
        (∑ x, (ε x : ℂ)) * ((χ g₀ - 1) ^ k * (1 + χ g₀) ^ m) := by ring
    _ = (1 - χ g₀) ^ m * (1 - χ g₀) ^ k * repRingCharacter ℂ G ρ g₀ := h6
    _ = _ := by
      rw [← h7]
      ring

theorem sum_signs_sq_le {ι : Type*} [Fintype ι] {ε : ι → ℤ} (h : ∀ i, ε i = 1 ∨ ε i = -1) :
    (∑ i, ε i) ^ 2 ≤ (Fintype.card ι : ℤ) ^ 2 := by
  refine sq_le_sq' ?_ ?_
  · rw [← Finset.card_univ, ← nsmul_one, ← Finset.sum_const, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rcases h i with h | h <;> simp [h]
  · rw [← Finset.card_univ, ← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ by rcases h i with h | h <;> simp [h]

theorem odd_sum_signs {ι : Type*} [Fintype ι] {ε : ι → ℤ} (h : ∀ i, ε i = 1 ∨ ε i = -1)
    (hι : Odd (Fintype.card ι)) : Odd (∑ i, ε i) := by
  have h1 : (∑ i, ε i) % 2 = (∑ _i : ι, (1 : ℤ)) % 2 := by
    refine Finset.sum_int_mod _ _ _ |>.trans ((congrArg (· % 2) ?_).trans
      (Finset.sum_int_mod _ _ _).symm)
    exact Finset.sum_congr rfl fun i _ ↦ by rcases h i with h | h <;> simp [h]
  rw [Int.odd_iff, h1, ← Int.odd_iff]
  simpa using hι

/-- If the number `N` of the fixed points is odd, then `3ᵐ ≤ N²`. -/
theorem StableFrame.three_pow_le_sq_card_fixedPoints {G : Type} [Group G] (h3 : Nat.card G = 3)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MulAction G M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : StableFrame (M := M) I F) (hs : ∀ g : G, ContMDiff I I ∞ (g • · : M → M))
    (hT : ∀ x ∈ fixedPoints G M, ∀ v : TangentSpace I x,
      (∀ g : G, (mfderiv I I (g • · : M → M) x v : E) = (v : E)) → v = 0)
    {m : ℕ} (hm : finrank ℝ E = 2 * m) (hodd : Odd (Nat.card (fixedPoints G M))) :
    3 ^ m ≤ Nat.card (fixedPoints G M) ^ 2 := by
  have : Finite (fixedPoints G M) := Nat.finite_of_card_ne_zero hodd.pos.ne'
  let _ := Fintype.ofFinite (fixedPoints G M)
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨ε, hε, hd⟩ := Φ.exists_signs_isolated_fixedPoints h3 hs hT hm
  have h1 : (∑ x, ε x) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 fun h ↦ ?_
    have h2 := odd_sum_signs hε hodd
    rw [h] at h2
    exact Int.not_odd_zero h2
  exact_mod_cast (Int.le_of_dvd (lt_of_le_of_ne (sq_nonneg _) h1.symm) hd).trans
    (sum_signs_sq_le hε)

end TopComb
