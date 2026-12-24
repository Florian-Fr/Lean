module

public import Mathlib.Algebra.Module.Submodule.Union
public import TopComb.Index.EquivHopf.ManifoldRetraction
public import TopComb.KTheory.IsolatedFixedPoints.TubeClasses
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Equivariant embeddings for actions of the group of order 3 with isolated fixed points

Let the group `G` of order 3 act smoothly on a closed manifold `M` such that the fixed points are
isolated, and let `χ` be an injective character of `G`. We construct a smooth equivariant embedding
of `M` in `ℂ × ℂᴬ`, where `G` acts trivially on the first factor and by `χ` on the second one
(`TopComb.exists_characterEmbedding`). For an equivariant embedding `p : M → ⨁_G ℝᴺ` in a multiple
of the regular representation it is composed of the coordinates of the Fourier transforms
`s = ∑ p_h` and `t = ∑ χ(h) p_h`: the vectors `t` and `s ⊗ t`, and the value of a linear form at `s`
which separates the finitely many fixed points.
-/

@[expose] public section

noncomputable section

open Topology Manifold Complex MulAction
open scoped ContDiff ComplexConjugate Classical

namespace TopComb

open EquivHopf

variable {G : Type*} [Group G] [Fintype G]

/-! ### The Fourier transform for the group of order 3 -/

theorem conj_character {χ : G →* ℂ} (g : G) : conj (χ g) = χ g⁻¹ := by
  have h1 : χ g⁻¹ * χ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : ‖χ g‖ = 1 := by
    have h3 : χ g ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
    exact norm_eq_one_of_pow_eq_one h3 Nat.card_pos.ne'
  have h3 : conj (χ g) * χ g = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, h2, one_pow, ofReal_one]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h3.trans h1.symm)

theorem character_sum {χ : G →* ℂ} (h3 : Nat.card G = 3) (hχ : Function.Injective χ) (g : G) :
    1 + χ g + conj (χ g) = if g = 1 then 3 else 0 := by
  split_ifs with hg
  · rw [hg, map_one, map_one]
    norm_num
  · have h1 : χ g ≠ 1 := fun h ↦ hg (hχ (h.trans (map_one χ).symm))
    have h2 : χ g ^ 3 = 1 := by rw [← map_pow, ← h3, pow_card_eq_one', map_one]
    have h4 : (χ g - 1) * (1 + χ g + χ g ^ 2) = 0 := by linear_combination h2
    have h5 := (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h1)
    have h6 : χ g⁻¹ = χ g ^ 2 := by
      refine mul_right_cancel₀ (b := χ g) (fun h ↦ ?_) ?_
      · rw [h] at h2
        norm_num at h2
      · rw [← map_mul, inv_mul_cancel, map_one, ← pow_succ, h2]
    rw [conj_character, h6, h5]

/-- A real function on `G` whose Fourier coefficient at `χ` is zero is constant. -/
theorem three_mul_eq_sum {χ : G →* ℂ} (h3 : Nat.card G = 3) (hχ : Function.Injective χ)
    {p : G → ℝ} (h : ∑ g, χ g * p g = 0) (k : G) : 3 * p k = ∑ g, p g := by
  have h1 : ∑ g, conj (χ g) * (p g : ℂ) = 0 := by
    have h2 := congrArg conj h
    rw [map_sum, map_zero] at h2
    simpa only [map_mul, conj_ofReal] using h2
  have h2 : ∑ g, (1 + χ (k⁻¹ * g) + conj (χ (k⁻¹ * g))) * (p g : ℂ) = 3 * p k := by
    simp only [character_sum h3 hχ, inv_mul_eq_one]
    rw [Finset.sum_eq_single k (fun g _ hg ↦ by simp [hg.symm]) (by simp)]
    simp
  have h4 : ∑ g, (1 + χ (k⁻¹ * g) + conj (χ (k⁻¹ * g))) * (p g : ℂ) =
      ∑ g, (p g : ℂ) + χ k⁻¹ * ∑ g, χ g * p g + conj (χ k⁻¹) * ∑ g, conj (χ g) * (p g : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_mul, map_mul]
    ring
  rw [h2, h, h1, mul_zero, mul_zero, add_zero, add_zero] at h4
  exact_mod_cast h4

/-! ### The map -/

variable {N : ℕ}

/-- The sum `s = ∑ p_h`. -/
def sumCoord (k : Fin N) : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
  ∑ g, (EuclideanSpace.proj k).comp (PiLp.proj 2 (fun _ : G ↦ EuclideanSpace ℝ (Fin N)) g)

omit [Group G] in
theorem sumCoord_apply (k : Fin N) (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) :
    sumCoord k p = ∑ g, p g k := by
  rw [sumCoord, sum_apply]
  rfl

/-- The Fourier coefficient `t = ∑ χ(h) p_h`. -/
def charCoord (χ : G →* ℂ) (k : Fin N) : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℂ :=
  ∑ g, χ g • ofRealCLM.comp ((EuclideanSpace.proj k).comp
    (PiLp.proj 2 (fun _ : G ↦ EuclideanSpace ℝ (Fin N)) g))

theorem charCoord_apply (χ : G →* ℂ) (k : Fin N) (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) :
    charCoord χ k p = ∑ g, χ g * (p g k : ℂ) := by
  rw [charCoord, sum_apply]
  rfl

theorem sumCoord_shift (k : Fin N) (g : G) (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) :
    sumCoord k (shiftRepresentation G _ g p) = sumCoord k p := by
  rw [sumCoord_apply, sumCoord_apply]
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) fun h ↦ p h k

theorem charCoord_shift (χ : G →* ℂ) (k : Fin N) (g : G)
    (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) :
    charCoord χ k (shiftRepresentation G _ g p) = χ g * charCoord χ k p := by
  rw [charCoord_apply, charCoord_apply, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  change χ (g * h) * (p (g⁻¹ * (g * h)) k : ℂ) = _
  rw [inv_mul_cancel_left, map_mul, mul_assoc]

/-- If the Fourier coefficient `t` is zero, then `p` is invariant. -/
theorem shift_eq_of_charCoord {χ : G →* ℂ} (h3 : Nat.card G = 3) (hχ : Function.Injective χ)
    {p : OrbitSum G (EuclideanSpace ℝ (Fin N))} (h : ∀ k, charCoord χ k p = 0) (g : G) :
    shiftRepresentation G _ g p = p := by
  refine PiLp.ext fun h' ↦ PiLp.ext fun k ↦ ?_
  have h1 := three_mul_eq_sum h3 hχ (p := fun g ↦ p g k) ((charCoord_apply χ k p).symm.trans (h k))
  change p (g⁻¹ * h') k = p h' k
  linarith [h1 (g⁻¹ * h'), h1 h']

/-- The vector `p` is determined by its Fourier coefficients. -/
theorem eq_zero_of_coords {χ : G →* ℂ} (h3 : Nat.card G = 3) (hχ : Function.Injective χ)
    {p : OrbitSum G (EuclideanSpace ℝ (Fin N))} (h : ∀ k, charCoord χ k p = 0)
    (h' : ∀ k, sumCoord k p = 0) : p = 0 := by
  refine PiLp.ext fun g ↦ PiLp.ext fun k ↦ ?_
  have h1 := three_mul_eq_sum h3 hχ (p := fun g ↦ p g k) ((charCoord_apply χ k p).symm.trans (h k))
  have h2 := h1 g
  rw [← sumCoord_apply, h' k] at h2
  change p g k = 0
  linarith

/-- The coordinates `t` and `s ⊗ t`. -/
def tensorCharCoord (χ : G →* ℂ) (i : Fin (N + 1)) (k : Fin N)
    (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) : ℂ :=
  Fin.cases (motive := fun _ ↦ ℂ) (charCoord χ k p)
    (fun i ↦ (sumCoord i p : ℂ) * charCoord χ k p) i

/-- The map to `ℂ × ℂᴬ` with the coordinates `c(p)`, `t` and `s ⊗ t`. -/
def charMap (χ : G →* ℂ) (c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)
    (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) : EuclideanSpace ℂ (Fin ((N + 1) * N + 1)) :=
  consVec (c p : ℂ) (WithLp.toLp 2 fun a ↦
    tensorCharCoord χ (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 p)

theorem charMap_zero (χ : G →* ℂ) (c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)
    (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) : charMap χ c p 0 = (c p : ℂ) := rfl

theorem charMap_succ (χ : G →* ℂ) (c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ)
    (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) (i : Fin (N + 1)) (k : Fin N) :
    charMap χ c p (finProdFinEquiv (i, k)).succ = tensorCharCoord χ i k p := by
  change tensorCharCoord χ (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2 p = _
  rw [Equiv.symm_apply_apply]

theorem contDiff_tensorCharCoord (χ : G →* ℂ) (i : Fin (N + 1)) (k : Fin N) :
    ContDiff ℝ ∞ (tensorCharCoord χ i k) := by
  refine Fin.cases (charCoord χ k).contDiff (fun i ↦ ?_) i
  exact (ofRealCLM.contDiff.comp (sumCoord i).contDiff).mul (charCoord χ k).contDiff

theorem contDiff_charMap (χ : G →* ℂ) (c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (charMap χ c) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((N + 1) * N + 1) ↦ ℂ)).symm.contDiff.comp
    (contDiff_pi.2 fun i ↦ ?_)
  refine Fin.cases (ofRealCLM.contDiff.comp c.contDiff) (fun a ↦ ?_) i
  exact contDiff_tensorCharCoord χ _ _

theorem tensorCharCoord_shift (χ : G →* ℂ) (i : Fin (N + 1)) (k : Fin N) (g : G)
    (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) :
    tensorCharCoord χ i k (shiftRepresentation G _ g p) = χ g * tensorCharCoord χ i k p := by
  refine Fin.cases (charCoord_shift χ k g p) (fun i ↦ ?_) i
  change (sumCoord i _ : ℂ) * charCoord χ k _ = χ g * ((sumCoord i p : ℂ) * charCoord χ k p)
  rw [sumCoord_shift, charCoord_shift]
  ring

theorem charMap_shift (χ : G →* ℂ) {c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ}
    (hc : ∀ g p, c (shiftRepresentation G _ g p) = c p) (g : G)
    (p : OrbitSum G (EuclideanSpace ℝ (Fin N))) :
    charMap χ c (shiftRepresentation G _ g p) = wtVec χ g (charMap χ c p) := by
  rw [charMap, charMap, wtVec_consVec, hc]
  congr 1
  refine PiLp.ext fun a ↦ ?_
  exact tensorCharCoord_shift χ _ _ g p

/-- The fibres of the map. -/
theorem charMap_eq {χ : G →* ℂ} (h3 : Nat.card G = 3) (hχ : Function.Injective χ)
    {c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ}
    {p q : OrbitSum G (EuclideanSpace ℝ (Fin N))} (h : charMap χ c p = charMap χ c q) :
    p = q ∨ ((∀ k, charCoord χ k p = 0) ∧ (∀ k, charCoord χ k q = 0) ∧ c p = c q) := by
  have h1 (k) : charCoord χ k p = charCoord χ k q := by
    have := congrArg (fun u ↦ u (finProdFinEquiv (0, k)).succ) h
    simp only [charMap_succ] at this
    exact this
  by_cases h2 : ∀ k, charCoord χ k p = 0
  · exact Or.inr ⟨h2, fun k ↦ (h1 k).symm.trans (h2 k), ofReal_injective (congrArg (· 0) h)⟩
  · push Not at h2
    obtain ⟨k, hk⟩ := h2
    refine Or.inl (sub_eq_zero.1 (eq_zero_of_coords h3 hχ (fun k ↦ ?_) fun i ↦ ?_))
    · rw [map_sub, h1, sub_self]
    · have h4 := congrArg (fun u ↦ u (finProdFinEquiv (i.succ, k)).succ) h
      simp only [charMap_succ] at h4
      change (sumCoord i p : ℂ) * charCoord χ k p = (sumCoord i q : ℂ) * charCoord χ k q at h4
      rw [← h1 k] at h4
      rw [map_sub, ofReal_injective (mul_right_cancel₀ hk h4), sub_self]

/-- The kernel of the derivative. -/
theorem fderiv_charMap_eq_zero {χ : G →* ℂ} (h3 : Nat.card G = 3) (hχ : Function.Injective χ)
    {c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ}
    {p v : OrbitSum G (EuclideanSpace ℝ (Fin N))} (h : fderiv ℝ (charMap χ c) p v = 0) :
    v = 0 ∨ ((∀ k, charCoord χ k p = 0) ∧ ∀ k, charCoord χ k v = 0) := by
  have h0 (a : Fin ((N + 1) * N + 1)) : fderiv ℝ (fun q ↦ charMap χ c q a) p v = 0 := by
    let L : EuclideanSpace ℂ (Fin ((N + 1) * N + 1)) →L[ℝ] ℂ :=
      (EuclideanSpace.proj a : EuclideanSpace ℂ (Fin ((N + 1) * N + 1)) →L[ℂ] ℂ).restrictScalars ℝ
    have h1 := (L.hasFDerivAt.comp p
      ((contDiff_charMap χ c).differentiable (by simp) p).hasFDerivAt).fderiv
    refine (DFunLike.congr_fun h1 v).trans ?_
    change L (fderiv ℝ (charMap χ c) p v) = 0
    rw [h, map_zero]
  have h1 (k) : charCoord χ k v = 0 := by
    have h2 := h0 (finProdFinEquiv (0, k)).succ
    simp only [charMap_succ] at h2
    change fderiv ℝ (charCoord χ k) p v = 0 at h2
    rwa [ContinuousLinearMap.fderiv] at h2
  by_cases h2 : ∀ k, charCoord χ k p = 0
  · exact Or.inr ⟨h2, h1⟩
  · push Not at h2
    obtain ⟨k, hk⟩ := h2
    refine Or.inl (eq_zero_of_coords h3 hχ h1 fun i ↦ ?_)
    have h4 := h0 (finProdFinEquiv (i.succ, k)).succ
    simp only [charMap_succ] at h4
    have h5 := ((ofRealCLM.hasFDerivAt.comp p (sumCoord i).hasFDerivAt).mul
      (charCoord χ k).hasFDerivAt).fderiv
    have h6 := (DFunLike.congr_fun h5 v).symm.trans h4
    change (sumCoord i p : ℂ) * charCoord χ k v + charCoord χ k p * (sumCoord i v : ℂ) = 0 at h6
    rw [h1, mul_zero, zero_add] at h6
    exact ofReal_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hk)

/-! ### The embedding -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MulAction G M]

/-- **Equivariant embedding for isolated fixed points.** Let the group `G` of order 3 act smoothly
on the closed manifold `M` with finitely many fixed points, and suppose that no tangent vector at a
fixed point is invariant. Then `M` has a smooth equivariant embedding in `ℂ × ℂᴬ`, with the trivial
action on the first factor and the action by the injective character `χ` on the second one. -/
theorem exists_characterEmbedding {χ : G →* ℂ} (h3 : Nat.card G = 3) (hχ : Function.Injective χ)
    (hs : ∀ g : G, ContMDiff I I ∞ (g • · : M → M)) [Finite (fixedPoints G M)]
    (hT : ∀ x ∈ fixedPoints G M, ∀ v : TangentSpace I x,
      (∀ g : G, (mfderiv I I (g • · : M → M) x v : E) = (v : E)) → v = 0) :
    ∃ (A : ℕ) (j : M → EuclideanSpace ℂ (Fin (A + 1))),
      IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) ∞ j ∧
      ∀ (g : G) x, j (g • x) = wtVec χ g (j x) := by
  let τ : G →* Equiv.Perm M := MulAction.toPermHom G M
  obtain ⟨N, o, ho, heq⟩ := exists_equivariant_smooth_embedding (I := I) τ hs
  have heq' (g : G) (x : M) : o (g • x) = shiftRepresentation G _ g (o x) := heq g x
  have hfix {x : M} (h : ∀ k, charCoord χ k (o x) = 0) : x ∈ fixedPoints G M := fun g ↦
    ho.isEmbedding.injective ((heq' g x).trans (shift_eq_of_charCoord h3 hχ h g))
  let S : OrbitSum G (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun k ↦ (sumCoord (G := G) k).toLinearMap
  have hS (g : G) (p) : S (shiftRepresentation G _ g p) = S p :=
    PiLp.ext fun k ↦ sumCoord_shift k g p
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun z : {z : fixedPoints G M × fixedPoints G M // S (o z.1) ≠ S (o z.2)} ↦
      S (o z.1.1) - S (o z.1.2)) fun z ↦ sub_ne_zero.2 z.2
  let c : OrbitSum G (EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (f ∘ₗ S)
  have hc (g : G) (p) : c (shiftRepresentation G _ g p) = c p := congrArg f (hS g p)
  have hsm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin ((N + 1) * N + 1))) ∞ (charMap χ c ∘ o) :=
    (contDiff_charMap χ c).contMDiff.comp ho.contMDiff
  have hinj : Function.Injective (charMap χ c ∘ o) := by
    intro x y hxy
    rcases charMap_eq h3 hχ hxy with h | ⟨h1, h2, h4⟩
    · exact ho.isEmbedding.injective h
    · by_contra hne
      have h5 : S (o x) ≠ S (o y) := by
        intro h5
        refine hne (ho.isEmbedding.injective (sub_eq_zero.1
          (eq_zero_of_coords h3 hχ (fun k ↦ ?_) fun k ↦ ?_)))
        · rw [map_sub, h1, h2, sub_self]
        · rw [map_sub]
          exact sub_eq_zero.2 (congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u k) h5)
      refine hf ⟨(⟨x, hfix h1⟩, ⟨y, hfix h2⟩), h5⟩ ?_
      rw [map_sub]
      exact sub_eq_zero.2 h4
  refine ⟨(N + 1) * N, charMap χ c ∘ o, ⟨hsm.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_,
    (hsm.continuous.isClosedEmbedding hinj).isEmbedding⟩, fun g x ↦ ?_⟩
  · have hod : MDifferentiableAt I 𝓘(ℝ, OrbitSum G (EuclideanSpace ℝ (Fin N))) o x :=
      ho.contMDiff.mdifferentiable (by simp) x
    have hoi := ho.isImmersion.mfderiv_injective (by simp) x
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [mfderiv_comp x ((contDiff_charMap χ c).contMDiff.mdifferentiable (by simp) (o x)) hod,
      mfderiv_eq_fderiv] at hv
    rcases fderiv_charMap_eq_zero h3 hχ hv with h | ⟨h1, h2⟩
    · exact hoi (h.trans (map_zero _).symm)
    · have hx := hfix h1
      refine hT x hx v fun g ↦ ?_
      have h4 : (fun y ↦ o (g • y)) = shiftRepresentation G _ g ∘ o := funext (heq' g)
      have hgm : MDifferentiableAt I I (g • · : M → M) x := (hs g).mdifferentiable (by simp) x
      have hod' : MDifferentiableAt I 𝓘(ℝ, OrbitSum G (EuclideanSpace ℝ (Fin N))) o (g • x) :=
        ho.contMDiff.mdifferentiable (by simp) (g • x)
      have h5 := hod'.hasMFDerivAt.comp x hgm.hasMFDerivAt
      have h6 := ((shiftRepresentation G (EuclideanSpace ℝ (Fin N)) g).hasFDerivAt
        (x := o x)).hasMFDerivAt.comp x hod.hasMFDerivAt
      have h7 := hasMFDerivAt_unique h5 (h6.congr_of_eventuallyEq (.of_eq h4))
      have h8 : (mfderiv I 𝓘(ℝ, OrbitSum G (EuclideanSpace ℝ (Fin N))) o (g • x) :
          E →L[ℝ] OrbitSum G (EuclideanSpace ℝ (Fin N))) (mfderiv I I (g • · : M → M) x v : E) =
            shiftRepresentation G (EuclideanSpace ℝ (Fin N)) g
              (mfderiv I 𝓘(ℝ, OrbitSum G (EuclideanSpace ℝ (Fin N))) o x v) :=
        DFunLike.congr_fun h7 v
      replace h8 := h8.trans (shift_eq_of_charCoord h3 hχ h2 g)
      have h9 : ∀ y, y = x → ∀ w : E, (mfderiv I 𝓘(ℝ, OrbitSum G (EuclideanSpace ℝ (Fin N))) o y :
          E →L[ℝ] OrbitSum G (EuclideanSpace ℝ (Fin N))) w =
            (mfderiv I 𝓘(ℝ, OrbitSum G (EuclideanSpace ℝ (Fin N))) o x : E →L[ℝ] _) w := by
        rintro _ rfl _
        rfl
      exact hoi ((h9 _ (hx g) _).symm.trans h8)
  · exact (congrArg _ (heq' g x)).trans (charMap_shift χ hc g _)

end TopComb
