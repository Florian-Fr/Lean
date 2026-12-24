module

public import TopComb.Index.EquivHopf.ManifoldRetraction
public import TopComb.KTheory.IsolatedFixedPoints.FrameGradings

/-!
# Gradings for stably framed manifolds

Let `M` be a manifold with a smooth embedding `j : M → V = ℂⁿ`, and suppose that `TM ⊕ ℂ` has a
continuous frame. We describe the frame by a smooth map `π : W → M` on an open subset of a vector
space `F`, a continuous section `s` of `π`, and a continuous family `κ` of linear maps `F → ℂ` such
that `(dπ, κ) : F → TM ⊕ ℂ` is bijective at the points of the section (`TopComb.StableFrame`). For a
product of spheres `W` is the product of the punctured Euclidean spaces.

If the dimension of `M` is even, then the tangent spaces of `M` in `V` have a continuous family of
gradings of the Clifford module (`TopComb.StableFrame.exists_isGrading`). If a group of order 3 acts
on the connected manifold `M` and `j` is equivariant, then this family is equivariant
(`TopComb.StableFrame.exists_equivariant_isGrading`).
-/

@[expose] public section

noncomputable section

open Topology Manifold Matrix Complex Module
open scoped ContDiff Kronecker InnerProductSpace

namespace TopComb

open Clifford

theorem consVec_add {A : ℕ} (z z' : ℂ) (v v' : EuclideanSpace ℂ (Fin A)) :
    consVec (z + z') (v + v') = consVec z v + consVec z' v' :=
  PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

theorem consVec_real_smul {A : ℕ} (r : ℝ) (z : ℂ) (v : EuclideanSpace ℂ (Fin A)) :
    consVec (r • z) (r • v) = r • consVec z v :=
  PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

theorem consVec_injective {A : ℕ} {z z' : ℂ} {v v' : EuclideanSpace ℂ (Fin A)}
    (h : consVec z v = consVec z' v') : z = z' ∧ v = v' :=
  ⟨congrArg (fun u : EuclideanSpace ℂ (Fin (A + 1)) ↦ u 0) h,
    PiLp.ext fun i ↦ congrArg (fun u : EuclideanSpace ℂ (Fin (A + 1)) ↦ u i.succ) h⟩

theorem inner_consVec {A : ℕ} (z z' : ℂ) (v v' : EuclideanSpace ℂ (Fin A)) :
    ⟪consVec z v, consVec z' v'⟫_ℝ = ⟪z, z'⟫_ℝ + ⟪v, v'⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
  [ChartedSpace H M]

/-- **A stable frame** of the manifold `M`: a smooth map `π : W → M` on an open subset `W` of a
finite-dimensional vector space `F`, a continuous section `s` of `π`, and a continuous family `κ` of
linear maps `F → ℂ` such that `(dπ, κ) : F → TM ⊕ ℂ` is bijective at the points of the section. A
basis of `F` gives a continuous frame of `TM ⊕ ℂ`. -/
structure StableFrame (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The open subset. -/
  W : Set F
  /-- The map to the manifold. -/
  π : F → M
  /-- The section. -/
  s : M → F
  /-- The linear maps. -/
  κ : M → F →L[ℝ] ℂ
  isOpen : IsOpen W
  contMDiffOn : ContMDiffOn 𝓘(ℝ, F) I ∞ π W
  continuous_s : Continuous s
  s_mem : ∀ x, s x ∈ W
  π_s : ∀ x, π (s x) = x
  continuous_κ : Continuous κ
  injective : ∀ x v, (mfderiv 𝓘(ℝ, F) I π (s x) v : E) = 0 → κ x v = 0 → v = 0
  finrank_eq : finrank ℝ F = finrank ℝ E + 2

namespace StableFrame

variable {I} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (Φ : StableFrame (M := M) I F) {A : ℕ}

/-- The tangent space of an embedded manifold as a subspace. -/
def _root_.TopComb.tangentRange (I : ModelWithCorners ℝ E H)
    (j : M → EuclideanSpace ℂ (Fin A)) (x : M) : Submodule ℝ (EuclideanSpace ℂ (Fin A)) :=
  (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin A)) j x : E →L[ℝ] EuclideanSpace ℂ (Fin A)).range

include Φ in
/-- **Gradings for a stably framed manifold.** The tangent spaces of an embedded manifold of even
dimension with a stable frame have a continuous family of gradings. -/
theorem exists_isGrading (hE : Even (finrank ℝ E)) {j : M → EuclideanSpace ℂ (Fin A)}
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin A)) ∞ j)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin A)) j x)) :
    ∃ Ω : M → Matrix (Index A) (Index A) ℂ, Continuous Ω ∧
      ∀ x, IsGrading (tangentRange I j x) (Ω x) := by
  let V := EuclideanSpace ℂ (Fin A)
  let dj (x : M) : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) j x
  let D (x : M) : F →L[ℝ] V := fderiv ℝ (j ∘ Φ.π) (Φ.s x)
  have hπ (x) : MDifferentiableAt 𝓘(ℝ, F) I Φ.π (Φ.s x) :=
    (Φ.contMDiffOn.contMDiffAt (Φ.isOpen.mem_nhds (Φ.s_mem x))).mdifferentiableAt (by simp)
  have hD (x : M) (v : F) : D x v = dj x (mfderiv 𝓘(ℝ, F) I Φ.π (Φ.s x) v : E) := by
    have h1 := (hj.mdifferentiable (by simp) (Φ.π (Φ.s x))).hasMFDerivAt.comp (Φ.s x)
      (hπ x).hasMFDerivAt
    have h2 : D x v = (mfderiv I 𝓘(ℝ, V) j (Φ.π (Φ.s x)) : E →L[ℝ] V)
        (mfderiv 𝓘(ℝ, F) I Φ.π (Φ.s x) v : E) := by
      have h4 := h1.mfderiv
      rw [mfderiv_eq_fderiv] at h4
      exact DFunLike.congr_fun h4 v
    have h3 : ∀ y, y = x → ∀ w : E, (mfderiv I 𝓘(ℝ, V) j y : E →L[ℝ] V) w = dj x w := by
      rintro _ rfl _
      rfl
    exact h2.trans (h3 _ (Φ.π_s x) _)
  have hDc : Continuous D := by
    have h1 : ContDiffOn ℝ ∞ (j ∘ Φ.π) Φ.W :=
      contMDiffOn_iff_contDiffOn.1 (hj.comp_contMDiffOn Φ.contMDiffOn)
    exact (h1.continuousOn_fderiv_of_isOpen Φ.isOpen (by simp)).comp_continuous
      Φ.continuous_s Φ.s_mem
  let L (x : M) : F →ₗ[ℝ] EuclideanSpace ℂ (Fin (A + 1)) :=
    { toFun := fun v ↦ consVec (Φ.κ x v) (D x v)
      map_add' := fun v w ↦ by rw [map_add, map_add, consVec_add]
      map_smul' := fun r v ↦ by rw [map_smul, map_smul, consVec_real_smul]; rfl }
  let P (x : M) : ℂ × E →ₗ[ℝ] EuclideanSpace ℂ (Fin (A + 1)) :=
    { toFun := fun p ↦ consVec p.1 (dj x p.2)
      map_add' := fun v w ↦ by rw [Prod.fst_add, Prod.snd_add, map_add, consVec_add]
      map_smul' := fun r v ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, map_smul, consVec_real_smul]; rfl }
  have hdj (x) {v : E} (h : dj x v = 0) : v = 0 := hinj x (h.trans (map_zero (dj x)).symm)
  have hz : consVec 0 0 = (0 : EuclideanSpace ℂ (Fin (A + 1))) :=
    PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  have hL (x) : Function.Injective (L x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨h1, h2⟩ := consVec_injective (Eq.trans hv hz.symm)
    exact Φ.injective x v (hdj x ((hD x v).symm.trans h2)) h1
  have hP (x) : Function.Injective (P x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨h1, h2⟩ := consVec_injective (Eq.trans hv hz.symm)
    exact Prod.ext h1 (hdj x h2)
  have hLP (x) : LinearMap.range (L x) = LinearMap.range (P x) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨(Φ.κ x v, (mfderiv 𝓘(ℝ, F) I Φ.π (Φ.s x) v : E)),
        congrArg (consVec (Φ.κ x v)) (hD x v).symm⟩
    · rw [LinearMap.finrank_range_of_inj (hL x), LinearMap.finrank_range_of_inj (hP x),
        finrank_prod, Complex.finrank_real_complex, Φ.finrank_eq, add_comm]
  let b := finBasis ℝ F
  have hk : Even (finrank ℝ F) := by
    rw [Φ.finrank_eq]
    exact hE.add even_two
  obtain ⟨Ω, hΩ, hg⟩ := exists_continuous_isGrading hk (f := fun i x ↦ L x (b i))
    (fun i ↦ continuous_consVec.comp ((Φ.continuous_κ.clm_apply continuous_const).prodMk
      (hDc.clm_apply continuous_const)))
    fun x ↦ b.linearIndependent.map' (L x) (LinearMap.ker_eq_bot.2 (hL x))
  refine ⟨fun x ↦ lowMat (Ω x), continuous_lowMat.comp hΩ, fun x ↦ ?_⟩
  have h1 : Submodule.span ℝ (Set.range fun i ↦ L x (b i)) = LinearMap.range (P x) := by
    rw [← hLP, ← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  have h2 := hg x
  rw [h1] at h2
  refine h2.lowMat (fun z ↦ ⟨(z, 0), congrArg (consVec z) (map_zero (dj x))⟩) ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨(0, v), rfl⟩
  · rintro v hv _ ⟨p, rfl⟩
    refine (inner_consVec p.1 0 (dj x p.2) v).trans ?_
    rw [inner_zero_right, zero_add]
    exact hv _ ⟨p.2, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The derivative of an equivariant map. -/
theorem _root_.TopComb.wtVec_mfderiv {G : Type*} [Group G] [MulAction G M] {χ : G →* ℂ}
    (hχ : ∀ g, ‖χ g‖ = 1) {j : M → EuclideanSpace ℂ (Fin (A + 1))}
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) ∞ j) {g : G}
    (hs : ContMDiff I I ∞ (g • · : M → M)) (heq : ∀ x, j (g • x) = wtVec χ g (j x)) (x : M)
    (v : E) : wtVec χ g ((mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) j x :
        E →L[ℝ] EuclideanSpace ℂ (Fin (A + 1))) v) =
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) j (g • x) :
        E →L[ℝ] EuclideanSpace ℂ (Fin (A + 1))) (mfderiv I I (g • · : M → M) x v : E) := by
  have h5 := (hj.mdifferentiable (by simp) (g • x)).hasMFDerivAt.comp x
    (hs.mdifferentiable (by simp) x).hasMFDerivAt
  have h6 := ((wtIsometry hχ g).toContinuousLinearMap.hasFDerivAt
    (x := j x)).hasMFDerivAt.comp x (hj.mdifferentiable (by simp) x).hasMFDerivAt
  have h7 := hasMFDerivAt_unique h5 (h6.congr_of_eventuallyEq (.of_eq (funext heq)))
  exact (DFunLike.congr_fun h7 v).symm

include Φ in
/-- **Equivariant gradings for a stably framed manifold.** Let a group of order 3 act smoothly on
the connected manifold `M` of even dimension with a stable frame, and let `j` be an equivariant
immersion in `ℂ × ℂᴬ`. Then the tangent spaces have a continuous equivariant family of gradings. -/
theorem exists_equivariant_isGrading [ConnectedSpace M] {G : Type*} [Group G] [MulAction G M]
    (h3 : Nat.card G = 3) {χ : G →* ℂ} (hχ : ∀ g, ‖χ g‖ = 1)
    (hs : ∀ g : G, ContMDiff I I ∞ (g • · : M → M)) (hE : Even (finrank ℝ E))
    {j : M → EuclideanSpace ℂ (Fin (A + 1))}
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) ∞ j)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℂ (Fin (A + 1))) j x))
    (heq : ∀ (g : G) x, j (g • x) = wtVec χ g (j x)) :
    ∃ Ω : M → Matrix (Index (A + 1)) (Index (A + 1)) ℂ, Continuous Ω ∧
      (∀ x, IsGrading (tangentRange I j x) (Ω x)) ∧
      ∀ g x, tubeRep χ A g * Ω x = Ω (g • x) * tubeRep χ A g := by
  obtain ⟨Ω, hc, hΩ⟩ := Φ.exists_isGrading hE hj hinj
  have : ContinuousConstSMul G M := ⟨fun g ↦ (hs g).continuous⟩
  refine ⟨Ω, hc, hΩ, tubeRep_mul_grading h3 hχ ?_ hc hΩ⟩
  rintro g x _ ⟨v, rfl⟩
  exact ⟨_, (wtVec_mfderiv hχ hj (hs g) (heq g) x v).symm⟩

end StableFrame

end TopComb
