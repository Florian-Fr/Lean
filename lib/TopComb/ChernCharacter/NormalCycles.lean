module

public import TopComb.ChernCharacter.CycleValues
public import TopComb.IndexClasses.StableClasses
public import TopComb.InvolutionInvariant.NormalFrames

/-!
# The index of a manifold and its normal bundle

Let `C` be a closed connected oriented manifold of dimension `2 m`, smoothly embedded in a
Euclidean space `V` of even dimension. The normal bundle is a normalized bundle over `C`, and `C` is
the zero set of its normal section near `C`. So the index of `C` is a stable class of the normal
bundle evaluated on `[C]`.

* `TopComb.IndexClasses.isFrameOrientation_normal`: the orientation of the normal bundle;
* `TopComb.IndexClasses.exists_normalBundle_cupIndex_eq`: if `m` is even and the codimension is at
  least `2 m + 2`, the index is `σᵐ ⟨cls_{2m}(ν), [C]⟩`, for the class `cls` of `IndexClasses/` and
  the number `σ` that compares its units with the integral classes.
-/

@[expose] public section

noncomputable section

open Topology Module Set Function TauCeti Bornology Manifold
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionInvariant
open TopComb.NormalFieldCuts
open TopComb.ComplexProjectionBundle (thomScale thomScale_ne_zero)

open TopComb.IndexClasses.IsSmoothRetraction (normalOp)

open scoped ContDiff

namespace TopComb.IndexClasses

variable {F G V C : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace C] [T2Space C] [ChartedSpace F C] [IsManifold 𝓘(ℝ, F) ∞ C]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {n : ℕ}
  {θ : C(C, V)} {O : Set V} {r : V → C}

omit [T2Space C] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ C] [FiniteDimensional ℝ V] in
/-- An orthogonal retraction is a smooth retraction onto the image. -/
theorem isSmoothRetraction_of_orthogonal
    (hr : IsOrthogonalRetraction 𝓘(ℝ, F) id (.id ℝ V) θ O r) (hθ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ θ) :
    IsSmoothRetraction O (θ ∘ r) θ
      ⟨fun x ↦ r x, continuousOn_iff_continuous_domRestrict.1 hr.contMDiffOn.continuousOn⟩ where
  isOpen := hr.isOpen
  contDiffOn _ hx := (hr.contDiffAt_comp hθ hx).contDiffWithinAt
  mem := hr.apply_mem
  apply_eq _ := rfl
  map_eq := hr.retr_apply

/-- The positive frames of the normal spaces: `a` is the sign of the orientations of `C`. -/
def posFrames (θ : C → V) (r : V → C) (M : V ≃L[ℝ] F × G) (a : C → ℝ) (x : C) : Set (G →L[ℝ] V) :=
  {l | (∀ v, fderiv ℝ (θ ∘ r) (θ x) (l v) = 0) ∧ 0 < a x * frameDet M (mvfderiv 𝓘(ℝ, F) θ x) l}

omit [FiniteDimensional ℝ V] in
/-- **The orientation of the normal bundle** of an oriented manifold in `V`. -/
theorem isFrameOrientation_normal (hr : IsOrthogonalRetraction 𝓘(ℝ, F) id (.id ℝ V) θ O r)
    (hθ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ θ) (hi : ∀ x, Injective (mvfderiv 𝓘(ℝ, F) θ x))
    (hG : 0 < finrank ℝ G) (M : V ≃L[ℝ] F × G) {μ : ∀ x : C, PairH ℝ C {x}ᶜ n →ₗ[ℝ] ℝ}
    (hμ : IsOrientationFamily μ) {t : PairH ℝ F {0}ᶜ n} (ht : t ≠ 0) (P : C(C, V →L[ℝ] V))
    (hP : ∀ x, P x = normalOp (θ ∘ r) θ x) : IsFrameOrientation P
      (posFrames θ r M fun x ↦ 1 * chartValue 𝓘(ℝ, F) (μ x) t) := by
  have ha (x : C) : 1 * chartValue 𝓘(ℝ, F) (μ x) t ≠ 0 := mul_ne_zero one_ne_zero
    (chartValue_ne_zero BoundarylessManifold.isInteriorPoint (hμ.ne_zero x) ht)
  constructor
  · intro x
    obtain ⟨l, hl, h⟩ := exists_frameDet_pos (M := M) (F := G) (ha x) (hi x)
      (D := fderiv ℝ (θ ∘ r) (θ x)) (fun v ↦ (hr.exists_fderiv_eq hθ x v).imp fun _ h ↦ h.symm)
      (hr.fderiv_retr_mvfderiv hθ x) hG
    exact ⟨l, hl, h⟩
  · rintro x l ⟨hl, -⟩ v
    rw [hP]
    change l v - fderiv ℝ (θ ∘ r) (θ x) (l v) = l v
    rw [hl, sub_zero]
  · rintro x l ⟨-, h⟩
    exact injective_right_of_frameDet (right_ne_zero_of_mul h.ne')
  · rintro x l ⟨hl, h⟩ l' ⟨hl', h'⟩ L rfl
    exact det_pos_of_frameDet h h'
  · rintro x₀ l₀ ⟨hl, h⟩ U hU
    exact (eventually_exists_frame hμ 1 t hθ (hr.fderiv_retr_idem hθ)
      (continuousAt_fderiv_comp hr hθ x₀) hl h hU).mono fun x ⟨l, hlU, hl⟩ ↦ ⟨l, hl, hlU⟩

omit [T2Space C] [IsManifold 𝓘(ℝ, F) ∞ C] [FiniteDimensional ℝ V] in
/-- The normal spaces have the dimension of `G`, for an identification of `V` with `F × G`. -/
theorem finrank_range_normalOp (hr : IsOrthogonalRetraction 𝓘(ℝ, F) id (.id ℝ V) θ O r)
    (hθ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ θ) (hi : ∀ x, Injective (mvfderiv 𝓘(ℝ, F) θ x))
    (hG : 0 < finrank ℝ G) (M : V ≃L[ℝ] F × G) (x : C) :
    finrank ℝ (normalOp (θ ∘ r) θ x : V →ₗ[ℝ] V).range = finrank ℝ G := by
  obtain ⟨l, hl, h⟩ := exists_frameDet_pos (M := M) (F := G) one_ne_zero (hi x)
    (D := fderiv ℝ (θ ∘ r) (θ x)) (fun v ↦ (hr.exists_fderiv_eq hθ x v).imp fun _ h ↦ h.symm)
    (hr.fderiv_retr_mvfderiv hθ x) hG
  have h₀ := right_ne_zero_of_mul h.ne'
  rw [← LinearMap.finrank_range_of_inj (f := (l : G →ₗ[ℝ] V)) (injective_right_of_frameDet h₀)]
  refine congrArg (fun W : Submodule ℝ V ↦ finrank ℝ W) (Submodule.ext fun v ↦ ?_)
  constructor
  · rintro ⟨w, rfl⟩
    refine exists_eq_of_frameDet h₀ (hr.fderiv_retr_mvfderiv hθ x) hl ?_
    change fderiv ℝ (θ ∘ r) (θ x) (w - fderiv ℝ (θ ∘ r) (θ x) w) = 0
    rw [map_sub, hr.fderiv_retr_idem hθ, sub_self]
  · rintro ⟨w, rfl⟩
    refine ⟨l w, ?_⟩
    change l w - fderiv ℝ (θ ∘ r) (θ x) (l w) = l w
    rw [hl, sub_zero]

/-- **The index and the normal bundle.** Let `C` be a closed connected oriented manifold of
dimension `2 m`, `m > 0` even, smoothly embedded by `θ` in the Euclidean space `V` of even
codimension at least `2 m + 2`, and let `ν` be the family of the orthogonal projections to the
normal spaces of `θ(C)`. Then `ν` is the family of a normalized bundle, and
`index C = σᵐ ⟨cls_{2m}(ν), [C]⟩`. -/
theorem exists_normalBundle_cupIndex_eq [CompactSpace C] [ConnectedSpace C] {m k : ℕ}
    (o : HomologicalOrientation C F (m + m)) (hF : finrank ℝ F = m + m) (hm : Even m) (hm₀ : m ≠ 0)
    (hθ : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ θ) (hV : finrank ℝ V = m + m + 2 * (k + 1))
    (hk : m + m + 2 ≤ 2 * (k + 1)) (ν : C(C, V →L[ℝ] V))
    (hν : ∀ x v, ν x (mvfderiv 𝓘(ℝ, F) θ x v) = 0)
    (hν' : ∀ x a, (∀ v, inner ℝ a (mvfderiv 𝓘(ℝ, F) θ x v) = 0) → ν x a = a) :
    ∃ ξ : OrBundle C, Nonempty (FibreIso ξ.P ν (.id C)) ∧
      (cupIndex (rfl : m + m = m + m) (topEval (k := ℝ) o hF) : ℝ) =
        thomScale ^ m * topEval (k := ℝ) o hF (ξ.cls (m + m)) := by
  have hθ' := hθ.contMDiff
  have hi (x) : Injective (mvfderiv 𝓘(ℝ, F) θ x) := hθ.isImmersion.mfderiv_injective (by simp) x
  obtain ⟨O, r, hr⟩ := exists_isOrthogonalRetraction (I := 𝓘(ℝ, F)) (T := id) (σ := .id ℝ V)
    (fun _ ↦ rfl) contMDiff_id (fun _ ↦ rfl) (fun _ ↦ rfl) hθ fun _ ↦ rfl
  have hr' := isSmoothRetraction_of_orthogonal hr hθ'
  let G := EuclideanSpace ℝ (Fin (2 * (k + 1)))
  have hG : finrank ℝ G = 2 * (k + 1) := finrank_euclideanSpace_fin
  have hG₀ : 0 < finrank ℝ G := by omega
  let M : V ≃L[ℝ] F × G := .ofFinrankEq (by rw [hV, finrank_prod, hF, hG])
  -- the family `ν`
  have hνr (x) : ν x = normalOp (θ ∘ r) θ x := by
    refine ContinuousLinearMap.ext fun a ↦ ?_
    obtain ⟨u, hu⟩ := hr.exists_fderiv_eq hθ' x a
    have h₁ : ν x (a - fderiv ℝ (θ ∘ r) (θ x) a) = a - fderiv ℝ (θ ∘ r) (θ x) a := by
      refine hν' x _ fun v ↦ ?_
      rw [inner_sub_left, hr.inner_fderiv hθ', hr.fderiv_retr_mvfderiv hθ', sub_self]
    rw [map_sub, hu, hν, sub_zero] at h₁
    rw [h₁, ← hu]
    rfl
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := m + m) (by omega)
  obtain ⟨μ, hμ⟩ : ∃ μ : ∀ x : C, PairH ℝ C {x}ᶜ (m + m) →ₗ[ℝ] ℝ, IsOrientationFamily μ := by
    generalize m + m = N at *
    subst hn
    exact ⟨_, isOrientationFamily_pointFunctional o hF⟩
  obtain ⟨t, ht⟩ : ∃ t : PairH ℝ F {0}ᶜ (m + m), t ≠ 0 := by
    obtain ⟨Λ, hΛ⟩ := exists_isUnitClass (V := F) (n := m + m) (k := m - 1) (by omega) hF
    exact ⟨Λ, hΛ.gen.4⟩
  have H := isFrameOrientation_normal hr hθ' hi hG₀ M hμ ht ν hνr
  have hP (x) : IsIdempotentElem (ν x) := hνr x ▸ hr'.isIdempotentElem_normalOp x
  let ξ : OrBundle C := .ofFrames ν hP (exists_bound_of_compact ν) H (fun x ↦ by
    rw [hνr]; exact finrank_range_normalOp hr hθ' hi hG₀ M x) hG.symm
  obtain ⟨O', hO, hmem, H₁⟩ := hr'.exists_isTransverseZeroSet ν hνr
  obtain ⟨c, hA, hO₁, t', hc, ht', h₁, h₂⟩ := OrBundle.exists_isCarrier (ξ := ξ) H₁
    θ (fun _ ↦ Iff.rfl) fun y h ↦ hr.retr_apply y
  obtain ⟨u, hu⟩ := exists_isUnitClass (V := V) (n := m + m + ξ.rk) (k := m + k)
    (by change _ = m + m + 2 * (k + 1); omega) hV
  obtain ⟨ε, hε, h₃⟩ := OrBundle.exists_lam_eq_topEval (ξ := ξ) H₁ hA hO₁ hc.isCycle.isBounded
    t' ht' h₁ h₂ hθ' (hr.contMDiffOn.mono hO) (fun _ ↦ rfl) hr.retr_apply o hF (by omega)
    ⟨m, rfl⟩ rfl hu
  have : ∀ q, FiniteDimensional ℝ (AbsH ℝ C q) := finiteDimensional_absH ℝ C F
  have := ChartedSpace.locallyPathConnectedSpace F C
  have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h₄ := hc.cupIndex_lam hu rfl hk rfl hm
  refine ⟨ξ, ⟨.ofEquiv (.refl ℝ V) fun _ _ ↦ rfl⟩, ?_⟩
  have h₅ : ξ.lam rfl u c = (ε * thomScale ^ m) • topEval (k := ℝ) o hF :=
    LinearMap.ext fun y ↦ by
      rw [h₃, show (m + m) / 2 = m by omega]
      rfl
  have h₆ : 0 < thomScale ^ m := hm.pow_pos thomScale_ne_zero
  rw [h₅, LinearMap.smul_apply, smul_eq_mul] at h₄
  rcases hε with rfl | rfl
  · rwa [one_mul, cupIndex_smul_of_pos _ _ h₆] at h₄
  · rw [mul_smul, neg_one_smul ℝ (_ • _), cupIndex_neg, cupIndex_smul_of_pos _ _ h₆, Int.cast_neg,
      neg_one_mul, neg_mul] at h₄
    exact neg_injective h₄

end TopComb.IndexClasses
