module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Basic
public import TopComb.TransformationGroups.SphereInvolutions.Discs

/-!
# Equivalences of smooth involutions

* `TopComb.SmoothInvolution.Equivalent.refl`, `symm`, `trans`: the relation `≈` is an equivalence
  relation;
* `TopComb.SmoothInvolution.isEquivalence_of_point`: an equivariant diffeomorphism is an equivalence
  if it preserves the orientations at one point of the manifold and at one point of the fixed set,
  if both are connected;
* `TopComb.SmoothInvolution.conj`: transport of an involution along a diffeomorphism.

For `M = Sⁿ` these are the statements of `TopComb.TransformationGroups.SphereInvolutions.Discs` and
`TopComb.TransformationGroups.SphereInvolutions.LocalMaps` with the same names.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {C : SmoothInvolution n k P}

theorem mdifferentiable (A : SmoothInvolution n k M) : MDifferentiable (𝓡 n) (𝓡 n) A :=
  A.contMDiff.mdifferentiable (by simp)

variable {h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N} {h' : N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ P}

theorem IsEquivalence.refl (A : SmoothInvolution n k M) :
    A.IsEquivalence A (Diffeomorph.refl (𝓡 n) M ∞) :=
  ⟨fun _ => rfl, .id _, .id _⟩

theorem IsEquivalence.symm (H : A.IsEquivalence B h) : B.IsEquivalence A h.symm where
  apply_eq x := h.injective ((h.apply_symm_apply _).trans
    ((congrArg B (h.apply_symm_apply x)).symm.trans (H.apply_eq _).symm))
  preserves := H.preserves.symm h fun _ => rfl
  preserves_fixed := H.preserves_fixed.symm h H.apply_eq

theorem IsEquivalence.trans (H : A.IsEquivalence B h) (H' : B.IsEquivalence C h') :
    A.IsEquivalence C (h.trans h') where
  apply_eq x := (congrArg h' (H.apply_eq x)).trans (H'.apply_eq _)
  preserves := H'.preserves.comp H.preserves (h'.mdifferentiable (by simp))
    (h.mdifferentiable (by simp))
  preserves_fixed := H'.preserves_fixed.comp H.preserves_fixed (h'.mdifferentiable (by simp))
    (h.mdifferentiable (by simp))

theorem Equivalent.refl (A : SmoothInvolution n k M) : A.Equivalent A := ⟨_, .refl A⟩

theorem Equivalent.symm (H : A.Equivalent B) : B.Equivalent A :=
  let ⟨_, H⟩ := H
  ⟨_, H.symm⟩

theorem Equivalent.trans (H : A.Equivalent B) (H' : B.Equivalent C) : A.Equivalent C :=
  let ⟨_, H⟩ := H
  let ⟨_, H'⟩ := H'
  ⟨_, H.trans H'⟩

/-- **Equivalences and orientations.** An equivariant diffeomorphism preserves the orientations if
it does so at one point of the manifold and at one point of the fixed set, if this set is connected.
-/
theorem isEquivalence_of_point [PreconnectedSpace M] (hF : IsPreconnected {x | A x = x})
    (hc : ∀ x, h (A x) = B (h x)) {x y : M} {b : Fin n → TangentSpace (𝓡 n) x}
    (hb : A.orientation.Positive x b)
    (hb' : B.orientation.Positive (h x) fun i => mfderiv (𝓡 n) (𝓡 n) h x (b i))
    {c : Fin k → TangentSpace (𝓡 n) y} (hc₁ : A.fixedOrientation.Positive y c)
    (hc₂ : B.fixedOrientation.Positive (h y) fun i => mfderiv (𝓡 n) (𝓡 n) h y (c i)) :
    A.IsEquivalence B h :=
  ⟨hc, FixedOrientation.preserves_of_isPreconnected h.isLocalDiffeomorph mdifferentiable_id
      mdifferentiable_id (fun _ => rfl)
      (by rw [show {x : M | id x = x} = univ from eq_univ_of_forall fun _ => rfl]
          exact isPreconnected_univ) hb hb',
    FixedOrientation.preserves_of_isPreconnected h.isLocalDiffeomorph A.mdifferentiable
      B.mdifferentiable hc hF hc₁ hc₂⟩

/-- The composition of an invariant chart with an equivalence. -/
theorem IsPositiveChart.comp_isEquivalence {e : Euc n → M} (he : A.IsPositiveChart e)
    (H : A.IsEquivalence B h) : B.IsPositiveChart (h ∘ e) := by
  have hd : ∀ v w, mfderiv (𝓡 n) (𝓡 n) (h ∘ e) v w =
      mfderiv (𝓡 n) (𝓡 n) h (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) := fun v w =>
    mfderiv_comp_apply v (h.mdifferentiable (by simp) _)
      ((he.isLocalDiffeomorph v).mdifferentiableAt (by simp)) w
  refine ⟨fun v => (he.isLocalDiffeomorph v).comp _ _ (h.isLocalDiffeomorph _),
    h.injective.comp he.injective, fun v => ?_, fun v => ?_, fun v hv => ?_⟩
  · exact (congrArg h (he.apply_eq v)).trans (H.apply_eq _)
  · exact (H.preserves _ _ (he.positive v)).congr_point rfl fun i => hd v _
  · exact (H.preserves_fixed _ _ (he.fixedPositive v hv)).congr_point rfl fun i => hd v _

/-- Opposite objects of equivalent objects are equivalent. -/
theorem Equivalent.neg [NeZero n] [NeZero k] (H : A.Equivalent B) : A.neg.Equivalent B.neg :=
  let ⟨h, H⟩ := H
  ⟨h, H.apply_eq, H.preserves.reverse, H.preserves_fixed.reverse⟩

/-- **Transport of an object** along a diffeomorphism. -/
def conj (A : SmoothInvolution n k M) (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    SmoothInvolution n k N where
  toFun x := h (A (h.symm x))
  contMDiff := h.contMDiff.comp (A.contMDiff.comp h.symm.contMDiff)
  involutive x := by simp [A.involutive _]
  exists_apply_eq := let ⟨x, hx⟩ := A.exists_apply_eq; ⟨h x, by simp [hx]⟩
  orientation := A.orientation.comap h.symm.isLocalDiffeomorph mdifferentiable_id
    mdifferentiable_id fun _ => rfl
  fixedOrientation := A.fixedOrientation.comap h.symm.isLocalDiffeomorph
    ((h.contMDiff.comp (A.contMDiff.comp h.symm.contMDiff)).mdifferentiable (by simp))
    A.mdifferentiable fun _ => h.symm_apply_apply _

theorem isEquivalence_conj (A : SmoothInvolution n k M) (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    A.IsEquivalence (A.conj h) h :=
  IsEquivalence.symm (A := A.conj h) (h := h.symm)
    ⟨fun _ => h.symm_apply_apply _, fun _ _ h => h.2, fun _ _ h => h.2⟩

/-- The identity of `M` as an involution, with a given orientation. -/
def idObject [Nonempty M] (o : FixedOrientation (𝓡 n) (id : M → M) n) :
    SmoothInvolution n n M where
  toFun := id
  contMDiff := contMDiff_id
  involutive _ := rfl
  exists_apply_eq := ⟨Classical.arbitrary M, rfl⟩
  orientation := o
  fixedOrientation := o

end TopComb.SmoothInvolution
