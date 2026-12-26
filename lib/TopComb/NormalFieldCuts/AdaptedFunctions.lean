module

public import TopComb.NormalFieldCuts.NormalFields
public import TopComb.NormalFieldCuts.ParametricTransversality
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Odd functions adapted to a normal field

Let `T` be a smooth involution of a manifold `M`, `F` its fixed set and `ξ` a normal field.

* `TopComb.NormalFieldCuts.IsAdapted`: a smooth function `f` with `f ∘ T = -f` is adapted to `ξ` if
  `df(ξ) > 0` at the points of `F` with `ξ ≠ 0`;
* `TopComb.NormalFieldCuts.IsOddPair`: a pair of smooth maps `h`, `k` to a Euclidean space with `h`
  invariant and `k` odd, for which `⟨h, k⟩` is adapted to `ξ`; on `F` one has `h = dk(ξ)`;
* `TopComb.NormalFieldCuts.exists_isOddPair`: such pairs exist on compact manifolds;
* `TopComb.NormalFieldCuts.exists_isAdapted`: on a closed manifold each normal field without zeros
  on `F` has an adapted function which is regular at all its zeros.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Bundle TauCeti MeasureTheory

open scoped ContDiff

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Functions adapted to a normal field** `ξ` on the fixed set of `T`: the smooth function `f`
satisfies `f ∘ T = -f`, and `df(ξ) > 0` at the fixed points of `T` where `ξ` is not zero. -/
structure IsAdapted (T : M → M) (ξ : ∀ x : M, TangentSpace I x) (f : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  odd : ∀ x, f (T x) = -f x
  pos : ∀ x, T x = x → ξ x ≠ 0 → 0 < mvfderiv I f x (ξ x)

/-- **Regular zeros**: the derivative of `f` is not zero at the zeros of `f`. -/
def HasRegularZeros (f : M → ℝ) : Prop := ∀ x, f x = 0 → mvfderiv I f x ≠ 0

variable [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Pairs of maps for a normal field** `ξ` on the fixed set `F` of `T`: the smooth map `h` is
invariant, `k ∘ T = -k`, `k` is zero exactly on `F` and has an injective derivative on the normal
spaces of `F`, and `h = dk(ξ)` on `F`. At the zeros of `ξ` this equation holds also for the
derivatives along `F`. -/
structure IsOddPair (T : M → M) (ξ : ∀ x : M, TangentSpace I x) (h k : M → V) : Prop where
  contMDiff_fst : ContMDiff I 𝓘(ℝ, V) ∞ h
  contMDiff_snd : ContMDiff I 𝓘(ℝ, V) ∞ k
  fst_invol : ∀ x, h (T x) = h x
  snd_invol : ∀ x, k (T x) = -k x
  snd_eq_zero : ∀ x, k x = 0 → T x = x
  fst_eq : ∀ x, T x = x → h x = mvfderiv I k x (ξ x)
  injective : ∀ x, T x = x → ∀ w : TangentSpace I x, (mfderiv I I T x w : E) = -(w : E) →
    mvfderiv I k x w = 0 → w = 0
  mvfderiv_fst : ∀ y ∈ zeroSet I T ξ, ∀ v : TangentSpace I y, (mfderiv I I T y v : E) = v →
    mvfderiv I h y v = mvfderiv I k y (fieldDeriv I ξ y v)

variable {I} {T : M → M} {ξ : ∀ x : M, TangentSpace I x} {h k : M → V}

namespace IsOddPair

variable (P : IsOddPair I T ξ h k)

include P

theorem snd_of_fixed {x : M} (hx : T x = x) : k x = 0 := by
  have h1 := P.snd_invol x
  rw [hx] at h1
  have h2 : (2 : ℝ) • k x = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The derivative of `⟨h, k⟩` on the fixed set. -/
theorem mvfderiv_inner {x : M} (hx : T x = x) (w : TangentSpace I x) :
    mvfderiv I (fun z => inner ℝ (h z) (k z)) x w = inner ℝ (h x) (mvfderiv I k x w) := by
  have h1 := (P.contMDiff_fst x).mdifferentiableAt (n := ∞) (by simp)
  have h2 := (P.contMDiff_snd x).mdifferentiableAt (n := ∞) (by simp)
  have h3 := h1.prodMk_space h2
  have h4 := mvfderiv_comp_apply_of_differentiableAt (I := I)
    (φ := fun p : V × V => inner ℝ p.1 p.2) (g := fun z => (h z, k z)) (x := x)
    ((contDiff_fst.inner ℝ contDiff_snd).differentiable (n := ∞) (by simp) _) h3 w
  have h5 := (ContinuousLinearMap.snd ℝ V V).mvfderiv_comp_apply h3 w
  refine h4.trans ?_
  have h6 := (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V) (p := (h x, k x))).inner ℝ
    (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V) (p := (h x, k x)))
  rw [h6.fderiv]
  change inner ℝ (h x) (mvfderiv I (fun z => (h z, k z)) x w).2 +
    inner ℝ (mvfderiv I (fun z => (h z, k z)) x w).1 (k x) = _
  rw [P.snd_of_fixed hx, inner_zero_right, add_zero]
  exact congrArg _ h5.symm

/-- **The function of a pair** is adapted to the normal field. -/
theorem isAdapted (hξ : IsNormalField I T ξ) : IsAdapted I T ξ fun x => inner ℝ (h x) (k x) where
  contMDiff := by
    exact (contDiff_fst.inner ℝ contDiff_snd).contMDiff.comp
      (P.contMDiff_fst.prodMk_space P.contMDiff_snd)
  odd x := by rw [P.fst_invol, P.snd_invol, inner_neg_right]
  pos x hx h0 := by
    rw [P.mvfderiv_inner hx, P.fst_eq x hx, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 fun h1 => h0 (P.injective x hx _ (hξ.normal x hx) h1)) 2

/-- The differential of `⟨h, k⟩` is zero at the zeros of the normal field. -/
theorem mvfderiv_eq_zero {x : M} (hx : x ∈ zeroSet I T ξ) :
    mvfderiv I (fun z => inner ℝ (h z) (k z)) x = 0 := by
  ext w
  rw [P.mvfderiv_inner hx.1, P.fst_eq x hx.1, hx.2, map_zero, inner_zero_left]
  rfl

/-- **Perturbed pairs.** For a smooth invariant function `μ` and a vector `a` the maps
`h + μ |k|² a` and `k` are a pair for the same field. -/
theorem perturb {μ : M → ℝ} (hμ : ContMDiff I 𝓘(ℝ, ℝ) ∞ μ) (hμT : ∀ x, μ (T x) = μ x) (a : V) :
    IsOddPair I T ξ (fun x => h x + (μ x * ‖k x‖ ^ 2) • a) k := by
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => ‖k x‖ ^ 2 :=
    (contDiff_norm_sq ℝ).contMDiff.comp P.contMDiff_snd
  have h2 : ContMDiff I 𝓘(ℝ, V) ∞ fun x => (μ x * ‖k x‖ ^ 2) • a :=
    (hμ.mul h1).smul contMDiff_const
  refine ⟨P.contMDiff_fst.add h2, P.contMDiff_snd, fun x => ?_, P.snd_invol, P.snd_eq_zero,
    fun x hx => ?_, P.injective, fun y hy v hv => ?_⟩
  · rw [P.fst_invol, hμT, P.snd_invol, norm_neg]
  · rw [P.snd_of_fixed hx, P.fst_eq x hx,
      show (μ x * ‖(0 : V)‖ ^ 2) • a = 0 by simp]
    exact add_zero _
  · have h3 := P.snd_of_fixed hy.1
    have h4 : mvfderiv I (fun x => ‖k x‖ ^ 2) y v = 0 := by
      refine (mvfderiv_comp_apply_of_differentiableAt (φ := fun z : V => ‖z‖ ^ 2) (g := k)
        ((contDiff_norm_sq ℝ).differentiable (n := ∞) (by simp) _)
        ((P.contMDiff_snd y).mdifferentiableAt (n := ∞) (by simp)) v).trans ?_
      have h5 : fderiv ℝ (fun z : V => ‖z‖ ^ 2) (k y) = 0 := by
        ext z
        rw [h3, fderiv_norm_sq_apply]
        simp
      rw [h5]
      rfl
    have h5 : mvfderiv I (fun x => (μ x * ‖k x‖ ^ 2) • a) y v = 0 := by
      have h6 := mvfderiv_smul (I := I) (x := y) (a := fun x => μ x * ‖k x‖ ^ 2) (g := fun _ => a)
        (((hμ.mul h1) y).mdifferentiableAt (n := ∞) (by simp)) mdifferentiableAt_const
      refine (DFunLike.congr_fun h6 v).trans ?_
      rw [mvfderiv_const, smul_zero, zero_add, ContinuousLinearMap.smulRight_apply,
        mvfderiv_fun_mul ((hμ y).mdifferentiableAt (n := ∞) (by simp))
          ((h1 y).mdifferentiableAt (n := ∞) (by simp))]
      simp [h3, h4]
    rw [mvfderiv_fun_add ((P.contMDiff_fst y).mdifferentiableAt (n := ∞) (by simp))
      ((h2 y).mdifferentiableAt (n := ∞) (by simp))]
    refine (congrArg₂ (· + ·) (P.mvfderiv_fst y hy v hv) h5).trans (add_zero _)

end IsOddPair

/-- **Existence of pairs** for a normal field on a compact manifold, possibly with boundary. -/
theorem exists_isOddPair [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) (hξ : IsNormalField I T ξ) :
    ∃ (n : ℕ) (h k : M → EuclideanSpace ℝ (Fin n)), IsOddPair I T ξ h k := by
  obtain ⟨n, j, hj, hjc, hji⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let k : M → EuclideanSpace ℝ (Fin n) := fun x => j x - j (T x)
  have hk : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ k := hj.sub (hj.comp hsm)
  let u : M → EuclideanSpace ℝ (Fin n) := fun x => mvfderiv I k x (ξ x)
  have hu : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ u := hk.mvfderiv hξ.contMDiff (by simp)
  have huT := hu.comp hsm
  have hd : ∀ {x : M} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : M → V'},
      T x = x → ContMDiff I 𝓘(ℝ, V') ∞ g → ∀ w : TangentSpace I x,
        mvfderiv I (g ∘ T) x w = mvfderiv I g x (mfderiv I I T x w : E) := by
    intro x V' _ _ g hx hg w
    exact mvfderiv_comp_apply_of_eq x ((hg x).mdifferentiableAt (n := ∞) (by simp))
      ((hsm x).mdifferentiableAt (n := ∞) (by simp)) hx w
  have h₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      fun x => (1 / 2 : ℝ) • (u x + u (T x)) :=
    (contDiff_const_smul (1 / 2 : ℝ)).contMDiff.comp (hu.add huT)
  refine ⟨n, fun x => (1 / 2 : ℝ) • (u x + u (T x)), k, h₁, hk,
    fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx w hw h0 => ?_,
    fun y hy v hv => ?_⟩
  · rw [hT x, add_comm]
  · change j (T x) - j (T (T x)) = -(j x - j (T x))
    rw [hT x, neg_sub]
  · exact (hjc.injective (sub_eq_zero.1 hx)).symm
  · rw [hx]
    change (1 / 2 : ℝ) • (u x + u x) = u x
    module
  · have h1 : mvfderiv I k x w = mvfderiv I j x w - mvfderiv I (j ∘ T) x w := by
      have h2 := mvfderiv_fun_sub ((hj x).mdifferentiableAt (n := ∞) (by simp))
        ((hj.comp hsm x).mdifferentiableAt (n := ∞) (by simp))
      exact DFunLike.congr_fun h2 w
    rw [hd hx hj, hw] at h1
    have h2 : mvfderiv I j x (-(w : E)) = -mvfderiv I j x w := map_neg (mvfderiv I j x) w
    rw [h2, h0, sub_neg_eq_add, ← two_smul ℝ] at h1
    have h3 := (smul_eq_zero.1 h1.symm).resolve_left two_ne_zero
    refine hji x ?_
    rw [map_zero, ← mvfderiv_apply_eq_mfderiv_apply]
    exact h3
  · have h1 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u y :=
      (hu y).mdifferentiableAt (n := ∞) (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (u ∘ T) y :=
      (huT y).mdifferentiableAt (n := ∞) (by simp)
    have h3 := mvfderiv_const_smul (h1.add h2) (1 / 2 : ℝ)
    refine (DFunLike.congr_fun h3 v).trans ?_
    rw [mvfderiv_add h1 h2]
    change (1 / 2 : ℝ) • (mvfderiv I u y v + mvfderiv I (u ∘ T) y v) = _
    rw [hd hy.1 hu, hv, ← mvfderiv_directional (hk y) (hξ.contMDiff y) hy.2 v]
    change (1 / 2 : ℝ) • (mvfderiv I u y v + mvfderiv I u y v) = mvfderiv I u y v
    module

omit [IsManifold I ∞ M] in
/-- **Regular zeros outside of the fixed set.** Let `f₀` and `K` be smooth on `M` and let the local
diffeomorphism `e : N → M` be defined on a manifold without boundary. For a suitable vector `a` the
function `f₀ + ⟨a, K⟩` is regular at its zeros in the image of `e` with `K ≠ 0`. -/
theorem exists_regular_perturbation [FiniteDimensional ℝ V] {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] [SecondCountableTopology N] {e : N → M} (he : ContMDiff I' I ∞ e)
    {f₀ : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀) {K : M → V} (hK : ContMDiff I 𝓘(ℝ, V) ∞ K) :
    ∃ a : V, ∀ x ∈ range e, K x ≠ 0 → f₀ x + inner ℝ (K x) a = 0 →
      mvfderiv I (fun z => f₀ z + inner ℝ (K z) a) x ≠ 0 := by
  borelize V
  have hB : ContMDiff I' 𝓘(ℝ, V →L[ℝ] ℝ) ∞ fun z => innerSL ℝ (K (e z)) :=
    (innerSL ℝ (E := V)).contDiff.contMDiff.comp (hK.comp he)
  have h1 := exists_null_set_param_manifold (I := I') (Measure.addHaar : Measure V)
    (s := f₀ ∘ e) (B := fun z => innerSL ℝ (K (e z))) (O := {z | K (e z) ≠ 0})
    (isOpen_ne_fun (hK.comp he).continuous continuous_const) (fun x _ => (hf.comp he) x)
    (fun x _ => hB x) fun x hx r => by
      refine ⟨(r / ‖K (e x)‖ ^ 2) • K (e x), ?_⟩
      have h2 : inner ℝ (K (e x)) (K (e x)) = ‖K (e x)‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [innerSL_apply_apply, inner_smul_right, h2]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  obtain ⟨a, ha⟩ := (measure_eq_zero_iff_ae_notMem.1 h1).exists
  refine ⟨a, ?_⟩
  rintro _ ⟨x, rfl⟩ hx h0 hd
  refine ha ⟨x, hx, h0, fun hs => ?_⟩
  have h2 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun z => f₀ z + inner ℝ (K z) a :=
    hf.add ((contDiff_id.inner ℝ contDiff_const).contMDiff.comp hK)
  obtain ⟨v, hv⟩ := hs 1
  have h3 := mvfderiv_comp_apply x ((h2 (e x)).mdifferentiableAt (n := ∞) (by simp))
    ((he x).mdifferentiableAt (n := ∞) (by simp)) v
  rw [hd] at h3
  exact one_ne_zero (hv.symm.trans h3)

/-- **Adapted functions on a closed manifold.** Let `ξ` be a normal field on a closed manifold.
There is a function adapted to `ξ` whose critical zeros are exactly the zeros of `ξ` on the fixed
set. -/
theorem exists_isAdapted_of_closed [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [I.Boundaryless] (hT : Function.Involutive T)
    (hsm : ContMDiff I I ∞ T) (hξ : IsNormalField I T ξ) :
    ∃ f : M → ℝ, IsAdapted I T ξ f ∧
      ∀ x, (f x = 0 ∧ mvfderiv I f x = 0) ↔ x ∈ zeroSet I T ξ := by
  obtain ⟨n, h, k, P⟩ := exists_isOddPair hT hsm hξ
  obtain ⟨a, ha⟩ := exists_regular_perturbation (I' := I) (N := M) (e := id) contMDiff_id
    (P.isAdapted hξ).contMDiff (K := fun x => ‖k x‖ ^ 2 • k x)
    (((contDiff_norm_sq ℝ).contMDiff.comp P.contMDiff_snd).smul P.contMDiff_snd)
  have P' := P.perturb (μ := fun _ => 1) contMDiff_const (fun _ => rfl) a
  have h1 : ∀ x, inner ℝ (h x + ((1 : ℝ) * ‖k x‖ ^ 2) • a) (k x) =
      inner ℝ (h x) (k x) + inner ℝ (‖k x‖ ^ 2 • k x) a := fun x => by
    rw [inner_add_left, one_mul, real_inner_smul_left, real_inner_smul_left, real_inner_comm a]
  refine ⟨_, P'.isAdapted hξ, fun x => ⟨fun ⟨h2, h3⟩ => ?_, fun hx => ⟨?_, P'.mvfderiv_eq_zero hx⟩⟩⟩
  · have h4 : T x = x := by
      by_contra h5
      have h6 : k x ≠ 0 := fun h7 => h5 (P.snd_eq_zero x h7)
      refine ha x ⟨x, rfl⟩ (smul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 h6)) h6)
        ((h1 x).symm.trans h2) ?_
      rwa [← funext h1]
    refine ⟨h4, by_contra fun h5 => ?_⟩
    have h6 := (P'.isAdapted hξ).pos x h4 h5
    rw [h3] at h6
    exact lt_irrefl _ h6
  · rw [P.snd_of_fixed hx.1, inner_zero_right]

/-- **Adapted functions with regular zeros.** For each normal field without zeros on the fixed set
of a smooth involution of a closed manifold there is an adapted function that is regular at all its
zeros. -/
theorem exists_isAdapted [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [I.Boundaryless] (hT : Function.Involutive T)
    (hsm : ContMDiff I I ∞ T) (hξ : IsNormalField I T ξ) (h0 : ∀ x, T x = x → ξ x ≠ 0) :
    ∃ f : M → ℝ, IsAdapted I T ξ f ∧ HasRegularZeros I f := by
  obtain ⟨f, h1, h2⟩ := exists_isAdapted_of_closed hT hsm hξ
  exact ⟨f, h1, fun x hx hd => h0 x ((h2 x).1 ⟨hx, hd⟩).1 ((h2 x).1 ⟨hx, hd⟩).2⟩

end TopComb.NormalFieldCuts
