module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TopComb.ChernClasses.Complexification
public import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings
public import TopComb.StageTangent.LiftedClass
public import TopComb.StageTangent.LogCoefficients
public import TopComb.StageTangent.TangentModels

/-!
# Almost parallelizable manifolds

Let `Y` be a manifold of dimension `d` and `y₀` a point such that the tangent bundle of `Y ∖ {y₀}`
is stably trivial. Let `E` be the bundle of a tangent model of `Y`, so `E = TY ⊗ ℂ`. Over `Y ∖ {y₀}`
the bundle `E` is stably trivial, hence its Chern polynomial is `T^d` there. The restriction
`Hʲ(Y) → Hʲ(Y ∖ {y₀})` is injective for `j ≠ d`, since `Hʲ(Y, Y ∖ {y₀}) = 0`. So the power sums
`s_k(E)` vanish for `k ≥ 1` with `2k ≠ d`. If `d = 4n` with `n ≥ 1`, then

`f_1(E)^{1/2} = 1 + c s_{2n}(E) x^{2n} + …`,  `c = -B_{2n} / (4n (2n)!) ≠ 0`.

* `TopComb.StageTangent.complexifyFiberMap`, `TopComb.StageTangent.polyOf_complexify`: comparison
  with the complexification of a real bundle that is stably isomorphic to the tangent bundle;
* `TopComb.StageTangent.polyOf_of_framing`: the Chern polynomial for a stable framing;
* `TopComb.StageTangent.injective_cohomologyMap_compl_point`: the injectivity of the restriction;
* `TopComb.StageTangent.TangentModel.powerSum_eq_zero`: the vanishing of the power sums;
* `TopComb.StageTangent.TangentModel.powerSum_complexify`: the power sums of the complexification of
  a real bundle that is stably isomorphic to the tangent bundle;
* `TopComb.StageTangent.TangentModel.coeff_tangentSeries`: the coefficients of `f_1(E)^{1/2}`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold TauCeti Module Bundle Topology CategoryTheory TopologicalSpace

open PowerSeries (coeff)

open scoped ContDiff Manifold Nat

namespace TopComb.StageTangent

open StageLocalization CircleSigns

/-- The power sums `s_k` of `Tʳ` vanish for `k ≥ 1`. -/
theorem powerSum_X_pow {A : Type} [CommRing A] (r : ℕ) {k : ℕ} (hk : 0 < k) :
    CircleSigns.powerSum (Polynomial.X ^ r : Polynomial A) k = 0 := by
  nontriviality A
  have h := powerSum_prod (.replicate r (0 : A)) k
  rwa [Multiset.map_replicate, Multiset.prod_replicate, map_zero, add_zero,
    Multiset.map_replicate, Multiset.sum_replicate, zero_pow hk.ne', smul_zero] at h

section Framing

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The inverse of a framing**: linear isomorphisms `ℝⁿ → T_x M ⊕ ℝᵐ` which depend continuously on
the point `x`. -/
theorem exists_inverse_framing (h : HasFraming I M V W) :
    ∃ (m n : ℕ) (s : ∀ x : M, (Fin n → ℝ) →ₗ[ℝ] TangentSpace I x × (Fin m → ℝ)),
      (∀ x, Bijective (s x)) ∧ (∀ w, Continuous fun x ↦ (⟨x, (s x w).1⟩ : TangentBundle I M)) ∧
        ∀ w, Continuous fun x ↦ (s x w).2 := by
  have h' := h.congr (V' := Fin (finrank ℝ V) → ℝ) (W' := W) (.ofFinrankEq _ _ (by simp))
    (.refl ℝ W)
  obtain ⟨m, n, ⟨i⟩⟩ := h'.isStablyTrivial
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let D := tangentBundleOf I M
  let P := TopVectorBundle.product ℝ M (Fin m → ℝ)
  let κ := TopVectorBundle.productHomeomorph ℝ M (Fin m → ℝ)
  let ψ := TopVectorBundle.productHomeomorph ℝ M (Fin n → ℝ)
  let Φ : D.Total ≃ₜ TangentBundle I M :=
    TopVectorBundle.ofVectorBundleHomeomorph ℝ E₀ (TangentSpace I : M → Type)
  have hc (w : Fin n → ℝ) : Continuous fun x : M ↦
      (⟨x, i.inv.app x w⟩ : (D.whitneySum P).Total) :=
    i.inv.continuous_total.comp (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))
  refine ⟨m, n, fun x ↦ i.inv.app x, fun x ↦ TopVectorBundle.bijective_app_of_isIso i.inv x,
    fun w ↦ ?_, fun w ↦ ?_⟩
  · exact Φ.continuous.comp ((TopVectorBundle.continuous_whitneyFst D P).comp (hc w))
  · have h₁ := κ.continuous.comp ((TopVectorBundle.continuous_whitneySnd D P).comp (hc w))
    exact (continuous_snd.comp h₁).congr fun x ↦ rfl

variable {N : ℕ} {F : ComplexProjectionBundle M (EuclideanSpace ℂ (Fin N))}
  {L : TangentBundle I M → EuclideanSpace ℂ (Fin N)}

variable {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] {ι : Type} [Fintype ι]
  (b : OrthonormalBasis ι ℝ V₀) {R : ProjectionBundle M V₀} {m : ℕ}
  {s : ∀ x : M, V₀ →ₗ[ℝ] TangentSpace I x × (Fin m → ℝ)}

/-- **Comparison with a complexification.** Let `L` be a map on the tangent bundle of `M`, linear on
the tangent spaces, with values in the fibres of the complex bundle `F` and with
`L(a) + i L(b) ≠ 0` for `(a, b) ≠ 0`. Let `R` be a real vector bundle and `s_x : R_x → T_x M ⊕ ℝᵐ`
injective linear maps which depend continuously on `x`. The maps `(L ⊕ 1) ∘ s_x` define a fibrewise
injective map `R ⊗ ℂ → F ⊕ ℂᵐ`. -/
def complexifyFiberMap (hc : Continuous L)
    (hL : ∀ x, IsLinearMap ℝ fun v : TangentSpace I x ↦ L ⟨x, v⟩)
    (h₀ : ∀ x (a b : TangentSpace I x), L ⟨x, a⟩ + Complex.I • L ⟨x, b⟩ = 0 → a = 0 ∧ b = 0)
    (hF : ∀ x (a : TangentSpace I x), L ⟨x, a⟩ ∈ F.fiber x)
    (hs : ∀ x, ∀ v ∈ R.fiber x, s x v = 0 → v = 0)
    (hs₁ : ∀ w, Continuous fun x ↦ (⟨x, (s x w).1⟩ : TangentBundle I M))
    (hs₂ : ∀ w, Continuous fun x ↦ (s x w).2) :
    ComplexProjectionBundle.FiberMap (.id M) (R.complexify b)
      (F.sum (ComplexProjectionBundle.trivial M (EuclideanSpace ℂ (Fin m)))) :=
  let A : ∀ x : M, V₀ →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin m)) := fun x ↦
    { toFun := fun w ↦ WithLp.toLp 2 (L ⟨x, (s x w).1⟩,
        WithLp.toLp 2 fun i ↦ (((s x w).2 i : ℝ) : ℂ))
      map_add' := fun v w ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i ↦ ?_))
        · exact (congrArg (fun v : TangentSpace I x ↦ L ⟨x, v⟩)
            (congrArg Prod.fst (map_add (s x) v w))).trans ((hL x).map_add _ _)
        · change (((s x (v + w)).2 i : ℝ) : ℂ) = ((s x v).2 i : ℂ) + ((s x w).2 i : ℂ)
          rw [map_add, ← Complex.ofReal_add]
          rfl
      map_smul' := fun c w ↦ by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i ↦ ?_))
        · exact (congrArg (fun v : TangentSpace I x ↦ L ⟨x, v⟩)
            (congrArg Prod.fst (map_smul (s x) c w))).trans ((hL x).map_smul _ _)
        · change (((s x (c • w)).2 i : ℝ) : ℂ) = c • ((s x w).2 i : ℂ)
          rw [_root_.map_smul, Complex.real_smul, ← Complex.ofReal_mul]
          rfl }
  have hA (w : V₀) : Continuous fun x ↦ A x w := by
    refine (WithLp.prod_continuous_toLp 2 _ _).comp ((hc.comp (hs₁ w)).prodMk ?_)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      Complex.continuous_ofReal.comp ((continuous_apply i).comp (hs₂ w)))
  have hsum (x : M) (u : EuclideanSpace ℂ ι) : ∑ j, u j • A x (b j) =
      A x (Complexify.re b u) + Complex.I • A x (Complexify.im b u) := by
    have h₁ (w : V₀) : A x w = ∑ j, ((b.repr w j : ℝ) : ℂ) • A x (b j) := by
      conv_lhs => rw [← b.sum_repr w, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.coe_smul, _root_.map_smul]
    rw [h₁ (Complexify.re b u), h₁ (Complexify.im b u), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← add_smul, mul_comm Complex.I, Complexify.repr_re, Complexify.repr_im,
      Complex.re_add_im]
  let op : C(M, EuclideanSpace ℂ ι →L[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin m))) :=
    ⟨fun x ↦ ∑ j, (EuclideanSpace.proj j : EuclideanSpace ℂ ι →L[ℂ] ℂ).smulRight
      (A x (b j)), continuous_finsetSum _ fun j _ ↦
        ((ContinuousLinearMap.smulRightL ℂ _ _ _).continuous.comp (hA _))⟩
  have hop (x : M) (u : EuclideanSpace ℂ ι) : op x u =
      A x (Complexify.re b u) + Complex.I • A x (Complexify.im b u) := by
    rw [← hsum]
    change (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℂ ι →L[ℂ] ℂ).smulRight
      (A x (b j))) u = _
    rw [_root_.sum_apply]
    rfl
  { op := op
    mem := fun x u _ ↦ by
      rw [hop]
      refine F.mem_fiber_sum.2 ⟨?_, ?_⟩
      · exact (F.fiber x).add_mem (hF x _) ((F.fiber x).smul_mem _ (hF x _))
      · rw [ComplexProjectionBundle.fiber_trivial]
        exact Submodule.mem_top
    inj := fun x u hu₀ hu ↦ by
      rw [hop] at hu
      have h₁ := h₀ x _ _ (congrArg WithLp.fst hu)
      have h₂ (i : Fin m) : (s x (Complexify.re b u)).2 i = 0 ∧
          (s x (Complexify.im b u)).2 i = 0 := by
        have h₃ : (((s x (Complexify.re b u)).2 i : ℝ) : ℂ) +
            Complex.I * ((s x (Complexify.im b u)).2 i : ℝ) = 0 :=
          congrArg (fun w ↦ (WithLp.snd w) i) hu
        have h₄ := congrArg Complex.re h₃
        have h₅ := congrArg Complex.im h₃
        simp at h₄ h₅
        exact ⟨h₄, h₅⟩
      obtain ⟨hu₁, hu₂⟩ := (R.mem_fiber_complexify b).1 hu₀
      have h₆ := hs x _ hu₁ (Prod.ext h₁.1 (funext fun i ↦ (h₂ i).1))
      have h₇ := hs x _ hu₂ (Prod.ext h₁.2 (funext fun i ↦ (h₂ i).2))
      exact Complexify.ext_parts b (h₆.trans (map_zero _).symm) (h₇.trans (map_zero _).symm) }

theorem hasRank_trivial_fin (l : ℕ) :
    (ComplexProjectionBundle.trivial M (EuclideanSpace ℂ (Fin l))).HasRank l := by
  simpa using ComplexProjectionBundle.hasRank_trivial (X := M) (V := EuclideanSpace ℂ (Fin l))

omit [FiniteDimensional ℝ E₀] in
/-- **The Chern polynomial of a complexification and of a tangent model.** In the situation of
`complexifyFiberMap` let `r` be the rank of `F` and `r + m` the rank of `R`. Then the Chern
polynomials satisfy `C(R ⊗ ℂ) = C(F) Tᵐ`. -/
theorem polyOf_complexify [Nonempty M] (hc : Continuous L)
    (hL : ∀ x, IsLinearMap ℝ fun v : TangentSpace I x ↦ L ⟨x, v⟩)
    (h₀ : ∀ x (a b : TangentSpace I x), L ⟨x, a⟩ + Complex.I • L ⟨x, b⟩ = 0 → a = 0 ∧ b = 0)
    (hF : ∀ x (a : TangentSpace I x), L ⟨x, a⟩ ∈ F.fiber x)
    (hs : ∀ x, ∀ v ∈ R.fiber x, s x v = 0 → v = 0)
    (hs₁ : ∀ w, Continuous fun x ↦ (⟨x, (s x w).1⟩ : TangentBundle I M))
    (hs₂ : ∀ w, Continuous fun x ↦ (s x w).2) {r : ℕ} (hr : F.HasRank r)
    (hR : R.HasRank (r + m)) :
    polyOf ℂ (R.complexify b) = polyOf ℂ F * Polynomial.X ^ m := by
  have hrm := hr.sum (hasRank_trivial_fin m)
  rw [polyOf_congr ℂ (complexifyFiberMap b hc hL h₀ hF hs hs₁ hs₂) (hR.complexify b) hrm,
    polyOf_eq ℂ hrm, hr.chernPoly_sum ℂ (hasRank_trivial_fin m), polyOf_eq ℂ hr,
    ComplexProjectionBundle.chernPoly_trivial ℂ _ (by simp)]

/-- **The Chern polynomial for a stable framing.** Let `L` be a map on the tangent bundle of `M`,
linear on the tangent spaces, with values in the fibres of the complex bundle `F` and with
`L(a) + i L(b) ≠ 0` for `(a, b) ≠ 0`, and let the rank of `F` be the dimension of `M`. If the
tangent bundle of `M` has a framing `T_x M ⊕ V ≅ W`, then the Chern polynomial of `F` is a power of
`T`. -/
theorem polyOf_of_framing [Nonempty M] (h : HasFraming I M V W) (hc : Continuous L)
    (hL : ∀ x, IsLinearMap ℝ fun v : TangentSpace I x ↦ L ⟨x, v⟩)
    (h₀ : ∀ x (a b : TangentSpace I x), L ⟨x, a⟩ + Complex.I • L ⟨x, b⟩ = 0 → a = 0 ∧ b = 0)
    (hF : ∀ x (a : TangentSpace I x), L ⟨x, a⟩ ∈ F.fiber x) {r : ℕ} (hr : F.HasRank r)
    (hd : r = finrank ℝ E₀) : polyOf ℂ F = Polynomial.X ^ r := by
  obtain ⟨m, n, s, hs, hs₁, hs₂⟩ := exists_inverse_framing h
  have hmn : n = r + m := by
    obtain ⟨x⟩ := ‹Nonempty M›
    have h₁ := (LinearEquiv.ofBijective (s x) (hs x)).finrank_eq
    change finrank ℝ (Fin n → ℝ) = finrank ℝ (E₀ × (Fin m → ℝ)) at h₁
    rwa [finrank_prod, finrank_fin_fun, finrank_fin_fun, ← hd] at h₁
  let R : ProjectionBundle M (EuclideanSpace ℝ (Fin n)) := .trivial M _
  have hR : R.HasRank (r + m) := by
    rw [← hmn]
    simpa using ProjectionBundle.hasRank_trivial (X := M) (V := EuclideanSpace ℝ (Fin n))
  have hC : R.complexify (EuclideanSpace.basisFun (Fin n) ℝ) =
      ComplexProjectionBundle.trivial M (EuclideanSpace ℂ (Fin n)) := by
    refine ComplexProjectionBundle.ext_fiber fun x ↦ ?_
    rw [ComplexProjectionBundle.fiber_trivial]
    refine top_unique fun u _ ↦ (R.mem_fiber_complexify _).2 ?_
    rw [ProjectionBundle.fiber_trivial]
    exact ⟨Submodule.mem_top, Submodule.mem_top⟩
  have hp := polyOf_complexify (EuclideanSpace.basisFun (Fin n) ℝ) (R := R)
    (s := fun x ↦ (s x).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap) hc hL h₀ hF
    (fun x v _ hv ↦ WithLp.ofLp_injective 2 ((injective_iff_map_eq_zero _).1 (hs x).1 _ hv))
    (fun w ↦ hs₁ w) (fun w ↦ hs₂ w) hr hR
  rw [hC, polyOf_eq ℂ (hasRank_trivial_fin n),
    ComplexProjectionBundle.chernPoly_trivial ℂ _ (by simp), hmn, pow_add] at hp
  exact ((Polynomial.monic_X_pow m).isRegular.right hp).symm

end Framing

section Point

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [T1Space M]

/-- **The restriction to the complement of a point.** For a point `y₀` of a manifold `M` of
dimension `d` the restriction `Hʲ(M; ℂ) → Hʲ(M ∖ {y₀}; ℂ)` is injective for `j ≠ d`. -/
theorem injective_cohomologyMap_compl_point [ChartedSpace E₀ M] {y₀ : M} {U : Opens M}
    (hU : (U : Set M) = {y₀}ᶜ) {j : ℕ} (hj : j ≠ finrank ℝ E₀) :
    Injective (cohomologyMap (K := ℂ) (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
      C(U, M))) j) := by
  obtain rfl : U = ⟨{y₀}ᶜ, isOpen_compl_singleton⟩ := Opens.ext hU
  let P := TopPair.ofSubset ({y₀}ᶜ : Set (TopCat.of M))
  have h₁ := isZero_singularCohomology_complSingleton_of_ne (k := ℂ) (ModuleCat.of ℂ ℂ)
    (ModuleCat.of ℂ ℂ) (chartAt E₀ y₀) (mem_chart_source E₀ y₀) rfl hj
  have h₂ := (P.singularCohomology_exact_space (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).mono_g
    (h₁.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).1 h₂

end Point

namespace TangentModel

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction Circle M] {n : ℕ} {E : CircleBundle M n}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {y₀ : M} {U : Opens M}

/-- **The power sums of an almost parallelizable manifold.** Let the tangent bundle of `M ∖ {y₀}` be
stably trivial. Then the power sums `s_k` of the bundle `TM ⊗ ℂ` of a tangent model vanish for all
`k ≥ 1` such that `2k` is not the dimension of `M`. -/
theorem powerSum_eq_zero [IsManifold IM 1 M] [Nonempty M] (T : TangentModel IM E)
    (hU : (U : Set M) = {y₀}ᶜ) (h : HasFraming IM U V W) {k : ℕ} (hk : 0 < k)
    (hkd : 2 * k ≠ finrank ℝ EM) : CircleSigns.powerSum (polyOf ℂ E.bundle) k = 0 := by
  have hr := T.hasRank
  let i : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let _ : ChartedSpace EM HM := IM.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace EM M := ChartedSpace.comp EM HM M
  have hz : hr.powerSum ℂ k = 0 := by
    refine injective_cohomologyMap_compl_point (E₀ := EM) hU hkd ?_
    rw [map_zero]
    rcases isEmpty_or_nonempty U with hUe | hUn
    · have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (TopCat.of U) (2 * k))
      exact Subsingleton.elim _ _
    refine evenClass_injective (K := ℂ) (X := TopCat.of U) (even_two_mul k) ?_
    rw [map_zero, ← evenMap_evenClass, hr.evenClass_powerSum ℂ,
      ComplexProjectionBundle.HasRank.evenPowerSum]
    have hrU : (E.bundle.pullback i).HasRank (finrank ℝ EM) := fun x ↦ hr x.1
    have hd (x : U) : Bijective (mfderiv IM IM (Subtype.val : U → M) x) := by
      rw [← (isLocalDiffeomorph_subtype_val (I := IM) (n := ∞) (U := U)
        ).mfderivToContinuousLinearEquiv_coe (by simp) x]
      exact ContinuousLinearEquiv.bijective _
    have h₁ := polyOf_of_framing (F := E.bundle.pullback i)
      (L := fun q ↦ T.map (tangentMap IM IM (Subtype.val : U → M) q)) h
      (T.map.continuous.comp (contMDiff_subtype_val.continuous_tangentMap (n := ∞) (by simp)))
      (fun x ↦ ?_) (fun x a b hab ↦ ?_) (fun x a ↦ T.map_mem x.1 _) hrU rfl
    · have h₂ := polyOf_fiberMap ℂ (ComplexProjectionBundle.FiberMap.ofPullback _ _) hrU hr
      rw [h₁, polyOf_eq ℂ hr] at h₂
      rcases subsingleton_or_nontrivial (EvenCohomology ℂ (TopCat.of U)) with h₃ | h₃
      · exact Subsingleton.elim _ _
      refine (powerSum_map (evenMap (TopCat.ofHom i)).toRingHom
        (hr.isMonicOfRank_chernPoly ℂ).monic k).symm.trans ?_
      rw [← h₂]
      exact powerSum_X_pow _ hk
    · exact ((T.fiberMap x.1).comp (mfderiv IM IM (Subtype.val : U → M) x).toLinearMap).isLinear
    · exact (T.eq_zero_of_add hab).imp (fun h' ↦ (injective_iff_map_eq_zero _).1 (hd x).1 a h')
        fun h' ↦ (injective_iff_map_eq_zero _).1 (hd x).1 b h'
  rw [polyOf_eq ℂ hr]
  exact (hr.evenClass_powerSum ℂ k).symm.trans (by rw [hz, map_zero])

omit [IM.Boundaryless] [T2Space M] in
/-- **The power sums of a tangent model** are those of `R ⊗ ℂ` for each real vector bundle `R` with
continuous families of isomorphisms `s_x : R_x → T_x M ⊕ ℝᵐ`. -/
theorem powerSum_complexify [IsManifold IM 1 M] [Nonempty M] (T : TangentModel IM E)
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V₀) {R : ProjectionBundle M V₀} {m : ℕ}
    {s : ∀ x : M, V₀ →ₗ[ℝ] TangentSpace IM x × (Fin m → ℝ)}
    (hs : ∀ x, ∀ v ∈ R.fiber x, s x v = 0 → v = 0)
    (hs₁ : ∀ w, Continuous fun x ↦ (⟨x, (s x w).1⟩ : TangentBundle IM M))
    (hs₂ : ∀ w, Continuous fun x ↦ (s x w).2) (hR : R.HasRank (finrank ℝ EM + m)) {k : ℕ}
    (hk : 0 < k) : CircleSigns.powerSum (polyOf ℂ (R.complexify b)) k =
      CircleSigns.powerSum (polyOf ℂ E.bundle) k := by
  have hX := powerSum_X_pow (A := EvenCohomology ℂ (TopCat.of M)) m hk
  rw [polyOf_complexify b T.map.continuous T.isLinearMap (fun x a b ↦ T.eq_zero_of_add)
    T.map_mem hs hs₁ hs₂ T.hasRank hR, powerSum_mul ?_ (Polynomial.monic_X_pow m), hX, add_zero]
  rw [polyOf_eq ℂ T.hasRank]
  exact (T.hasRank.isMonicOfRank_chernPoly ℂ).monic

/-- **The class `f_1(TM ⊗ ℂ)^{1/2}` of an almost parallelizable manifold** of dimension `4m`, where
`m ≥ 1`. It is `1 + c s_{2m} x^{2m} + …` with the constant `c = -B_{2m} / (4m (2m)!)`, which is not
zero by `bernoulli_coefficient_ne_zero`. -/
theorem coeff_tangentSeries [IsManifold IM 1 M] [Nonempty M] (T : TangentModel IM E)
    (hU : (U : Set M) = {y₀}ᶜ) (h : HasFraming IM U V W) {m : ℕ} (hm : m ≠ 0)
    (hd : finrank ℝ EM = 4 * m) {j : ℕ} (hj : j ≤ 2 * m) :
    coeff j (tangentSeries E.bundle) = if j = 0 then 1 else if j = 2 * m then
      (-(bernoulli (2 * m) / (2 * (2 * m : ℕ) * (2 * m)!) : ℚ) : ℂ) •
        CircleSigns.powerSum (polyOf ℂ E.bundle) (2 * m) else 0 :=
  coeff_halfClass_localSeries_one (by omega)
    (fun _ hi hi' ↦ T.powerSum_eq_zero hU h hi (by omega)) hj

end TangentModel

end TopComb.StageTangent
