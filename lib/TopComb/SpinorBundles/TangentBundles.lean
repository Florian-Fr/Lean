module

public import TopComb.SpinorBundles.Main
public import TopComb.CircleBoundaryIndex.ClutchingBundles
public import TopComb.StageTangent.AlmostParallelizable

/-!
# Spinor bundles of stable tangent bundles

Let `M` be a smooth manifold and `V` a Euclidean space. A real tangent model of `M` is a real vector
bundle `T` in `V` over `M` with a map `L : TM → V` that maps the tangent spaces isomorphically to
the fibres of `T`. For an immersion `θ : M → V` the bundle of the images of the differentials has
this property, and `T.compl` is the normal bundle.

* `TopComb.exists_realTangentModel`: the tangent model of an immersion;
* `TopComb.RealTangentModel.powerSum_complexify`: the power sums of `(T ⊕ ℝʲ) ⊗ ℂ` are those of each
  complex tangent model of `M`;
* `TopComb.RealTangentModel.exists_fiberMap`: if `M` has a stable framing over the open subset `P`,
  then `T ⊕ ℝʲ` is trivial over `P` for all large `j`;
* `TopComb.RealTangentModel.exists_spinorBundle`: if in addition `M` is closed of dimension `d` and
  `H¹(M, P; ℤ/2) = 0`, `H²(M, P; ℤ/2) = 0`, then `T ⊕ ℝʲ` has a real Clifford bundle of rank `16^q`
  for all large `q` and `d + j = 8q`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold Module Bundle Topology TopologicalSpace
open TopComb.ProjectionBundle TopComb.AlexanderSpanier TopComb.FramedManifolds

open scoped ContDiff Manifold RealInnerProductSpace

namespace TopComb

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  (I : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Real tangent models**: a real vector bundle `T` in `V` with a map `L : TM → V` that is linear
and injective on the tangent spaces and maps `T_x M` onto the fibre of `T` over `x`. -/
structure RealTangentModel [IsManifold I 1 M] (T : ProjectionBundle M V) where
  /-- The map `L`. -/
  map : C(TangentBundle I M, V)
  isLinearMap : ∀ x, IsLinearMap ℝ fun v : TangentSpace I x ↦ map ⟨x, v⟩
  eq_zero : ∀ x (v : TangentSpace I x), map ⟨x, v⟩ = 0 → v = 0
  mem_fiber : ∀ x w, w ∈ T.fiber x ↔ ∃ v : TangentSpace I x, map ⟨x, v⟩ = w

/-- **Continuous frames of the images of the tangent spaces.** Let `L : TM → V` be linear and
injective on the tangent spaces. In a trivialization `e` of `TM` near `x₀` the maps
`A_x = L ∘ e_x⁻¹` are continuous at `x₀`. -/
theorem exists_tangentFrame [FiniteDimensional ℝ EM] [IsManifold I 1 M]
    {L : TangentBundle I M → V} (hL : Continuous L)
    (hl : ∀ x, IsLinearMap ℝ fun v : TangentSpace I x ↦ L ⟨x, v⟩) (x₀ : M) :
    ∃ A : M → EuclideanSpace ℝ (Fin (finrank ℝ EM)) →L[ℝ] V, ContinuousAt A x₀ ∧
      ∀ x, ∀ hx : x ∈ (trivializationAt EM (TangentSpace I : M → Type) x₀).baseSet, ∀ w,
        A x w = L ⟨x, ((trivializationAt EM (TangentSpace I : M → Type) x₀).linearEquivAt ℝ x
          hx).symm (toEuclidean.symm w)⟩ := by
  let e := trivializationAt EM (TangentSpace I : M → Type) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let s (x : M) : EM →ₗ[ℝ] V := ((hl x).mk' _).comp (e.symmL ℝ x).toLinearMap
  have hs (x : M) (hx : x ∈ e.baseSet) (w) : s x w = L ⟨x, e.symm x w⟩ :=
    congrArg (fun v ↦ L ⟨x, v⟩) (e.symmL_apply hx w)
  have hsc (w : EM) : ContinuousAt (fun x ↦ s x w) x₀ := by
    have h₁ : ContinuousAt (fun x ↦ L (e.toOpenPartialHomeomorph.symm (x, w))) x₀ :=
      hL.continuousAt.comp (ContinuousAt.comp (f := fun x ↦ (x, w))
        (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hx₀))
          (continuousAt_id.prodMk continuousAt_const))
    refine h₁.congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    rw [hs x hx]
    exact congrArg L (e.mk_symm hx _).symm
  refine ⟨fun x ↦ (s x ∘ₗ toEuclidean.symm.toLinearMap).toContinuousLinearMap,
    continuousAt_clm_apply.2 fun w ↦ hsc _, fun x hx w ↦ hs x hx _⟩

section Existence

variable [FiniteDimensional ℝ EM] [FiniteDimensional ℝ V]

/-- **The tangent model of an immersion** `θ : M → V`: the fibres are the images of the
differentials. -/
theorem exists_realTangentModel [IsManifold I ∞ M] {θ : M → V} (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) θ x)) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    ∃ (T : ProjectionBundle M V) (R : RealTangentModel I T),
      ∀ x (v : TangentSpace I x), R.map ⟨x, v⟩ = mfderiv I 𝓘(ℝ, V) θ x v := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let D (p : TangentBundle I M) : V := mfderiv I 𝓘(ℝ, V) θ p.proj p.2
  have hD : Continuous D :=
    (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V) (n := 0)).continuous.comp
      (hθ.continuous_tangentMap (by simp))
  have hl (x : M) : IsLinearMap ℝ fun v : TangentSpace I x ↦ D ⟨x, v⟩ :=
    (mfderiv I 𝓘(ℝ, V) θ x).toLinearMap.isLinear
  have h0 (x : M) (v : TangentSpace I x) (h : D ⟨x, v⟩ = 0) : v = 0 :=
    hi x (h.trans (map_zero _).symm)
  obtain ⟨T, hT⟩ := exists_projectionBundle_of_frames
    (W := EuclideanSpace ℝ (Fin (finrank ℝ EM)))
    (fun x ↦ LinearMap.range ((hl x).mk' _)) fun x₀ ↦ by
      obtain ⟨A, hA, hA'⟩ := exists_tangentFrame I hD hl x₀
      let e := trivializationAt EM (TangentSpace I : M → Type) x₀
      refine ⟨A, hA, ?_⟩
      filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)]
        with x hx
      refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, fun w ↦ ⟨?_, ?_⟩⟩
      · rw [hA' x hx] at hw
        have h1 := h0 x _ hw
        rwa [LinearEquiv.map_eq_zero_iff, ContinuousLinearEquiv.map_eq_zero_iff] at h1
      · rintro ⟨v, rfl⟩
        refine ⟨toEuclidean (e.linearEquivAt ℝ x hx v), ?_⟩
        rw [hA' x hx, ContinuousLinearEquiv.symm_apply_apply]
        exact congrArg (fun v ↦ D ⟨x, v⟩) ((e.linearEquivAt ℝ x hx).symm_apply_apply v)
      · rintro ⟨v, rfl⟩
        exact ⟨_, (hA' x hx v).symm⟩
  exact ⟨T, ⟨⟨D, hD⟩, hl, h0, fun x w ↦ by rw [hT]; rfl⟩, fun x v ↦ rfl⟩

end Existence

namespace RealTangentModel

variable {I} [IsManifold I 1 M] {T : ProjectionBundle M V} (R : RealTangentModel I T)

/-- The map `L` on a tangent space. -/
def fiberMap (x : M) : TangentSpace I x →ₗ[ℝ] V := (R.isLinearMap x).mk' _

@[simp] theorem fiberMap_apply (x : M) (v : TangentSpace I x) : R.fiberMap x v = R.map ⟨x, v⟩ :=
  rfl

theorem fiberMap_injective (x : M) : Injective (R.fiberMap x) :=
  (injective_iff_map_eq_zero _).2 (R.eq_zero x)

theorem range_fiberMap (x : M) : LinearMap.range (R.fiberMap x) = T.fiber x :=
  Submodule.ext fun w ↦ (R.mem_fiber x w).symm

/-- The linear isomorphism of a tangent space with the fibre. -/
def fiberEquiv (x : M) : TangentSpace I x ≃ₗ[ℝ] T.fiber x :=
  (LinearEquiv.ofInjective _ (R.fiberMap_injective x)).trans (.ofEq _ _ (R.range_fiberMap x))

theorem coe_fiberEquiv (x : M) (v : TangentSpace I x) :
    (R.fiberEquiv x v : V) = R.map ⟨x, v⟩ := rfl

include R in
/-- **The rank of a tangent model** is the dimension of the manifold. -/
theorem hasRank : T.HasRank (finrank ℝ EM) := fun x ↦ (R.fiberEquiv x).finrank_eq.symm

/-- The projection of `V` to the fibre of `T`, as a map to the tangent space. -/
def toTangent (x : M) : V →ₗ[ℝ] TangentSpace I x :=
  (R.fiberEquiv x).symm.toLinearMap ∘ₗ (T.pr x).toLinearMap.codRestrict _ (T.pr_mem x)

theorem map_toTangent (x : M) (w : V) : R.map ⟨x, R.toTangent x w⟩ = T.pr x w :=
  congrArg Subtype.val ((R.fiberEquiv x).apply_symm_apply ⟨T.pr x w, T.pr_mem x w⟩)

/-- The maps to the tangent spaces depend continuously on the point. -/
theorem continuous_toTangent [FiniteDimensional ℝ EM] [FiniteDimensional ℝ V] (w : V) :
    Continuous fun x ↦ (⟨x, R.toTangent x w⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  let e := trivializationAt EM (TangentSpace I : M → Type) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  refine (FiberBundle.continuousAt_totalSpace EM _).2 ⟨continuousAt_id, ?_⟩
  obtain ⟨A, hA, hA'⟩ := exists_tangentFrame I R.map.continuous R.isLinearMap x₀
  let ad := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (finrank ℝ EM)))
    (F := V)
  have hinj (x : M) (hx : x ∈ e.baseSet) : Injective (A x) :=
    (injective_iff_map_eq_zero _).2 fun w hw ↦ by
      rw [hA' x hx] at hw
      have h1 := R.eq_zero x _ hw
      rwa [LinearEquiv.map_eq_zero_iff, ContinuousLinearEquiv.map_eq_zero_iff] at h1
  have hu (x : M) (hx : x ∈ e.baseSet) : IsUnit (ad (A x) ∘L A x) := by
    have h : Injective (ad (A x) ∘L A x) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ hinj x hx ?_
      have h₁ : ⟪A x w, A x w⟫ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact (congrArg (⟪·, w⟫) hw).trans (inner_zero_left _)
      rw [map_zero]
      exact inner_self_eq_zero.1 h₁
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨h, LinearMap.surjective_of_injective (f := (ad (A x) ∘L A x).toLinearMap) h⟩
  have h₁ : ContinuousAt (fun x ↦ ad (A x)) x₀ := ad.continuous.continuousAt.comp hA
  have h₂ : ContinuousAt (fun x ↦ Ring.inverse (ad (A x) ∘L A x)) x₀ := by
    obtain ⟨B, hB⟩ := hu x₀ hx₀
    have h₃ := NormedRing.inverse_continuousAt B
    rw [hB] at h₃
    exact ContinuousAt.comp (f := fun x ↦ ad (A x) ∘L A x) h₃ (h₁.clm_comp hA)
  have h₄ : ContinuousAt (fun x ↦ (toEuclidean (E := EM)).symm
      (Ring.inverse (ad (A x) ∘L A x) (ad (A x) w))) x₀ :=
    toEuclidean.symm.continuous.continuousAt.comp
      (h₂.clm_apply (h₁.clm_apply (continuousAt_const (y := w))))
  refine h₄.congr ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  -- the coordinates `u` of the tangent vector satisfy `A u = pr w`, hence `A^* A u = A^* w`
  set u := toEuclidean (e.linearEquivAt ℝ x hx (R.toTangent x w)) with hudef
  have h5 : A x u = T.pr x w := by
    rw [hA' x hx, hudef, ContinuousLinearEquiv.symm_apply_apply, ← R.map_toTangent]
    exact congrArg (fun v ↦ R.map ⟨x, v⟩) ((e.linearEquivAt ℝ x hx).symm_apply_apply _)
  have h6 : (ad (A x) ∘L A x) u = ad (A x) w := by
    refine ext_inner_right ℝ fun z ↦ ?_
    change ⟪ad (A x) (A x u), z⟫ = _
    rw [h5, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      T.symm, T.mem_fiber.1 ((R.mem_fiber x _).2 ⟨_, (hA' x hx z).symm⟩)]
  rw [← h6]
  have h7 : Ring.inverse (ad (A x) ∘L A x) ((ad (A x) ∘L A x) u) = u :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu x hx)) u
  rw [h7, hudef, ContinuousLinearEquiv.symm_apply_apply]
  exact e.linearEquivAt_apply x hx _

include R in
/-- **The power sums of `(T ⊕ ℝʲ) ⊗ ℂ`** are those of each complex tangent model of the manifold. -/
theorem powerSum_complexify [IsManifold I ∞ M] [MulAction Circle M] [Nonempty M]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ V] {n : ℕ} {E : StageTangent.CircleBundle M n}
    (S : StageTangent.TangentModel I E) {j : ℕ} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (WithLp 2 (V × EuclideanSpace ℝ (Fin j)))) {k : ℕ} (hk : 0 < k) :
    CircleSigns.powerSum
        (StageTangent.polyOf ℂ ((T.sum (trivial M (EuclideanSpace ℝ (Fin j)))).complexify b)) k =
      CircleSigns.powerSum (StageTangent.polyOf ℂ E.bundle) k := by
  refine S.powerSum_complexify b (m := j) (s := fun x ↦ (R.toTangent x ∘ₗ
    (WithLp.fstL 2 ℝ V (EuclideanSpace ℝ (Fin j))).toLinearMap).prod
      ((EuclideanSpace.equiv (Fin j) ℝ).toLinearMap ∘ₗ
        (WithLp.sndL 2 ℝ V (EuclideanSpace ℝ (Fin j))).toLinearMap))
    (fun x v hv h ↦ ?_) (fun w ↦ R.continuous_toTangent _) (fun w ↦ continuous_const) ?_ hk
  · have h1 : R.toTangent x v.fst = 0 := congrArg Prod.fst h
    have h2 : v.snd = 0 := (EuclideanSpace.equiv (Fin j) ℝ).map_eq_zero_iff.1 (congrArg Prod.snd h)
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ h2)
    change v.fst = 0
    rw [← T.mem_fiber.1 (T.mem_fiber_sum.1 hv).1, ← R.map_toTangent, h1]
    exact (R.isLinearMap x).map_zero
  · have h := R.hasRank.sum (hasRank_trivial (X := M) (V := EuclideanSpace ℝ (Fin j)))
    rwa [finrank_euclideanSpace_fin] at h

end RealTangentModel

section Framing

variable {I} [FiniteDimensional ℝ EM] [IsManifold I ∞ M] {T : ProjectionBundle M V}

/-- **Stable framings trivialize the stable tangent bundle.** If the open subset `P` of `M` has a
stable framing, the restriction of `T ⊕ ℝʲ` to `P` is trivial for all large `j`. -/
theorem RealTangentModel.exists_fiberMap
    (R : haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp); RealTangentModel I T)
    {P : Opens M} {F W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (h : haveI : IsManifold I 1 P := .of_le (n := ∞) (by simp); HasFraming I P F W) :
    ∃ j₀, ∀ j ≥ j₀, Nonempty (FiberMap (.id (P : Set M))
      (trivial (P : Set M) (EuclideanSpace ℝ (Fin (finrank ℝ EM + j))))
      ((T.sum (trivial M (EuclideanSpace ℝ (Fin j)))).pullback (incl (P : Set M)))) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 P := .of_le (n := ∞) (by simp)
  obtain ⟨m, n, s, hs, hs₁, hs₂⟩ := StageTangent.exists_inverse_framing h
  refine ⟨m, fun j hj ↦ ?_⟩
  rcases isEmpty_or_nonempty P with hP | ⟨⟨x₀⟩⟩
  · exact ⟨⟨.const _ 0, fun x ↦ hP.elim x, fun x ↦ hP.elim x⟩⟩
  have hn : n = finrank ℝ EM + m := by
    have h1 := (LinearEquiv.ofBijective (s x₀) (hs x₀)).finrank_eq
    rwa [finrank_fin_fun, show finrank ℝ (TangentSpace I x₀ × (Fin m → ℝ)) = finrank ℝ EM + m from
      (finrank_prod (R := ℝ) (M := EM)).trans (by rw [finrank_fin_fun])] at h1
  let e : EuclideanSpace ℝ (Fin (finrank ℝ EM + j)) ≃L[ℝ] (Fin n → ℝ) × (Fin (j - m) → ℝ) :=
    .ofFinrankEq (by simp; omega)
  let g : ((Fin m → ℝ) × (Fin (j - m) → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin j) :=
    .ofFinrankEq (by simp; omega)
  let i : P → M := Subtype.val
  have hi : Continuous (tangentMap I I i) :=
    (contMDiff_subtype_val (n := ∞)).continuous_tangentMap (by simp)
  have hii (x : P) : Injective (mfderiv I I i x) := by
    rw [← (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := P)
      ).mfderivToContinuousLinearEquiv_coe (by simp) x]
    exact ContinuousLinearEquiv.injective _
  let A (x : P) : EuclideanSpace ℝ (Fin (finrank ℝ EM + j)) →ₗ[ℝ]
      WithLp 2 (V × EuclideanSpace ℝ (Fin j)) :=
    (WithLp.linearEquiv 2 ℝ (V × EuclideanSpace ℝ (Fin j))).symm.toLinearMap ∘ₗ
      ((R.fiberMap (i x) ∘ₗ (mfderiv I I i x).toLinearMap ∘ₗ .fst ℝ _ _ ∘ₗ s x ∘ₗ
        .fst ℝ _ _).prod (g.toLinearMap ∘ₗ ((LinearMap.snd ℝ _ _ ∘ₗ s x).prodMap .id))) ∘ₗ
          e.toLinearMap
  have hA (x : P) (v) : A x v = WithLp.toLp 2
      (R.map (tangentMap I I i ⟨x, (s x (e v).1).1⟩), g ((s x (e v).1).2, (e v).2)) := rfl
  have hAc : Continuous fun x ↦ (A x).toContinuousLinearMap :=
    continuous_clm_apply.2 fun v ↦ by
      change Continuous fun x ↦ A x v
      simp only [hA]
      exact (WithLp.prod_continuous_toLp 2 _ _).comp
        ((R.map.continuous.comp (hi.comp (hs₁ _))).prodMk
          (g.continuous.comp ((hs₂ _).prodMk continuous_const)))
  refine ⟨⟨⟨_, hAc⟩, fun x v _ ↦ ?_, fun x v _ hv ↦ ?_⟩⟩
  · refine (T.mem_fiber_sum (x := i x)).2 ⟨(R.mem_fiber _ _).2 ⟨_, rfl⟩, ?_⟩
    rw [fiber_trivial]
    exact Submodule.mem_top
  · have h1 : R.map ⟨i x, mfderiv I I i x (s x (e v).1).1⟩ = 0 := congrArg WithLp.fst hv
    have h2 : g ((s x (e v).1).2, (e v).2) = 0 := congrArg WithLp.snd hv
    have h3 := Prod.ext_iff.1 (g.map_eq_zero_iff.1 h2)
    have h4 : (s x (e v).1).1 = 0 := hii x ((R.eq_zero _ _ h1).trans (map_zero _).symm)
    have h5 : (e v).1 = 0 := (hs x).1 ((Prod.ext h4 h3.1).trans (map_zero _).symm)
    exact e.map_eq_zero_iff.1 (Prod.ext h5 h3.2)

end Framing

/-- **Spinor bundles of stable tangent bundles.** Let `C` be a closed smooth manifold of dimension
`d` with a tangent model `T`, and let `P` be an open subset with a stable framing and with
`H¹(C, P; ℤ/2) = 0` and `H²(C, P; ℤ/2) = 0`. For all large `q` and `d + j = 8q` the bundle
`T ⊕ ℝʲ` has a real Clifford bundle of rank `16^q`. -/
theorem RealTangentModel.exists_spinorBundle [FiniteDimensional ℝ V] {d : ℕ} {C : Type}
    [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) C] [IsManifold (𝓡 d) ∞ C] {T : ProjectionBundle C V}
    (R : haveI : IsManifold (𝓡 d) 1 C := .of_le (n := ∞) (by simp); RealTangentModel (𝓡 d) T)
    {P : Opens C} {F W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (h : haveI : IsManifold (𝓡 d) 1 P := .of_le (n := ∞) (by simp); HasFraming (𝓡 d) P F W)
    (h₁ : Subsingleton (PairH (ZMod 2) C (P : Set C) 1))
    (h₂ : Subsingleton (PairH (ZMod 2) C (P : Set C) 2)) :
    ∃ q₀, ∀ q ≥ q₀, ∀ j, d + j = 8 * q → ∃ (N : ℕ)
      (S : CliffordBundle ℝ (T.sum (trivial C (EuclideanSpace ℝ (Fin j)))) (Fin N)),
        S.HasRank (16 ^ q) := by
  have : IsManifold (𝓡 d) 1 C := .of_le (n := ∞) (by simp)
  obtain ⟨j₀, hj₀⟩ := R.exists_fiberMap h
  refine ⟨d + j₀, fun q hq j hj ↦ ?_⟩
  obtain ⟨φ⟩ := hj₀ j (by omega)
  have hr := R.hasRank.sum (hasRank_trivial (X := C) (V := EuclideanSpace ℝ (Fin j)))
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hj] at hr
  rw [finrank_euclideanSpace_fin, hj] at φ
  exact exists_spinorBundle_of_subsingleton (EuclideanSpace ℝ (Fin d)) hr φ h₁ h₂

end TopComb
