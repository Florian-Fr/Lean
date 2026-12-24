module

public import TopComb.TransformationGroups.SmoothNormalBundles.TangentSubspace
public import TopComb.TransformationGroups.VectorBundle.Pullback

/-!
# The normal bundle of a submanifold

Let `A` be a submanifold of the smooth manifold `M`, whose components may have different dimensions
(`IsSmoothSubmanifold`). The normal space of `A` at `x ∈ A` is `T_x M / T_x A`, and the normal
bundle `ν(A, M)` is the vector bundle over `A` with these fibres; its total space has the quotient
topology of the restriction of the tangent bundle of `M` to `A`.

* `SubmanifoldNormalSpace IM A x`: the space `T_x M / T_x A`;
* `normalClass IM A`: the map `TM|_A → ν(A, M)`; `isOpenQuotientMap_normalClass`: it is an open
  quotient map;
* `submanifoldNormalBundle hA`: the normal bundle, a vector bundle whose rank is locally constant.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold Module Filter

open scoped ContDiff Manifold

namespace TopComb

open LinearBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The normal space `T_x M / T_x A` at `x` of a subset `A` of the manifold `M`. -/
abbrev SubmanifoldNormalSpace (A : Set M) (x : M) : Type _ :=
  TangentSpace IM x ⧸ subsetTangentSpace IM A x

/-- The map from the restriction of the tangent bundle of `M` to `A` to the family of the normal
spaces: a tangent vector `v ∈ T_x M`, `x ∈ A`, goes to its class in `T_x M / T_x A`. -/
def normalClass (A : Set M) (p : {p : TangentBundle IM M // p.proj ∈ A}) :
    LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y) :=
  ⟨⟨p.1.proj, p.2⟩, Submodule.Quotient.mk p.1.2⟩

variable {IM}

/-- Every element of a normal space is the class of a tangent vector. -/
theorem normalClass_surjective (A : Set M) : Surjective (normalClass IM A) := by
  rintro ⟨y, n⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ n
  exact ⟨⟨⟨(y : M), v⟩, y.2⟩, rfl⟩

variable [IsManifold IM ∞ M]

variable (IM) in
/-- The quotient topology on the union of the normal spaces of `A`, from the restriction of the
tangent bundle of `M` to `A`. -/
abbrev normalTopology (A : Set M) :
    TopologicalSpace (LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y)) :=
  .coinduced (normalClass IM A) inferInstance

omit [IsManifold IM ∞ M] in
/-- **Frames of the tangent bundle from charts.** A local diffeomorphism `f` at `x` with values in
the model space trivializes the tangent bundle over an open neighbourhood `U` of `x`: there are
maps `D : TM → ℝⁿ`, continuous over `U`, and `R : M × ℝⁿ → TM`, continuous on `U × ℝⁿ`, such that
`D` is the differential of `f` on `T_z M` for `z ∈ U`, an isomorphism with the inverse `R(z, ·)`. -/
theorem exists_tangent_frame [IsManifold IM 1 M] {f : M → EM} {x : M}
    (hf : IsLocalDiffeomorphAt IM 𝓘(ℝ, EM) ∞ f x) :
    ∃ (U : Set M) (D : TangentBundle IM M → EM) (R : M × EM → EM), IsOpen U ∧ x ∈ U ∧
      ContinuousOn D (TotalSpace.proj ⁻¹' U) ∧
      ContinuousOn (fun q : M × EM ↦ (⟨q.1, R q⟩ : TangentBundle IM M)) (U ×ˢ univ) ∧
      ∀ z ∈ U, IsLocalDiffeomorphAt IM 𝓘(ℝ, EM) ∞ f z ∧ ∃ e : TangentSpace IM z ≃L[ℝ] EM,
        (∀ v, (mfderiv IM 𝓘(ℝ, EM) f z v : EM) = e v) ∧ (∀ v, D ⟨z, v⟩ = e v) ∧
          ∀ w, (R (z, w) : EM) = e.symm w := by
  have hinv := hf.localInverse_isLocalDiffeomorphAt
  set g := hf.localInverse
  have hev : ∀ᶠ z in 𝓝 x, IsLocalDiffeomorphAt IM 𝓘(ℝ, EM) ∞ f z ∧ g ∘ f =ᶠ[𝓝 z] id ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, EM) IM ∞ g (f z) := by
    filter_upwards [hf.eventually, hf.localInverse_eventuallyEq_left.eventually_nhds,
      (hf.mdifferentiableAt (by simp)).continuousAt.eventually hinv.eventually] with z h1 h2 h3
      using ⟨h1, h2, h3⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
  refine ⟨U, fun p ↦ (mfderiv IM 𝓘(ℝ, EM) f p.proj p.2 : EM),
    fun q ↦ (mfderiv 𝓘(ℝ, EM) IM g (f q.1) q.2 : EM), hUo, hxU, fun p hp ↦ ?_, fun q hq ↦ ?_,
    fun z hz ↦ ⟨(hU z hz).1, (hU z hz).1.mfderivToContinuousLinearEquiv (by simp), fun v ↦ rfl,
      fun v ↦ rfl, fun w ↦ ?_⟩⟩
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 := (hU p.proj hp).1.contMDiffAt.continuousAt_tangentMap (by simp)
    exact (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EM)).continuous).continuousAt.comp h1
  · refine ContinuousAt.continuousWithinAt ?_
    have hz := hU q.1 hq.1
    have h1 : ContinuousAt (tangentMap 𝓘(ℝ, EM) IM g) (⟨f q.1, q.2⟩ : TangentBundle 𝓘(ℝ, EM) EM) :=
      hz.2.2.contMDiffAt.continuousAt_tangentMap (by simp)
    have h2 : ContinuousAt (fun q : M × EM ↦ (⟨f q.1, q.2⟩ : TangentBundle 𝓘(ℝ, EM) EM)) q :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EM)).symm.continuous.continuousAt.comp
        (((hz.1.mdifferentiableAt (by simp)).continuousAt.comp continuousAt_fst).prodMk
          continuousAt_snd)
    refine (ContinuousAt.comp (f := fun q : M × EM ↦ (⟨f q.1, q.2⟩ : TangentBundle 𝓘(ℝ, EM) EM))
      h1 h2).congr ?_
    filter_upwards [continuousAt_fst.eventually hz.2.1] with q' hq'
    have hq'' : g (f q'.1) = q'.1 := hq'
    change (⟨g (f q'.1), (mfderiv 𝓘(ℝ, EM) IM g (f q'.1) q'.2 : EM)⟩ : TangentBundle IM M) = _
    rw [hq'']
  · have hz' := hU z hz
    let e := hz'.1.mfderivToContinuousLinearEquiv (n := ∞) (by simp)
    have h1 : ∀ v : TangentSpace IM z,
        (mfderiv 𝓘(ℝ, EM) IM g (f z) (mfderiv IM 𝓘(ℝ, EM) f z v) : EM) = v := fun v ↦ by
      refine (mfderiv_comp_apply z (hz'.2.2.mdifferentiableAt (by simp))
        (hz'.1.mdifferentiableAt (by simp)) v).symm.trans ?_
      have h3 : (mfderiv IM IM (g ∘ f) z : EM →L[ℝ] EM) = mfderiv IM IM id z :=
        hz'.2.1.mfderiv_eq
      exact (congrArg (fun T : EM →L[ℝ] EM ↦ T v) h3).trans
        (congrArg (fun T : EM →L[ℝ] EM ↦ T v) (mfderiv_id (I := IM) (x := z)))
    have h2 := h1 (e.symm w)
    have h3 : (mfderiv IM 𝓘(ℝ, EM) f z (e.symm w) : EM) = w := e.apply_symm_apply w
    exact (congrArg (fun u : EM ↦ (mfderiv 𝓘(ℝ, EM) IM g (f z) u : EM)) h3).symm.trans h2

variable [FiniteDimensional ℝ EM]

/-- **Local structure of the normal bundle.** Near a point `x` of a submanifold `A` the normal
spaces of `A` have continuous coordinates in `ℝⁿ/L`, where `A` is given by the subspace `L` in a
chart; moreover every tangent vector at `x` is the value of a local section of `TM|_A → ν(A, M)`,
continuous at its class. -/
theorem exists_normal_frame {A : Set M} {d : ℕ} (x : A) (hA : IsSubmanifoldAt IM A x d) :
    letI := normalTopology IM A
    ∃ (L : Submodule ℝ EM) (φ : LocalFrame ℝ (fun y : A ↦ SubmanifoldNormalSpace IM A y) (EM ⧸ L)),
      finrank ℝ L = d ∧ x ∈ φ.base ∧ ∀ p : {p : TangentBundle IM M // p.proj ∈ A},
        p.1.proj = x → ∃ S : LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y) →
          {p : TangentBundle IM M // p.proj ∈ A}, ContinuousAt S (normalClass IM A p) ∧
            S (normalClass IM A p) = p ∧ ∀ᶠ e in 𝓝 (normalClass IM A p),
              normalClass IM A (S e) = e := by
  let _ := normalTopology IM A
  have hq : IsQuotientMap (normalClass IM A) := ⟨⟨rfl⟩, normalClass_surjective A⟩
  have hπ : Continuous (TotalSpace.proj :
      LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y) → A) :=
    hq.continuous_iff.2 (((FiberBundle.continuous_proj EM (TangentSpace IM)).comp
      continuous_subtype_val).subtype_mk _)
  obtain ⟨f, L, hf, hL, hfA⟩ := hA
  obtain ⟨U₀, D, R, hU₀, hxU₀, hD, hR, hDR⟩ := exists_tangent_frame hf
  obtain ⟨U₁, hU₁, hU₁o, hxU₁⟩ := eventually_nhds_iff.1 hfA.eventually_nhds
  let U : Set A := Subtype.val ⁻¹' (U₀ ∩ U₁)
  have hU : IsOpen U := (hU₀.inter hU₁o).preimage continuous_subtype_val
  have hxU : x ∈ U := ⟨hxU₀, hxU₁⟩
  -- The coordinates and the frame of the normal spaces.
  obtain ⟨s, hs⟩ := L.mkQ.exists_rightInverse_of_surjective L.range_mkQ
  have hs' : ∀ w, L.mkQ (s w) = w := fun w ↦ LinearMap.congr_fun hs w
  have : IsClosed (L : Set EM) := L.isClosed_of_finiteDimensional
  have : T2Space (EM ⧸ L) := inferInstance
  have hsc : Continuous s := s.continuous_of_finiteDimensional
  have hmkc : Continuous L.mkQ := L.mkQ.continuous_of_finiteDimensional
  let c : LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y) → EM ⧸ L :=
    fun e ↦ L.mkQ (D ⟨e.proj, Quotient.out e.2⟩)
  let r : A × EM → {p : TangentBundle IM M // p.proj ∈ A} := fun q ↦ ⟨⟨q.1, R (q.1, q.2)⟩, q.1.2⟩
  have hrc : ContinuousOn r (U ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    rw [continuousOn_iff_continuous_domRestrict] at hR
    exact hR.comp (f := fun q : ↥(U ×ˢ (univ : Set EM)) ↦
      (⟨((q.1.1 : M), q.1.2), ⟨q.2.1.1, mem_univ _⟩⟩ : ↥(U₀ ×ˢ (univ : Set EM)))) (by fun_prop)
  have key : ∀ y ∈ U, ∃ (e : TangentSpace IM (y : M) ≃L[ℝ] EM)
      (Λ : SubmanifoldNormalSpace IM A y ≃ₗ[ℝ] EM ⧸ L),
      (∀ v, D ⟨y, v⟩ = e v) ∧ (∀ w, (R ((y : M), w) : EM) = e.symm w) ∧
        (∀ v, Λ (Submodule.Quotient.mk v) = L.mkQ (e v)) ∧ ∀ n, c ⟨y, n⟩ = Λ n := by
    intro y hy
    obtain ⟨hfy, e, he, heD, heR⟩ := hDR y hy.1
    have hS : (subsetTangentSpace IM A (y : M)).map (e.toLinearEquiv : TangentSpace IM (y : M) →ₗ[ℝ]
        EM) = L := by
      ext w
      refine (Submodule.mem_map_equiv (p := subsetTangentSpace IM A (y : M))
        (e := e.toLinearEquiv)).trans ?_
      rw [mem_subsetTangentSpace_iff y.2 hfy (hU₁ y hy.2), he]
      exact iff_of_eq (congrArg (· ∈ L) (e.apply_symm_apply w))
    let Λ : SubmanifoldNormalSpace IM A y ≃ₗ[ℝ] EM ⧸ L :=
      Submodule.Quotient.equiv _ _ e.toLinearEquiv hS
    refine ⟨e, Λ, heD, heR, fun v ↦ rfl, fun n ↦ ?_⟩
    have h1 : Λ (Submodule.Quotient.mk (Quotient.out n)) = L.mkQ (e (Quotient.out n)) := rfl
    have h2 : (Submodule.Quotient.mk (Quotient.out n) : SubmanifoldNormalSpace IM A y) = n :=
      Quotient.out_eq n
    rw [h2] at h1
    exact (congrArg L.mkQ (heD _)).trans h1.symm
  have hcq : ∀ p : {p : TangentBundle IM M // p.proj ∈ A}, (⟨p.1.proj, p.2⟩ : A) ∈ U →
      c (normalClass IM A p) = L.mkQ (D p.1) := fun p hp ↦ by
    obtain ⟨e, Λ, h1, -, h2, h3⟩ := key _ hp
    exact (h3 _).trans ((h2 _).trans (congrArg L.mkQ (h1 _).symm))
  have hqr : ∀ y ∈ U, ∀ w : EM, c (normalClass IM A (r (y, w))) = L.mkQ w := fun y hy w ↦ by
    obtain ⟨e, Λ, h1, h1', h2, h3⟩ := key y hy
    refine (hcq _ hy).trans (congrArg L.mkQ ?_)
    refine (h1 _).trans ?_
    rw [h1']
    exact e.apply_symm_apply w
  have hcinj : ∀ y ∈ U, ∀ n n' : SubmanifoldNormalSpace IM A y, c ⟨y, n⟩ = c ⟨y, n'⟩ → n = n' :=
    fun y hy n n' h ↦ by
      obtain ⟨e, Λ, -, -, -, h3⟩ := key y hy
      exact Λ.injective (by rw [← h3, ← h3, h])
  have hcc : ContinuousOn c (TotalSpace.proj ⁻¹' U) := by
    rw [hq.continuousOn_isOpen_iff (hU.preimage hπ)]
    have h1 : ContinuousOn (fun p : {p : TangentBundle IM M // p.proj ∈ A} ↦ L.mkQ (D p.1))
        (normalClass IM A ⁻¹' (TotalSpace.proj ⁻¹' U)) :=
      hmkc.comp_continuousOn (hD.comp continuous_subtype_val.continuousOn fun p hp ↦ hp.1)
    exact h1.congr fun p hp ↦ hcq p hp
  let φ : LocalFrame ℝ (fun y : A ↦ SubmanifoldNormalSpace IM A y) (EM ⧸ L) :=
    .ofMaps hU c (fun q ↦ normalClass IM A (r (q.1, s q.2))) hcc
      (hq.continuous.comp_continuousOn (hrc.comp
        (continuous_fst.prodMk (hsc.comp continuous_snd)).continuousOn
        fun q hq ↦ ⟨hq.1, mem_univ _⟩)) fun y hy ↦ by
          obtain ⟨e, Λ, h1, h1', h2, h3⟩ := key y hy
          refine ⟨Λ, h3, fun w ↦ ?_⟩
          have h4 : (normalClass IM A (r (y, s w))) = ⟨y, (normalClass IM A (r (y, s w))).2⟩ := rfl
          rw [h4]
          refine congrArg _ (Λ.injective ?_)
          rw [Λ.apply_symm_apply]
          exact (h3 _).symm.trans ((hqr y hy (s w)).trans (hs' w))
  refine ⟨L, φ, hL, hxU, fun p hp ↦ ?_⟩
  have hpU : (⟨p.1.proj, p.2⟩ : A) ∈ U := by
    have : (⟨p.1.proj, p.2⟩ : A) = x := Subtype.ext hp
    exact this ▸ hxU
  -- The section `e ↦ R(proj e, s(c e) + k)`, with `k ∈ L` chosen so that it passes through `p`.
  let k : EM := D p.1 - s (c (normalClass IM A p))
  have hk : L.mkQ k = 0 := by
    rw [map_sub, hs', hcq p hpU, sub_self]
  have hmem : (TotalSpace.proj : LinearBundle.Total (fun y : A ↦ SubmanifoldNormalSpace IM A y) →
      A) ⁻¹' U ∈ 𝓝 (normalClass IM A p) := (hU.preimage hπ).mem_nhds hpU
  refine ⟨fun e ↦ r (e.proj, s (c e) + k), ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun e : LinearBundle.Total
        (fun y : A ↦ SubmanifoldNormalSpace IM A y) ↦ r (e.proj, s (c e) + k))
        (TotalSpace.proj ⁻¹' U) :=
      hrc.comp (hπ.continuousOn.prodMk ((hsc.comp_continuousOn hcc).add continuousOn_const))
        fun e he ↦ ⟨he, mem_univ _⟩
    exact h1.continuousAt hmem
  · obtain ⟨e, Λ, h1, h1', h2, h3⟩ := key _ hpU
    have h4 : s (c (normalClass IM A p)) + k = D p.1 := add_sub_cancel _ _
    have h5 : (R (p.1.proj, D p.1) : EM) = p.1.2 := by
      rw [h1' (D p.1)]
      exact (congrArg e.symm (h1 p.1.2)).trans (e.symm_apply_apply _)
    refine Subtype.ext ?_
    change (⟨p.1.proj, R (p.1.proj, s (c (normalClass IM A p)) + k)⟩ : TangentBundle IM M) = p.1
    rw [h4, h5]
  · filter_upwards [hmem] with e he
    obtain ⟨y, n⟩ := e
    refine congrArg (TotalSpace.mk (F := Unit) y) (hcinj y he _ _ ?_)
    refine (hqr y he _).trans ?_
    rw [map_add, hk, add_zero, hs']

/-- For a submanifold `A` the map `TM|_A → ν(A, M)` is an open quotient map. -/
theorem isOpenQuotientMap_normalClass {A : Set M} (hA : IsSmoothSubmanifold IM A) :
    letI := normalTopology IM A
    IsOpenQuotientMap (normalClass IM A) := by
  let _ := normalTopology IM A
  refine ⟨normalClass_surjective A, continuous_coinduced_rng, ?_⟩
  refine IsOpenMap.of_nhds_le fun p ↦ ?_
  obtain ⟨d, hd⟩ := hA p.1.proj p.2
  obtain ⟨-, -, -, -, h⟩ := exists_normal_frame ⟨p.1.proj, p.2⟩ hd
  obtain ⟨S, hS, hSp, hev⟩ := h p rfl
  have h1 : Tendsto S (𝓝 (normalClass IM A p)) (𝓝 p) := by
    have := hS.tendsto
    rwa [hSp] at this
  calc 𝓝 (normalClass IM A p) = map (normalClass IM A ∘ S) (𝓝 (normalClass IM A p)) := by
        conv_lhs => rw [← map_id (f := 𝓝 (normalClass IM A p))]
        exact map_congr (hev.mono fun _ h ↦ h.symm)
    _ = map (normalClass IM A) (map S (𝓝 (normalClass IM A p))) := map_map.symm
    _ ≤ map (normalClass IM A) (𝓝 p) := map_mono h1

/-- **The normal bundle** `ν(A, M)` of a submanifold `A` of the smooth manifold `M`: the vector
bundle over `A` with the fibres `T_x M / T_x A`. Its total space has the quotient topology of the
restriction of the tangent bundle of `M` to `A`. The components of `A` may have different
dimensions; the rank of the bundle is locally constant. -/
def submanifoldNormalBundle {A : Set M} (hA : IsSmoothSubmanifold IM A) : TopVectorBundle ℝ A where
  Fiber y := SubmanifoldNormalSpace IM A y
  topologicalSpace := normalTopology IM A
  exists_trivialization x := by
    let _ := normalTopology IM A
    obtain ⟨d, hd⟩ := hA x x.2
    obtain ⟨L, φ, -, hx, -⟩ := exists_normal_frame x hd
    have hπ : Continuous (π Unit (fun y : A ↦ SubmanifoldNormalSpace IM A y)) :=
      (⟨⟨rfl⟩, normalClass_surjective A⟩ : IsQuotientMap (normalClass IM A)).continuous_iff.2
        (((FiberBundle.continuous_proj EM (TangentSpace IM)).comp
          continuous_subtype_val).subtype_mk _)
    have : IsClosed (L : Set EM) := L.isClosed_of_finiteDimensional
    have : T2Space (EM ⧸ L) := inferInstance
    exact φ.exists_trivialization hπ hx

omit [IsManifold IM ∞ M] in
/-- The dimensions of `T_x M / T_x A` and of `A` at `x` add up to the dimension of `M`. -/
theorem finrank_submanifoldNormalSpace_add {A : Set M} {x : M} (hx : x ∈ A) {d : ℕ}
    (hA : IsSubmanifoldAt IM A x d) :
    finrank ℝ (SubmanifoldNormalSpace IM A x) + d = finrank ℝ EM := by
  have : FiniteDimensional ℝ (TangentSpace IM x) := inferInstanceAs (FiniteDimensional ℝ EM)
  rw [← hA.finrank_subsetTangentSpace hx]
  exact (subsetTangentSpace IM A x).finrank_quotient_add_finrank

end TopComb
