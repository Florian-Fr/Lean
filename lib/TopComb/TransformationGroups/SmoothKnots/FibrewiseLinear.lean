module

public import TopComb.TransformationGroups.SmoothTubes.Isotopy
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Smooth maps that are linear on the fibres of a vector bundle

* `TopComb.exists_contMDiff_linear_of_local`: smooth maps `E(ξ) → V` that are linear on the fibres
  and satisfy a convex condition on every fibre exist globally if they exist locally.
* `TopComb.exists_smoothBundleEquiv`: a smooth map `E(ξ) → V` that is a linear isomorphism on every
  fibre defines an equivalence of `ξ` with the trivial bundle; `TopComb.exists_diffeomorph_prod`
  states this with the product `B × V`.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Manifold Topology Module Filter

open scoped ContDiff Manifold

namespace TopComb

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : B → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IB]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IB] in
/-- **Convex conditions on fibrewise linear maps.** Let `t(x)` be a convex set of linear maps
`ξ_x → V` for every `x ∈ B`. If every point of `B` has a neighbourhood over which there is a smooth
map to `V` that restricts on the fibres to members of the sets `t(x)`, then there is one on
`E(ξ)`. -/
theorem exists_contMDiff_linear_of_local [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B]
    [SigmaCompactSpace B] {t : ∀ x, Set (ξ x →ₗ[ℝ] V)} (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x₀ : B, ∃ U ∈ 𝓝 x₀, ∃ Λ : TotalSpace F ξ → V,
      ContMDiffOn (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞ Λ (TotalSpace.proj ⁻¹' U) ∧
        ∀ x ∈ U, ∃ L ∈ t x, ∀ v, Λ ⟨x, v⟩ = L v) :
    ∃ Λ : TotalSpace F ξ → V, ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞ Λ ∧
      ∀ x, ∃ L ∈ t x, ∀ v, Λ ⟨x, v⟩ = L v := by
  classical
  choose U hU Λ hΛ hΛt using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ
    (fun x ↦ interior (U x)) (fun x ↦ isOpen_interior) fun x _ ↦
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  have hsum : ∀ x, ∑ᶠ i, ρ i x = 1 := fun x ↦ ρ.sum_eq_one (mem_univ x)
  let f : B → TotalSpace F ξ → V := fun i p ↦ ρ i p.proj • Λ i p
  have hproj : ContMDiff (IB.prod 𝓘(ℝ, F)) IB ∞ (TotalSpace.proj : TotalSpace F ξ → B) :=
    contMDiff_proj ξ
  have hlf : LocallyFinite fun i ↦ support (f i) := by
    refine (ρ.locallyFinite.preimage_continuous hproj.continuous).subset fun i p hp ↦ ?_
    exact left_ne_zero_of_smul hp
  have hsm : ∀ i, ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞ (f i) := by
    intro i p
    by_cases hp : p.proj ∈ tsupport (ρ i)
    · have h1 : U i ∈ 𝓝 p.proj := mem_interior_iff_mem_nhds.1 (hρ i hp)
      exact ((ρ i).contMDiff.comp hproj).contMDiffAt.smul
        ((hΛ i).contMDiffAt (hproj.continuous.continuousAt.preimage_mem_nhds h1))
    · have h1 : ∀ᶠ q in 𝓝 p, f i q = 0 := by
        have h2 : ∀ᶠ y in 𝓝 p.proj, ρ i y = 0 :=
          (isClosed_tsupport _).isOpen_compl.mem_nhds hp |> fun h ↦
            Filter.mem_of_superset h fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        filter_upwards [hproj.continuous.continuousAt.eventually h2] with q hq
        change ρ i q.proj • _ = _
        rw [hq, zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq h1
  refine ⟨fun p ↦ ∑ᶠ i, f i p, contMDiff_finsum hsm hlf, fun x ↦ ?_⟩
  have hfin : (support fun i ↦ ρ i x).Finite := ρ.locallyFinite.point_finite x
  have hex : ∀ i, ρ i x ≠ 0 → ∃ L ∈ t x, ∀ v, Λ i ⟨x, v⟩ = L v := fun i hi ↦
    hΛt i x (interior_subset (hρ i (subset_tsupport _ hi)))
  let L : B → ξ x →ₗ[ℝ] V := fun i ↦ if h : ρ i x ≠ 0 then (hex i h).choose else 0
  have hL : ∀ i, ρ i x ≠ 0 → L i ∈ t x ∧ ∀ v, Λ i ⟨x, v⟩ = L i v := fun i hi ↦ by
    have h1 : L i = (hex i hi).choose := dite_eq_left hi
    rw [h1]
    exact (hex i hi).choose_spec
  refine ⟨∑ i ∈ hfin.toFinset, ρ i x • L i, ?_, fun v ↦ ?_⟩
  · refine (ht x).sum_mem (fun i _ ↦ ρ.nonneg i x) ?_ fun i hi ↦
      (hL i (hfin.mem_toFinset.1 hi)).1
    rw [← hsum x, finsum_eq_sum_of_support_toFinset_subset _ hfin subset_rfl]
  · rw [LinearMap.sum_apply]
    change ∑ᶠ i, ρ i x • Λ i ⟨x, v⟩ = _
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun i hi ↦
      hfin.mem_toFinset.2 (left_ne_zero_of_smul hi)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [LinearMap.smul_apply, (hL i (hfin.mem_toFinset.1 hi)).2 v]

/-- A family of linear maps on a finite-dimensional space is smooth if all its values are. -/
theorem contMDiffAt_clm_of_apply {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
    [TopologicalSpace M] [ChartedSpace HM M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    {Φ : M → F →L[ℝ] V} {x : M} (h : ∀ w, ContMDiffAt IM 𝓘(ℝ, V) ∞ (fun y ↦ Φ y w) x) :
    ContMDiffAt IM 𝓘(ℝ, F →L[ℝ] V) ∞ Φ x := by
  let b := Module.finBasis ℝ F
  let K : (Fin (finrank ℝ F) → V) →ₗ[ℝ] F →L[ℝ] V :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (b.constr ℝ).toLinearMap
  have hK : ∀ y, Φ y = K fun i ↦ Φ y (b i) := fun y ↦ by
    have h1 : (Φ y : F →ₗ[ℝ] V) = b.constr ℝ fun i ↦ Φ y (b i) :=
      b.ext fun i ↦ by rw [b.constr_basis]; rfl
    exact ContinuousLinearMap.coe_injective h1
  have h2 : ContMDiffAt IM 𝓘(ℝ, Fin (finrank ℝ F) → V) ∞ (fun y i ↦ Φ y (b i)) x :=
    contMDiffAt_pi_module_iff.2 fun i ↦ h (b i)
  rw [show Φ = K ∘ fun y i ↦ Φ y (b i) from funext hK]
  exact (LinearMap.toContinuousLinearMap K).contDiff.contMDiff.contMDiffAt.comp x h2

/-- **Smooth fibrewise isomorphisms with a vector space** define equivalences of the bundle with the
trivial bundle. -/
theorem exists_smoothBundleEquiv [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    (hdim : finrank ℝ F = finrank ℝ V) {Λ : TotalSpace F ξ → V}
    (hΛ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞ Λ)
    (hL : ∀ x, ∃ L : ξ x →ₗ[ℝ] V, Injective L ∧ ∀ v, Λ ⟨x, v⟩ = L v) :
    ∃ θ : SmoothBundleEquiv IB F ξ V (Trivial B V), ∀ x v, θ.toEquiv x v = Λ ⟨x, v⟩ := by
  choose L hLi hL using hL
  have hrank : ∀ x, finrank ℝ (ξ x) = finrank ℝ V := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).toLinearEquiv.finrank_eq.trans hdim
  have hfin : ∀ x, FiniteDimensional ℝ (ξ x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ F ξ x).symm.toLinearEquiv.finiteDimensional
  let e : ∀ x, ξ x ≃ₗ[ℝ] V := fun x ↦ LinearEquiv.ofInjectiveOfFinrankEq (L x) (hLi x) (hrank x)
  have he : ∀ x v, e x v = Λ ⟨x, v⟩ := fun x v ↦ (hL x v).symm
  have hproj : ContMDiff (IB.prod 𝓘(ℝ, F)) IB ∞ (TotalSpace.proj : TotalSpace F ξ → B) :=
    contMDiff_proj ξ
  refine ⟨⟨e, ?_, fun q ↦ ?_⟩, he⟩
  · refine fun p ↦ contMDiffAt_totalSpace_iff.2 ⟨hproj p, ?_⟩
    exact (hΛ p).congr_of_eventuallyEq (.of_forall fun p ↦ he p.proj p.2)
  · -- the inverse in the trivialization at the point
    obtain ⟨x₀, w₀⟩ := q
    let t := trivializationAt F ξ x₀
    have hx₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let Φ : B → F →L[ℝ] V := fun x ↦
      LinearMap.toContinuousLinearMap ((L x).comp (t.symmₗ ℝ x))
    have hΦ : ∀ x ∈ t.baseSet, ∀ w, Φ x w = Λ (t.toOpenPartialHomeomorph.symm (x, w)) :=
      fun x hx w ↦ by
        rw [← t.mk_symm hx, hL]
        exact congrArg (L x) (t.symmₗ_apply hx w)
    have hΦs : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] V) ∞ Φ x₀ := by
      refine contMDiffAt_clm_of_apply fun w ↦ ?_
      have h1 : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) ∞
          (fun x ↦ t.toOpenPartialHomeomorph.symm (x, w)) x₀ := by
        refine ContMDiffAt.comp x₀ (g := t.toOpenPartialHomeomorph.symm) (f := fun x ↦ (x, w))
          (t.contMDiffOn_symm.contMDiffAt (t.open_target.mem_nhds (t.mem_target.2 hx₀)))
            (contMDiffAt_id.prodMk contMDiffAt_const)
      refine (hΛ.contMDiffAt.comp x₀ h1).congr_of_eventuallyEq ?_
      filter_upwards [t.open_baseSet.mem_nhds hx₀] with x hx
      exact hΦ x hx w
    have hinv : ∀ x (hx : x ∈ t.baseSet), Φ x =
        ((t.linearEquivAt ℝ x hx).symm.trans (e x)).toContinuousLinearEquiv := fun x hx ↦ by
      ext w
      change L x (t.symmₗ ℝ x w) = e x ((t.linearEquivAt ℝ x hx).symm w)
      rw [t.symmₗ_apply hx, t.linearEquivAt_symm_apply]
      rfl
    have hΦi : ContMDiffAt IB 𝓘(ℝ, V →L[ℝ] F) ∞ (fun x ↦ (Φ x).inverse) x₀ := by
      have h1 : (Φ x₀).IsInvertible := ⟨_, (hinv x₀ hx₀).symm⟩
      exact (h1.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x₀ hΦs
    have hfst : ContMDiffAt (IB.prod 𝓘(ℝ, V)) IB ∞
        (TotalSpace.proj : TotalSpace V (Trivial B V) → B) ⟨x₀, w₀⟩ :=
      (contMDiff_proj (Trivial B V)) _
    have hsnd : ContMDiffAt (IB.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
        (fun p : TotalSpace V (Trivial B V) ↦ (p.2 : V)) ⟨x₀, w₀⟩ :=
      (contMDiffAt_totalSpace_iff.1 (contMDiffAt_id (x := (⟨x₀, w₀⟩ :
        TotalSpace V (Trivial B V))))).2
    have h2 : ContMDiffAt (IB.prod 𝓘(ℝ, V)) (IB.prod 𝓘(ℝ, F)) ∞
        (fun p : TotalSpace V (Trivial B V) ↦
          t.toOpenPartialHomeomorph.symm (p.proj, (Φ p.proj).inverse p.2)) ⟨x₀, w₀⟩ := by
      refine ContMDiffAt.comp (⟨x₀, w₀⟩ : TotalSpace V (Trivial B V))
        (g := t.toOpenPartialHomeomorph.symm)
        (f := fun p : TotalSpace V (Trivial B V) ↦ (p.proj, (Φ p.proj).inverse p.2))
        (t.contMDiffOn_symm.contMDiffAt (t.open_target.mem_nhds (t.mem_target.2 hx₀))) ?_
      exact hfst.prodMk ((hΦi.comp (⟨x₀, w₀⟩ : TotalSpace V (Trivial B V)) hfst).clm_apply hsnd)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hfst.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hx₀)] with p hp
    rw [hinv p.proj hp, ContinuousLinearMap.inverse_equiv, ← t.mk_symm hp]
    refine congrArg (TotalSpace.mk p.proj) ?_
    change (e p.proj).symm p.2 = (t.linearEquivAt ℝ p.proj hp).symm
      (t.linearEquivAt ℝ p.proj hp ((e p.proj).symm p.2))
    rw [LinearEquiv.symm_apply_apply]

/-- **Smooth fibrewise isomorphisms with a vector space `V`** define diffeomorphisms of the total
space with `B × V`. -/
theorem exists_diffeomorph_prod [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    (hdim : finrank ℝ F = finrank ℝ V) {Λ : TotalSpace F ξ → V}
    (hΛ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞ Λ)
    (hL : ∀ x, ∃ L : ξ x →ₗ[ℝ] V, Injective L ∧ ∀ v, Λ ⟨x, v⟩ = L v) :
    ∃ Θ : TotalSpace F ξ ≃ₘ⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, V)⟯ (B × V),
      ∀ p, Θ p = (p.proj, Λ p) := by
  obtain ⟨θ, hθ⟩ := exists_smoothBundleEquiv (IB := IB) hdim hΛ hL
  refine ⟨θ.total.trans (Bundle.Trivial.diffeomorphProd IB B V ∞), fun p ↦ ?_⟩
  change Bundle.Trivial.diffeomorphProd IB B V ∞ (θ.total p) = _
  rw [Bundle.Trivial.diffeomorphProd_apply]
  exact Prod.ext rfl (hθ p.proj p.2)

end TopComb
