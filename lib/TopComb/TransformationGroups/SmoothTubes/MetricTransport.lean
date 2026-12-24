module

public import TopComb.TransformationGroups.SmoothTubes.Isotopy
public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Smooth
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The canonical isometry between two inner products on a vector bundle

Let `h` and `k` be two inner products on a finite-dimensional real vector space `V`. There is one
and only one linear map `S : V → V` that is self-adjoint and nonnegative for `h` and is an isometry
from `(V, h)` to `(V, k)`. For inner products on the fibres of a smooth vector bundle these maps
form a smooth bundle map. It is used to deform a vector bundle equivalence of euclidean
`G`-vector bundles into an equivariant one that preserves the inner products (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 310, for closed tubes).

* `TopComb.IsInnerForm h`: the bilinear form `h` is symmetric and positive definite;
* `TopComb.IsMetricTransport h k S`: the conditions on `S`;
* `TopComb.metricTransport h k`: the map `S`;
* `TopComb.metricTransport_naturality`: it commutes with isomorphisms that preserve `h` and `k`;
* `TopComb.contMDiff_metricTransport`: the smoothness for smooth families of inner products.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter Function Manifold Module

open scoped Topology ContDiff Manifold

namespace TopComb

section Fiber

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- The bilinear form is symmetric and positive definite. -/
def IsInnerForm (h : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  (∀ u v, h u v = h v u) ∧ ∀ v, v ≠ 0 → 0 < h v v

theorem IsInnerForm.nonneg {h : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h) (v : V) : 0 ≤ h v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hh.2 v hv).le

/-- The linear map `S` is self-adjoint and nonnegative for the form `h`, and it carries `h` to the
form `k`. -/
structure IsMetricTransport (h k : V →L[ℝ] V →L[ℝ] ℝ) (S : V →ₗ[ℝ] V) : Prop where
  /-- The map is self-adjoint for `h`. -/
  symm : ∀ u v, h (S u) v = h u (S v)
  /-- The map is nonnegative for `h`. -/
  nonneg : ∀ u, 0 ≤ h (S u) u
  /-- The map carries `h` to `k`. -/
  isometry : ∀ u v, k (S u) (S v) = h u v

open Classical in
/-- **The canonical isometry** from the inner product `h` to the inner product `k`: the linear map
`S`, self-adjoint and nonnegative for `h`, with `k(S u, S v) = h(u, v)`. -/
def metricTransport (h k : V →L[ℝ] V →L[ℝ] ℝ) : V →ₗ[ℝ] V :=
  if H : ∃ S, IsMetricTransport h k S then H.choose else 0

/-- The bilinear form `(u, v) ↦ h(L u, L v)` on a finite-dimensional space for a linear map `L`. -/
def pullbackBilin {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    (h : V →L[ℝ] V →L[ℝ] ℝ) (L : E₁ →ₗ[ℝ] V) : E₁ →L[ℝ] E₁ →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v ↦ h (L u) (L v)) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)).toContinuousBilinearMap

@[simp]
theorem pullbackBilin_apply {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] (h : V →L[ℝ] V →L[ℝ] ℝ) (L : E₁ →ₗ[ℝ] V) (u v : E₁) :
    pullbackBilin h L u v = h (L u) (L v) := rfl

variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]

/-- The coordinates of an inner product have a strictly positive operator. -/
theorem IsInnerForm.isStrictlyPositive {b : V →L[ℝ] V →L[ℝ] ℝ} (hb : IsInnerForm b)
    {L : E₀ →ₗ[ℝ] V} (hL : Injective L) : IsStrictlyPositive
      (InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) (pullbackBilin b L)) :=
  InnerProductSpace.isStrictlyPositive_continuousLinearMapOfBilin_iff.2
    ⟨fun _ _ ↦ hb.1 _ _, fun _ hv ↦ hb.2 _ ((map_ne_zero_iff L hL).2 hv)⟩

/-- The canonical isometry in coordinates. -/
theorem isMetricTransport_iff {h k : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h) (hk : IsInnerForm k)
    (L : E₀ ≃L[ℝ] V) (S : V →ₗ[ℝ] V) :
    IsMetricTransport h k S ↔ ∀ u : E₀, S (L u) =
      L ((pullbackBilin h L.toLinearMap).metricChangeBetween
        (pullbackBilin k L.toLinearMap) u) := by
  let S' : E₀ →L[ℝ] E₀ :=
    LinearMap.toContinuousLinearMap (L.symm.toLinearMap ∘ₗ S ∘ₗ L.toLinearMap)
  have hS' : ∀ u, L (S' u) = S (L u) := fun u ↦ L.apply_symm_apply _
  have h1 := ContinuousLinearMap.metricChangeBetween_eq_iff _ _
    (hh.isStrictlyPositive (L := L.toLinearMap) L.injective)
    (hk.isStrictlyPositive (L := L.toLinearMap) L.injective) S'
  constructor
  · intro H u
    rw [h1.2 ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩, hS']
    · change h (L (S' u)) (L v) = h (L u) (L (S' v))
      rw [hS', hS', H.symm]
    · change 0 ≤ h (L (S' u)) (L u)
      rw [hS']; exact H.nonneg _
    · change k (L (S' u)) (L (S' v)) = h (L u) (L v)
      rw [hS', hS', H.isometry]
  · intro H
    obtain ⟨h2, h3, h4⟩ := h1.1 (ContinuousLinearMap.ext fun u ↦
      L.injective ((H u).symm.trans (hS' u).symm))
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
    · have h5 : h (L (S' (L.symm u))) (L (L.symm v)) = h (L (L.symm u)) (L (S' (L.symm v))) :=
        h2 _ _
      simpa [hS'] using h5
    · have h5 : 0 ≤ h (L (S' (L.symm u))) (L (L.symm u)) := h3 _
      simpa [hS'] using h5
    · have h5 : k (L (S' (L.symm u))) (L (S' (L.symm v))) = h (L (L.symm u)) (L (L.symm v)) :=
        h4 _ _
      simpa [hS'] using h5

/-- The canonical isometry exists. -/
theorem isMetricTransport_metricTransport {h k : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h)
    (hk : IsInnerForm k) (L : E₀ ≃L[ℝ] V) : IsMetricTransport h k (metricTransport h k) := by
  have H : ∃ S, IsMetricTransport h k S :=
    ⟨L.toLinearMap ∘ₗ ((pullbackBilin h L.toLinearMap).metricChangeBetween
      (pullbackBilin k L.toLinearMap)).toLinearMap ∘ₗ L.symm.toLinearMap,
      (isMetricTransport_iff hh hk L _).2 fun u ↦ by simp⟩
  rw [metricTransport, dite_eq_left H]
  exact H.choose_spec

/-- The canonical isometry is unique. -/
theorem IsMetricTransport.eq {h k : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h) (hk : IsInnerForm k)
    (L : E₀ ≃L[ℝ] V) {S : V →ₗ[ℝ] V} (hS : IsMetricTransport h k S) :
    metricTransport h k = S := by
  ext v
  obtain ⟨u, rfl⟩ := L.surjective v
  rw [(isMetricTransport_iff hh hk L _).1 hS,
    (isMetricTransport_iff hh hk L _).1 (isMetricTransport_metricTransport hh hk L)]

/-- The canonical isometry in coordinates. -/
theorem metricTransport_apply {h k : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h) (hk : IsInnerForm k)
    (L : E₀ ≃L[ℝ] V) (u : E₀) :
    metricTransport h k (L u) =
      L ((pullbackBilin h L.toLinearMap).metricChangeBetween (pullbackBilin k L.toLinearMap) u) :=
  (isMetricTransport_iff hh hk L _).1 (isMetricTransport_metricTransport hh hk L) u

/-- The canonical isometry from an inner product to itself is the identity. -/
theorem metricTransport_self {h : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h) (L : E₀ ≃L[ℝ] V) :
    metricTransport h h = LinearMap.id :=
  IsMetricTransport.eq hh hh L ⟨fun _ _ ↦ rfl, hh.nonneg, fun _ _ ↦ rfl⟩

/-- The canonical isometry is injective. -/
theorem metricTransport_injective {h k : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h)
    (hk : IsInnerForm k) (L : E₀ ≃L[ℝ] V) : Injective (metricTransport h k) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra hne
  have h1 := (isMetricTransport_metricTransport hh hk L).isometry v v
  rw [hv, map_zero] at h1
  exact (hh.2 v hne).ne h1

/-- **Naturality.** A linear isomorphism that preserves both inner products commutes with the
canonical isometries. -/
theorem metricTransport_naturality {h k : V →L[ℝ] V →L[ℝ] ℝ} (hh : IsInnerForm h)
    (hk : IsInnerForm k) (L : E₀ ≃L[ℝ] V) {h' k' : W →L[ℝ] W →L[ℝ] ℝ} (hh' : IsInnerForm h')
    (hk' : IsInnerForm k') (L' : E₀ ≃L[ℝ] W) (R : V ≃ₗ[ℝ] W)
    (hR : ∀ u v, h' (R u) (R v) = h u v) (kR : ∀ u v, k' (R u) (R v) = k u v) (v : V) :
    metricTransport h' k' (R v) = R (metricTransport h k v) := by
  have H := isMetricTransport_metricTransport hh hk L
  have h1 : IsMetricTransport h' k'
      (R.toLinearMap ∘ₗ metricTransport h k ∘ₗ R.symm.toLinearMap) := by
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := R.surjective u
      obtain ⟨v, rfl⟩ := R.surjective v
      simpa [hR] using H.symm u v
    · obtain ⟨u, rfl⟩ := R.surjective u
      simpa [hR] using H.nonneg u
    · obtain ⟨u, rfl⟩ := R.surjective u
      obtain ⟨v, rfl⟩ := R.surjective v
      simpa [hR, kR] using H.isometry u v
  rw [h1.eq hh' hk' L']
  simp

end Fiber

section Bundle

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IA]

/-- A family of bilinear forms on the fibres that depends on a parameter `t ∈ ℝ` is smooth if its
values on all pairs of smooth sections over open sets are smooth functions of `t` and the point of
the base. -/
def IsSmoothFormFamily (IA : ModelWithCorners ℝ EA HA) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ξ : A → Type*} [TopologicalSpace (TotalSpace F ξ)]
    [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
    [FiberBundle F ξ] (h : ℝ → ∀ x : A, ξ x →L[ℝ] ξ x →L[ℝ] ℝ) : Prop :=
  ∀ (u : Set A) (s t : ∀ x, ξ x), IsOpen u →
    ContMDiffOn IA (IA.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F ξ)) u →
    ContMDiffOn IA (IA.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, t x⟩ : TotalSpace F ξ)) u →
    ContMDiffOn (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × A ↦ h z.1 z.2 (s z.2) (t z.2)) (univ ×ˢ u)

/-- A bilinear form on a finite-dimensional space as a combination of products of coordinates. -/
theorem bilinear_eq_sum {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E₀) [FiniteDimensional ℝ E₀]
    (H : E₀ →L[ℝ] E₀ →L[ℝ] ℝ) :
    H = ∑ i, ∑ j, H (b i) (b j) •
      (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
        (LinearMap.toContinuousLinearMap (b.coord j)) := by
  refine ContinuousLinearMap.coe_injective (b.ext fun i' ↦ ?_)
  refine ContinuousLinearMap.coe_injective (b.ext fun j' ↦ ?_)
  classical
  simp [Finsupp.single_apply, Finset.sum_ite_eq]

/-- **Smoothness of the canonical isometries.** For two smooth families of inner products on the
fibres of a smooth vector bundle the canonical isometries form a smooth map
`ℝ × E(ξ) → E(ξ)`. -/
theorem contMDiff_metricTransport {h k : ℝ → ∀ x : A, ξ x →L[ℝ] ξ x →L[ℝ] ℝ}
    (hh : IsSmoothFormFamily IA F h) (hk : IsSmoothFormFamily IA F k)
    (hpos : ∀ t x, IsInnerForm (h t x)) (kpos : ∀ t x, IsInnerForm (k t x)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) (IA.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × TotalSpace F ξ ↦
        (⟨z.2.proj, metricTransport (h z.1 z.2.proj) (k z.1 z.2.proj) z.2.2⟩ :
          TotalSpace F ξ)) := by
  rintro ⟨t₀, p₀⟩
  let E₀ := EuclideanSpace ℝ (Fin (finrank ℝ F))
  let T : F ≃L[ℝ] E₀ := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e := trivializationAt F ξ p₀.proj
  have he : p₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt F ξ p₀.proj
  let L : ∀ x : A, E₀ →L[ℝ] ξ x := fun x ↦ (e.symmL ℝ x).comp (T.symm : E₀ →L[ℝ] F)
  let L' : ∀ x ∈ e.baseSet, E₀ ≃L[ℝ] ξ x := fun x hx ↦
    T.symm.trans (e.continuousLinearEquivAt ℝ x hx).symm
  have hL : ∀ x (hx : x ∈ e.baseSet), (L' x hx : E₀ →L[ℝ] ξ x) = L x := fun x hx ↦ by
    ext u
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx) (T.symm u)
  -- The forms in the coordinates of the trivialization are smooth.
  let V : Set (ℝ × A) := univ ×ˢ e.baseSet
  have key : ∀ {b : ℝ → ∀ x : A, ξ x →L[ℝ] ξ x →L[ℝ] ℝ}, IsSmoothFormFamily IA F b →
      ContMDiffOn (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, E₀ →L[ℝ] E₀ →L[ℝ] ℝ) ∞
        (fun z : ℝ × A ↦ pullbackBilin (b z.1 z.2) (L z.2).toLinearMap) V := fun {b} hb ↦ by
    let B := (EuclideanSpace.basisFun (Fin (finrank ℝ F)) ℝ).toBasis
    have hsec : ∀ i, ContMDiffOn IA (IA.prod 𝓘(ℝ, F)) ∞
        (fun x ↦ (⟨x, L x (B i)⟩ : TotalSpace F ξ)) e.baseSet := fun i ↦ by
      have h1 : ContMDiffOn IA (IA.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (x, T.symm (B i))) e.baseSet :=
        contMDiffOn_id.prodMk contMDiffOn_const
      refine ((e.contMDiffOn_symm (IB := IA) (n := ∞)).comp h1 fun x hx ↦ e.mem_target.2 hx).congr
        fun x hx ↦ ?_
      change (⟨x, e.symmL ℝ x (T.symm (B i))⟩ : TotalSpace F ξ) = _
      rw [e.symmL_apply, e.mk_symm hx]
      · rfl
      · exact hx
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, E₀ →L[ℝ] E₀ →L[ℝ] ℝ) ∞
        (fun z : ℝ × A ↦ ∑ i, ∑ j, (b z.1 z.2 (L z.2 (B i)) (L z.2 (B j))) •
          (LinearMap.toContinuousLinearMap (B.coord i)).smulRight
            (LinearMap.toContinuousLinearMap (B.coord j))) V :=
      contMDiffOn_finsetSum fun i _ ↦ contMDiffOn_finsetSum fun j _ ↦
        (hb _ _ _ e.open_baseSet (hsec i) (hsec j)).smul contMDiffOn_const
    exact h2.congr fun z _ ↦ bilinear_eq_sum B _
  have hHK := (key hh).prodMk_space (key hk)
  let C := {H : (E₀ →L[ℝ] E₀ →L[ℝ] ℝ) × (E₀ →L[ℝ] E₀ →L[ℝ] ℝ) |
    IsStrictlyPositive (InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) H.1) ∧
      IsStrictlyPositive (InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) H.2)}
  have hC : ContDiffOn ℝ ∞ (fun H : (E₀ →L[ℝ] E₀ →L[ℝ] ℝ) × (E₀ →L[ℝ] E₀ →L[ℝ] ℝ) ↦
      H.1.metricChangeBetween H.2) C :=
    contDiffOn_fst.metricChangeBetween contDiffOn_snd (fun _ hH ↦ hH.1) fun _ hH ↦ hH.2
  have hmaps : ∀ z ∈ V, (pullbackBilin (h z.1 z.2) (L z.2).toLinearMap,
      pullbackBilin (k z.1 z.2) (L z.2).toLinearMap) ∈ C := fun z hz ↦ by
    have hinj : Injective (L z.2) := by
      rw [← hL z.2 hz.2]; exact (L' z.2 hz.2).injective
    exact ⟨(hpos _ _).isStrictlyPositive (L := (L z.2).toLinearMap) hinj,
      (kpos _ _).isStrictlyPositive (L := (L z.2).toLinearMap) hinj⟩
  have hS : ContMDiffOn (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, E₀ →L[ℝ] E₀) ∞ (fun z : ℝ × A ↦
      (pullbackBilin (h z.1 z.2) (L z.2).toLinearMap).metricChangeBetween
        (pullbackBilin (k z.1 z.2) (L z.2).toLinearMap)) V :=
    hC.contMDiffOn.comp hHK hmaps
  have hS' := hS.contMDiffAt ((isOpen_univ.prod e.open_baseSet).mem_nhds
    (show (t₀, p₀.proj) ∈ V from ⟨mem_univ _, he⟩))
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) (𝓘(ℝ, ℝ).prod IA) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ (z.1, z.2.proj)) (t₀, p₀) :=
    contMDiffAt_fst.prodMk ((contMDiff_proj ξ).comp contMDiff_snd _)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) 𝓘(ℝ, E₀) ∞
      (fun z : ℝ × TotalSpace F ξ ↦ T (e z.2).2) (t₀, p₀) := by
    have h3 : ContMDiffAt (IA.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun p : TotalSpace F ξ ↦ (e p).2) p₀ :=
      ((e.contMDiffAt_iff (f := id) (e.mem_source.2 he)).1 contMDiffAt_id).2
    exact T.contDiff.contMDiff.contMDiffAt.comp (t₀, p₀)
      (h3.comp (t₀, p₀) (f := Prod.snd) contMDiffAt_snd)
  refine (e.contMDiffAt_iff (e.mem_source.2 he)).2 ⟨(contMDiff_proj ξ).comp contMDiff_snd _, ?_⟩
  have h4 := T.symm.contDiff.contMDiff.contMDiffAt.comp (t₀, p₀)
    ((hS'.comp (t₀, p₀) h1).clm_apply h2)
  refine h4.congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ z : ℝ × TotalSpace F ξ in 𝓝 (t₀, p₀), z.2.proj ∈ e.baseSet :=
    (((FiberBundle.continuous_proj F ξ).comp continuous_snd).tendsto (t₀, p₀)).eventually
      (e.open_baseSet.mem_nhds he)
  filter_upwards [h5] with z hz
  obtain ⟨t, x, v⟩ := z
  have h6 : L' x hz (T (e ⟨x, v⟩).2) = v := by
    change (e.continuousLinearEquivAt ℝ x hz).symm (T.symm (T (e ⟨x, v⟩).2)) = v
    rw [T.symm_apply_apply]
    exact (e.continuousLinearEquivAt ℝ x hz).symm_apply_apply v
  have h7 := metricTransport_apply (hpos t x) (kpos t x) (L' x hz) (T (e ⟨x, v⟩).2)
  have h8 : ((L' x hz).toLinearMap : E₀ →ₗ[ℝ] ξ x) = (L x).toLinearMap :=
    LinearMap.ext fun u ↦ congrArg (fun S : E₀ →L[ℝ] ξ x ↦ S u) (hL x hz)
  rw [h6, h8] at h7
  change (e ⟨x, metricTransport (h t x) (k t x) v⟩).2 = _
  rw [h7]
  exact (e.continuousLinearEquivAt ℝ x hz).apply_symm_apply _

end Bundle

end TopComb
