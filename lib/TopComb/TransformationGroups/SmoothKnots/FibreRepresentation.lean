module

public import TopComb.TransformationGroups.SmoothKnots.PairRepIsometry
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TopComb.TransformationGroups.SmoothTubes.GBundle

/-!
# The representations in the fibres of an `O(n)`-vector bundle

Let `ξ` be a smooth `O(n)`-vector bundle over a manifold `A` on which `O(n)` acts trivially.

* `TopComb.IsSmoothGVectorBundle.fibreRep`: the representation of `O(n)` in the fibre `ξ_x`;
* `TopComb.IsFibreFrame`: equivariant linear isometries `ℂⁿ → ξ_x`;
* `TopComb.basePairSet`: the set of the translates of the vectors `v` of the fibres with
  `⟨v, g v⟩ = ⟨b, g b⟩` for all `g`, where `b = (e₀, e₁) ∈ ℂⁿ`; it is closed
  (`TopComb.isClosed_basePairSet`), closed subsets of it have closed images in `A`
  (`TopComb.isClosed_image_proj_of_subset`), and it consists of the vectors `P (g b)` for the
  equivariant linear isometries `P : ℂⁿ → ξ_x` and `g ∈ O(n)`.
-/

@[expose] public section

noncomputable section

open Bundle Set Function Manifold Topology Module Filter MulAction Matrix

open scoped ContDiff Manifold

namespace TopComb

universe u

section Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {A : Type u} [TopologicalSpace A] [ChartedSpace HB A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : A → Type u} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ IB]

omit [ContMDiffVectorBundle ∞ F ξ IB] in
/-- **Closed sets of bounded vectors** in the total space of a euclidean vector bundle have closed
images in the base. -/
theorem isClosed_image_proj_of_subset [FiniteDimensional ℝ F]
    (γ : ContMDiffRiemannianMetric IB ∞ F ξ) {S : Set (TotalSpace F ξ)} (hS : IsClosed S) {c : ℝ}
    (hc : ∀ p ∈ S, γ.inner p.proj p.2 p.2 ≤ c) : IsClosed (TotalSpace.proj '' S) := by
  have := isTopologicalAddGroup_fiber F ξ
  have := continuousSMul_fiber F ξ
  let _ : RiemannianBundle ξ := ⟨γ.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle F ξ :=
    ⟨γ.inner, γ.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hnorm : ∀ (x : A) (v : ξ x), ‖v‖ ^ 2 = γ.inner x v v := fun x v ↦
    (real_inner_self_eq_norm_sq v).symm
  have hc0 : 0 < |c| + 1 := by positivity
  let r := |c| + 1
  have hcont : Continuous fun p : TotalSpace F ξ ↦ (⟨p.proj, r • p.2⟩ : TotalSpace F ξ) := by
    have h1 : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞
        (fun p : TotalSpace F ξ ↦ (⟨p.proj, r • p.2⟩ : TotalSpace F ξ)) := fun p ↦ by
      let e := trivializationAt F ξ p.proj
      have hproj : ContMDiff (IB.prod 𝓘(ℝ, F)) IB ∞ (TotalSpace.proj : TotalSpace F ξ → A) :=
        contMDiff_proj ξ
      refine contMDiffAt_totalSpace_iff.2 ⟨hproj p, ?_⟩
      have h2 : ContMDiffAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun q ↦ r • (e q).2) p :=
        (contDiff_const_smul r).contMDiff.contMDiffAt.comp p
          (contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2
      change ContMDiffAt _ _ _ (fun q : TotalSpace F ξ ↦ (e ⟨q.proj, r • q.2⟩).2) p
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hproj.continuous.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p.proj))] with q hq
      exact (e.linear ℝ hq).map_smul r q.2
    exact h1.continuous
  have h2 := TauCeti.isClosed_image_proj_of_subset_discBundle (𝕜 := ℝ) (hS.preimage hcont)
    fun p hp ↦ TauCeti.mem_discBundle.2 ?_
  · convert h2 using 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨p.proj, r⁻¹ • p.2⟩, ?_, rfl⟩
      change (⟨p.proj, r • r⁻¹ • p.2⟩ : TotalSpace F ξ) ∈ S
      rwa [smul_inv_smul₀ hc0.ne']
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  · have h3 : ‖r • p.2‖ ^ 2 ≤ c := (hnorm _ _).trans_le (hc _ hp)
    rw [norm_smul, Real.norm_of_nonneg hc0.le, mul_pow] at h3
    by_contra h4
    have h5 : 1 < ‖p.2‖ ^ 2 := one_lt_pow₀ (not_le.1 h4) two_ne_zero
    have h6 : r ≤ r ^ 2 := le_self_pow₀ (by simp [r]) two_ne_zero
    nlinarith [le_abs_self c, hc0]

end Bundle

section Rep

variable {n : ℕ} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {A : Type u} [TopologicalSpace A] [ChartedSpace HB A] [MulAction (orthogonalGroup (Fin n) ℝ) A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ξ : A → Type u} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
  [FiberBundle F ξ] [MulAction (orthogonalGroup (Fin n) ℝ) (TotalSpace F ξ)]
  (h : IsSmoothGVectorBundle I IB (orthogonalGroup (Fin n) ℝ) F ξ)
  (hA : ∀ (g : orthogonalGroup (Fin n) ℝ) (x : A), g • x = x)

namespace IsSmoothGVectorBundle

include h hA in
theorem exists_fibreRep (x : A) : ∃ ρ : orthogonalGroup (Fin n) ℝ →* (ξ x →ₗ[ℝ] ξ x),
    ∀ g v, g • (⟨x, v⟩ : TotalSpace F ξ) = ⟨x, ρ g v⟩ := by
  have h1 : ∀ g, ∃ L : ξ x →ₗ[ℝ] ξ x, ∀ v, g • (⟨x, v⟩ : TotalSpace F ξ) = ⟨x, L v⟩ := fun g ↦ by
    have h2 := h.exists_linearMap g x
    rw [hA] at h2
    exact h2
  choose L hL using h1
  have hinj : ∀ v w : ξ x, (⟨x, v⟩ : TotalSpace F ξ) = ⟨x, w⟩ → v = w := fun v w hvw ↦ by
    simpa using hvw
  refine ⟨{ toFun := L, map_one' := ?_, map_mul' := fun g g' ↦ ?_ }, hL⟩
  · exact LinearMap.ext fun v ↦ hinj _ _ (by rw [← hL, one_smul]; rfl)
  · refine LinearMap.ext fun v ↦ hinj _ _ ?_
    rw [← hL, mul_smul, hL g' v, hL g]
    rfl

/-- The representation of `O(n)` in a fibre of an `O(n)`-vector bundle over a manifold with the
trivial action. -/
def fibreRep (x : A) : orthogonalGroup (Fin n) ℝ →* (ξ x →ₗ[ℝ] ξ x) :=
  (h.exists_fibreRep hA x).choose

theorem smul_mk_fibreRep (g : orthogonalGroup (Fin n) ℝ) (x : A) (v : ξ x) :
    g • (⟨x, v⟩ : TotalSpace F ξ) = ⟨x, h.fibreRep hA x g v⟩ :=
  (h.exists_fibreRep hA x).choose_spec g v

theorem smul_eq_fibreRep (g : orthogonalGroup (Fin n) ℝ) (p : TotalSpace F ξ) :
    g • p = ⟨p.proj, h.fibreRep hA p.proj g p.2⟩ :=
  h.smul_mk_fibreRep hA g p.proj p.2

end IsSmoothGVectorBundle

variable [VectorBundle ℝ F ξ] (γ : ContMDiffRiemannianMetric IB ∞ F ξ)

/-- The translates of the vectors `v` of the fibres with `⟨v, g v⟩ = ⟨b, g b⟩` for all `g ∈ O(n)`,
where `b = (e₀, e₁) ∈ ℂⁿ`. -/
def basePairSet (hn : 2 ≤ n) : Set (TotalSpace F ξ) :=
  {p | ∃ g', ∀ g, γ.inner p.proj (h.fibreRep hA p.proj g' p.2)
    (h.fibreRep hA p.proj g (h.fibreRep hA p.proj g' p.2)) =
      pairInner (basePair hn) (g • basePair hn)}

/-- An equivariant linear isometry of `ℂⁿ` onto the fibre `ξ_x`. -/
structure IsFibreFrame (x : A) (P : FramePair n ≃ₗ[ℝ] ξ x) : Prop where
  map_smul : ∀ g z, P (g • z) = h.fibreRep hA x g (P z)
  inner_eq : ∀ z w, γ.inner x (P z) (P w) = pairInner z w

variable {h hA γ} {hn : 2 ≤ n}

theorem inner_fibreRep (hγ : IsInvariantMetric (orthogonalGroup (Fin n) ℝ) γ)
    (g : orthogonalGroup (Fin n) ℝ) (x : A) (v w : ξ x) :
    γ.inner x (h.fibreRep hA x g v) (h.fibreRep hA x g w) = γ.inner x v w :=
  hγ g x x v w _ _ (h.smul_mk_fibreRep hA g x v) (h.smul_mk_fibreRep hA g x w)

theorem basePairSet_inner_self (hγ : IsInvariantMetric (orthogonalGroup (Fin n) ℝ) γ)
    {p : TotalSpace F ξ} (hp : p ∈ basePairSet h hA γ hn) : γ.inner p.proj p.2 p.2 = 2 := by
  obtain ⟨g', hg'⟩ := hp
  have h1 := hg' 1
  rw [map_one, one_smul, pairInner_self, pairGram_basePair] at h1
  exact (inner_fibreRep (h := h) (hA := hA) hγ g' p.proj p.2 p.2).symm.trans h1

theorem isClosed_basePairSet :
    IsClosed (basePairSet h hA γ hn) := by
  let S (g : orthogonalGroup (Fin n) ℝ) : Set (orthogonalGroup (Fin n) ℝ × TotalSpace F ξ) :=
    {q | γ.inner q.2.proj (h.fibreRep hA q.2.proj q.1 q.2.2)
      (h.fibreRep hA q.2.proj g (h.fibreRep hA q.2.proj q.1 q.2.2)) =
        pairInner (basePair hn) (g • basePair hn)}
  have h1 : basePairSet h hA γ hn = Prod.snd '' ⋂ g, S g := by
    ext p
    refine ⟨fun ⟨g', hg'⟩ ↦ ⟨(g', p), mem_iInter.2 hg', rfl⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, mem_iInter.1 hq⟩
  rw [h1]
  refine isClosedMap_snd_of_compactSpace _ (isClosed_iInter fun g ↦ ?_)
  refine isClosed_eq ?_ continuous_const
  have h3 : ContMDiff (I.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      fun q : orthogonalGroup (Fin n) ℝ × TotalSpace F ξ ↦
        (⟨q.2.proj, h.fibreRep hA q.2.proj q.1 q.2.2⟩ : TotalSpace F ξ) :=
    h.contMDiff_smul.congr fun q ↦ (h.smul_eq_fibreRep hA q.1 q.2).symm
  have h4 := ((h.contMDiff_const_smul g).comp h3).congr fun q ↦
    (h.smul_mk_fibreRep hA g q.2.proj (h.fibreRep hA q.2.proj q.1 q.2.2)).symm
  have h2 : ContMDiff (I.prod (IB.prod 𝓘(ℝ, F))) 𝓘(ℝ, ℝ) ∞
      fun q : orthogonalGroup (Fin n) ℝ × TotalSpace F ξ ↦
        γ.inner q.2.proj (h.fibreRep hA q.2.proj q.1 q.2.2)
          (h.fibreRep hA q.2.proj g (h.fibreRep hA q.2.proj q.1 q.2.2)) := by
    rw [← contMDiffOn_univ] at h3 h4 ⊢
    exact fun q hq ↦ contMDiffWithinAt_metric_inner γ (h3 q hq) (h4 q hq)
  exact h2.continuous

namespace IsFibreFrame

variable {x : A} {P : FramePair n ≃ₗ[ℝ] ξ x} (hP : IsFibreFrame h hA γ x P)

include hP

theorem mk_mem (g : orthogonalGroup (Fin n) ℝ) :
    (⟨x, P (g • basePair hn)⟩ : TotalSpace F ξ) ∈ basePairSet h hA γ hn := by
  refine ⟨g⁻¹, fun g' ↦ ?_⟩
  change γ.inner x (h.fibreRep hA x g⁻¹ (P (g • basePair hn)))
    (h.fibreRep hA x g' (h.fibreRep hA x g⁻¹ (P (g • basePair hn)))) = _
  rw [← hP.map_smul, inv_smul_smul, ← hP.map_smul, hP.inner_eq]

theorem exists_eq {v : ξ x} (hv : (⟨x, v⟩ : TotalSpace F ξ) ∈ basePairSet h hA γ hn) :
    ∃ g : orthogonalGroup (Fin n) ℝ, v = P (g • basePair hn) := by
  obtain ⟨g', hg'⟩ := hv
  obtain ⟨g, hg⟩ := exists_smul_basePair_eq_of_inner hn (u := g' • P.symm v) fun g ↦ by
    rw [← hP.inner_eq, hP.map_smul, hP.map_smul, hP.map_smul, P.apply_symm_apply]
    exact hg' g
  exact ⟨g'⁻¹ * g, by rw [mul_smul, hg, inv_smul_smul, P.apply_symm_apply]⟩

end IsFibreFrame

end Rep

end TopComb
