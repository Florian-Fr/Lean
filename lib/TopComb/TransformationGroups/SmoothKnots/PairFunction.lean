module

public import TopComb.TransformationGroups.SmoothKnots.NormalFunction
public import TopComb.TransformationGroups.SmoothKnots.LinkingPhase
public import TopComb.TransformationGroups.SmoothKnots.EmbeddedExtension
public import TopComb.TransformationGroups.SmoothKnots.BoundaryDefiningFunction
public import TopComb.TransformationGroups.SmoothKnots.SubmanifoldStructure

/-!
# Regular families for knot pairs

Let `(X, Σ)` be a pair of a compact contractible smooth manifold with boundary `X` of dimension
`k + 3 ≥ 4` and a closed connected orientable submanifold `Σ` of `∂X` of codimension two.

* `TopComb.IsKnotPair.exists_boundaryFunction`: there is a smooth map `∂X → ℂ` with zero set `Σ` and
  with differential onto at the points of `Σ`.
* `TopComb.IsKnotPair.exists_isRegularFamily`: there is a regular family `s : X → ℝ × ℂ` with zero
  set `Σ`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Filter Bundle Manifold TauCeti Module

open TopComb.Cech TopComb.AlexanderDuality

open scoped ContDiff Manifold

namespace TopComb

/-- Charts of a manifold inside an open set, defined on the whole model space. -/
theorem exists_chart_subset {k : ℕ} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) Z] (y : Z) {U : Set Z} (hU : IsOpen U) (hy : y ∈ U) :
    ∃ c : C(EuclideanSpace ℝ (Fin k), Z), IsOpenEmbedding c ∧ c 0 = y ∧ range c ⊆ U := by
  let U' : TopologicalSpace.Opens Z := ⟨U, hU⟩
  obtain ⟨c, hc, hc0⟩ := exists_chart_at (M := U') (E := EuclideanSpace ℝ (Fin k))
    (F := EuclideanSpace ℝ (Fin k)) rfl ⟨y, hy⟩ 0
  refine ⟨⟨fun u ↦ c u, continuous_subtype_val.comp c.continuous⟩,
    hU.isOpenEmbedding_subtypeVal.comp hc, congrArg Subtype.val hc0, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (c u).2

section Tube

variable {k : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Z]
  {E : Z → Type*} [TopologicalSpace (TotalSpace ℂ E)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [∀ y, TopologicalSpace (E y)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]

/-- **Local product charts of a tube**: for an open embedding `Φ : E → B` of a plane bundle and a
linear isomorphism `a : ℂ → E_y` there is an open embedding `e : ℝᵏ × ℂ → B` with
`e(0, z) = Φ(a z)` that carries `ℝᵏ × 0` to the zero section. -/
theorem exists_chart_of_tube {B : Type*} [TopologicalSpace B] {Φ : TotalSpace ℂ E → B}
    (hΦ : IsOpenEmbedding Φ) (y : Z) (a : ℂ ≃L[ℝ] E y) :
    ∃ e : C(EuclideanSpace ℝ (Fin k) × ℂ, B), IsOpenEmbedding e ∧
      (∀ z, e (0, z) = Φ ⟨y, a z⟩) ∧ ∀ p, ∃ v, e p = Φ v ∧ (v.2 = 0 ↔ p.2 = 0) := by
  let t := trivializationAt ℂ E y
  have hy : y ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  obtain ⟨c, hc, hc0, hcU⟩ := exists_chart_subset (k := k) y t.open_baseSet hy
  let A : ℂ ≃L[ℝ] ℂ := a.trans (t.continuousLinearEquivAt ℝ y hy)
  let j : EuclideanSpace ℝ (Fin k) × ℂ → Z × ℂ := fun p ↦ (c p.1, A p.2)
  have hj : IsOpenEmbedding j := hc.prodMap A.toHomeomorph.isOpenEmbedding
  have hjt : range j ⊆ t.target := by
    rintro _ ⟨p, rfl⟩
    exact t.mem_target.2 (hcU (mem_range_self _))
  let ψ := t.toOpenPartialHomeomorph.symm
  have hψ : IsOpenEmbedding (ψ ∘ j) := by
    refine .of_continuous_injective_isOpenMap (ψ.continuousOn.comp_continuous hj.continuous
      fun p ↦ hjt (mem_range_self p)) (fun p q h ↦ hj.injective (ψ.injOn (hjt (mem_range_self p))
        (hjt (mem_range_self q)) h)) fun O hO ↦ ?_
    rw [image_comp]
    exact ψ.isOpen_image_of_subset_source (hj.isOpenMap O hO)
      ((image_subset_range _ _).trans hjt)
  have hval : ∀ p, ψ (j p) = ⟨c p.1, t.symm (c p.1) (A p.2)⟩ := fun p ↦
    (t.mk_symm (hcU (mem_range_self p.1)) _).symm
  refine ⟨⟨fun p ↦ Φ (ψ (j p)), hΦ.continuous.comp hψ.continuous⟩, hΦ.comp hψ, fun z ↦ ?_,
    fun p ↦ ⟨_, rfl, ?_⟩⟩
  · have h1 : ψ (j (0, z)) = ⟨y, a z⟩ := by
      have h2 : j (0, z) = t ⟨y, a z⟩ := by
        refine Prod.ext ?_ rfl
        exact hc0.trans
          (t.coe_fst (x := ⟨y, a z⟩) (t.mem_source.2 hy)).symm
      rw [h2]
      exact t.toOpenPartialHomeomorph.left_inv (t.mem_source.2 hy)
    exact congrArg Φ h1
  · rw [hval]
    have h1 := (t.continuousLinearEquivAt ℝ (c p.1) (hcU (mem_range_self p.1))).symm
    change (t.continuousLinearEquivAt ℝ (c p.1) (hcU (mem_range_self p.1))).symm (A p.2) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, EmbeddingLike.map_eq_zero_iff]

end Tube

variable {k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)}

/-- **The function on the boundary** of a knot pair: a smooth map `∂X → ℂ` with zero set `Σ` and
with differential onto at the points of `Σ`. -/
theorem IsKnotPair.exists_boundaryFunction (h : IsKnotPair Z) (hk : k ≠ 0) :
    ∃ w : (𝓡∂ (k + 2 + 1)).boundary X → ℂ, ContMDiff (𝓡 (k + 2)) 𝓘(ℝ, ℂ) ∞ w ∧
      (∀ b, w b = 0 ↔ b ∈ Z) ∧ ∀ b ∈ Z, Surjective (mfderiv (𝓡 (k + 2)) 𝓘(ℝ, ℂ) w b) := by
  classical
  let B := (𝓡∂ (k + 2 + 1)).boundary X
  have : IsManifold (𝓡 (k + 2)) ∞ B := isManifold_boundary X
  have hcl : IsClosed ((𝓡∂ (k + 2 + 1)).boundary X) :=
    (𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
  have : CompactSpace B := isCompact_iff_compactSpace.1 hcl.isCompact
  have : CompactSpace Z := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  have : SecondCountableTopology X := secondCountableTopology_of_chartedSpace k X
  obtain ⟨iZ, hZm, hZe⟩ := exists_chartedSpace_of_isSubmanifoldAt h.isSubmanifoldAt
  let F : SmoothEmbedding (𝓡 k) (𝓡 (k + 2)) ∞ Z B :=
    ⟨⟨Subtype.val, hZe.contMDiff⟩, hZe.isSmoothEmbedding Subtype.val_injective⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) -
      finrank ℝ (EuclideanSpace ℝ (Fin k)) := by simp
  have : IsManifold (𝓡 k) 1 Z := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 (k + 2)) 1 B := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 k) (∞ + 1) Z := by simpa using (inferInstance : IsManifold (𝓡 k) ∞ Z)
  have : IsManifold (𝓡 (k + 2)) (∞ + 1) B := by
    simpa using (inferInstance : IsManifold (𝓡 (k + 2)) ∞ B)
  let _ := F.normalSpaceFiberBundle hn hdim
  let _ := F.normalSpaceVectorBundle hn hdim
  have := F.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  obtain ⟨W, -, Φ₀, hΦ₀⟩ := F.exists_diffeomorph_normalBundle_subset (P := ℂ) hdim isOpen_univ
    (subset_univ _)
  let Φ : TotalSpace ℂ (fun y : Z ↦ F.NormalSpace y hn) → B := fun v ↦ Φ₀ v
  let y₀ : Z := ⟨h.connected.nonempty.some, h.connected.nonempty.some_mem⟩
  let Ψ : B → TotalSpace ℂ (fun y : Z ↦ F.NormalSpace y hn) := fun b ↦
    if hb : b ∈ W then Φ₀.symm ⟨b, hb⟩ else ⟨y₀, 0⟩
  have hΨW : ∀ b : W, Ψ b = Φ₀.symm b := fun b ↦ by simp [Ψ, b.2]
  have hΦ : IsOpenEmbedding Φ :=
    W.isOpen.isOpenEmbedding_subtypeVal.comp Φ₀.toHomeomorph.isOpenEmbedding
  have hΦr : range Φ = W := by
    rw [show Φ = Subtype.val ∘ Φ₀ from rfl, range_comp,
      (show Surjective Φ₀ from Φ₀.surjective).range_eq, image_univ]
    exact Subtype.range_coe
  have hΨΦ : ∀ v, Ψ (Φ v) = v := fun v ↦ (hΨW (Φ₀ v)).trans (Φ₀.symm_apply_apply v)
  have hzero : ∀ y : Z, Φ ⟨y, 0⟩ = y := fun y ↦ hΦ₀ y
  have hZΦ : ∀ v, Φ v ∈ Z ↔ v.2 = 0 := fun v ↦ by
    constructor
    · intro hv
      have h1 : v = ⟨⟨Φ v, hv⟩, 0⟩ := hΦ.injective (hzero ⟨Φ v, hv⟩).symm
      rw [h1]
    · obtain ⟨y, v⟩ := v
      intro hv
      have hv' : v = (0 : F.NormalSpace y hn) := hv
      rw [hv', hzero]
      exact y.2
  obtain ⟨f₀, hf₀⟩ := h.exists_linkingPhase hk
  let f : B → Circle := fun b ↦ if hb : b ∈ Zᶜ then f₀ ⟨b, hb⟩ else 1
  have hf₀f : ∀ b : (Zᶜ : Set B), f b = f₀ ⟨b, b.2⟩ := fun b ↦ by
    simp only [f]
    rw [dite_eq_left b.2]
  refine exists_normalFunction_of_vectorBundle (IN := 𝓡 k) (IB := 𝓡 (k + 2)) (Φ := Φ) (Ψ := Ψ)
    (f := f) hΦ (contMDiff_subtype_val.comp Φ₀.contMDiff) ?_ hΨΦ h.isClosed hZΦ
      (fun b hb ↦ ⟨_, hzero ⟨b, hb⟩⟩) ?_ fun y a γ hγ ↦ ?_
  · rw [hΦr]
    intro b hb
    have h1 : ContMDiff (𝓡 (k + 2)) ((𝓡 k).prod 𝓘(ℝ, ℂ)) ∞ fun b : W ↦ Ψ b := by
      simp only [hΨW]
      exact Φ₀.symm.contMDiff
    exact (contMDiffAt_subtype_iff (x := ⟨b, hb⟩).1 (h1 _)).contMDiffWithinAt
  · rw [continuousOn_iff_continuous_domRestrict]
    exact f₀.continuous.congr fun b ↦ (hf₀f b).symm
  · obtain ⟨e, he, he0, hez⟩ := exists_chart_of_tube (k := k) hΦ y a
    have heZ : ∀ p, e p ∈ Z ↔ p.2 = 0 := fun p ↦ by
      obtain ⟨v, hv, hv0⟩ := hez p
      rw [hv, hZΦ, hv0]
    have h1 := hf₀ e he heZ
    convert h1
    ext z
    rw [hγ, ← he0]
    exact congrArg _ (hf₀f ⟨e (0, z), fun hz ↦ Circle.coe_ne_zero z ((heZ _).1 hz)⟩)

/-- **Regular families from their values on the boundary**: for a smooth map `w : ∂X → ℂ` with
differential onto at its zeros there is a regular family `s : X → ℝ × ℂ` with second component `w`
on `∂X`. -/
theorem exists_isRegularFamily_of_boundary {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {w : (𝓡∂ (m + 1)).boundary X → ℂ} (hw : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ w)
    (hwr : ∀ b, w b = 0 → Surjective (mfderiv (𝓡 m) 𝓘(ℝ, ℂ) w b)) :
    ∃ s : X → ℝ × ℂ, IsRegularFamily m s ∧ (∀ b : (𝓡∂ (m + 1)).boundary X, (s b).2 = w b) ∧
      ∀ x, s x = 0 ↔ ∃ b : (𝓡∂ (m + 1)).boundary X, (b : X) = x ∧ w b = 0 := by
  obtain ⟨f, hf, hf0, hfb, hfr⟩ := exists_boundaryDefiningFunction (m := m) (X := X)
  have hcl : IsClosed ((𝓡∂ (m + 1)).boundary X) :=
    (𝓡∂ (m + 1)).isClosed_boundary_of_finiteDimensional
  have hj := isSmoothlyEmbedded_boundary (m := m) X
  obtain ⟨W, hW, hWw⟩ := hj.exists_extension (by rwa [Subtype.range_coe]) hw
  let s : X → ℝ × ℂ := fun x ↦ (f x, W x)
  have hs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) ∞ s := hf.prodMk_space hW
  have hds : ∀ x (u : EuclideanSpace ℝ (Fin (m + 1))),
      (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ × ℂ) s x u : ℝ × ℂ) =
        ((mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) u,
          (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) W x : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℂ) u) := by
    intro x u
    have h1 := (hs.contMDiffAt (x := x)).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have h2 := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasMFDerivAt.comp x h1
    have h3 := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasMFDerivAt.comp x h1
    exact Prod.ext
      (congrArg (fun D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ ↦ D u) h2.mfderiv).symm
      (congrArg (fun D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℂ ↦ D u) h3.mfderiv).symm
  have hzero : ∀ x, s x = 0 ↔ ∃ b : (𝓡∂ (m + 1)).boundary X, (b : X) = x ∧ w b = 0 := fun x ↦ by
    constructor
    · intro h
      have hx : x ∈ (𝓡∂ (m + 1)).boundary X := (hfb x).1 (congrArg Prod.fst h)
      exact ⟨⟨x, hx⟩, rfl, (hWw ⟨x, hx⟩).symm.trans (congrArg Prod.snd h)⟩
    · rintro ⟨b, rfl, hb⟩
      exact Prod.ext ((hfb b).2 b.2) ((hWw b).trans hb)
  refine ⟨s, ⟨hs, hf0, hfb, fun x hx ↦ ?_, fun x hx c ↦ ?_⟩, hWw, hzero⟩
  · obtain ⟨u, hu⟩ := hfr x hx
    refine ⟨u, ?_⟩
    rw [hds]
    exact hu
  · obtain ⟨b, rfl, hb⟩ := (hzero x).1 hx
    obtain ⟨u, hu⟩ := hfr b ((hfb b).2 b.2)
    let D₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f b
    let D₁ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℂ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) W b
    let J : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      mfderiv (𝓡 m) (𝓡∂ (m + 1)) (Subtype.val : (𝓡∂ (m + 1)).boundary X → X) b
    have hJ := (hj.contMDiff.contMDiffAt (x := b)).mdifferentiableAt (by simp)
    have h0 : ∀ v, D₀ (J v) = 0 := fun v ↦ by
      have h1 := (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp b hJ.hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡 m) 𝓘(ℝ, ℝ) (f ∘ Subtype.val) b
          (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
        (hasMFDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq
          (.of_forall fun b' ↦ (hfb b').2 b'.2)
      exact congrArg (fun D : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦ D v) (hasMFDerivAt_unique h1 h2)
    have h1 : ∀ c₁ : ℂ, ∃ v, D₁ (J v) = c₁ := fun c₁ ↦ by
      obtain ⟨v, hv⟩ := hwr b hb c₁
      refine ⟨v, Eq.trans ?_ hv⟩
      have h1 := (hW.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp b hJ.hasMFDerivAt
      have h2 : W ∘ Subtype.val = w := funext hWw
      rw [h2] at h1
      exact congrArg (fun D : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ ↦ D v) h1.mfderiv.symm
    have hu' : D₀ u ≠ 0 := hu
    obtain ⟨v, hv⟩ := h1 (c.2 - D₁ ((c.1 / D₀ u) • u))
    refine ⟨(c.1 / D₀ u) • u + J v, ?_⟩
    rw [hds]
    change (D₀ ((c.1 / D₀ u) • u + J v), D₁ ((c.1 / D₀ u) • u + J v)) = c
    refine Prod.ext ?_ ?_
    · simp only [map_add, map_smul, h0, add_zero, smul_eq_mul]
      field_simp
    · simp only [map_add, hv]
      ring

/-- **The regular family of a knot pair**: for `dim X ≥ 4` there is a regular family
`s : X → ℝ × ℂ` with zero set `Σ`. -/
theorem IsKnotPair.exists_isRegularFamily (h : IsKnotPair Z) (hk : k ≠ 0) :
    ∃ s : X → ℝ × ℂ, IsRegularFamily (k + 2) s ∧ ∀ x, s x = 0 ↔ x ∈ Subtype.val '' Z := by
  obtain ⟨w, hw, hwZ, hwr⟩ := h.exists_boundaryFunction hk
  obtain ⟨s, hs, -, hs0⟩ := exists_isRegularFamily_of_boundary hw fun b hb ↦ hwr b ((hwZ b).1 hb)
  refine ⟨s, hs, fun x ↦ (hs0 x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨b, rfl, hb⟩
    exact ⟨b, (hwZ b).1 hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, rfl, (hwZ b).2 hb⟩

end TopComb
