module

public import TopComb.TransformationGroups.SphereInvolutions.Germs
public import TopComb.TransformationGroups.InvolutionCylinder
public import TopComb.TransformationGroups.InvolutionFixedDegrees
public import TopComb.Smooth.IsotopyFixedPoints
public import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization

/-!
# Smooth involutions as actions of a group of order two

* `TopComb.exists_linearizing_chart`: a smooth involution is linear in a chart at a fixed point;
* `TopComb.exists_equivariant_diffeomorph_apply_eq`: two points of one component of the fixed set
  are interchanged by an equivariant diffeomorphism of compact support that preserves orientations.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module TauCeti

open scoped Manifold ContDiff

namespace TopComb

/-- The group of order two as a manifold of dimension zero. -/
@[implicit_reducible]
def chartedSpaceUnits : ChartedSpace (Fin 0 → ℝ) ℤˣ := ChartedSpace.ofDiscreteTopology

attribute [local instance] chartedSpaceUnits

theorem lieGroup_units : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ ℤˣ :=
  { IsManifold.of_discreteTopology ∞ with
    contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {T : M → M}

omit [TopologicalSpace M] in
theorem involutionAction_neg_one (hT : Function.Involutive T) (x : M) :
    letI := involutionAction T hT
    (-1 : ℤˣ) • x = T x := ite_eq_right (by decide)

omit [TopologicalSpace M] in
theorem fixedPoints_involutionAction (hT : Function.Involutive T) :
    letI := involutionAction T hT
    MulAction.fixedPoints ℤˣ M = {x | T x = x} := by
  let := involutionAction T hT
  ext x
  refine ⟨fun h => (involutionAction_neg_one hT x).symm.trans (h (-1)), fun h g => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact one_smul _ x
  · exact (involutionAction_neg_one hT x).trans h

theorem contMDiffSMul_involutionAction (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) :
    letI := involutionAction T hT
    ContMDiffSMul 𝓘(ℝ, Fin 0 → ℝ) I ∞ ℤˣ M := by
  let := involutionAction T hT
  refine ⟨fun p => ?_⟩
  have h1 : ∀ g : ℤˣ, ContMDiff I I ∞ fun x : M => g • x := fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact contMDiff_id.congr fun x => one_smul _ x
    · exact hsm.congr fun x => involutionAction_neg_one hT x
  refine ((h1 p.1).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt (x := p)).preimage_mem_nhds
    (mem_nhds_discrete.2 (mem_singleton p.1))] with q hq
  change q.1 • q.2 = p.1 • q.2
  rw [show q.1 = p.1 from hq]

/-- **A smooth involution is linear near a fixed point** in a suitable chart, which has the
derivative `1` at the point; it is given by the differential of the involution. -/
theorem exists_linearizing_chart [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) {x : M} (hx : T x = x) :
    ∃ e : OpenPartialHomeomorph M E, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target ∧
      (∀ z ∈ e.source, T z ∈ e.source ∧ e (T z) = (mfderiv I I T x (e z) : E)) ∧
      HasMFDerivAt I 𝓘(ℝ, E) e x (ContinuousLinearMap.id ℝ E) := by
  let := involutionAction T hT
  have := lieGroup_units
  have := contMDiffSMul_involutionAction hT hsm
  have : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ ℤˣ := IsManifold.of_discreteTopology ∞
  have hfix : ∀ g : ℤˣ, g • x = x := by
    have : x ∈ MulAction.fixedPoints ℤˣ M := by rw [fixedPoints_involutionAction hT]; exact hx
    exact this
  obtain ⟨σ, e, -, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_equivariant_contMDiff_chart_of_compactSpace (I := I) (n := ⊤) 𝓘(ℝ, Fin 0 → ℝ)
      (by simp) hfix
  refine ⟨e, h1, h2, h3, h4, fun z hz => ?_, h7⟩
  have h8 := h5 (-1) z hz
  have h9 : ((-1 : ℤˣ) • · : M → M) = T := funext (involutionAction_neg_one hT)
  rw [involutionAction_neg_one hT, h6] at h8
  refine ⟨h8.1, h8.2.trans ?_⟩
  rw [h9]
  rfl

/-- **The differentials of a family of maps depend continuously on the parameter.** -/
theorem continuous_mfderiv_family {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H₁ P] [IsManifold I₁ 1 P]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ 1 N] [IsManifold I 1 M]
    {F : P × M → N} (hF : ContMDiff (I₁.prod I) I₂ ∞ F) {Z : Type*} [TopologicalSpace Z]
    {t : Z → P} {x : Z → M} {c : ∀ z, TangentSpace I (x z)} (ht : Continuous t)
    (hc : Continuous fun z => (⟨x z, c z⟩ : TangentBundle I M)) :
    Continuous fun z => (⟨F (t z, x z), mfderiv I I₂ (fun y => F (t z, y)) (x z) (c z)⟩ :
      TangentBundle I₂ N) := by
  have h1 : Continuous (tangentMap (I₁.prod I) I₂ F) := ContMDiff.continuous_tangentMap hF (by simp)
  have h0 : Continuous fun q : P => (⟨q, 0⟩ : TangentBundle I₁ P) :=
    (Bundle.contMDiff_zeroSection (IB := I₁) (n := 0) ℝ (TangentSpace I₁ : P → Type _)).continuous
  have h2 : Continuous (equivTangentBundleProd I₁ P I M).symm :=
    (contMDiff_equivTangentBundleProd_symm (I := I₁) (I' := I) (M := P) (M' := M)
      (n := 0)).continuous
  refine (h1.comp (h2.comp ((h0.comp ht).prodMk hc))).congr fun z => ?_
  change (⟨F (t z, x z), mfderiv (I₁.prod I) I₂ F (t z, x z) (0, c z)⟩ : TangentBundle I₂ N) = _
  congr 1
  have h3 := mfderiv_comp_apply (I' := I₁.prod I) (f := fun y => (t z, y)) (g := F) (x z)
    (hF.mdifferentiable (by simp) _)
    ((contMDiff_const (n := 1)).prodMk contMDiff_id |>.mdifferentiable (by simp) _) (c z)
  refine Eq.trans ?_ h3.symm
  rw [mfderiv_prod_right]
  rfl

/-- **Equivariant diffeotopies preserve the orientations** of the fixed set. -/
theorem preserves_final [IsManifold I 1 M] [FiniteDimensional ℝ E]
    (hsm : ContMDiff I I ∞ T) {k : ℕ}
    (o : FixedOrientation I T k) (Ψ : Diffeotopy I ∞ M) (h : ∀ t x, Ψ (t, T x) = T (Ψ (t, x))) :
    o.Preserves o Ψ.final := by
  rw [show ⇑Ψ.final = fun y => Ψ (1, y) from funext Ψ.final_apply]
  intro x b hb
  have hx := o.apply_eq_of_positive hb
  have key := o.positive_iff_of_preconnected (Z := unitInterval) (γ := fun t => Ψ (t, x))
    (b := fun t i => mfderiv I I (fun y => Ψ (t, y)) x (b i))
    (Ψ.contMDiff.continuous.comp (Continuous.prodMk_left x))
    (fun i => continuous_mfderiv_family Ψ.contMDiff continuous_id continuous_const)
    (fun t => by rw [← h, hx])
    (fun t => (isFixedFrame_map_iff (ψ := fun y => Ψ (t, y))
      (by
        rw [show (fun y => Ψ (t, y)) = Ψ.timeSlice t from
          funext fun y => (Ψ.timeSlice_apply t y).symm]
        exact (Ψ.timeSlice t).isLocalDiffeomorph x) (hsm.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) _) hx (.of_forall fun y => h t y)).2 hb.isFixedFrame) 1 0
  refine key.2 ?_
  have h0 : (fun y => Ψ (0, y)) = id := funext Ψ.apply_zero
  have h1 : ∀ i, (mfderiv I I (fun y => Ψ (0, y)) x (b i) : E) = b i := fun i => by
    rw [h0, mfderiv_id]
    rfl
  have h2 : ∀ (y : M) (_ : x = y) (c : Fin k → E), (∀ i, c i = (b i : E)) →
      o.Positive y c := by
    rintro y rfl c hc
    rwa [show c = b from funext hc]
  exact h2 _ (Ψ.apply_zero x).symm _ h1

/-- **Points of a component of the fixed set** are interchanged by an equivariant diffeomorphism
that is the identity outside a compact set and preserves all orientations of fixed sets. -/
theorem exists_equivariant_diffeomorph_apply_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] (hT : Function.Involutive T)
    (hsm : ContMDiff I I ∞ T) {x y : M} (hx : T x = x) (hy : T y = y)
    (hF : IsPreconnected {x | T x = x}) :
    ∃ Ψ : M ≃ₘ^∞⟮I, I⟯ M, (∀ z, Ψ (T z) = T (Ψ z)) ∧ Ψ x = y ∧
      (∃ K, IsCompact K ∧ ∀ z ∉ K, Ψ z = z) ∧
      (∀ {k : ℕ} (o : FixedOrientation I T k), o.Preserves o Ψ) ∧
      ∀ {k : ℕ} (o : FixedOrientation I (id : M → M) k), o.Preserves o Ψ := by
  let := involutionAction T hT
  have := lieGroup_units
  have := contMDiffSMul_involutionAction hT hsm
  obtain ⟨Ψ, h1, ⟨K, hK, h2⟩, -, h3⟩ := exists_equivariant_diffeotopy_apply_eq (I := I)
    (J := 𝓘(ℝ, Fin 0 → ℝ)) (G := ℤˣ) (x := x) (y := y) (by
      rw [fixedPoints_involutionAction hT, hF.connectedComponentIn hx]
      exact hy)
  have h4 : ∀ t z, Ψ (t, T z) = T (Ψ (t, z)) := fun t z => by
    rw [← involutionAction_neg_one hT, h1, involutionAction_neg_one hT]
  have h5 : ⇑Ψ.final = fun z => Ψ (1, z) := funext Ψ.final_apply
  exact ⟨Ψ.final, by rw [h5]; exact h4 1, by rw [h5]; exact h3, ⟨K, hK, by rw [h5]; exact h2 1⟩,
    fun o => preserves_final hsm o Ψ h4,
    fun o => preserves_final contMDiff_id o Ψ fun _ _ => rfl⟩

end TopComb
