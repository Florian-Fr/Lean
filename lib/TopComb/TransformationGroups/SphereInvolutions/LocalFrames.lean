module

public import TopComb.TransformationGroups.SphereInvolutions.InvolutionActions
public import TopComb.TransformationGroups.SphereInvolutions.ProductOrientation

/-!
# Continuous local frames of fixed sets

* `TopComb.continuousAt_smul_add`: combinations of continuous vector fields along a map;
* `TopComb.OrientsNear.exists_field`: a local orientation is given by continuous frames with a
  prescribed value at the point;
* `TopComb.exists_orientsNear`: a smooth involution has local orientations of its fixed set at each
  fixed point;
* `TopComb.sameSide_of_triangular`: frames related by a triangular matrix;
* `TopComb.mfderiv_eq_of_eqOn_side`: the differentials of maps that agree on one side of a level of
  `M × ℝ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped Manifold ContDiff

namespace TopComb

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}

theorem sameSide_of_triangular {b c : Fin (k + 1) → E} {κ : ℝ} (hκ : 0 < κ) {l : Fin k → ℝ}
    (h₀ : b 0 = κ • c 0) (h : ∀ i : Fin k, b i.succ = c i.succ + l i • c 0) : SameSide b c := by
  refine ⟨Matrix.of (Fin.cons (Fin.cons κ 0) fun i => Fin.cons (l i) ((1 : Matrix _ _ ℝ) i)), ?_,
    fun i => ?_⟩
  · have h1 : (Matrix.of (Fin.cons (Fin.cons κ 0) fun i => Fin.cons (l i)
        ((1 : Matrix (Fin k) (Fin k) ℝ) i)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).det = κ := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      rw [show Matrix.submatrix _ Fin.succ Fin.succ = (1 : Matrix (Fin k) (Fin k) ℝ) from rfl,
        Matrix.det_one, mul_one]
    rwa [h1]
  · rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [h₀]
    · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero]
      rw [h, sum_one_smul (fun i => c i.succ) i, add_comm]

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I 1 M] {T : M → M}

/-- **Combinations of vector fields along a map** are continuous. -/
theorem continuousAt_smul_add {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {γ : Z → M} {a : Z → ℝ}
    {u v : ∀ z, TangentSpace I (γ z)} (ha : ContinuousAt a z₀)
    (hu : ContinuousAt (fun z => (⟨γ z, u z⟩ : TangentBundle I M)) z₀)
    (hv : ContinuousAt (fun z => (⟨γ z, v z⟩ : TangentBundle I M)) z₀) :
    ContinuousAt (fun z => (⟨γ z, (a z • (u z : E) + (v z : E) : E)⟩ : TangentBundle I M)) z₀ := by
  rw [FiberBundle.continuousAt_totalSpace] at hu hv ⊢
  refine ⟨hu.1, ((ha.smul hu.2).add hv.2).congr ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, γ z ∈ (trivializationAt E (TangentSpace I) (γ z₀)).baseSet :=
    hu.1.eventually_mem ((trivializationAt E (TangentSpace I) (γ z₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (γ z₀)))
  filter_upwards [h1] with z hz
  have h2 := (trivializationAt E (TangentSpace I) (γ z₀)).linear ℝ hz
  exact ((h2.map_add _ _).trans (congrArg₂ _ (h2.map_smul _ _) rfl)).symm

theorem continuousAt_zero_field {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {γ : Z → M}
    (hγ : ContinuousAt γ z₀) :
    ContinuousAt (fun z => (⟨γ z, (0 : E)⟩ : TangentBundle I M)) z₀ :=
  (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) (n := 0)
    (IB := I)).continuous.continuousAt.comp hγ

theorem continuousAt_sum_smul {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {γ : Z → M}
    (hγ : ContinuousAt γ z₀) {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    {u : ι → ∀ z, TangentSpace I (γ z)}
    (hu : ∀ i, ContinuousAt (fun z => (⟨γ z, u i z⟩ : TangentBundle I M)) z₀) :
    ContinuousAt (fun z => (⟨γ z, (∑ i ∈ s, a i • (u i z : E) : E)⟩ : TangentBundle I M)) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (continuousAt_zero_field hγ).congr (.of_forall fun z =>
      congrArg (Bundle.TotalSpace.mk (γ z)) (Finset.sum_empty
        (f := fun i => a i • (u i z : E))).symm)
  | insert i s hi ih =>
    exact (continuousAt_smul_add (a := fun _ => a i) continuousAt_const (hu i) ih).congr
      (.of_forall fun z => congrArg (Bundle.TotalSpace.mk (γ z))
        (Finset.sum_insert (f := fun i => a i • (u i z : E)) hi).symm)

/-- **Local orientations are given by continuous frames** with a prescribed positive frame at the
point. -/
theorem OrientsNear.exists_field {P : ∀ x : M, (Fin k → TangentSpace I x) → Prop} {x : M}
    (h : OrientsNear I T P x) (hx : T x = x) {b : Fin k → TangentSpace I x} (hb : P x b) :
    ∃ V : ∀ y : M, Fin k → TangentSpace I y,
      (∀ i, ContinuousAt (fun y => (⟨y, V y i⟩ : TangentBundle I M)) x) ∧ V x = b ∧
      ∀ᶠ y in 𝓝 x, T y = y → IsFixedFrame I T y (V y) ∧ ∀ c, P y c ↔ SameSide c (V y) := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨A, hA, hAb⟩ := ((h.self_of_nhds hx).2 b).1 hb
  refine ⟨fun y i => (∑ j, A i j • (V y j : E) : E), fun i =>
    continuousAt_sum_smul continuousAt_id _ hV, funext fun i => (hAb i).symm, ?_⟩
  filter_upwards [h] with y hy hTy
  have h1 : SameSide (E := E) (fun i => ∑ j, A i j • (V y j : E)) (V y) := ⟨A, hA, fun _ => rfl⟩
  exact ⟨(hy hTy).1.of_sameSide h1, fun c => ((hy hTy).2 c).trans
    ⟨fun h => h.trans h1.symm, fun h => h.trans h1⟩⟩

/-- **Local orientations of the fixed set** of a smooth involution: near a fixed point there is one
for which a given frame at the point is positive. -/
theorem exists_orientsNear [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) {x : M} (hx : T x = x)
    {b : Fin k → TangentSpace I x} (hb : IsFixedFrame I T x b) :
    ∃ P : ∀ x : M, (Fin k → TangentSpace I x) → Prop,
      (∀ᶠ y in 𝓝 x, T y = y → OrientsNear I T P y) ∧ P x b := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := exists_linearizing_chart hT hsm hx
  let L : E →L[ℝ] E := mfderiv I I T x
  have hLd : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) L y = L := fun y => by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  have h0t : (0 : E) ∈ e.target := h2 ▸ e.map_source h1
  have hx0 : e.symm 0 = x := by rw [← h2, e.left_inv h1]
  have hψ : ∀ y ∈ e.target, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ e.symm y := fun y hy =>
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ :=
      { toPartialEquiv := e.symm.toPartialEquiv
        open_source := e.open_target
        open_target := e.open_source
        contMDiffOn_toFun := h4
        contMDiffOn_invFun := h3 }) hy fun _ _ => rfl
  let P : ∀ x : M, (Fin k → TangentSpace I x) → Prop := fun z c =>
    ∃ y ∈ e.target, e.symm y = z ∧
      SameSide (E := E) c fun i => mfderiv 𝓘(ℝ, E) I e.symm y (b i : E)
  have hL : ∀ y, OrientsNear 𝓘(ℝ, E) L (fun _ c => SameSide (E := E) c b) y := fun y => by
    refine ⟨fun _ => b, fun i => ?_, .of_forall fun y _ => ⟨⟨hb.1, fun v => ?_⟩, fun _ => Iff.rfl⟩⟩
    · exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.continuousAt.comp
        (f := fun y : E => (y, (b i : E))) (continuousAt_id.prodMk continuousAt_const)
    · rw [hLd]
      exact hb.2 v
  have hc : ∀ y ∈ e.target, e.symm (L y) = T (e.symm y) := fun y hy => by
    have h7 := h5 _ (e.map_target hy)
    exact (congrArg e.symm (h7.2.trans (congrArg L (e.right_inv hy)))).symm.trans (e.left_inv h7.1)
  have hP : ∀ᶠ z in 𝓝 x, T z = z → OrientsNear I T P z := by
    filter_upwards [e.open_source.mem_nhds h1] with z hz hTz
    have hy := e.map_source hz
    have ht := e.open_target.mem_nhds hy
    have h7 : OrientsNear I T P (e.symm (e z)) := by
      refine (hL (e z)).map ((h5 z hz).2.symm.trans (congrArg e hTz)) (hψ _ hy)
        (.of_forall fun y => L.mdifferentiableAt)
        (.of_forall fun y => hsm.mdifferentiable (by simp) _) ?_ ?_
      · filter_upwards [ht] with y hy using hc y hy
      · filter_upwards [ht] with y hy _ c
        constructor
        · exact fun h => ⟨y, hy, rfl, (sameSide_mfderiv_iff (hψ y hy)).2 h⟩
        · rintro ⟨y', hy', hyy', h⟩
          obtain rfl := e.symm.injOn hy' hy hyy'
          exact (sameSide_mfderiv_iff (hψ y' hy')).1 h
    rwa [e.left_inv hz] at h7
  refine ⟨P, hP, 0, h0t, hx0, ?_⟩
  have h7 : ∀ v : E, (mfderiv 𝓘(ℝ, E) I e.symm 0 v : E) = v := fun v => by
    have h8 : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e x) := by
      rw [h2]
      exact (hψ 0 h0t).mdifferentiableAt (by simp)
    have h9 := mfderiv_comp_apply x h8 h6.mdifferentiableAt (v : E)
    have h10 : (e.symm ∘ e) =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_source.mem_nhds h1] with z hz using e.left_inv hz
    rw [h10.mfderiv_eq, mfderiv_id, h6.mfderiv] at h9
    have key : ∀ y : E, y = 0 → (mfderiv 𝓘(ℝ, E) I e.symm y v : E) = v →
        (mfderiv 𝓘(ℝ, E) I e.symm 0 v : E) = v := by
      rintro _ rfl h
      exact h
    exact key _ h2 h9.symm
  have h8 : (fun i => (mfderiv 𝓘(ℝ, E) I e.symm 0 (b i : E) : E)) = b := funext fun i => h7 _
  rw [h8]
  exact .refl _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [IsManifold I 1 M] in
/-- **Differentials of maps of `M × ℝ` that agree on one side of a level.** -/
theorem mfderiv_eq_of_eqOn_side {f g : M × ℝ → N} {Q : Set ℝ} (hQ : UniqueDiffOn ℝ Q) {z : M × ℝ}
    (hz : z.2 ∈ Q) (hf : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) I' f z)
    (hg : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) I' g z) (h : ∀ y : M × ℝ, y.2 ∈ Q → f y = g y)
    (v : E × ℝ) :
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) I' f z v : E') = mfderiv (I.prod 𝓘(ℝ, ℝ)) I' g z v := by
  have hs : UniqueMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (univ ×ˢ Q) z :=
    (uniqueMDiffOn_univ.prod hQ.uniqueMDiffOn) z ⟨mem_univ _, hz⟩
  have h1 := mfderivWithin_eq_mfderiv hs hf
  have h2 := mfderivWithin_eq_mfderiv hs hg
  have h3 := mfderivWithin_congr (I := I.prod 𝓘(ℝ, ℝ)) (I' := I') (f := g) (f₁ := f)
    (s := univ ×ˢ Q) (fun y hy => h y hy.2) (h z hz)
  exact (congrArg (fun A : E × ℝ →L[ℝ] E' => A v) h1).symm.trans
    ((congrArg (fun A : E × ℝ →L[ℝ] E' => A v) h3).trans
      (congrArg (fun A : E × ℝ →L[ℝ] E' => A v) h2))

end TopComb
