module

public import TopComb.CircleSigns.IntertwiningPaths
public import TopComb.CircleSigns.SignParity
public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent

@[expose] public section

/-!
# Transport of tangent spaces along a path of fixed points

Let the circle act smoothly on a manifold `M`, let `w = exp(2 π i u / r)`, and let `γ` be a path in
the fixed point set of `w` between two fixed points `p` and `p'` of the circle. Let the tangent
bundle of `M` be stably trivial over a set which contains the orbits of the points of `γ`.

* `TopComb.CircleSigns.TangentFraming`: stable trivializations over a set;
* `exists_transport`: isomorphisms `T_{γ(0)} M → T_{γ(s)} M` which commute with `w`;
* `exists_weightSquare`: a path of isomorphisms `ℂ^q × F → T_{γ(s)} M` which carry a rotation into
  the differential of `w`, and a homotopy (`IsWeightSquare`) between the actions of the circle on
  `T_p M` and on `T_{p'} M`.
-/

noncomputable section

open Module Set unitInterval Bundle
open scoped Manifold ContDiff

namespace TopComb.CircleSigns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (J) in
/-- The vector `v` of the model space, as a tangent vector at `x`. -/
def tangentAt (x : M) (v : E) : TangentBundle J M := ⟨x, v⟩

/-- **Stable framings over a set**: linear isomorphisms `T_x M ⊕ V → W`, which depend continuously
on `x` in the set `A`. The values outside `A` play no role. -/
structure TangentFraming (J : ModelWithCorners ℝ E H) (A : Set M) (V W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [IsManifold J ∞ M] where
  /-- The isomorphism at a point. -/
  toEquiv : M → (E × V) ≃L[ℝ] W
  continuousOn : ContinuousOn
    (fun a : TangentBundle J M × V ↦ toEquiv a.1.proj (a.1.2, a.2)) {a | a.1.proj ∈ A}

omit [FiniteDimensional ℝ E] in
/-- Local frames of the tangent bundle along a map. -/
theorem exists_local_frame {Z : Type*} [TopologicalSpace Z] {x : Z → M} (hx : Continuous x)
    (z₀ : Z) : ∃ S : Z → E ≃L[ℝ] E, ∀ v₀ : E,
      ContinuousAt (fun p : Z × E ↦ tangentAt J (x p.1) (S p.1 p.2)) (z₀, v₀) := by
  classical
  have : IsManifold J 1 M := .of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace J : M → Type _) (x z₀)
  let S : Z → E ≃L[ℝ] E := fun z ↦
    if h : x z ∈ e.baseSet then (e.continuousLinearEquivAt ℝ (x z) h).symm else .refl ℝ E
  have hmem : x z₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  refine ⟨S, fun v₀ ↦ ?_⟩
  have h0 : ContinuousAt (fun y : M × E ↦ tangentAt J y.1 (e.symm y.1 y.2)) (x z₀, v₀) :=
    e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hmem, mem_univ _⟩)
  have h1 : ContinuousAt (fun p : Z × E ↦ tangentAt J (x p.1) (e.symm (x p.1) p.2)) (z₀, v₀) :=
    ContinuousAt.comp (g := fun y : M × E ↦ tangentAt J y.1 (e.symm y.1 y.2))
      (f := fun p : Z × E ↦ (x p.1, p.2)) h0 (by fun_prop)
  refine h1.congr ?_
  have h2 : ∀ᶠ p : Z × E in nhds (z₀, v₀), x p.1 ∈ e.baseSet :=
    (hx.comp continuous_fst).continuousAt (e.open_baseSet.mem_nhds hmem)
  filter_upwards [h2] with p hp
  have h3 : S p.1 = (e.continuousLinearEquivAt ℝ (x p.1) hp).symm := dite_eq_left hp
  rw [h3]
  rfl

/-- The inverse of a framing is continuous. -/
theorem TangentFraming.continuous_symm {A : Set M} (θ : TangentFraming J A V W) {Z : Type*}
    [TopologicalSpace Z] {x : Z → M} (hx : Continuous x) (hA : ∀ z, x z ∈ A) {y : Z → W}
    (hy : Continuous y) :
    Continuous fun z ↦ (tangentAt J (x z) ((θ.toEquiv (x z)).symm (y z)).1,
      ((θ.toEquiv (x z)).symm (y z)).2) := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  obtain ⟨S, hS⟩ := exists_local_frame (J := J) hx z₀
  let Θ : Z → (E × V) ≃L[ℝ] W := fun z ↦
    ((S z).prodCongr (.refl ℝ V)).trans (θ.toEquiv (x z))
  have hΘ : ContinuousAt (fun z ↦ (Θ z : (E × V) →L[ℝ] W)) z₀ := by
    refine continuousAt_clm_apply.2 fun v ↦ ?_
    have h1 : ContinuousAt (fun z ↦ (tangentAt J (x z) (S z v.1), v.2)) z₀ :=
      ((hS v.1).comp (f := fun z ↦ (z, v.1)) (by fun_prop)).prodMk continuousAt_const
    have h2 := (θ.continuousOn (tangentAt J (x z₀) (S z₀ v.1), v.2) (hA z₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun z ↦ hA z⟩)
    exact h2
  have hinv : ContinuousAt (fun z ↦ ContinuousLinearMap.inverse (Θ z : (E × V) →L[ℝ] W)) z₀ := by
    have : CompleteSpace (E × V) := FiniteDimensional.completeSpace ℝ _
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (Θ z₀)).continuousAt.comp
      (f := fun z ↦ (Θ z : (E × V) →L[ℝ] W)) hΘ
  have h3 : ContinuousAt (fun z ↦ (Θ z).symm (y z)) z₀ := by
    refine (hinv.clm_apply hy.continuousAt).congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  have h4 : (fun z ↦ (tangentAt J (x z) ((θ.toEquiv (x z)).symm (y z)).1,
      ((θ.toEquiv (x z)).symm (y z)).2)) =
      fun z ↦ (tangentAt J (x z) (S z ((Θ z).symm (y z)).1), ((Θ z).symm (y z)).2) := by
    funext z
    refine Prod.ext (congrArg (tangentAt J (x z)) ?_) rfl
    exact ((S z).apply_symm_apply _).symm
  rw [h4]
  exact ((hS _).comp (f := fun z ↦ (z, ((Θ z).symm (y z)).1))
    (continuousAt_id.prodMk h3.fst)).prodMk h3.snd

section Action

variable [MulAction Circle M] [ContMDiffConstSMul J ∞ Circle M]

variable (J) in
/-- The differential at `x` of the translation with `c`. -/
def dAct (c : Circle) (x : M) : E →L[ℝ] E := mfderiv J J (fun y : M ↦ c • y) x

omit [FiniteDimensional ℝ E] in
theorem smul_tangentAt (c : Circle) (x : M) (v : E) :
    c • tangentAt J x v = tangentAt J (c • x) (dAct J c x v) :=
  TangentBundle.smul_eq_tangentMap c _

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [ContMDiffConstSMul J ∞ Circle M] in
theorem dAct_one (x : M) : dAct J 1 x = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : (fun y : M ↦ (1 : Circle) • y) = id := funext fun y ↦ one_smul _ y
  rw [dAct, h1, mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
theorem dAct_mul (c d : Circle) (x : M) : dAct J (c * d) x = dAct J c (d • x) ∘L dAct J d x := by
  have h1 : (fun y : M ↦ (c * d) • y) = (fun y ↦ c • y) ∘ fun y ↦ d • y :=
    funext fun y ↦ mul_smul c d y
  have h2 (c : Circle) : MDifferentiable J J fun y : M ↦ c • y :=
    (contMDiff_const_smul (n := ∞) c).mdifferentiable (by simp)
  rw [dAct, h1, mfderiv_comp x (h2 c _) (h2 d x)]
  rfl

/-- The operator of `W` given by the differential of `c` on `T_x M` and the sign `ε` on `V`. -/
def frameOp {A : Set M} (θ : TangentFraming J A V W) (c : Circle) (ε : ℤˣ) (x : M) : W →L[ℝ] W :=
  (θ.toEquiv (c • x) : (E × V) →L[ℝ] W) ∘L
    ((dAct J c x).prodMap (((ε : ℤ) : ℝ) • ContinuousLinearMap.id ℝ V)) ∘L
      ((θ.toEquiv x).symm : W →L[ℝ] E × V)

variable {A : Set M} (θ : TangentFraming J A V W)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [ContMDiffConstSMul J ∞ Circle M] in
theorem frameOp_apply (c : Circle) (ε : ℤˣ) (x : M) (a : E × V) :
    frameOp θ c ε x (θ.toEquiv x a) =
      θ.toEquiv (c • x) (dAct J c x a.1, ((ε : ℤ) : ℝ) • a.2) := by
  simp only [frameOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem frameOp_mul (c d : Circle) (ε δ : ℤˣ) (x : M) :
    frameOp θ (c * d) (ε * δ) x = frameOp θ c ε (d • x) * frameOp θ d δ x := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  obtain ⟨a, rfl⟩ := (θ.toEquiv x).surjective y
  change _ = frameOp θ c ε (d • x) (frameOp θ d δ x _)
  rw [frameOp_apply, frameOp_apply, frameOp_apply, dAct_mul, mul_smul c d x]
  refine congrArg _ (Prod.ext rfl ?_)
  simp [mul_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [ContMDiffConstSMul J ∞ Circle M] in
theorem frameOp_one (x : M) : frameOp θ 1 1 x = 1 := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  obtain ⟨a, rfl⟩ := (θ.toEquiv x).surjective y
  rw [frameOp_apply, dAct_one, one_smul]
  simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem isUnit_frameOp (c : Circle) (ε : ℤˣ) (x : M) : IsUnit (frameOp θ c ε x) := by
  refine ⟨⟨frameOp θ c ε x, frameOp θ c⁻¹ ε⁻¹ (c • x), ?_, ?_⟩, rfl⟩
  · have h := frameOp_mul θ c c⁻¹ ε ε⁻¹ (c • x)
    rw [inv_smul_smul, mul_inv_cancel, mul_inv_cancel, frameOp_one] at h
    exact h.symm
  · rw [← frameOp_mul, inv_mul_cancel, inv_mul_cancel, frameOp_one]

theorem continuous_frameOp [FiniteDimensional ℝ W] [ContMDiffSMul (𝓡 1) J ∞ Circle M] (ε : ℤˣ)
    {Z : Type*} [TopologicalSpace Z] {c : Z → Circle} (hc : Continuous c) {x : Z → M}
    (hx : Continuous x) (hA : ∀ z, x z ∈ A) (hcA : ∀ z, c z • x z ∈ A) :
    Continuous fun z ↦ frameOp θ (c z) ε (x z) := by
  have h0 : Continuous fun a : Circle × TangentBundle J M ↦ a.1 • a.2 :=
    (ContMDiffSMul.contMDiff_smul : ContMDiff ((𝓡 1).prod J.tangent) J.tangent ∞
      fun a : Circle × TangentBundle J M ↦ a.1 • a.2).continuous
  refine continuous_clm_apply.2 fun y ↦ ?_
  have h1 := θ.continuous_symm hx hA (continuous_const (y := y))
  have h2 : Continuous fun z ↦ (c z • tangentAt J (x z) ((θ.toEquiv (x z)).symm y).1,
      ((ε : ℤ) : ℝ) • ((θ.toEquiv (x z)).symm y).2) :=
    (h0.comp (hc.prodMk h1.fst)).prodMk (h1.snd.const_smul _)
  have h3 := θ.continuousOn.comp_continuous h2 fun z ↦ by
    rw [mem_ofPred_eq, smul_tangentAt]
    exact hcA z
  refine h3.congr fun z ↦ ?_
  change θ.toEquiv (c z • tangentAt J (x z) _).proj ((c z • tangentAt J (x z) _).2, _) = _
  rw [smul_tangentAt]
  rfl

/-- **A weight frame** at a fixed point `p` of the circle: an isomorphism `ℂ^q × F → T_p M` which
carries the action of `c` through the weights `m_j` on `ℂ^q` and the trivial action on `F` into the
differential of `c`. -/
structure IsWeightFrame (J : ModelWithCorners ℝ E H) {q : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : Fin q → ℤ) (p : M) (e : ((Fin q → ℂ) × F) ≃L[ℝ] E) : Prop where
  smul_eq : ∀ c : Circle, c • p = p
  dAct_apply : ∀ (c : Circle) (v : (Fin q → ℂ) × F),
    dAct J c p (e v) = e (fun j ↦ ((c ^ m j : Circle) : ℂ) * v.1 j, v.2)

section Transport

variable {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem weightRot_apply (m : Fin q → ℤ) (x : ℝ) (v : (Fin q → ℂ) × F) :
    weightRot F m x v =
      (fun j ↦ ((Circle.exp (2 * Real.pi * x) ^ m j : Circle) : ℂ) * v.1 j, v.2) := by
  refine Prod.ext (funext fun j ↦ ?_) (one_smul ℝ _)
  change (Circle.exp (2 * Real.pi * (m j * x)) : ℂ) * v.1 j = _
  rw [show 2 * Real.pi * (m j * x) = m j • (2 * Real.pi * x) by rw [zsmul_eq_mul]; ring]
  congr 2
  exact map_zsmul Circle.expHom (m j) _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [ContMDiffConstSMul J ∞ Circle M] in
theorem frameOp_frame {m : Fin q → ℤ} {p : M} {e : ((Fin q → ℂ) × F) ≃L[ℝ] E}
    (he : IsWeightFrame J m p e) (x : ℝ) (ε : ℤˣ) (a : ((Fin q → ℂ) × F) × V) :
    frameOp θ (Circle.exp (2 * Real.pi * x)) ε p (θ.toEquiv p (e a.1, a.2)) =
      θ.toEquiv p (e (weightRot F m x a.1), ((ε : ℤ) : ℝ) • a.2) := by
  rw [frameOp_apply, he.smul_eq, he.dAct_apply, weightRot_apply]

/-- An isomorphism of `A × V` which commutes with the sign on `V` is a product. -/
theorem block_of_commute_neg {E₁ E₂ V : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : (E₁ × V) →L[ℝ] E₂ × V} (h : ∀ a, T (a.1, -a.2) = ((T a).1, -(T a).2)) :
    T = ((ContinuousLinearMap.fst ℝ E₂ V ∘L T ∘L .inl ℝ E₁ V).prodMap
      (ContinuousLinearMap.snd ℝ E₂ V ∘L T ∘L .inr ℝ E₁ V)) := by
  have : HasUniqueDiv V := .of_isTorsionFree ℝ V
  have : HasUniqueDiv E₂ := .of_isTorsionFree ℝ E₂
  have h1 (a : E₁) : (T (a, 0)).2 = 0 := by
    have h2 := congrArg Prod.snd (h (a, 0))
    simp only [neg_zero] at h2
    exact self_eq_neg.1 h2
  have h3 (b : V) : (T (0, b)).1 = 0 := by
    have h2 := congrArg Prod.fst (h (0, b))
    have h4 : ((0, -b) : E₁ × V) = -(0, b) := by simp
    simp only [h4, map_neg, Prod.fst_neg] at h2
    exact self_eq_neg.1 h2.symm
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have h5 : T a = T (a.1, 0) + T (0, a.2) := by rw [← map_add]; simp
  refine Prod.ext ?_ ?_
  · rw [h5, Prod.fst_add, h3, add_zero]; rfl
  · rw [h5, Prod.snd_add, h1, zero_add]; rfl

theorem bijective_of_prodMap {E₁ E₂ V : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : E₁ →L[ℝ] E₂} {T : V →L[ℝ] V} (h : Function.Bijective (S.prodMap T)) :
    Function.Bijective S ∧ Function.Bijective T := by
  have h1 : Function.Bijective (Prod.map S T) := h
  exact Prod.map_bijective.1 h1

/-- **Parallel transport.** Let `γ` be a path of fixed points of an element `w` of finite order,
over which the tangent bundle is stably framed by `θ`. There is a path `h` of isomorphisms
`T_{γ(0)} M → T_{γ(s)} M` which commute with the differentials of `w`; it is a part of a path `g` of
isomorphisms of `W`, which commute with the operators of `w` and with the sign on `V`. -/
theorem exists_transport (θ : TangentFraming J A V W) [FiniteDimensional ℝ W]
    [ContMDiffSMul (𝓡 1) J ∞ Circle M] {w : Circle} (hwr : IsOfFinOrder w) {γ : I → M}
    (hγ : Continuous γ) (hw : ∀ s, w • γ s = γ s) (hγA : ∀ s, γ s ∈ A) :
    ∃ (g : I → W →L[ℝ] W) (h : I → E →L[ℝ] E), Continuous g ∧ g 0 = 1 ∧ (∀ s, IsUnit (g s)) ∧
      (∀ s ε, g s * frameOp θ w ε (γ 0) = frameOp θ w ε (γ s) * g s) ∧
      (∀ s ε, g s * frameOp θ 1 ε (γ 0) = frameOp θ 1 ε (γ s) * g s) ∧
      (∀ s v, θ.toEquiv (γ s) (h s v, 0) = g s (θ.toEquiv (γ 0) (v, 0))) ∧
      (∀ v, Continuous fun s ↦ tangentAt J (γ s) (h s v)) ∧ (∀ s, Function.Bijective (h s)) ∧
      (∀ s v, dAct J w (γ s) (h s v) = h s (dAct J w (γ 0) v)) ∧ h 0 = 1 := by
  classical
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : Finite (Subgroup.zpowers w) := hwr.finite_zpowers
  let Γ := Subgroup.zpowers w × ℤˣ
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hfix (a : Subgroup.zpowers w) (s : I) : (a : Circle) • γ s = γ s := by
    obtain ⟨k, hk⟩ := a.2
    have h1 : w ∈ MulAction.stabilizer Circle (γ s) := hw s
    have h2 := (MulAction.stabilizer Circle (γ s)).zpow_mem h1 k
    simp only at hk
    rw [← hk]
    exact h2
  let ρ : I → Γ →* (W →L[ℝ] W) := fun s ↦
    { toFun := fun a ↦ frameOp θ a.1 a.2 (γ s)
      map_one' := frameOp_one θ (γ s)
      map_mul' := fun a b ↦ by
        change frameOp θ (a.1 * b.1) (a.2 * b.2) (γ s) = _
        rw [frameOp_mul, hfix] }
  obtain ⟨g, hg, hg0, hgu, hgρ⟩ := exists_intertwining_path ρ fun a ↦
    continuous_frameOp θ a.2 (continuous_const (y := (a.1 : Circle))) hγ hγA fun s ↦ by
      rw [hfix]
      exact hγA s
  have hgρ' (s ε) : g s * frameOp θ w ε (γ 0) = frameOp θ w ε (γ s) * g s :=
    hgρ s (⟨w, Subgroup.mem_zpowers w⟩, ε)
  have hgε (s ε) : g s * frameOp θ 1 ε (γ 0) = frameOp θ 1 ε (γ s) * g s := hgρ s (1, ε)
  have hgbij (s) : Function.Bijective (g s) := ContinuousLinearMap.isUnit_iff_bijective.1 (hgu s)
  let G : I → (E × V) →L[ℝ] E × V := fun s ↦
    ((θ.toEquiv (γ s)).symm : W →L[ℝ] E × V) ∘L g s ∘L (θ.toEquiv (γ 0) : _ →L[ℝ] W)
  have hθG (s a) : θ.toEquiv (γ s) (G s a) = g s (θ.toEquiv (γ 0) a) :=
    (θ.toEquiv (γ s)).apply_symm_apply _
  have hop (s) (a : E × V) : frameOp θ 1 (-1) (γ s) (θ.toEquiv (γ s) a) =
      θ.toEquiv (γ s) (a.1, -a.2) := by
    rw [frameOp_apply, dAct_one, one_smul]
    exact congrArg _ (Prod.ext rfl (by simp))
  have hGneg (s a) : G s (a.1, -a.2) = ((G s a).1, -(G s a).2) := by
    refine (θ.toEquiv (γ s)).injective ?_
    have h1 := congrArg (fun T : W →L[ℝ] W ↦ T (θ.toEquiv (γ 0) a)) (hgε s (-1))
    change g s (frameOp θ 1 (-1) (γ 0) (θ.toEquiv (γ 0) a)) =
      frameOp θ 1 (-1) (γ s) (g s (θ.toEquiv (γ 0) a)) at h1
    rwa [hop, ← hθG, ← hθG, hop] at h1
  let h : I → E →L[ℝ] E := fun s ↦ ContinuousLinearMap.fst ℝ E V ∘L G s ∘L .inl ℝ _ V
  have hGh (s) : G s = (h s).prodMap (ContinuousLinearMap.snd ℝ E V ∘L G s ∘L .inr ℝ _ V) :=
    block_of_commute_neg (hGneg s)
  have hGv (s v) : G s (v, 0) = (h s v, 0) := by
    rw [hGh s]
    exact Prod.ext rfl (ContinuousLinearMap.snd ℝ E V ∘L G s ∘L .inr ℝ _ V).map_zero
  have hθh (s v) : θ.toEquiv (γ s) (h s v, 0) = g s (θ.toEquiv (γ 0) (v, 0)) := by rw [← hGv, hθG]
  have hGbij (s) : Function.Bijective (G s) :=
    (θ.toEquiv (γ s)).symm.bijective.comp ((hgbij s).comp (θ.toEquiv (γ 0)).bijective)
  refine ⟨g, h, hg, hg0, hgu, hgρ', hgε, hθh, fun v ↦ ?_, fun s ↦ ?_, fun s v ↦ ?_, ?_⟩
  · exact (θ.continuous_symm hγ hγA
      (hg.clm_apply (continuous_const (y := θ.toEquiv (γ 0) (v, 0))))).fst
  · exact (bijective_of_prodMap (hGh s ▸ hGbij s)).1
  · have h1 := congrArg (fun T : W →L[ℝ] W ↦ T (θ.toEquiv (γ 0) (v, 0))) (hgρ' s 1)
    change g s (frameOp θ w 1 (γ 0) (θ.toEquiv (γ 0) (v, 0))) =
      frameOp θ w 1 (γ s) (g s (θ.toEquiv (γ 0) (v, 0))) at h1
    rw [frameOp_apply, ← hθh, frameOp_apply, hw s, hw 0] at h1
    simp only [smul_zero] at h1
    rw [← hθh] at h1
    exact (congrArg Prod.fst ((θ.toEquiv (γ s)).injective h1)).symm
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := hθh 0 v
    rw [hg0] at h1
    exact congrArg Prod.fst ((θ.toEquiv (γ 0)).injective h1)

/-- **Transport along a path of fixed points of `w = exp(2 π i u / r)`.** Let `γ` be a path of fixed
points of `w` between two fixed points of the circle, with weight frames `e` and `e'` for the
weights `m` and `m' = m + r n`, and let the tangent bundle be stably framed over a set which
contains the orbits of the points of `γ`. There is a path `h` of isomorphisms `ℂ^q × F → T_{γ(s)} M`
from `e` to `e' ∘ K` which carry the rotation with the weights `m` into the differential of `w`, and
`K` is the change of coordinates in a homotopy between the two families of weights. -/
theorem exists_weightSquare (θ : TangentFraming J A V W) [FiniteDimensional ℝ W]
    [ContMDiffSMul (𝓡 1) J ∞ Circle M] {r : ℕ}
    (hr : 0 < r) {u : ℤ} (hu : Odd u) (hur : IsCoprime u r) {m m' n : Fin q → ℤ}
    (hn : ∀ j, m' j - m j = r * n j) {γ : I → M} (hγ : Continuous γ)
    (hw : ∀ s, Circle.exp (2 * Real.pi * (u / r)) • γ s = γ s) (hA : ∀ (c : Circle) s, c • γ s ∈ A)
    {e e' : ((Fin q → ℂ) × F) ≃L[ℝ] E} (he : IsWeightFrame J m (γ 0) e)
    (he' : IsWeightFrame J m' (γ 1) e') :
    ∃ (K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F)) (K' : V →L[ℝ] V)
      (U : I × I → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V))
      (h : I → ((Fin q → ℂ) × F) →L[ℝ] E), IsWeightSquare r u m m' n K K' U ∧
        (∀ v, Continuous fun s ↦ tangentAt J (γ s) (h s v)) ∧ (∀ s, Function.Bijective (h s)) ∧
        (∀ s v, dAct J (Circle.exp (2 * Real.pi * (u / r))) (γ s) (h s v) =
          h s (weightRot F m (u / r) v)) ∧ (∀ v, h 0 v = e v) ∧ ∀ v, h 1 v = e' (K v) := by
  classical
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  set w : Circle := Circle.exp (2 * Real.pi * (u / r)) with hwdef
  have hγA (s) : γ s ∈ A := by simpa using hA 1 s
  -- the finite group generated by `w`, and the sign on `V`
  have hwr : IsOfFinOrder w := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, ?_⟩
    have h1 : (r : ℝ) ≠ 0 := by positivity
    rw [hwdef]
    refine ((map_nsmul Circle.expHom r (2 * Real.pi * (u / r))).symm).trans ?_
    refine Circle.exp_eq_one.2 ⟨u, ?_⟩
    rw [nsmul_eq_mul]
    field_simp
  have hγA (s) : γ s ∈ A := by simpa using hA 1 s
  obtain ⟨g, h', hg, hg0, hgu, hgρ', hgε, hθh, hh', hhbij, hhw, hh0⟩ :=
    exists_transport θ hwr hγ hw hγA
  -- the coordinates at the ends
  let H₀ : (((Fin q → ℂ) × F) × V) ≃L[ℝ] W := (e.prodCongr (.refl ℝ V)).trans (θ.toEquiv (γ 0))
  let H₁ : (((Fin q → ℂ) × F) × V) ≃L[ℝ] W := (e'.prodCongr (.refl ℝ V)).trans (θ.toEquiv (γ 1))
  have hH₀ (x : ℝ) (ε : ℤˣ) (a) : frameOp θ (Circle.exp (2 * Real.pi * x)) ε (γ 0) (H₀ a) =
      H₀ (weightRot F m x a.1, ((ε : ℤ) : ℝ) • a.2) := frameOp_frame θ he x ε a
  have hH₁ (x : ℝ) (ε : ℤˣ) (a) : frameOp θ (Circle.exp (2 * Real.pi * x)) ε (γ 1) (H₁ a) =
      H₁ (weightRot F m' x a.1, ((ε : ℤ) : ℝ) • a.2) := frameOp_frame θ he' x ε a
  have hneg (a : ((Fin q → ℂ) × F) × V) : ((((-1 : ℤˣ) : ℤ) : ℝ) • a.2) = -a.2 := by simp
  have hrot0 (a : ((Fin q → ℂ) × F) × V) (ε : ℤˣ) :
      frameOp θ 1 ε (γ 0) (H₀ a) = H₀ (a.1, ((ε : ℤ) : ℝ) • a.2) := by
    have h1 := hH₀ 0 ε a
    rwa [mul_zero, Circle.exp_zero, weightRot_zero] at h1
  have hrot1 (a : ((Fin q → ℂ) × F) × V) (ε : ℤˣ) :
      frameOp θ 1 ε (γ 1) (H₁ a) = H₁ (a.1, ((ε : ℤ) : ℝ) • a.2) := by
    have h1 := hH₁ 0 ε a
    rwa [mul_zero, Circle.exp_zero, weightRot_zero] at h1
  have hgbij (s) : Function.Bijective (g s) := ContinuousLinearMap.isUnit_iff_bijective.1 (hgu s)
  -- the change of coordinates at the end
  let L : (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V) :=
    (H₁.symm : W →L[ℝ] _) ∘L g 1 ∘L (H₀ : _ →L[ℝ] W)
  have hLH (a) : H₁ (L a) = g 1 (H₀ a) := H₁.apply_symm_apply _
  have hLneg (a) : L (a.1, -a.2) = ((L a).1, -(L a).2) := by
    refine H₁.injective ?_
    have h1 := congrArg (fun T : W →L[ℝ] W ↦ T (H₀ a)) (hgε 1 (-1))
    change g 1 (frameOp θ 1 (-1) (γ 0) (H₀ a)) = frameOp θ 1 (-1) (γ 1) (g 1 (H₀ a)) at h1
    rwa [hrot0, hneg, ← hLH, ← hLH, hrot1, hneg] at h1
  let K : ((Fin q → ℂ) × F) →L[ℝ] ((Fin q → ℂ) × F) :=
    ContinuousLinearMap.fst ℝ _ V ∘L L ∘L .inl ℝ _ V
  let K' : V →L[ℝ] V := ContinuousLinearMap.snd ℝ _ V ∘L L ∘L .inr ℝ _ V
  have hLK : L = K.prodMap K' := block_of_commute_neg hLneg
  have hLbij : Function.Bijective L := H₁.symm.bijective.comp ((hgbij 1).comp H₀.bijective)
  have hKbij := bijective_of_prodMap (hLK ▸ hLbij)
  -- the homotopy
  let κ : (W →L[ℝ] W) → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V) := fun T ↦
    (H₀.symm : W →L[ℝ] _) ∘L T ∘L (H₀ : _ →L[ℝ] W)
  let U : I × I → (((Fin q → ℂ) × F) × V) →L[ℝ] (((Fin q → ℂ) × F) × V) := fun x ↦
    κ (Ring.inverse (g x.1) *
      frameOp θ (Circle.exp (2 * Real.pi * (u / r * x.2))) 1 (γ x.1) * g x.1)
  have hκ0 (x : ℝ) : κ (frameOp θ (Circle.exp (2 * Real.pi * x)) 1 (γ 0)) =
      stab V (weightRot F m x) := by
    refine ContinuousLinearMap.ext fun a ↦ ?_
    change H₀.symm (frameOp θ _ 1 (γ 0) (H₀ a)) = _
    rw [hH₀, H₀.symm_apply_apply]
    refine Prod.ext rfl ?_
    change (((1 : ℤˣ) : ℤ) : ℝ) • a.2 = a.2
    simp
  have hginv : Continuous fun s ↦ Ring.inverse (g s) := by
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    obtain ⟨x, hx⟩ := hgu s
    have h1 : ContinuousAt Ring.inverse (g s) := hx ▸ NormedRing.inverse_continuousAt x
    exact h1.comp hg.continuousAt
  have hval : weightRot F m' (u / r) = weightRot F m (u / r) := by
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    rw [weightRot, weightRot]
    congr 1
    funext j
    have h2 : (m' j : ℝ) = m j + r * n j := by exact_mod_cast eq_add_of_sub_eq' (hn j)
    rw [show 2 * Real.pi * (m' j * (u / r : ℝ)) =
      2 * Real.pi * (m j * (u / r)) + ((n j * u : ℤ) : ℝ) * (2 * Real.pi) by
        rw [h2]; push_cast; field_simp, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hLw (a) : L (weightRot F m (u / r) a.1, a.2) =
      (weightRot F m (u / r) (L a).1, (L a).2) := by
    refine H₁.injective ?_
    have h1 := congrArg (fun T : W →L[ℝ] W ↦ T (H₀ a)) (hgρ' 1 1)
    change g 1 (frameOp θ w 1 (γ 0) (H₀ a)) = frameOp θ w 1 (γ 1) (g 1 (H₀ a)) at h1
    rw [hH₀, ← hLH, ← hLH, hH₁, hval] at h1
    simpa using h1
  refine ⟨K, K', U, fun s ↦ h' s ∘L (e : _ →L[ℝ] E), ⟨hr, hu, hur, hn, ?_, fun x ↦ ?_,
    ContinuousLinearMap.isUnit_iff_bijective.2 hKbij.1,
    ContinuousLinearMap.isUnit_iff_bijective.2 hKbij.2, ?_, fun s ↦ ?_, fun s ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_⟩, fun v ↦ ?_, fun s ↦ ?_, fun s v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · have h1 := continuous_frameOp θ 1 (Z := I × I)
      (c := fun x ↦ Circle.exp (2 * Real.pi * (u / r * x.2))) (by fun_prop)
      (hγ.comp continuous_fst) (fun x ↦ hγA x.1) fun x ↦ hA _ x.1
    exact continuous_const.clm_comp ((((hginv.comp continuous_fst).mul h1).mul
      (hg.comp continuous_fst)).clm_comp continuous_const)
  · have h1 := (((hgu x.1).ringInverse).mul (isUnit_frameOp θ
      (Circle.exp (2 * Real.pi * (u / r * x.2))) 1 (γ x.1))).mul (hgu x.1)
    exact ContinuousLinearMap.isUnit_iff_bijective.2 (H₀.symm.bijective.comp
      ((ContinuousLinearMap.isUnit_iff_bijective.1 h1).comp H₀.bijective))
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    exact congrArg Prod.fst (hLw (v, 0))
  · have h1 : Circle.exp (2 * Real.pi * (u / r * ((0 : I) : ℝ))) = 1 := by simp
    simp only [U, h1, frameOp_one, mul_one, Ring.inverse_mul_cancel _ (hgu s)]
    exact ContinuousLinearMap.ext fun a ↦ H₀.symm_apply_apply a
  · have h1 : Circle.exp (2 * Real.pi * (u / r * ((1 : I) : ℝ))) = w := by simp [hwdef]
    simp only [U, h1]
    rw [mul_assoc, ← hgρ' s 1, ← mul_assoc, Ring.inverse_mul_cancel _ (hgu s), one_mul]
    exact hκ0 _
  · simp only [U, hg0, Ring.inverse_one, one_mul, mul_one]
    exact hκ0 _
  · rw [← hLK]
    refine ContinuousLinearMap.ext fun a ↦ ?_
    change H₁.symm ((g 1) (H₀ (U (1, t) a))) = stab V (weightRot F m' _) (L a)
    have h1 : H₀ (U (1, t) a) = Ring.inverse (g 1) (frameOp θ
        (Circle.exp (2 * Real.pi * (u / r * t))) 1 (γ 1) (g 1 (H₀ a))) :=
      H₀.apply_symm_apply _
    have h2 (y : W) : g 1 (Ring.inverse (g 1) y) = y :=
      congrArg (fun T : W →L[ℝ] W ↦ T y) (Ring.mul_inverse_cancel _ (hgu 1))
    rw [h1, h2, ← hLH, hH₁, H₁.symm_apply_apply]
    refine Prod.ext rfl ?_
    change (((1 : ℤˣ) : ℤ) : ℝ) • (L a).2 = (L a).2
    simp
  · exact hh' (e v)
  · exact (hhbij s).comp e.bijective
  · change dAct J w (γ s) (h' s (e v)) = h' s (e _)
    rw [hhw, he.dAct_apply, weightRot_apply]
  · change h' 0 (e v) = e v
    rw [hh0]
    rfl
  · have h1 : θ.toEquiv (γ 1) (h' 1 (e v), 0) = θ.toEquiv (γ 1) (e' (L (v, 0)).1, (L (v, 0)).2) :=
      (hθh 1 (e v)).trans (hLH (v, 0)).symm
    exact congrArg Prod.fst ((θ.toEquiv (γ 1)).injective h1)

end Transport

end Action

end TopComb.CircleSigns
