module

public import TopComb.TransformationGroups.FixedPointRepresentationsForget
public import TopComb.TransformationGroups.FixedPointRepresentationsFamilies
public import TopComb.TransformationGroups.VectorBundleSum.Idempotent

@[expose] public section

/-!
# Vector bundles over a suspension and clutching functions

Let `X` be a compact Hausdorff space and `f : X → GL(V)` a continuous family of automorphisms of a
finite-dimensional real or complex vector space `V`. A vector bundle `D` over the suspension `SX` is
given by `f` if there are isomorphisms `h_{(x, t)} : V ≅ D_{[x, t]}`, continuous in `(x, t)`, such
that `h_{(x, 0)}` and `h_{(x, 1)} f(x)⁻¹` do not depend on `x`.

* `TopComb.IsClutching D f`: this relation;
* `TopComb.exists_isClutching`: every family `f` gives a vector bundle. It is the image of the
  idempotent `i r` of `SX × (V × V)`, where `i(v) = ((1 - t) v + t f(x) v, s v)` and
  `r(u, w) = (1 - t) u + t f(x)⁻¹ u + s (2 w - f(x) w - f(x)⁻¹ w)` with `s² = t (1 - t)`;
* `TopComb.IsClutching.whitneySum`: the direct sum;
* `TopComb.IsClutching.nonempty_iso_product`: if `f` is homotopic to a constant map, then the bundle
  is trivial;
* `TopComb.IsClutching.exists_homotopy`: if the bundle is trivial, then `f` is homotopic to a
  constant map;
* `TopComb.exists_isClutching_of_bundle`: every vector bundle over `SX`, `X` nonempty, is given by a
  family.

Reference: M. F. Atiyah, *K-theory*, Section 1.4.
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open scoped unitInterval

namespace TopComb

open LinearBundle KTheory

/-! ### Points of the suspension -/

theorem Suspension.eq_of_mk_eq {X : Type*} {x x' : X} {t t' : I}
    (h : Suspension.mk x t = Suspension.mk x' t') : t = t' ∧ (t = 0 ∨ t = 1 ∨ x = x') := by
  obtain rfl : t = t' := congrArg Suspension.height h
  refine ⟨rfl, ?_⟩
  by_cases h0 : t = 0
  · exact .inl h0
  by_cases h1 : t = 1
  · exact .inr (.inl h1)
  have h2 := Suspension.proj_eq_proj_iff.1 h
  rw [Suspension.representative_of_ne h0 h1, Suspension.representative_of_ne h0 h1] at h2
  exact .inr (.inr (congrArg Prod.fst (Sum.inr_injective h2)))

theorem Suspension.surjective_mk {X : Type*} [Nonempty X] :
    Surjective fun p : X × I => Suspension.mk p.1 p.2 := fun z => by
  induction z using Suspension.ind with
  | h0 => exact ⟨(Classical.arbitrary X, 0), Suspension.mk_zero _⟩
  | h1 => exact ⟨(Classical.arbitrary X, 1), Suspension.mk_one _⟩
  | h x t => exact ⟨(x, t), rfl⟩

section Clutching

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [TopologicalSpace X]
  {V : Type} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  {V' : Type} [AddCommGroup V'] [Module 𝕜 V'] [TopologicalSpace V'] [IsTopologicalAddGroup V']
  [ContinuousSMul 𝕜 V'] [T2Space V'] [FiniteDimensional 𝕜 V']

omit [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] in
/-- **The vector bundle `D` over the suspension `SX` is given by the clutching function**
`f : X → GL(V)`: there are isomorphisms `h_{(x, t)} : V ≅ D_{[x, t]}`, continuous in `(x, t)`, such
that `h_{(x, 0)}` and `h_{(x, 1)} f(x)⁻¹` do not depend on `x`. -/
def IsClutching (D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)) (f : X → V ≃ₗ[𝕜] V) : Prop :=
  ∃ (h : ∀ p : X × I, V ≃ₗ[𝕜] D.Fiber (.mk p.1 p.2)) (c₀ c₁ : V → D.Total),
    (Continuous fun q : (X × I) × V => (⟨.mk q.1.1 q.1.2, h q.1 q.2⟩ : D.Total)) ∧
      (∀ x v, (⟨.mk x 0, h (x, 0) v⟩ : D.Total) = c₀ v) ∧
        ∀ x v, (⟨.mk x 1, h (x, 1) v⟩ : D.Total) = c₁ (f x v)

/-! ### The bundle of a clutching function -/

section Construction

variable (f : X → V ≃ₗ[𝕜] V)

/-- The number `√(t (1 - t))` of `𝕜`. -/
def clutchHeight (t : I) : 𝕜 := ((Real.sqrt (t * (1 - t)) : ℝ) : 𝕜)

theorem continuous_clutchHeight : Continuous (clutchHeight (𝕜 := 𝕜)) :=
  RCLike.continuous_ofReal.comp (by fun_prop)

theorem clutchHeight_mul_self (t : I) :
    clutchHeight (𝕜 := 𝕜) t * clutchHeight t = ((t : ℝ) : 𝕜) * (1 - ((t : ℝ) : 𝕜)) := by
  rw [clutchHeight, ← RCLike.ofReal_mul, Real.mul_self_sqrt
    (mul_nonneg t.2.1 (by linarith [t.2.2]))]
  push_cast
  rfl

theorem clutchHeight_zero : clutchHeight (𝕜 := 𝕜) 0 = 0 := by simp [clutchHeight]

theorem clutchHeight_one : clutchHeight (𝕜 := 𝕜) 1 = 0 := by simp [clutchHeight]

/-- The linear map `i(v) = ((1 - t) v + t f(x) v, s v)`. -/
def clutchIncl (x : X) (t : I) : V →ₗ[𝕜] V × V :=
  ((1 - ((t : ℝ) : 𝕜)) • LinearMap.id + ((t : ℝ) : 𝕜) • (f x).toLinearMap).prod
    (clutchHeight (𝕜 := 𝕜) t • LinearMap.id)

/-- The linear map `r(u, w) = (1 - t) u + t f(x)⁻¹ u + s (2 w - f(x) w - f(x)⁻¹ w)`. -/
def clutchProj (x : X) (t : I) : V × V →ₗ[𝕜] V :=
  LinearMap.coprod ((1 - ((t : ℝ) : 𝕜)) • LinearMap.id + ((t : ℝ) : 𝕜) • (f x).symm.toLinearMap)
    (clutchHeight (𝕜 := 𝕜) t • ((2 : 𝕜) • LinearMap.id - (f x).toLinearMap -
      (f x).symm.toLinearMap))

omit [TopologicalSpace X] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
  [T2Space V] [FiniteDimensional 𝕜 V] in
theorem clutchIncl_apply (x : X) (t : I) (v : V) : clutchIncl f x t v =
    ((1 - ((t : ℝ) : 𝕜)) • v + ((t : ℝ) : 𝕜) • f x v, clutchHeight (𝕜 := 𝕜) t • v) := rfl

omit [TopologicalSpace X] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
  [T2Space V] [FiniteDimensional 𝕜 V] in
theorem clutchProj_apply (x : X) (t : I) (w : V × V) : clutchProj f x t w =
    ((1 - ((t : ℝ) : 𝕜)) • w.1 + ((t : ℝ) : 𝕜) • (f x).symm w.1) +
      clutchHeight (𝕜 := 𝕜) t • ((2 : 𝕜) • w.2 - f x w.2 - (f x).symm w.2) := rfl

omit [TopologicalSpace X] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
  [T2Space V] [FiniteDimensional 𝕜 V] in
theorem clutchProj_clutchIncl (x : X) (t : I) (v : V) :
    clutchProj f x t (clutchIncl f x t v) = v := by
  rw [clutchProj_apply, clutchIncl_apply]
  simp only [map_add, map_smul, LinearEquiv.symm_apply_apply, smul_sub, smul_add, smul_smul]
  have h := clutchHeight_mul_self (𝕜 := 𝕜) t
  have h2 : clutchHeight (𝕜 := 𝕜) t * (2 * clutchHeight t) =
      2 * (((t : ℝ) : 𝕜) * (1 - ((t : ℝ) : 𝕜))) := by rw [← h]; ring
  rw [h, h2]
  module

/-- The idempotent of `V × V` over the point `z` of the suspension. -/
def clutchIdem (z : Suspension X) : V × V →ₗ[𝕜] V × V :=
  Suspension.lift (LinearMap.inl 𝕜 V V ∘ₗ LinearMap.fst 𝕜 V V)
    (LinearMap.inl 𝕜 V V ∘ₗ LinearMap.fst 𝕜 V V)
    (fun x t => clutchIncl f x t ∘ₗ clutchProj f x t)
    (fun x => LinearMap.ext fun w => by
      rw [LinearMap.comp_apply, clutchIncl_apply, clutchProj_apply, clutchHeight_zero]
      simp)
    (fun x => LinearMap.ext fun w => by
      rw [LinearMap.comp_apply, clutchIncl_apply, clutchProj_apply, clutchHeight_one]
      simp) z

omit [TopologicalSpace X] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
  [T2Space V] [FiniteDimensional 𝕜 V] in
theorem clutchIdem_mk (x : X) (t : I) (w : V × V) :
    clutchIdem f (.mk x t) w = clutchIncl f x t (clutchProj f x t w) := rfl

omit [TopologicalSpace X] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
  [T2Space V] [FiniteDimensional 𝕜 V] in
theorem clutchIdem_idem (z : Suspension X) (w : V × V) :
    clutchIdem f z (clutchIdem f z w) = clutchIdem f z w := by
  induction z using Suspension.ind with
  | h0 => rfl
  | h1 => rfl
  | h x t => rw [clutchIdem_mk, clutchIdem_mk, clutchProj_clutchIncl]

variable {f} (hf : IsContinuousFamily f)

include hf

omit [T2Space V] [FiniteDimensional 𝕜 V] in
theorem continuous_clutchIncl :
    Continuous fun q : (X × I) × V => clutchIncl f q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (X × I) × V => ((q.1.2 : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (by fun_prop)
  have h2 : Continuous fun q : (X × I) × V => f q.1.1 q.2 :=
    hf.continuous.comp (by fun_prop : Continuous fun q : (X × I) × V => (q.1.1, q.2))
  exact (((continuous_const.sub h1).smul continuous_snd).add (h1.smul h2)).prodMk
    ((continuous_clutchHeight.comp (continuous_snd.comp continuous_fst)).smul continuous_snd)

theorem continuous_clutchProj :
    Continuous fun q : (X × I) × V × V => clutchProj f q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (X × I) × V × V => ((q.1.2 : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (by fun_prop)
  have h2 : Continuous fun q : (X × I) × V × V => f q.1.1 q.2.2 :=
    hf.continuous.comp (by fun_prop : Continuous fun q : (X × I) × V × V => (q.1.1, q.2.2))
  have h3 : Continuous fun q : (X × I) × V × V => (f q.1.1).symm q.2.2 :=
    hf.symm.continuous.comp (by fun_prop : Continuous fun q : (X × I) × V × V => (q.1.1, q.2.2))
  have h4 : Continuous fun q : (X × I) × V × V => (f q.1.1).symm q.2.1 :=
    hf.symm.continuous.comp (by fun_prop : Continuous fun q : (X × I) × V × V => (q.1.1, q.2.1))
  have h5 : Continuous fun q : (X × I) × V × V => q.2.1 := by fun_prop
  have h6 : Continuous fun q : (X × I) × V × V => q.2.2 := by fun_prop
  exact (((continuous_const.sub h1).smul h5).add (h1.smul h4)).add
    ((continuous_clutchHeight.comp (continuous_snd.comp continuous_fst)).smul
      (((continuous_const.smul h6).sub h2).sub h3))

theorem continuous_clutchIdem [CompactSpace X] [T2Space X] :
    Continuous fun q : Suspension X × V × V => clutchIdem f q.1 q.2 :=
  Suspension.continuous_prod ((continuous_fst.comp continuous_id).prodMk continuous_const)
    ((continuous_fst.comp continuous_id).prodMk continuous_const)
    ((continuous_clutchIncl hf).comp (continuous_fst.prodMk (continuous_clutchProj hf)))

/-- **The vector bundle of a clutching function** (M. F. Atiyah, *K-theory*, Section 1.4). -/
theorem exists_isClutching [CompactSpace X] [T2Space X] :
    ∃ D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X), IsClutching D f := by
  let T := TopVectorBundle.product 𝕜 (Suspension X) (V × V)
  let φ := TopVectorBundle.productHomeomorph 𝕜 (Suspension X) (V × V)
  let p : TopVectorBundle.Hom T T :=
    { app := fun z => clutchIdem f z
      continuous_total := φ.symm.continuous.comp (T.continuous_proj.prodMk
        ((continuous_clutchIdem hf).comp φ.continuous)) }
  have hp : ∀ x v, p.app x (p.app x v) = p.app x v := clutchIdem_idem f
  let D := p.range hp
  have hD : ∀ {a b : D.Total}, p.rangeTotalIncl a = p.rangeTotalIncl b → a = b :=
    fun h => p.injective_rangeTotalIncl h
  have hi : ∀ (q : X × I) v, clutchIdem f (.mk q.1 q.2) (clutchIncl f q.1 q.2 v) =
      clutchIncl f q.1 q.2 v := fun q v => by rw [clutchIdem_mk, clutchProj_clutchIncl]
  let h : ∀ q : X × I, V ≃ₗ[𝕜] D.Fiber (.mk q.1 q.2) := fun q =>
    .ofLinearMap ((clutchIncl f q.1 q.2).codRestrict (LinearMap.range (clutchIdem f (.mk q.1 q.2)))
        fun v => ⟨_, hi q v⟩)
      (clutchProj f q.1 q.2 ∘ₗ Submodule.subtype (LinearMap.range (clutchIdem f (.mk q.1 q.2))))
      (LinearMap.ext fun w => Subtype.ext (by
        obtain ⟨_, w, rfl⟩ := w
        exact (clutchIdem_mk f q.1 q.2 _).symm.trans (clutchIdem_idem f (.mk q.1 q.2) w)))
      (LinearMap.ext fun v => clutchProj_clutchIncl f _ _ v)
  let c : (z : Suspension X) → (∀ v, clutchIdem f z (v, 0) = (v, 0)) → V → D.Total :=
    fun z hz v => ⟨z, ⟨(v, 0), (v, 0), hz v⟩⟩
  refine ⟨D, h, c .bot fun _ => rfl, c .top fun _ => rfl, ?_, fun x v => hD ?_, fun x v => hD ?_⟩
  · refine continuous_induced_rng.2 (φ.symm.continuous.comp
      ((Suspension.continuous_mk.comp continuous_fst).prodMk (continuous_clutchIncl hf)))
  · refine φ.injective (Prod.ext (Suspension.mk_zero x) ?_)
    change clutchIncl f x 0 v = (v, 0)
    rw [clutchIncl_apply, clutchHeight_zero]
    simp
  · refine φ.injective (Prod.ext (Suspension.mk_one x) ?_)
    change clutchIncl f x 1 v = (f x v, 0)
    rw [clutchIncl_apply, clutchHeight_one]
    simp

end Construction

/-! ### Properties of the relation -/

omit [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [IsTopologicalAddGroup V'] [ContinuousSMul 𝕜 V'] [T2Space V'] [FiniteDimensional 𝕜 V'] in
/-- The direct sum of the bundles of `f` and `f'` is given by `f ⊕ f'`. -/
theorem IsClutching.whitneySum {D D' : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)}
    {f : X → V ≃ₗ[𝕜] V} {f' : X → V' ≃ₗ[𝕜] V'} (h : IsClutching D f) (h' : IsClutching D' f')
    [Nonempty X] :
    IsClutching (D.whitneySum D') fun x => (f x).prodCongr (f' x) := by
  obtain ⟨h, c₀, c₁, hc, h0, h1⟩ := h
  obtain ⟨h', c₀', c₁', hc', h0', h1'⟩ := h'
  let x₀ : X := Classical.arbitrary X
  let H : ∀ p : X × I, (V × V') ≃ₗ[𝕜] (D.whitneySum D').Fiber (.mk p.1 p.2) := fun p =>
    (h p).prodCongr (h' p)
  have ext : ∀ {a b : (D.whitneySum D').Total},
      (⟨a.proj, a.2.1⟩ : D.Total) = ⟨b.proj, b.2.1⟩ →
        (⟨a.proj, a.2.2⟩ : D'.Total) = ⟨b.proj, b.2.2⟩ → a = b := by
    rintro ⟨x, v, v'⟩ ⟨y, w, w'⟩ e e'
    obtain rfl : x = y := congrArg TotalSpace.proj e
    obtain rfl : v = w := TotalSpace.mk_injective (F := Unit) x e
    obtain rfl : v' = w' := TotalSpace.mk_injective (F := Unit) x e'
    rfl
  refine ⟨H, fun v => ⟨.mk x₀ 0, H (x₀, 0) v⟩, fun v => ⟨.mk x₀ 1, H (x₀, 1)
    ((f x₀).symm v.1, (f' x₀).symm v.2)⟩, ?_, fun x v => ?_, fun x v => ?_⟩
  · exact TopVectorBundle.continuous_whitneySum_iff.2 ⟨Suspension.continuous_mk.comp continuous_fst,
      hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)),
      hc'.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  · exact ext ((h0 x v.1).trans (h0 x₀ v.1).symm) ((h0' x v.2).trans (h0' x₀ v.2).symm)
  · refine ext ((h1 x v.1).trans ?_) ((h1' x v.2).trans ?_)
    · exact (congrArg c₁ ((f x₀).apply_symm_apply _)).symm.trans (h1 x₀ _).symm
    · exact (congrArg c₁' ((f' x₀).apply_symm_apply _)).symm.trans (h1' x₀ _).symm

/-- The trivial bundle is given by the constant function `1`. -/
theorem isClutching_product : IsClutching (TopVectorBundle.product 𝕜 (Suspension X) V)
    fun _ => LinearEquiv.refl 𝕜 V := by
  let φ := TopVectorBundle.productHomeomorph 𝕜 (Suspension X) V
  refine ⟨fun _ => .refl 𝕜 V, fun v => φ.symm (.bot, v), fun v => φ.symm (.top, v), ?_,
    fun x v => ?_,
    fun x v => ?_⟩
  · exact φ.symm.continuous.comp ((Suspension.continuous_mk.comp continuous_fst).prodMk
      continuous_snd)
  · exact congrArg (fun z => φ.symm (z, v)) (Suspension.mk_zero x)
  · exact congrArg (fun z => φ.symm (z, v)) (Suspension.mk_one x)

omit [T2Space V] [FiniteDimensional 𝕜 V] in
/-- **Trivial bundles have null-homotopic clutching functions**: if the bundle given by `f` is
isomorphic to a product bundle, then `f` is homotopic to a constant family. -/
theorem IsClutching.exists_homotopy [Nonempty X] {D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)}
    {f : X → V ≃ₗ[𝕜] V} (h : IsClutching D f)
    (i : D ≅ TopVectorBundle.product 𝕜 (Suspension X) V') :
    ∃ (H : X × I → V ≃ₗ[𝕜] V) (L : V ≃ₗ[𝕜] V), IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧
      ∀ x, H (x, 1) = f x := by
  obtain ⟨h, c₀, c₁, hc, h0, h1⟩ := h
  let x₀ : X := Classical.arbitrary X
  let φ := TopVectorBundle.productHomeomorph 𝕜 (Suspension X) V'
  let τ : ∀ z, D.Fiber z ≃ₗ[𝕜] V' := fun z => .ofLinearMap (TopVectorBundle.Hom.app i.hom z)
    (TopVectorBundle.Hom.app i.inv z)
    (congrArg (fun k : TopVectorBundle.product 𝕜 (Suspension X) V' ⟶ _ =>
      TopVectorBundle.Hom.app k z) i.inv_hom_id)
    (congrArg (fun k : D ⟶ D => TopVectorBundle.Hom.app k z) i.hom_inv_id)
  let t : D.Total → V' := fun e => τ e.proj e.2
  have ht : Continuous t := continuous_snd.comp (φ.continuous.comp i.hom.continuous_total)
  let θ : X × I → V ≃ₗ[𝕜] V' := fun p => (h p).trans (τ _)
  have hθ : ∀ p v, θ p v = t ⟨.mk p.1 p.2, h p v⟩ := fun _ _ => rfl
  let A : V' ≃ₗ[𝕜] V := (θ (x₀, 1)).symm.trans (f x₀)
  have hA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  refine ⟨fun p => (θ p).trans A, (θ (x₀, 0)).trans A, hA.comp (ht.comp hc), fun x => ?_,
    fun x => ?_⟩
  · exact LinearEquiv.ext fun v => congrArg A (congrArg t ((h0 x v).trans (h0 x₀ v).symm) :
      θ (x, 0) v = θ (x₀, 0) v)
  · refine LinearEquiv.ext fun v => ?_
    have h2 : θ (x, 1) v = θ (x₀, 1) ((f x₀).symm (f x v)) := by
      rw [hθ, hθ]
      exact congrArg t ((h1 x v).trans ((congrArg c₁ ((f x₀).apply_symm_apply _)).symm.trans
        (h1 x₀ _).symm))
    change f x₀ ((θ (x₀, 1)).symm (θ (x, 1) v)) = f x v
    rw [h2, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-- **Null-homotopic clutching functions give trivial bundles.** -/
theorem IsClutching.nonempty_iso_product [CompactSpace X] [T2Space X] [Nonempty X]
    {D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)} {f : X → V ≃ₗ[𝕜] V} (h : IsClutching D f)
    {H : X × I → V ≃ₗ[𝕜] V} (hH : IsContinuousFamily H) (L : V ≃ₗ[𝕜] V)
    (hH0 : ∀ x, H (x, 0) = L) (hH1 : ∀ x, H (x, 1) = f x) :
    Nonempty (D ≅ TopVectorBundle.product 𝕜 (Suspension X) V) := by
  obtain ⟨h, c₀, c₁, hc, h0, h1⟩ := h
  let φ := TopVectorBundle.productHomeomorph 𝕜 (Suspension X) V
  let M : ∀ p : X × I, V ≃ₗ[𝕜] D.Fiber (.mk p.1 p.2) := fun p => (H p).symm.trans (h p)
  let m : (X × I) × V → D.Total := fun q => ⟨.mk q.1.1 q.1.2, M q.1 q.2⟩
  have hm : Continuous m := hc.comp (continuous_fst.prodMk hH.symm.continuous)
  have hm0 : ∀ x v, m ((x, 0), v) = c₀ (L.symm v) := fun x v => by
    refine (h0 x _).trans (congrArg (fun K : V ≃ₗ[𝕜] V => c₀ (K.symm v)) (hH0 x))
  have hm1 : ∀ x v, m ((x, 1), v) = c₁ v := fun x v => by
    refine (h1 x _).trans (congrArg c₁ ?_)
    exact (congrArg (fun K : V ≃ₗ[𝕜] V => f x (K.symm v)) (hH1 x)).trans
      ((f x).apply_symm_apply v)
  have hmq : ∀ p p' : X × I, Suspension.mk p.1 p.2 = .mk p'.1 p'.2 → ∀ v, m (p, v) = m (p', v) := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ hp v
    obtain ⟨rfl, rfl | rfl | rfl⟩ := Suspension.eq_of_mk_eq hp
    · rw [hm0, hm0]
    · rw [hm1, hm1]
    · rfl
  choose r hr using Suspension.surjective_mk (X := X)
  let T : Suspension X × V → D.Total := fun q => m (r q.1, q.2)
  have hT : ∀ x t v, T (.mk x t, v) = m ((x, t), v) := fun x t v =>
    hmq (r (.mk x t)) (x, t) (hr _) v
  let x₀ : X := Classical.arbitrary X
  have hTc : Continuous T := by
    refine Suspension.continuous_prod ?_ ?_ ?_
    · refine (hm.comp (continuous_const.prodMk continuous_id : Continuous fun v : V =>
        ((x₀, (0 : I)), v))).congr fun v => ?_
      exact (hT x₀ 0 v).symm.trans (congrArg (fun z => T (z, v)) (Suspension.mk_zero x₀))
    · refine (hm.comp (continuous_const.prodMk continuous_id : Continuous fun v : V =>
        ((x₀, (1 : I)), v))).congr fun v => ?_
      exact (hT x₀ 1 v).symm.trans (congrArg (fun z => T (z, v)) (Suspension.mk_one x₀))
    · exact hm.congr fun q => (hT _ _ _).symm
  refine ⟨(TopVectorBundle.isoMk (T ∘ φ) (hTc.comp φ.continuous) fun z => ?_).symm⟩
  generalize hp : r z = p
  have hz : z = .mk p.1 p.2 := by rw [← hp]; exact (hr z).symm
  subst hz
  refine ⟨M p, fun v => ?_⟩
  exact congrArg (fun p' => m (p', v)) hp

end Clutching

/-! ### Every bundle is given by a function -/

/-- Two continuous families of isomorphisms onto the fibre of a vector bundle over a point differ by
a continuous family of automorphisms. -/
theorem exists_transitionFamily {𝕜 : Type} [RCLike 𝕜] {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
    (D : TopVectorBundle.{0, 0, 0} 𝕜 Y) (z : X → Y) (y : Y) (hz : ∀ x, z x = y)
    (h : ∀ x, V ≃ₗ[𝕜] D.Fiber (z x))
    (hc : Continuous fun q : X × V => (⟨z q.1, h q.1 q.2⟩ : D.Total))
    (k : V ≃ₗ[𝕜] D.Fiber y) :
    ∃ g : X → V ≃ₗ[𝕜] V, IsContinuousFamily g ∧
      ∀ x v, (⟨z x, h x v⟩ : D.Total) = ⟨y, k (g x v)⟩ := by
  obtain ⟨n, i, r, hir⟩ := D.exists_retraction
  let φ := TopVectorBundle.productHomeomorph 𝕜 Y (Fin n → 𝕜)
  let ι : D.Total → Fin n → 𝕜 := fun e => TopVectorBundle.Hom.app i e.proj e.2
  have hι : Continuous ι := continuous_snd.comp (φ.continuous.comp i.continuous_total)
  let ρ : (Fin n → 𝕜) →ₗ[𝕜] V := k.symm.toLinearMap ∘ₗ TopVectorBundle.Hom.app r y
  have hρ : ∀ e : D.Total, e.proj = y → e = ⟨y, k (ρ (ι e))⟩ := by
    rintro ⟨x, v⟩ rfl
    refine congrArg (TotalSpace.mk x) ?_
    refine Eq.trans ?_ (k.apply_symm_apply _).symm
    exact (LinearMap.congr_fun (congrArg (fun f : D ⟶ D => TopVectorBundle.Hom.app f x) hir) v).symm
  let g : X → V →ₗ[𝕜] V := fun x => ρ ∘ₗ TopVectorBundle.Hom.app i (z x) ∘ₗ (h x).toLinearMap
  have hg : ∀ x v, (⟨z x, h x v⟩ : D.Total) = ⟨y, k (g x v)⟩ := fun x v => hρ ⟨z x, h x v⟩ (hz x)
  have hgi : ∀ x, Injective (g x) := fun x v w hvw => (h x).injective
    (TotalSpace.mk_injective (F := Unit) (z x) ((hg x v).trans
      ((congrArg (fun u => (⟨y, k u⟩ : D.Total)) hvw).trans (hg x w).symm)))
  refine ⟨fun x => .ofInjectiveEndo (g x) (hgi x), ?_, hg⟩
  exact ρ.continuous_of_finiteDimensional.comp (hι.comp hc)

/-- **Bundles over a suspension**: every vector bundle over `SX`, `X` a nonempty compact Hausdorff
space, is given by a family of automorphisms of `𝕜ⁿ` (M. F. Atiyah, *K-theory*, Section 1.4). -/
theorem exists_isClutching_of_bundle {𝕜 : Type} [RCLike 𝕜] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] (D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)) :
    ∃ (n : ℕ) (f : X → (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜)), IsContinuousFamily f ∧ IsClutching D f := by
  let _ : MulAction PUnit.{1} X :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have _ : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  obtain ⟨_, _⟩ := TopVectorBundle.lieGroup_punit
  let _ : MulAction PUnit.{1} (Suspension X) := Suspension.instMulAction
  have hs : ∀ (g : PUnit.{1}) (z : Suspension X), Suspension.translate g z = z := fun g z => by
    induction z using Suspension.ind with
    | h0 => rfl
    | h1 => rfl
    | h x t => rfl
  let ζ : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 PUnit.{1} (Suspension X) :=
    D.invariantPullback (.id _) fun g z => congrArg (ContinuousMap.id _) (hs g z)
  obtain ⟨h, hc, -⟩ := ζ.exists_transport
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) (X := X)
  let V := (ζ.fixedFiber .bot Suspension.smul_bot).PointFiber
  have hc' : Continuous fun q : (X × I) × V => (⟨.mk q.1.1 q.1.2, h q.1 q.2⟩ : D.Total) :=
    (D.continuous_pullbackMap (.id _)).comp hc
  let x₀ : X := Classical.arbitrary X
  have ht : ∀ t : I, Continuous fun q : X × V => (⟨.mk q.1 t, h (q.1, t) q.2⟩ : D.Total) := fun t =>
    hc'.comp (by fun_prop : Continuous fun q : X × V => ((q.1, t), q.2))
  obtain ⟨g₀, hg₀, h0⟩ := exists_transitionFamily D (fun x => .mk x 0) (.mk x₀ 0)
    (fun x => (Suspension.mk_zero x).trans (Suspension.mk_zero x₀).symm) (fun x => h (x, 0))
    (ht 0) (h (x₀, 0))
  obtain ⟨g₁, hg₁, h1⟩ := exists_transitionFamily D (fun x => .mk x 1) (.mk x₀ 1)
    (fun x => (Suspension.mk_one x).trans (Suspension.mk_one x₀).symm) (fun x => h (x, 1))
    (ht 1) (h (x₀, 1))
  let e : (Fin (Module.finrank 𝕜 V) → 𝕜) ≃ₗ[𝕜] V := (Module.finBasis 𝕜 V).equivFun.symm
  have he : IsContinuousFamily fun _ : X => e :=
    e.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
  refine ⟨_, fun x => (e.trans ((g₀ x).symm.trans (g₁ x))).trans e.symm,
    (he.trans (hg₀.symm.trans hg₁)).trans he.symm, fun p => (e.trans (g₀ p.1).symm).trans (h p),
    fun v => ⟨.mk x₀ 0, h (x₀, 0) (e v)⟩, fun v => ⟨.mk x₀ 1, h (x₀, 1) (e v)⟩, ?_, fun x v => ?_,
    fun x v => ?_⟩
  · exact hc'.comp (continuous_fst.prodMk ((he.trans hg₀.symm).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  · refine (h0 x _).trans (congrArg (fun u => (⟨.mk x₀ 0, h (x₀, 0) u⟩ : D.Total)) ?_)
    exact (g₀ x).apply_symm_apply _
  · refine (h1 x _).trans (congrArg (fun u => (⟨.mk x₀ 1, h (x₀, 1) u⟩ : D.Total)) ?_)
    exact (e.apply_symm_apply _).symm

end TopComb
