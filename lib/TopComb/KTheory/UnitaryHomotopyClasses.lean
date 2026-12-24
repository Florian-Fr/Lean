module

public import TopComb.KTheory.UnitaryHomotopyClutching

@[expose] public section

/-!
# The class of the bundle of a clutching function

Let `X` be a nonempty compact Hausdorff space and let `D_f` be the vector bundle over the suspension
`SX` which is given by the family `f : X → GL(V)`.

* `TopComb.IsClutching.nonempty_iso_of_homotopy`: homotopic families give isomorphic bundles;
* `TopComb.IsClutching.cls_add`: `[D_{fg}] + [SX × V] = [D_f] + [D_g]`;
* `TopComb.exists_homotopy_sq`: if `2 a` is a multiple of the class of the trivial line bundle for
  all `a ∈ KO(SX)`, then `f² ⊕ 1` is homotopic to a constant family for a trivial summand of
  sufficiently large dimension.

Reference: M. F. Atiyah, *K-theory*, Section 1.4 and Lemma 2.4.6.
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function
open Algebra (GrothendieckAddGroup)
open scoped unitInterval

namespace TopComb

open LinearBundle KTheory

section Classes

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [TopologicalSpace X]
  {V : Type} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]

/-! ### Homotopic families -/

/-- **Homotopic clutching functions give isomorphic bundles.** -/
theorem IsClutching.nonempty_iso_of_homotopy [CompactSpace X] [T2Space X] [Nonempty X]
    {D D' : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)} {f f' : X → V ≃ₗ[𝕜] V}
    (h : IsClutching D f) (h' : IsClutching D' f') (hf' : IsContinuousFamily f')
    {H : X × I → V ≃ₗ[𝕜] V} (hH : IsContinuousFamily H) (hH0 : ∀ x, H (x, 0) = f x)
    (hH1 : ∀ x, H (x, 1) = f' x) : Nonempty (D ≅ D') := by
  obtain ⟨h, c₀, c₁, hc, h0, h1⟩ := h
  obtain ⟨h', c₀', c₁', hc', h0', h1'⟩ := h'
  let x₀ : X := Classical.arbitrary X
  let q : C(X × I, Suspension X) := ⟨fun p => .mk p.1 p.2, Suspension.continuous_mk⟩
  let φ := TopVectorBundle.productHomeomorph 𝕜 (X × I) V
  -- the isomorphism `(X × I) × V ≅ q*D`
  let ψ : TopVectorBundle.product 𝕜 (X × I) V ≅ D.pullback q :=
    TopVectorBundle.isoOfBijective
      { app := fun p => (h p).toLinearMap
        continuous_total := TopVectorBundle.continuous_pullback_iff.2
          ⟨TopVectorBundle.continuous_proj _, hc.comp φ.continuous⟩ } fun p => (h p).bijective
  have hψ' : ∀ p u, TopVectorBundle.Hom.app ψ.inv p u = (h p).symm u := fun p u => by
    refine (h p).injective (Eq.trans ?_ ((h p).apply_symm_apply u).symm)
    exact LinearMap.congr_fun (congrArg (fun k : D.pullback q ⟶ D.pullback q =>
      TopVectorBundle.Hom.app k p) ψ.inv_hom_id) u
  let K : X × I → V ≃ₗ[𝕜] V := fun p => (H (p.1, unitInterval.symm p.2)).trans (f' p.1).symm
  have hK : IsContinuousFamily K :=
    (hH.comp (f := fun p : X × I => (p.1, unitInterval.symm p.2)) (by fun_prop)).trans
      (hf'.symm.comp continuous_fst)
  have hK0 : ∀ x v, K (x, 0) v = v := fun x v => by
    change (f' x).symm (H (x, unitInterval.symm 0) v) = v
    rw [unitInterval.symm_zero, hH1, LinearEquiv.symm_apply_apply]
  have hK1 : ∀ x v, f' x (K (x, 1) v) = f x v := fun x v => by
    change f' x ((f' x).symm (H (x, unitInterval.symm 1) v)) = f x v
    rw [unitInterval.symm_one, hH0, LinearEquiv.apply_symm_apply]
  let M : ∀ p : X × I, D.Fiber (.mk p.1 p.2) ≃ₗ[𝕜] D'.Fiber (.mk p.1 p.2) := fun p =>
    ((h p).symm.trans (K p)).trans (h' p)
  let m : (D.pullback q).Total → D'.Total := fun e => ⟨.mk e.proj.1 e.proj.2, M e.proj e.2⟩
  have hm : Continuous m := by
    have h2 : Continuous fun e : (D.pullback q).Total => (e.proj, K e.proj ((h e.proj).symm e.2)) :=
      (TopVectorBundle.continuous_proj _).prodMk (hK.continuous.comp
        ((φ.continuous.comp ψ.inv.continuous_total).congr fun e =>
          (Prod.ext rfl (hψ' e.proj e.2) :
            (e.proj, (TopVectorBundle.Hom.app ψ.inv e.proj e.2 : V)) =
            (e.proj, (h e.proj).symm e.2))))
    exact hc'.comp h2
  -- the values at points with the same image in the bundle
  have hmq : ∀ e e' : (D.pullback q).Total,
      D.pullbackMap q e = D.pullbackMap q e' → m e = m e' := by
    rintro ⟨⟨x, t⟩, u⟩ ⟨⟨x', t'⟩, u'⟩ he
    obtain ⟨v, rfl⟩ := (h (x, t)).surjective u
    obtain ⟨v', rfl⟩ := (h (x', t')).surjective u'
    have hm' : ∀ x t v, m ⟨(x, t), h (x, t) v⟩ = ⟨.mk x t, h' (x, t) (K (x, t) v)⟩ :=
      fun x t v => congrArg (fun w => (⟨.mk x t, h' (x, t) (K (x, t) w)⟩ : D'.Total))
        ((h (x, t)).symm_apply_apply v)
    rw [hm', hm']
    obtain ⟨rfl, rfl | rfl | rfl⟩ := Suspension.eq_of_mk_eq (congrArg TotalSpace.proj he)
    · have h2 : v = v' := by
        have h3 : (⟨.mk x 0, h (x, 0) v⟩ : D.Total) = ⟨.mk x 0, h (x, 0) v'⟩ :=
          (he : (⟨.mk x 0, h (x, 0) v⟩ : D.Total) = ⟨.mk x' 0, h (x', 0) v'⟩).trans
            ((h0 x' v').trans (h0 x v').symm)
        exact (h (x, 0)).injective (TotalSpace.mk_injective (F := Unit) _ h3)
      rw [hK0, hK0, h0', h0', h2]
    · have h2 : f x v = f x' v' := by
        have h3 : (⟨.mk x 1, h (x, 1) v⟩ : D.Total) =
            ⟨.mk x 1, h (x, 1) ((f x).symm (f x' v'))⟩ :=
          (he : (⟨.mk x 1, h (x, 1) v⟩ : D.Total) = ⟨.mk x' 1, h (x', 1) v'⟩).trans
            ((h1 x' v').trans ((h1 x _).trans (congrArg c₁ ((f x).apply_symm_apply _))).symm)
        rw [(h (x, 1)).injective (TotalSpace.mk_injective (F := Unit) _ h3),
          LinearEquiv.apply_symm_apply]
      rw [h1', h1', hK1, hK1, h2]
    · have h3 : (⟨.mk x t, h (x, t) v⟩ : D.Total) = ⟨.mk x t, h (x, t) v'⟩ := he
      rw [(h (x, t)).injective (TotalSpace.mk_injective (F := Unit) _ h3)]
  -- the retraction of a product bundle onto `D`
  obtain ⟨n, i, r, hir⟩ := D.exists_retraction
  let φ' := TopVectorBundle.productHomeomorph 𝕜 (Suspension X) (Fin n → 𝕜)
  choose s hs using Suspension.surjective_mk (X := X)
  let S : (Suspension X) × (Fin n → 𝕜) → D'.Total := fun a =>
    m ⟨s a.1, TopVectorBundle.Hom.app r (.mk (s a.1).1 (s a.1).2) a.2⟩
  have hS : ∀ x t w, S (.mk x t, w) = m ⟨(x, t), TopVectorBundle.Hom.app r (.mk x t) w⟩ :=
    fun x t w => hmq _ _ (by
      have h2 := hs (.mk x t)
      change (⟨.mk (s (.mk x t)).1 (s (.mk x t)).2, TopVectorBundle.Hom.app r _ w⟩ : D.Total) = _
      exact congrArg (fun z => (⟨z, TopVectorBundle.Hom.app r z w⟩ : D.Total)) h2)
  have hR : Continuous fun a : (X × I) × (Fin n → 𝕜) =>
      m ⟨a.1, TopVectorBundle.Hom.app r (.mk a.1.1 a.1.2) a.2⟩ :=
    hm.comp (TopVectorBundle.continuous_pullback_iff.2 ⟨continuous_fst,
      r.continuous_total.comp (φ'.symm.continuous.comp
        ((Suspension.continuous_mk.comp continuous_fst).prodMk continuous_snd))⟩)
  have hSc : Continuous S := by
    refine Suspension.continuous_prod ?_ ?_ (hR.congr fun a => (hS _ _ _).symm)
    · refine (hR.comp (continuous_const.prodMk continuous_id : Continuous fun w : Fin n → 𝕜 =>
        ((x₀, (0 : I)), w))).congr fun w => ?_
      exact (hS x₀ 0 w).symm.trans (congrArg (fun z => S (z, w)) (Suspension.mk_zero x₀))
    · refine (hR.comp (continuous_const.prodMk continuous_id : Continuous fun w : Fin n → 𝕜 =>
        ((x₀, (1 : I)), w))).congr fun w => ?_
      exact (hS x₀ 1 w).symm.trans (congrArg (fun z => S (z, w)) (Suspension.mk_one x₀))
  refine ⟨TopVectorBundle.isoMk (fun e => S (e.proj, TopVectorBundle.Hom.app i e.proj e.2))
    (hSc.comp (φ'.continuous.comp i.continuous_total)) fun z => ?_⟩
  obtain ⟨⟨x, t⟩, rfl⟩ := Suspension.surjective_mk z
  refine ⟨M (x, t), fun v => (hS x t _).trans ?_⟩
  exact congrArg (fun w => m ⟨(x, t), w⟩)
    (LinearMap.congr_fun (congrArg (fun k : D ⟶ D => TopVectorBundle.Hom.app k (.mk x t)) hir) v)

/-! ### The product of two families -/

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] in
variable (𝕜 V) in
/-- The rotation `(v, w) ↦ (c v - s w, s v + c w)` of `V × V` for `c² + s² = 1`. -/
def prodRotation (c s : 𝕜) (h : c * c + s * s = 1) : (V × V) ≃ₗ[𝕜] V × V :=
  .ofLinearMap
    ((c • LinearMap.fst 𝕜 V V - s • LinearMap.snd 𝕜 V V).prod
      (s • LinearMap.fst 𝕜 V V + c • LinearMap.snd 𝕜 V V))
    ((c • LinearMap.fst 𝕜 V V + s • LinearMap.snd 𝕜 V V).prod
      (-s • LinearMap.fst 𝕜 V V + c • LinearMap.snd 𝕜 V V))
    (LinearMap.ext fun w => Prod.ext
      (by
        change c • (c • w.1 + s • w.2) - s • (-s • w.1 + c • w.2) = w.1
        refine Eq.trans ?_ ((congrArg (· • w.1) h).trans (one_smul 𝕜 _))
        module)
      (by
        change s • (c • w.1 + s • w.2) + c • (-s • w.1 + c • w.2) = w.2
        refine Eq.trans ?_ ((congrArg (· • w.2) h).trans (one_smul 𝕜 _))
        module))
    (LinearMap.ext fun w => Prod.ext
      (by
        change c • (c • w.1 - s • w.2) + s • (s • w.1 + c • w.2) = w.1
        refine Eq.trans ?_ ((congrArg (· • w.1) h).trans (one_smul 𝕜 _))
        module)
      (by
        change -s • (c • w.1 - s • w.2) + c • (s • w.1 + c • w.2) = w.2
        refine Eq.trans ?_ ((congrArg (· • w.2) h).trans (one_smul 𝕜 _))
        module))

/-- The numbers `cos (π t / 2)` and `sin (π t / 2)` of `𝕜`. -/
theorem quarter_cos_sin (t : I) :
    ((Real.cos (Real.pi / 2 * t) : ℝ) : 𝕜) * ((Real.cos (Real.pi / 2 * t) : ℝ) : 𝕜) +
      ((Real.sin (Real.pi / 2 * t) : ℝ) : 𝕜) * ((Real.sin (Real.pi / 2 * t) : ℝ) : 𝕜) = 1 := by
  have h := Real.cos_sq_add_sin_sq (Real.pi / 2 * t)
  rw [sq, sq] at h
  exact_mod_cast congrArg (RCLike.ofReal : ℝ → 𝕜) h

variable (𝕜 V) in
/-- A path of rotations of `V × V` from the identity to `(v, w) ↦ (-w, v)`. -/
def prodQuarterTurn (t : I) : (V × V) ≃ₗ[𝕜] V × V := prodRotation 𝕜 V _ _ (quarter_cos_sin t)

omit [T2Space V] [FiniteDimensional 𝕜 V] in
theorem isContinuousFamily_prodQuarterTurn : IsContinuousFamily (prodQuarterTurn 𝕜 V) := by
  have h1 : Continuous fun q : I × V × V => ((Real.cos (Real.pi / 2 * q.1) : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (by fun_prop)
  have h2 : Continuous fun q : I × V × V => ((Real.sin (Real.pi / 2 * q.1) : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (by fun_prop)
  have h3 : Continuous fun q : I × V × V => q.2.1 := by fun_prop
  have h4 : Continuous fun q : I × V × V => q.2.2 := by fun_prop
  exact ((h1.smul h3).sub (h2.smul h4)).prodMk ((h2.smul h3).add (h1.smul h4))

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] in
theorem prodQuarterTurn_zero : prodQuarterTurn 𝕜 V 0 = .refl 𝕜 _ := LinearEquiv.ext fun w => by
  change ((((Real.cos (Real.pi / 2 * (0 : I)) : ℝ) : 𝕜) • w.1 -
      ((Real.sin (Real.pi / 2 * (0 : I)) : ℝ) : 𝕜) • w.2),
    ((Real.sin (Real.pi / 2 * (0 : I)) : ℝ) : 𝕜) • w.1 +
      ((Real.cos (Real.pi / 2 * (0 : I)) : ℝ) : 𝕜) • w.2) = w
  simp

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] in
theorem prodQuarterTurn_one (w : V × V) : prodQuarterTurn 𝕜 V 1 w = (-w.2, w.1) := by
  change ((((Real.cos (Real.pi / 2 * (1 : I)) : ℝ) : 𝕜) • w.1 -
      ((Real.sin (Real.pi / 2 * (1 : I)) : ℝ) : 𝕜) • w.2),
    ((Real.sin (Real.pi / 2 * (1 : I)) : ℝ) : 𝕜) • w.1 +
      ((Real.cos (Real.pi / 2 * (1 : I)) : ℝ) : 𝕜) • w.2) = _
  simp

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] in
theorem prodQuarterTurn_one_symm (w : V × V) : (prodQuarterTurn 𝕜 V 1).symm w = (w.2, -w.1) := by
  rw [LinearEquiv.symm_apply_eq, prodQuarterTurn_one, neg_neg]

omit [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] in
/-- Continuous families of block diagonal automorphisms. -/
theorem IsContinuousFamily.prodCongr {Y W : Type} [TopologicalSpace Y] [AddCommGroup W] [Module 𝕜 W]
    [TopologicalSpace W] {f : Y → V ≃ₗ[𝕜] V} {g : Y → W ≃ₗ[𝕜] W} (hf : IsContinuousFamily f)
    (hg : IsContinuousFamily g) : IsContinuousFamily fun y => (f y).prodCongr (g y) :=
  (hf.continuous.comp (by fun_prop : Continuous fun q : Y × V × W => (q.1, q.2.1))).prodMk
    (hg.continuous.comp (by fun_prop : Continuous fun q : Y × V × W => (q.1, q.2.2)))

theorem isContinuousFamily_const (L : V ≃ₗ[𝕜] V) : IsContinuousFamily fun _ : X => L :=
  L.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd

/-- **The product of two clutching functions**: `[D_{fg}] + [SX × V] = [D_f] + [D_g]`. The homotopy
from `fg ⊕ 1` to `f ⊕ g` is `(f ⊕ 1) R (g ⊕ 1) R⁻¹` for a path of rotations `R` of `V × V`
(M. F. Atiyah, *K-theory*, Lemma 2.4.6). -/
theorem IsClutching.cls_add [CompactSpace X] [T2Space X] [Nonempty X]
    {D D₁ D₂ : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)} {f g : X → V ≃ₗ[𝕜] V}
    (hf : IsContinuousFamily f) (hg : IsContinuousFamily g)
    (h : IsClutching D fun x => (g x).trans (f x)) (h₁ : IsClutching D₁ f)
    (h₂ : IsClutching D₂ g) :
    D.cls + (TopVectorBundle.product 𝕜 (Suspension X) V).cls = D₁.cls + D₂.cls := by
  have h1 : IsContinuousFamily fun p : X × I => prodQuarterTurn 𝕜 V p.2 :=
    isContinuousFamily_prodQuarterTurn.comp continuous_snd
  have h2 : IsContinuousFamily fun p : X × I => (g p.1).prodCongr (.refl 𝕜 V) :=
    (hg.comp continuous_fst).prodCongr (isContinuousFamily_const _)
  have h3 : IsContinuousFamily fun p : X × I => (f p.1).prodCongr (.refl 𝕜 V) :=
    (hf.comp continuous_fst).prodCongr (isContinuousFamily_const _)
  refine TopVectorBundle.cls_eq_cls_iff.2
    ((h.whitneySum isClutching_product).nonempty_iso_of_homotopy
    (h₁.whitneySum h₂) (hf.prodCongr hg) (((h1.symm.trans h2).trans h1).trans h3)
      (fun x => LinearEquiv.ext fun w => ?_) fun x => LinearEquiv.ext fun w => ?_)
  · change (f x).prodCongr (.refl 𝕜 V) (prodQuarterTurn 𝕜 V 0 ((g x).prodCongr (.refl 𝕜 V)
      ((prodQuarterTurn 𝕜 V 0).symm w))) = _
    rw [prodQuarterTurn_zero]
    rfl
  · change (f x).prodCongr (.refl 𝕜 V) (prodQuarterTurn 𝕜 V 1 ((g x).prodCongr (.refl 𝕜 V)
      ((prodQuarterTurn 𝕜 V 1).symm w))) = _
    rw [prodQuarterTurn_one, prodQuarterTurn_one_symm]
    exact Prod.ext (congrArg (f x) (neg_neg w.1)) rfl

omit [T2Space V] [FiniteDimensional 𝕜 V] in
/-- **Families with a stably trivial bundle are stably homotopic to a constant family.** -/
theorem IsClutching.exists_homotopy_of_eq_zsmul [CompactSpace X] [T2Space X] [Nonempty X]
    {D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)} {f : X → V ≃ₗ[𝕜] V} (h : IsClutching D f)
    (hD : ∃ m : ℤ, (GrothendieckAddGroup.of D.cls : TopVectorBundle.KGroup.{0, 0, 0} 𝕜 _) =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 _)) :
    ∃ (m : ℕ) (H : X × I → (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜))
      (L : (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜)),
      IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧
        ∀ x, H (x, 1) = (f x).prodCongr (.refl 𝕜 _) := by
  obtain ⟨m, n, ⟨i⟩⟩ := (TopVectorBundle.exists_of_eq_zsmul_iff D).1 hD
  exact ⟨m, (h.whitneySum isClutching_product).exists_homotopy i⟩

/-- **The class of a square**: let `2 a` be a multiple of the class of the trivial line bundle for
all `a ∈ K(SX)`. Then the class of the bundle with clutching function `f²` is a multiple of the
class of the trivial line bundle. -/
theorem IsClutching.exists_eq_zsmul_of_sq [CompactSpace X] [T2Space X] [Nonempty X]
    {D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension X)} {f : X → V ≃ₗ[𝕜] V}
    (hf : IsContinuousFamily f) (h : IsClutching D fun x => (f x).trans (f x))
    (hX : ∀ a : TopVectorBundle.KGroup.{0, 0, 0} 𝕜 (Suspension X), ∃ m : ℤ,
      2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 _)) :
    ∃ m : ℤ, (GrothendieckAddGroup.of D.cls : TopVectorBundle.KGroup.{0, 0, 0} 𝕜 _) =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 _) := by
  obtain ⟨D₁, h₁⟩ := exists_isClutching hf
  obtain ⟨m, hm⟩ := hX (GrothendieckAddGroup.of D₁.cls)
  refine ⟨m - Module.finrank 𝕜 V, ?_⟩
  have h2 := congrArg GrothendieckAddGroup.of (h.cls_add hf hf h₁ h₁)
  rw [map_add, map_add, TopVectorBundle.cls_product, map_nsmul, ← two_nsmul, hm] at h2
  rw [sub_smul, ← h2, natCast_zsmul, add_sub_cancel_right]

/-- **Squares of families**: let `2 a` be a multiple of the class of the trivial line bundle for all
`a ∈ K(SX)`. Then `f² ⊕ 1` is homotopic to a constant family, for a trivial summand of sufficiently
large dimension. -/
theorem exists_homotopy_sq [CompactSpace X] [T2Space X] [Nonempty X] {f : X → V ≃ₗ[𝕜] V}
    (hf : IsContinuousFamily f)
    (hX : ∀ a : TopVectorBundle.KGroup.{0, 0, 0} 𝕜 (Suspension X), ∃ m : ℤ,
      2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 _)) :
    ∃ (m : ℕ) (H : X × I → (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜))
      (L : (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜)),
      IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧
        ∀ x, H (x, 1) = ((f x).trans (f x)).prodCongr (.refl 𝕜 _) := by
  obtain ⟨D, h⟩ := exists_isClutching (hf.trans hf)
  exact h.exists_homotopy_of_eq_zsmul (h.exists_eq_zsmul_of_sq hf hX)

end Classes

end TopComb
