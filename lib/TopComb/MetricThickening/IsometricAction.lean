module

public import TopComb.MetricThickening.Isometry
public import TopComb.MetricThickening.Complex
public import TopComb.Index.Invariants
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Isometric actions on metric thickenings

An action of a monoid `G` on a metric space `X` by isometries gives an action on finitely supported
probability laws, `g • ∑ tᵢ δ_{xᵢ} = ∑ tᵢ δ_{g • xᵢ}`. It is an action by isometries for the first
Wasserstein metric, and it preserves the diameters of the supports, so it restricts to the metric
thickenings `MetricThickening X r` and `ComplexThickening (vietorisRipsLe X r)` (two encodings of
`VR^m(X; r)`), as in Section 2.1 of arXiv:2612.10355 and Section 2.3 of arXiv:2106.14677.

* `MetricThickening.isCancelSMul_intUnits`: an isometric involution without orbits of diameter at
  most `r` acts freely on `VR^m(X; r)`.
* `MetricThickening.inclusion`: the inclusion `VR^m(X; r) → VR^m(X; s)` for `r ≤ s`, an equivariant
  isometric embedding.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {G X : Type*} [Monoid G] [MulAction G X]

namespace FiniteProbability

/-- The push-forward action on finitely supported laws. -/
instance : MulAction G (FiniteProbability X) where
  smul g μ := μ.map (g • ·)
  one_smul μ := by
    change μ.map (fun x => (1 : G) • x) = μ
    simp only [one_smul]
    exact map_id μ
  mul_smul g h μ := by
    change μ.map (fun x => (g * h) • x) = (μ.map (h • ·)).map (g • ·)
    rw [map_map]
    exact congrArg (fun f => μ.map f) (funext fun x => mul_smul g h x)

theorem smul_def (g : G) (μ : FiniteProbability X) : g • μ = μ.map (g • ·) := rfl

@[simp] theorem weights_smul (g : G) (μ : FiniteProbability X) :
    (g • μ).weights = μ.weights.mapDomain (g • ·) := rfl

theorem support_smul [DecidableEq X] (g : G) (μ : FiniteProbability X) :
    (g • μ).weights.support = μ.weights.support.image (g • ·) := support_map _ _

@[simp] theorem smul_dirac (g : G) (x : X) : g • dirac x = dirac (g • x) := map_dirac _ x

theorem linearExt_smul (f : X → ℝ) (g : G) (μ : FiniteProbability X) :
    linearExt f (g • μ) = linearExt (fun x => f (g • x)) μ := linearExt_map _ _ μ

theorem weights_smul_apply {G : Type*} [Group G] [MulAction G X] (g : G) (μ : FiniteProbability X)
    (x : X) : (g • μ).weights (g • x) = μ.weights x :=
  Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

variable [MetricSpace X] [IsIsometricSMul G X]

instance : IsIsometricSMul G (FiniteProbability X) := ⟨fun g => isometry_map _ (isometry_smul X g)⟩

end FiniteProbability

variable [MetricSpace X] [IsIsometricSMul G X] {r s : ℝ}

namespace MetricThickening

/-- The push-forward action on the metric thickening `VR^m(X; r)`. -/
instance : MulAction G (MetricThickening X r) where
  smul g μ := map (g • ·) (fun x y => (dist_smul g x y).le) μ
  one_smul μ := toFiniteProbability_injective (one_smul G μ.toFiniteProbability)
  mul_smul g h μ := toFiniteProbability_injective (mul_smul g h μ.toFiniteProbability)

theorem smul_def (g : G) (μ : MetricThickening X r) :
    g • μ = map (g • ·) (fun x y => (dist_smul g x y).le) μ := rfl

@[simp] theorem toFiniteProbability_smul (g : G) (μ : MetricThickening X r) :
    (g • μ).toFiniteProbability = g • μ.toFiniteProbability := rfl

@[simp] theorem weights_smul (g : G) (μ : MetricThickening X r) :
    (g • μ).weights = μ.weights.mapDomain (g • ·) := rfl

theorem support_smul [DecidableEq X] (g : G) (μ : MetricThickening X r) :
    (g • μ).weights.support = μ.weights.support.image (g • ·) :=
  FiniteProbability.support_smul g μ.toFiniteProbability

@[simp] theorem smul_dirac (hr : 0 ≤ r) (g : G) (x : X) :
    g • dirac hr x = dirac hr (g • x) :=
  toFiniteProbability_injective (FiniteProbability.smul_dirac g x)

instance : IsIsometricSMul G (MetricThickening X r) :=
  ⟨fun g => isometry_map _ (isometry_smul X g)⟩

/-- If the involution moves every point by more than `r`, then the action on `VR^m(X; r)` is
free. -/
theorem isCancelSMul_intUnits [MulAction ℤˣ X] [IsIsometricSMul ℤˣ X]
    (h : ∀ x : X, r < dist x ((-1 : ℤˣ) • x)) : IsCancelSMul ℤˣ (MetricThickening X r) :=
  Z2.isCancelSMul_of_ne fun μ => map_ne_self _ (isometry_smul X (-1 : ℤˣ)) h μ

/-- The inclusion of metric thickenings for two scales. -/
def inclusion (h : r ≤ s) (μ : MetricThickening X r) : MetricThickening X s :=
  ⟨μ.toFiniteProbability, fun x hx y hy => (μ.dist_le x hx y hy).trans h⟩

omit [MulAction G X] [IsIsometricSMul G X] in
@[simp] theorem weights_inclusion (h : r ≤ s) (μ : MetricThickening X r) :
    (inclusion h μ).weights = μ.weights := rfl

omit [MulAction G X] [IsIsometricSMul G X] in
theorem isometry_inclusion (h : r ≤ s) : Isometry (inclusion (X := X) h) :=
  Isometry.of_dist_eq fun _ _ => rfl

omit [MulAction G X] [IsIsometricSMul G X] in
theorem continuous_inclusion (h : r ≤ s) : Continuous (inclusion (X := X) h) :=
  (isometry_inclusion h).continuous

@[simp] theorem inclusion_smul (h : r ≤ s) (g : G) (μ : MetricThickening X r) :
    inclusion h (g • μ) = g • inclusion h μ := rfl

end MetricThickening

namespace ComplexThickening

/-- The push-forward action on `VR^m(X; r)`, for the encoding by the Vietoris–Rips complex. -/
instance : MulAction G (ComplexThickening (vietorisRipsLe X r)) where
  smul g μ := (vietorisRipsLeIsometryEquiv).symm (g • vietorisRipsLeIsometryEquiv μ)
  one_smul μ := Subtype.ext (one_smul G μ.1)
  mul_smul g h μ := Subtype.ext (mul_smul g h μ.1)

@[simp] theorem coe_smul (g : G) (μ : ComplexThickening (vietorisRipsLe X r)) :
    (g • μ).1 = g • μ.1 := rfl

instance : IsIsometricSMul G (ComplexThickening (vietorisRipsLe X r)) :=
  ⟨fun g => Isometry.of_dist_eq fun μ ν => dist_smul g μ.1 ν.1⟩

@[simp] theorem vietorisRipsLeIsometryEquiv_smul (g : G)
    (μ : ComplexThickening (vietorisRipsLe X r)) :
    vietorisRipsLeIsometryEquiv (g • μ) = g • vietorisRipsLeIsometryEquiv μ := rfl

@[simp] theorem vietorisRipsLeIsometryEquiv_symm_smul (g : G) (μ : MetricThickening X r) :
    vietorisRipsLeIsometryEquiv.symm (g • μ) = g • vietorisRipsLeIsometryEquiv.symm μ := rfl

end ComplexThickening

end TopComb
