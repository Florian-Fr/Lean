module

public import TopComb.LensSpace.Sphere
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Equivariant maps between circles

This is the case `n = 1` of the classification of `ℤ/m`-maps between unit spheres of free
representations (T. tom Dieck, *Transformation Groups*, II(4.11) and II(4.12)). The circle `S(r)` is
the unit circle of `ℂ` on which `a ∈ ℤ/m` acts by multiplication with `ζ^{ra}`.

Every map `f : S(r) → S(s)` is of the form `f(z) = zᵈ exp(iφ(z))` with a map `φ : S(r) → ℝ`, where
`d` is the degree of `f`. If `f` is a `ℤ/m`-map, then `φ` is invariant and `s = rd` in `ℤ/m`
(`TopComb.LensSphere.exists_circle_form`). Hence

* `TopComb.LensSphere.circle_weight_eq`: `s = rd`;
* `TopComb.LensSphere.isGHomotopic_of_circle`: `ℤ/m`-maps `S(r) → S(s)` with the same degree are
  `ℤ/m`-homotopic.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti unitInterval

namespace TopComb

/-- Every self-map of the circle is `z ↦ zᵈ exp(iφ(z))` for its degree `d` and a real function
`φ`. -/
theorem exists_circle_eq_zpow_mul_exp (F : C(Circle, Circle)) :
    ∃ φ : C(Circle, ℝ), ∀ z, F z = z ^ F.circleDegree * Circle.exp (φ z) := by
  let P : C(Circle, Circle) := ⟨(· ^ F.circleDegree), continuous_zpow _⟩
  obtain ⟨γ⟩ : Joined P F := Circle.joined_iff_circleDegree_eq.2 (ContinuousMap.circleDegree_zpow _)
  let H : C(I × Circle, Circle) := ⟨fun p ↦ (P p.2)⁻¹ * γ p.1 p.2, by fun_prop⟩
  have hH0 (z : Circle) : H (0, z) = Circle.exp (ContinuousMap.const Circle (0 : ℝ) z) := by
    change (P z)⁻¹ * γ 0 z = Circle.exp 0
    rw [γ.source, inv_mul_cancel, Circle.exp_zero]
  let L := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const Circle 0) hH0
  refine ⟨L.comp ⟨fun z ↦ (1, z), by fun_prop⟩, fun z ↦ ?_⟩
  have h1 : Circle.exp (L (1, z)) = (P z)⁻¹ * γ 1 z :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ hH0) (1, z)
  rw [γ.target] at h1
  exact (mul_inv_cancel_left (P z) (F z)).symm.trans (congrArg (P z * ·) h1.symm)

/-- If `F(az) = bF(z)` for a self-map `F(z) = zᵈ exp(iφ(z))` of the circle, then `b = aᵈ`, and `φ`
is invariant under multiplication with `a`. -/
theorem circle_twisted_equivariant {F : Circle → Circle} {φ : C(Circle, ℝ)} {d : ℤ} {a b : Circle}
    (hF : ∀ z, F z = z ^ d * Circle.exp (φ z)) (h : ∀ z, F (a * z) = b * F z) :
    b = a ^ d ∧ ∀ z, φ (a * z) = φ z := by
  have h1 (z : Circle) : Circle.exp (φ (a * z) - φ z) = b * (a ^ d)⁻¹ := by
    have h2 := h z
    rw [hF, hF, mul_zpow] at h2
    rw [Circle.exp_sub, div_eq_iff_eq_mul]
    have h3 : a ^ d * z ^ d * Circle.exp (φ (a * z)) =
        a ^ d * z ^ d * (b * (a ^ d)⁻¹ * Circle.exp (φ z)) := by
      have h4 : a ^ d * z ^ d * (b * (a ^ d)⁻¹ * Circle.exp (φ z)) =
          a ^ d * (a ^ d)⁻¹ * (b * (z ^ d * Circle.exp (φ z))) := by ac_rfl
      rw [h2, h4, mul_inv_cancel, one_mul]
    exact mul_left_cancel h3
  have hc (z z' : Circle) : φ (a * z) - φ z = φ (a * z') - φ z' :=
    Circle.isCoveringMap_exp.const_of_comp (g := fun z ↦ φ (a * z) - φ z) (by fun_prop)
      (fun z z' ↦ (h1 z).trans (h1 z').symm) z z'
  obtain ⟨z₀, -, h₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty φ.continuous.continuousOn
  obtain ⟨z₁, -, h₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty φ.continuous.continuousOn
  have h2 (z : Circle) : φ (a * z) = φ z := by
    have h3 : φ (a * z₀) ≤ φ z₀ := h₀ (Set.mem_univ _)
    have h4 : φ z₁ ≤ φ (a * z₁) := h₁ (Set.mem_univ _)
    have h5 := hc z z₀
    have h6 := hc z z₁
    linarith
  refine ⟨?_, h2⟩
  have h3 := h1 1
  rw [h2, sub_self, Circle.exp_zero] at h3
  exact eq_of_mul_inv_eq_one h3.symm

namespace LensSphere

variable {m : ℕ} {ℓ r s : Fin (0 + 1) → (ZMod m)ˣ}

variable (ℓ) in
/-- For `n = 1` the sphere `S(ℓ)` is the unit circle. -/
def circleHomeomorph : LensSphere m ℓ ≃ₜ Circle :=
  (toSphere ℓ).trans (isometrySphere oneIsometry)

theorem coe_circleHomeomorph (x : LensSphere m ℓ) :
    (circleHomeomorph ℓ x : ℂ) = x.coord 0 := rfl

variable (r s) in
/-- The map `z ↦ zᵈ exp(iφ(z))` from `S(r)` to `S(s)`. -/
def twist (d : ℤ) (φ : C(LensSphere m r, ℝ)) : C(LensSphere m r, LensSphere m s) :=
  ⟨fun x ↦ (circleHomeomorph s).symm (circleHomeomorph r x ^ d * Circle.exp (φ x)), by fun_prop⟩

theorem circleHomeomorph_twist (d : ℤ) (φ : C(LensSphere m r, ℝ)) (x : LensSphere m r) :
    circleHomeomorph s (twist r s d φ x) = circleHomeomorph r x ^ d * Circle.exp (φ x) :=
  (circleHomeomorph s).apply_symm_apply _

/-- The linear homotopy between two maps `z ↦ zᵈ exp(iφ(z))`. -/
def twistHomotopy (d : ℤ) (φ ψ : C(LensSphere m r, ℝ)) :
    C(I × LensSphere m r, LensSphere m s) :=
  ⟨fun p ↦ (circleHomeomorph s).symm (circleHomeomorph r p.2 ^ d *
    Circle.exp ((1 - (p.1 : ℝ)) * φ p.2 + p.1 * ψ p.2)), by fun_prop⟩

theorem twistHomotopy_zero (d : ℤ) (φ ψ : C(LensSphere m r, ℝ)) (x : LensSphere m r) :
    twistHomotopy (s := s) d φ ψ (0, x) = twist r s d φ x := by
  change (circleHomeomorph s).symm _ = (circleHomeomorph s).symm _
  simp

theorem twistHomotopy_one (d : ℤ) (φ ψ : C(LensSphere m r, ℝ)) (x : LensSphere m r) :
    twistHomotopy (s := s) d φ ψ (1, x) = twist r s d ψ x := by
  change (circleHomeomorph s).symm _ = (circleHomeomorph s).symm _
  simp

/-- The map `z ↦ zᵈ exp(iφ(z))` has degree `d`. -/
theorem degree_twist (d : ℤ) (φ : C(LensSphere m r, ℝ)) : degree (twist r s d φ) = d := by
  have h1 : (twist r s d φ).Homotopic (twist r s d 0) :=
    ⟨⟨twistHomotopy d φ 0, twistHomotopy_zero d φ 0, twistHomotopy_one d φ 0⟩⟩
  rw [degree_eq_of_homotopic h1]
  refine Eq.trans ?_ ((sphereDegree_spherePow (k := 0) fun _ ↦ d).trans (by simp))
  refine congrArg (degree (r := r) (s := s)) (ContinuousMap.ext fun x ↦ ?_)
  refine (circleHomeomorph s).injective ((circleHomeomorph_twist d 0 x).trans (Circle.ext ?_))
  change ((circleHomeomorph r x ^ d * Circle.exp 0 : Circle) : ℂ) = radialPow d (x.coord 0)
  rw [Circle.exp_zero, mul_one, Circle.coe_zpow, coe_circleHomeomorph, radialPow_of_norm_eq_one]
  rw [← coe_circleHomeomorph, Circle.norm_coe]

variable [NeZero m]

theorem circleHomeomorph_smul (a : Multiplicative (ZMod m)) (x : LensSphere m ℓ) :
    circleHomeomorph ℓ (a • x) = ZMod.toCircle ((ℓ 0 : ZMod m) * a.toAdd) *
      circleHomeomorph ℓ x :=
  Circle.ext (coord_smul a x 0)

/-- **The form of a `ℤ/m`-map `f : S(r) → S(s)` of circles**: `f(z) = zᵈ exp(iφ(z))`, where `d` is
the degree of `f` and `φ` is an invariant function, and `s = rd` in `ℤ/m`. -/
theorem exists_circle_form (f : GMap (Multiplicative (ZMod m)) (LensSphere m r) (LensSphere m s)) :
    ((r 0 : ZMod m) * degree f.1 = s 0) ∧ ∃ φ : C(LensSphere m r, ℝ),
      (∀ (a : Multiplicative (ZMod m)) x, φ (a • x) = φ x) ∧ f.1 = twist r s (degree f.1) φ := by
  let cr := circleHomeomorph r
  let cs := circleHomeomorph s
  let F : C(Circle, Circle) := ⟨fun z ↦ cs (f.1 (cr.symm z)), by fun_prop⟩
  obtain ⟨φ, hφ⟩ := exists_circle_eq_zpow_mul_exp F
  have hF (a : Multiplicative (ZMod m)) (z : Circle) :
      F (ZMod.toCircle ((r 0 : ZMod m) * a.toAdd) * z) =
        ZMod.toCircle ((s 0 : ZMod m) * a.toAdd) * F z := by
    have h1 : cr.symm (ZMod.toCircle ((r 0 : ZMod m) * a.toAdd) * z) = a • cr.symm z := by
      rw [Homeomorph.symm_apply_eq]
      exact ((circleHomeomorph_smul a _).trans (congrArg _ (cr.apply_symm_apply z))).symm
    change cs (f.1 (cr.symm _)) = _ * cs (f.1 (cr.symm z))
    rw [h1, f.2]
    exact circleHomeomorph_smul a _
  let ψ : C(LensSphere m r, ℝ) := φ.comp cr
  have hf : f.1 = twist r s F.circleDegree ψ := by
    refine ContinuousMap.ext fun x ↦ cs.injective ?_
    refine Eq.trans ?_ (circleHomeomorph_twist _ ψ x).symm
    have h1 := hφ (cr x)
    change cs (f.1 (cr.symm (cr x))) = _ at h1
    rwa [cr.symm_apply_apply] at h1
  have hd : degree f.1 = F.circleDegree := (congrArg degree hf).trans (degree_twist _ _)
  rw [hd]
  refine ⟨?_, ψ, fun a x ↦ ?_, hf⟩
  · have h1 := (circle_twisted_equivariant hφ (hF (Multiplicative.ofAdd 1))).1
    rw [toAdd_ofAdd, mul_one, mul_one, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul] at h1
    rw [mul_comm]
    exact (ZMod.injective_toCircle h1).symm
  · exact (congrArg φ (circleHomeomorph_smul a x)).trans
      ((circle_twisted_equivariant hφ (hF a)).2 (cr x))

/-- For a `ℤ/m`-map `S(r) → S(s)` of circles of degree `d` we have `s = rd` in `ℤ/m`. -/
theorem circle_weight_eq
    (f : GMap (Multiplicative (ZMod m)) (LensSphere m r) (LensSphere m s)) :
    (r 0 : ZMod m) * degree f.1 = s 0 := (exists_circle_form f).1

/-- Two `ℤ/m`-maps `S(r) → S(s)` of circles with the same degree are `ℤ/m`-homotopic. -/
theorem isGHomotopic_of_circle
    (f g : GMap (Multiplicative (ZMod m)) (LensSphere m r) (LensSphere m s))
    (h : degree f.1 = degree g.1) : IsGHomotopic (Multiplicative (ZMod m)) f.1 g.1 := by
  obtain ⟨hs, φ, hφ, hf⟩ := exists_circle_form f
  obtain ⟨-, ψ, hψ, hg⟩ := exists_circle_form g
  rw [hf, hg, ← h]
  refine ⟨twistHomotopy (degree f.1) φ ψ, fun a t x ↦ ?_, twistHomotopy_zero _ φ ψ,
    twistHomotopy_one _ φ ψ⟩
  refine (circleHomeomorph s).injective (Eq.trans ?_ (circleHomeomorph_smul a _).symm)
  refine ((circleHomeomorph s).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (congrArg _ ((circleHomeomorph s).apply_symm_apply _)).symm
  dsimp only
  rw [hφ, hψ, circleHomeomorph_smul, mul_zpow, mul_assoc, ← AddChar.map_zsmul_eq_zpow,
    zsmul_eq_mul, ← hs]
  congr 2
  ring

end LensSphere

end TopComb
