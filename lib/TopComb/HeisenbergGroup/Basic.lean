module

public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TopComb.CarnotCaratheodory.Distance
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The Heisenberg group with its Carnot–Carathéodory distance

The Heisenberg group is `ℝ³` with the product
`(x, y, z) (x', y', z') = (x + x', y + y', z + z' + x y')`. This is the group `TauCeti.Nil`. The
fields `(1, 0, 0)` and `(0, 1, x)` (`leftFields`) are left invariant, and their Lie bracket is
`(0, 0, 1)`. The type `Heis` is the group with the Carnot–Carathéodory distance of these two fields:
the infimum of the lengths `∫ √(x'² + y'²)` of the piecewise continuously differentiable curves with
`z' = x y'`.

The coordinates used here are the plane coordinate `planar p = x + i y` and the height
`height p = z - x y / 2`. In these coordinates the product is
`(w, h) (w', h') = (w + w', h + h' + Im (w̄ w') / 2)`, and an admissible curve is a curve whose
height is the signed area `½ ∫ (x y' - y x')` of its projection to the plane.

## Main definitions and results

* `Heis`: the group; it is a metric space with the Carnot–Carathéodory distance.
* `coordsHomeomorph`: the distance induces the usual topology of `ℝ³` (Chow and Rashevsky).
* `instIsIsometricSMul`: left translations are isometries.
* `dilation t`: the homomorphism `(x, y, z) ↦ (t x, t y, t² z)`; it multiplies the distance by `|t|`
  (`dist_dilation`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Set MeasureTheory TauCeti VectorField TopComb.CarnotCaratheodory TopComb.LengthStructures
open scoped ENNReal NNReal ComplexConjugate

namespace TopComb.HeisenbergGroup

/-! ### The fields -/

/-- The left invariant fields `(1, 0, 0)` and `(0, 1, x)` of the Heisenberg group. -/
noncomputable def leftFields : Fin 2 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  ![fun _ => (1, 0, 0), fun p => (0, 1, p.1)]

theorem contDiff_leftFields {n : WithTop ℕ∞} (i : Fin 2) : ContDiff ℝ n (leftFields i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)

/-- The Lie bracket of the two fields is the constant field `(0, 0, 1)`. -/
theorem lieBracket_leftFields (p : ℝ × ℝ × ℝ) :
    lieBracket ℝ (leftFields 0) (leftFields 1) p = (0, 0, 1) := by
  have h0 : HasFDerivAt (leftFields 0) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) p :=
    hasFDerivAt_const _ _
  have h1 : HasFDerivAt (leftFields 1) ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
      ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) p :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst)
  rw [lieBracket, h0.fderiv, h1.fderiv]
  simp [leftFields]

theorem isBracketGenerating_leftFields : IsBracketGenerating leftFields univ := by
  intro p _
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = w.1 • leftFields 0 p + w.2.1 • leftFields 1 p +
      (w.2.2 - w.2.1 * p.1) • lieBracket ℝ (leftFields 0) (leftFields 1) p := by
    rw [lieBracket_leftFields]
    ext <;> simp [leftFields]
  have hd (i : Fin 2) : Differentiable ℝ (leftFields i) :=
    (contDiff_leftFields (n := 1) i).differentiable one_ne_zero
  rw [hw]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .of 1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, .bracket (.of 0) (.of 1)
      (hd 0).differentiableOn (hd 1).differentiableOn, rfl⟩))

/-- **The length of a velocity vector** `v` at the point `p`: it is finite if and only if
`v₃ = x v₂`, and then it is the length `√(v₁² + v₂²)` of the projection of `v` to the plane. -/
theorem controlNorm_leftFields_of_eq {p v : ℝ × ℝ × ℝ} (h : v.2.2 = p.1 * v.2.1) :
    controlNorm leftFields p v = ‖(⟨v.1, v.2.1⟩ : ℂ)‖ₑ := by
  have hu (u : EuclideanSpace ℝ (Fin 2)) (hu : ∑ i, u i • leftFields i p = v) :
      ‖u‖ₑ = ‖(⟨v.1, v.2.1⟩ : ℂ)‖ₑ := by
    have h1 : u 0 = v.1 := by simpa [Fin.sum_univ_two, leftFields] using congrArg Prod.fst hu
    have h2 : u 1 = v.2.1 := by
      simpa [Fin.sum_univ_two, leftFields] using congrArg (fun q => q.2.1) hu
    rw [← ofReal_norm, ← ofReal_norm, EuclideanSpace.norm_eq, Complex.norm_def,
      Complex.normSq_apply]
    simp [Fin.sum_univ_two, h1, h2, sq]
  have hv : ∑ i, (!₂[v.1, v.2.1] : EuclideanSpace ℝ (Fin 2)) i • leftFields i p = v := by
    ext <;> simp [Fin.sum_univ_two, leftFields, h, mul_comm]
  refine le_antisymm ((combinationNorm_le hv).trans_eq (hu _ hv)) ?_
  exact le_iInf₂ fun u h' => (hu u h').ge

theorem controlNorm_leftFields_of_ne {p v : ℝ × ℝ × ℝ} (h : v.2.2 ≠ p.1 * v.2.1) :
    controlNorm leftFields p v = ∞ := by
  by_contra hne
  obtain ⟨u, hu, -⟩ := exists_enorm_eq_combinationNorm hne
  refine h ?_
  have h2 : u 1 = v.2.1 := by
    simpa [Fin.sum_univ_two, leftFields] using congrArg (fun q => q.2.1) hu
  have h3 : u 1 * p.1 = v.2.2 := by
    simpa [Fin.sum_univ_two, leftFields] using congrArg (fun q => q.2.2) hu
  rw [← h3, h2, mul_comm]

/-! ### The group -/

/-- **The Heisenberg group**: `ℝ³` with the product
`(x, y, z) (x', y', z') = (x + x', y + y', z + z' + x y')`, that is, the group `TauCeti.Nil`. As a
metric space it carries the Carnot–Carathéodory distance of the fields `(1, 0, 0)` and
`(0, 1, x)`. -/
def Heis : Type := Nil

namespace Heis

noncomputable instance : Group Heis := inferInstanceAs (Group Nil)

/-- The identity from `TauCeti.Nil` to `Heis`. -/
noncomputable def ofNil : Nil ≃* Heis := MulEquiv.refl Nil

/-- The coordinates `(x, y, z)`. -/
noncomputable def coords : Heis ≃ ℝ × ℝ × ℝ := Nil.toProd

@[simp] theorem coords_ofNil (p : Nil) : coords (ofNil p) = Nil.toProd p := rfl

theorem coords_mul (p q : Heis) : coords (p * q) =
    ((coords p).1 + (coords q).1, (coords p).2.1 + (coords q).2.1,
      (coords p).2.2 + (coords q).2.2 + (coords p).1 * (coords q).2.1) := by
  have h (p q : Nil) : Nil.toProd (p * q) = ((Nil.toProd p).1 + (Nil.toProd q).1,
      (Nil.toProd p).2.1 + (Nil.toProd q).2.1,
      (Nil.toProd p).2.2 + (Nil.toProd q).2.2 + (Nil.toProd p).1 * (Nil.toProd q).2.1) := by
    ext <;> simp
  exact h p q

theorem coords_one : coords 1 = (0, 0, 0) := by
  have h : Nil.toProd 1 = (0, 0, 0) := by ext <;> simp
  exact h

theorem coords_inv (p : Heis) : coords p⁻¹ =
    (-(coords p).1, -(coords p).2.1, -(coords p).2.2 + (coords p).1 * (coords p).2.1) := by
  have h (p : Nil) : Nil.toProd p⁻¹ = (-(Nil.toProd p).1, -(Nil.toProd p).2.1,
      -(Nil.toProd p).2.2 + (Nil.toProd p).1 * (Nil.toProd p).2.1) := by
    ext <;> simp
  exact h p

/-- The projection `(x, y, z) ↦ x + i y` to the plane. -/
noncomputable def planar (p : Heis) : ℂ := ⟨(coords p).1, (coords p).2.1⟩

/-- The height `z - x y / 2`. -/
noncomputable def height (p : Heis) : ℝ := (coords p).2.2 - (coords p).1 * (coords p).2.1 / 2

/-- The point with the projection `w` and the height `h`. -/
noncomputable def mk (w : ℂ) (h : ℝ) : Heis := coords.symm (w.re, w.im, h + w.re * w.im / 2)

theorem coords_mk (w : ℂ) (h : ℝ) : coords (mk w h) = (w.re, w.im, h + w.re * w.im / 2) :=
  coords.apply_symm_apply _

@[simp] theorem planar_mk (w : ℂ) (h : ℝ) : planar (mk w h) = w := by simp [planar, coords_mk]

@[simp] theorem height_mk (w : ℂ) (h : ℝ) : height (mk w h) = h := by simp [height, coords_mk]

@[ext]
theorem ext {p q : Heis} (h1 : planar p = planar q) (h2 : height p = height q) : p = q := by
  have hx : (coords p).1 = (coords q).1 := congrArg Complex.re h1
  have hy : (coords p).2.1 = (coords q).2.1 := congrArg Complex.im h1
  refine coords.injective (Prod.ext hx (Prod.ext hy ?_))
  simp only [height, hx, hy] at h2
  linarith

@[simp] theorem mk_planar_height (p : Heis) : mk (planar p) (height p) = p := by ext1 <;> simp

@[simp] theorem planar_mul (p q : Heis) : planar (p * q) = planar p + planar q := by
  simp [planar, coords_mul, Complex.ext_iff]

theorem height_mul (p q : Heis) :
    height (p * q) = height p + height q + (conj (planar p) * planar q).im / 2 := by
  simp [planar, height, coords_mul]
  ring

@[simp] theorem planar_one : planar 1 = 0 := by simp [planar, coords_one, Complex.ext_iff]

@[simp] theorem height_one : height 1 = 0 := by simp [height, coords_one]

@[simp] theorem planar_inv (p : Heis) : planar p⁻¹ = -planar p := by
  simp [planar, coords_inv, Complex.ext_iff]

@[simp] theorem height_inv (p : Heis) : height p⁻¹ = -height p := by
  simp [height, coords_inv]
  ring

theorem planar_inv_mul (p q : Heis) : planar (p⁻¹ * q) = planar q - planar p := by
  simp [sub_eq_neg_add]

theorem height_inv_mul (p q : Heis) :
    height (p⁻¹ * q) = height q - height p - (conj (planar p) * planar q).im / 2 := by
  simp [height_mul]
  ring

/-- The sets of coordinates `(x, y, z)` and `(w, h)` determine each other. -/
theorem coords_eq (p : Heis) : coords p =
    ((planar p).re, (planar p).im, height p + (planar p).re * (planar p).im / 2) := by
  conv_lhs => rw [← mk_planar_height p]
  exact coords_mk _ _

/-! ### The distance -/

theorem isCompatible_leftFields : (controlStructure leftFields univ).IsCompatible :=
  isCompatible_controlStructure isOpen_univ fun i =>
    (contDiff_leftFields (n := 0) i).continuous.continuousOn

/-- The group as the space of the length structure of the fields. -/
noncomputable def toSpace : Heis ≃ (controlStructure leftFields univ).Space :=
  (coords.trans (Equiv.Set.univ _).symm).trans (controlStructure leftFields univ).toSpace

theorem controlDistance_leftFields_ne_top (p q : (univ : Set (ℝ × ℝ × ℝ))) :
    controlDistance leftFields univ p q ≠ ∞ :=
  controlDistance_ne_top isOpen_univ isPreconnected_univ
    (fun i => (contDiff_leftFields i).contDiffOn) isBracketGenerating_leftFields p q

/-- **The Carnot–Carathéodory distance** of the Heisenberg group. -/
noncomputable instance : MetricSpace Heis :=
  letI : EMetricSpace Heis := EMetricSpace.induced toSpace toSpace.injective
    (LengthStructure.emetricSpace isCompatible_leftFields)
  EMetricSpace.toMetricSpace fun p q =>
    controlDistance_leftFields_ne_top ⟨coords p, mem_univ _⟩ ⟨coords q, mem_univ _⟩

/-- The distance is the Carnot–Carathéodory distance of the fields `(1, 0, 0)` and `(0, 1, x)`. -/
theorem edist_eq_controlDistance (p q : Heis) : edist p q =
    controlDistance leftFields univ ⟨coords p, mem_univ _⟩ ⟨coords q, mem_univ _⟩ := rfl

/-- The distance as an infimum over the admissible paths in `ℝ³`. -/
theorem edist_lt_iff {p q : Heis} {r : ℝ≥0∞} : edist p q < r ↔ ∃ (γ : ℝ → ℝ × ℝ × ℝ) (a b : ℝ),
    IsPiecewiseC1 γ a b ∧ γ a = coords p ∧ γ b = coords q ∧
      ∫⁻ t in Ioc a b, controlNorm leftFields (γ t) (deriv γ t) < r := by
  rw [edist_eq_controlDistance]
  refine pathEDist_finslerOn_lt_iff.trans ?_
  simp only [mapsTo_univ, true_and]

theorem isometry_toSpace : Isometry toSpace := fun _ _ => rfl

/-- The group is isometric to the space of the length structure of the fields. -/
noncomputable def isometryEquivSpace : Heis ≃ᵢ (controlStructure leftFields univ).Space :=
  ⟨toSpace, isometry_toSpace⟩

/-- **The distance induces the usual topology of `ℝ³`** (theorem of Chow and Rashevsky). -/
noncomputable def coordsHomeomorph : Heis ≃ₜ ℝ × ℝ × ℝ :=
  isometryEquivSpace.toHomeomorph.trans <|
    (controlHomeomorph isOpen_univ (fun i => (contDiff_leftFields i).contDiffOn)
      isBracketGenerating_leftFields).symm.trans (Homeomorph.Set.univ _)

@[simp] theorem coordsHomeomorph_apply (p : Heis) : coordsHomeomorph p = coords p := rfl

theorem continuous_planar : Continuous planar := by
  have h := coordsHomeomorph.continuous
  have h1 : Continuous fun p : Heis => ((coordsHomeomorph p).1, (coordsHomeomorph p).2.1) :=
    (continuous_fst.comp h).prodMk ((continuous_fst.comp continuous_snd).comp h)
  exact Complex.equivRealProdCLM.symm.continuous.comp h1

theorem continuous_height : Continuous height := by
  have h := coordsHomeomorph.continuous
  have hx := continuous_fst.comp h
  have hy := (continuous_fst.comp continuous_snd).comp h
  have hz := (continuous_snd.comp continuous_snd).comp h
  exact hz.sub ((hx.mul hy).div_const 2)

/-- The coordinates `(w, h)` as a homeomorphism. -/
noncomputable def planarHomeomorph : Heis ≃ₜ ℂ × ℝ where
  toFun p := (planar p, height p)
  invFun q := mk q.1 q.2
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := continuous_planar.prodMk continuous_height
  continuous_invFun := by
    have h : Continuous fun q : ℂ × ℝ => (q.1.re, q.1.im, q.2 + q.1.re * q.1.im / 2) := by fun_prop
    exact coordsHomeomorph.symm.continuous.comp h

@[simp] theorem planarHomeomorph_apply (p : Heis) :
    planarHomeomorph p = (planar p, height p) := rfl

@[simp] theorem planarHomeomorph_symm_apply (q : ℂ × ℝ) :
    planarHomeomorph.symm q = mk q.1 q.2 := rfl

instance : LocallyCompactSpace Heis :=
  coordsHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : ConnectedSpace Heis :=
  coordsHomeomorph.symm.surjective.connectedSpace coordsHomeomorph.symm.continuous

/-! ### Isometries and dilations -/

/-- Affine changes of the coordinates and the distance: a map that multiplies the lengths of the
velocity vectors at most by `C` multiplies the distances at most by `C`. -/
theorem edist_le_mul_of_affine {f : Heis → Heis} (e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ)
    (v : ℝ × ℝ × ℝ) (hf : ∀ p, coords (f p) = e (coords p) + v) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hC0 : C ≠ 0)
    (h : ∀ p u, controlNorm leftFields (e p + v) (e u) ≤ C * controlNorm leftFields p u)
    (p q : Heis) : edist (f p) (f q) ≤ C * edist p q := by
  rw [mul_comm]
  refine (ENNReal.div_le_iff hC0 hC).1 (le_of_forall_gt fun r hr => ?_)
  obtain ⟨γ, a, b, hγ, h1, h2, h3⟩ := edist_lt_iff.1 hr
  rw [ENNReal.div_lt_iff (.inl hC0) (.inl hC)]
  have hγ' : IsPiecewiseC1 (fun t => e (γ t) + v) a b := by
    clear h1 h2 h3
    induction hγ with
    | of hab h => exact .of hab ((e.contDiff.comp_contDiffOn h).add contDiffOn_const)
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  refine edist_lt_iff.2 ⟨_, a, b, hγ', by rw [hf, h1], by rw [hf, h2], ?_⟩
  have h4 (t : ℝ) : deriv (fun t => e (γ t) + v) t = e (deriv γ t) := by
    rw [deriv_add_const, ← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
    exact DFunLike.congr_fun (e.comp_fderiv (f := γ) (x := t)) 1
  calc ∫⁻ t in Ioc a b, controlNorm leftFields (e (γ t) + v) (deriv (fun t => e (γ t) + v) t)
      ≤ ∫⁻ t in Ioc a b, C * controlNorm leftFields (γ t) (deriv γ t) :=
        lintegral_mono fun t => by rw [h4]; exact h _ _
    _ = C * ∫⁻ t in Ioc a b, controlNorm leftFields (γ t) (deriv γ t) :=
        lintegral_const_mul' _ _ hC
    _ < r * C := by
        rw [mul_comm]
        exact ENNReal.mul_lt_mul_left hC0 hC h3

/-- The linear part `(u₁, u₂, u₃) ↦ (t u₁, t u₂, t² u₃ + s u₂)` of the coordinate changes. -/
noncomputable def linearPart (t : ℝ) (ht : t ≠ 0) (s : ℝ) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => (t * u.1, t * u.2.1, t ^ 2 * u.2.2 + s * u.2.1)
      map_add' := fun u v => by ext <;> simp <;> ring
      map_smul' := fun k u => by ext <;> simp <;> ring
      invFun := fun u => (t⁻¹ * u.1, t⁻¹ * u.2.1, (t ^ 2)⁻¹ * (u.2.2 - s * (t⁻¹ * u.2.1)))
      left_inv := fun u => by ext <;> simp <;> field_simp; ring
      right_inv := fun u => by ext <;> simp <;> field_simp; simp }

@[simp] theorem linearPart_apply (t : ℝ) (ht : t ≠ 0) (s : ℝ) (u : ℝ × ℝ × ℝ) :
    linearPart t ht s u = (t * u.1, t * u.2.1, t ^ 2 * u.2.2 + s * u.2.1) := rfl

theorem controlNorm_linearPart_le {t : ℝ} (ht : t ≠ 0) (s : ℝ) (v p u : ℝ × ℝ × ℝ)
    (hv : v.1 * t = s) : controlNorm leftFields (linearPart t ht s p + v) (linearPart t ht s u) ≤
      ‖t‖ₑ * controlNorm leftFields p u := by
  by_cases h : u.2.2 = p.1 * u.2.1
  · rw [controlNorm_leftFields_of_eq h, controlNorm_leftFields_of_eq, ← eNorm_smul]
    · refine le_of_eq (congrArg _ ?_)
      simp [Complex.ext_iff]
    · simp only [linearPart_apply, Prod.fst_add, h, ← hv]
      ring
  · rw [controlNorm_leftFields_of_ne h, ENNReal.mul_top (by simpa using ht)]
    exact le_top

/-- **Left translations are isometries**: the Carnot–Carathéodory distance is left invariant. -/
instance instIsIsometricSMul : IsIsometricSMul Heis Heis where
  isometry_smul g := by
    have key (g p q : Heis) : edist (g * p) (g * q) ≤ edist p q := by
      have h := edist_le_mul_of_affine (f := (g * ·)) (linearPart 1 one_ne_zero (coords g).1)
        (coords g) (fun p => by rw [coords_mul]; ext <;> simp <;> ring) (C := 1) (by simp)
        (by simp) (fun p u => by
          simpa using controlNorm_linearPart_le one_ne_zero (coords g).1 (coords g) p u (by simp))
        p q
      simpa using h
    refine fun p q => le_antisymm (key g p q) ?_
    simpa using key g⁻¹ (g * p) (g * q)

theorem dist_mul_left (g p q : Heis) : dist (g * p) (g * q) = dist p q :=
  dist_smul g p q

/-- The distance of two points is the distance of `p⁻¹ q` from the identity. -/
theorem dist_eq_dist_one (p q : Heis) : dist p q = dist 1 (p⁻¹ * q) := by
  rw [← dist_mul_left p 1, mul_one, mul_inv_cancel_left]

theorem edist_eq_edist_one (p q : Heis) : edist p q = edist 1 (p⁻¹ * q) := by
  rw [edist_dist, edist_dist, dist_eq_dist_one]

theorem dist_one_mul_le (p q : Heis) : dist 1 (p * q) ≤ dist 1 p + dist 1 q := by
  refine (dist_triangle 1 p (p * q)).trans_eq ?_
  rw [dist_eq_dist_one p, inv_mul_cancel_left]

theorem dist_one_inv (p : Heis) : dist 1 p⁻¹ = dist 1 p := by
  rw [dist_comm, dist_eq_dist_one, inv_inv, mul_one]

/-- **The dilation** `(x, y, z) ↦ (t x, t y, t² z)`, a homomorphism of the group. -/
noncomputable def dilation (t : ℝ) : Heis →* Heis where
  toFun p := mk (t • planar p) (t ^ 2 * height p)
  map_one' := by ext1 <;> simp
  map_mul' p q := by
    ext1
    · simp
    · rw [height_mk, height_mul, height_mul, height_mk, height_mk, planar_mk, planar_mk]
      simp
      ring

@[simp] theorem planar_dilation (t : ℝ) (p : Heis) : planar (dilation t p) = t • planar p :=
  planar_mk _ _

@[simp] theorem height_dilation (t : ℝ) (p : Heis) : height (dilation t p) = t ^ 2 * height p :=
  height_mk _ _

theorem coords_dilation (t : ℝ) (p : Heis) : coords (dilation t p) =
    (t * (coords p).1, t * (coords p).2.1, t ^ 2 * (coords p).2.2) := by
  rw [coords_eq (dilation t p), coords_eq p]
  ext <;> simp
  ring

@[simp] theorem dilation_one (p : Heis) : dilation 1 p = p := by ext1 <;> simp

theorem dilation_dilation (s t : ℝ) (p : Heis) :
    dilation s (dilation t p) = dilation (s * t) p := by
  ext1
  · simp [mul_assoc]
  · simp
    ring

@[simp] theorem dilation_zero (p : Heis) : dilation 0 p = 1 := by ext1 <;> simp

/-- **Dilations multiply the distance by `|t|`.** -/
theorem edist_dilation (t : ℝ) (p q : Heis) :
    edist (dilation t p) (dilation t q) = ‖t‖ₑ * edist p q := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have key (t : ℝ) (ht : t ≠ 0) (p q : Heis) :
      edist (dilation t p) (dilation t q) ≤ ‖t‖ₑ * edist p q :=
    edist_le_mul_of_affine (linearPart t ht 0) 0
      (fun p => by rw [coords_dilation]; ext <;> simp) (by simp) (by simpa using ht)
      (fun p u => controlNorm_linearPart_le ht 0 0 p u (by simp)) p q
  refine le_antisymm (key t ht p q) ?_
  have h := key t⁻¹ (inv_ne_zero ht) (dilation t p) (dilation t q)
  rw [dilation_dilation, dilation_dilation, inv_mul_cancel₀ ht, dilation_one, dilation_one] at h
  calc ‖t‖ₑ * edist p q ≤ ‖t‖ₑ * (‖t⁻¹‖ₑ * edist (dilation t p) (dilation t q)) := by gcongr
    _ = edist (dilation t p) (dilation t q) := by
      rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ ht]
      simp

theorem dist_dilation (t : ℝ) (p q : Heis) :
    dist (dilation t p) (dilation t q) = |t| * dist p q := by
  rw [dist_edist, edist_dilation, ENNReal.toReal_mul, ← dist_edist]
  simp

theorem dist_one_dilation (t : ℝ) (p : Heis) : dist 1 (dilation t p) = |t| * dist 1 p := by
  rw [← dist_dilation, map_one]

/-- **The reflection** `(x, y, z) ↦ (x, -y, -z)`, an automorphism of the group. In the coordinates
`(w, h)` it is `(w, h) ↦ (w̄, -h)`. -/
noncomputable def reflection : Heis →* Heis where
  toFun p := mk (conj (planar p)) (-height p)
  map_one' := by ext1 <;> simp
  map_mul' p q := by
    ext1
    · simp
    · rw [height_mk, height_mul, height_mul, height_mk, height_mk, planar_mk, planar_mk]
      simp
      ring

@[simp] theorem planar_reflection (p : Heis) : planar (reflection p) = conj (planar p) :=
  planar_mk _ _

@[simp] theorem height_reflection (p : Heis) : height (reflection p) = -height p := height_mk _ _

@[simp] theorem reflection_reflection (p : Heis) : reflection (reflection p) = p := by
  ext1 <;> simp

/-- The reflection is an isometry. -/
theorem isometry_reflection : Isometry reflection := by
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))
  have he (u : ℝ × ℝ × ℝ) : e u = (u.1, -u.2.1, -u.2.2) := rfl
  have key (p q : Heis) : edist (reflection p) (reflection q) ≤ edist p q := by
    have h := edist_le_mul_of_affine (f := reflection) e 0
      (fun p => by rw [coords_eq (reflection p), coords_eq p, he]; ext <;> simp; ring) (C := 1)
      (by simp) (by simp) (fun p u => by
        rw [one_mul, add_zero, he, he]
        by_cases h : u.2.2 = p.1 * u.2.1
        · rw [controlNorm_leftFields_of_eq h, controlNorm_leftFields_of_eq (by simp [h])]
          refine le_of_eq ?_
          rw [← ofReal_norm, ← ofReal_norm]
          exact congrArg ENNReal.ofReal (Complex.norm_conj ⟨u.1, u.2.1⟩)
        · rw [controlNorm_leftFields_of_ne h]
          exact le_top) p q
    simpa using h
  refine fun p q => le_antisymm (key p q) ?_
  simpa using key (reflection p) (reflection q)

theorem dist_one_reflection (p : Heis) : dist 1 (reflection p) = dist 1 p := by
  rw [← isometry_reflection.dist_eq 1 p, map_one]

end Heis

end TopComb.HeisenbergGroup
