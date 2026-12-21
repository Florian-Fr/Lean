module

public import TopComb.Homotopy.Freudenthal.Product
public import TopComb.MW.R2.Freudenthal

@[expose] public section

/-!
# Step B of Weber's theorem: Prop. 5, suspension in a sphere complement (W6)

Weber's Prop. 5 ([We67, §4]): let `Sⁱ ⊆ Sᵏ`,
`k − i ≥ 3`, and `f : Sʲ → Sᵏ − Sⁱ` with class `α ∈ πⱼ(Sᵏ⁻ⁱ⁻¹)`; the suspension
`g : Sʲ⁺¹ → Sᵏ⁺¹ − Sⁱ` of `f` has class `β = Eα`. In Lemma 6 it is used `r` times (the join with
`f₁(∂σʳ) ≅ Sʳ⁻¹`), together with the Freudenthal suspension theorem in the stable range.

**The model.** `Sᵏ` is the unit sphere of `U × W` (sup norm, `dim U = i + 1`, `dim W = k − i`) and
`Sⁱ` its intersection with `U × 0`; `SphCompl U W` is `Sᵏ − Sⁱ`. The identification
`Sᵏ − Sⁱ ≃ Sᵏ⁻ⁱ⁻¹` is the normal part `y ↦ y.2 ∈ W − 0`, a homotopy equivalence
(`homotopic_iff_normal`). The `r`-fold suspension of `f : S(V) → Sᵏ − Sⁱ` is the radial extension
of `f` joined with the new coordinates: `suspCompl r f (x, v) = (f̃(v).1, (−x, f̃(v).2))` on the
unit sphere of `ℝʳ × V`, where `f̃(v) = ‖v‖ f(v/‖v‖)`; it maps into the complement of the same
`Sⁱ` in the sphere of `U × (ℝʳ × W)` and is `f` on the equator `x = 0`.

## Main results

* `normal_suspCompl` (**Prop. 5**): the normal part of `suspCompl r f` is the product suspension
  `FrProd.prodMap r h` of the normal part `h` of `f̃`, whose class is the `r`-fold suspension of the
  class of `f` (`TopComb.FrProd.homotopic_comparison`).
* `homotopic_suspCompl`: the suspension respects homotopy in the complement.
* `homotopic_of_homotopic_suspCompl` (Freudenthal injectivity, `j ≤ 2b − 2`) and
  `exists_homotopic_suspCompl` (Freudenthal surjectivity, `j ≤ 2b − 1`), for `dim V = j + 1`,
  `dim W = b + 1`, `b ≥ 2`: in the stable range the `r`-fold suspension is a bijection of the
  homotopy classes of maps into the complements. For Weber's use (`j = p − r − 1`,
  `b = m − q − 1`) the condition `j ≤ 2b − 1` is `p + 2q + 2 ≤ 2m + r`.
* `weberProp5_rel` (the form used in Lemma 6, rel boundary, in the cube model
  `[-1,1]ʲ → ℝᵘ × (ℝᶜ − 0)`): a map `Θ` of `[-1,1]ʳ × [-1,1]ʲ` into the complement of `ℝᵘ × 0`
  that is the `r`-fold suspension `suspCube r h` on the boundary sphere agrees, along the
  straight-line boundary homotopy, with `suspCube r h₁` for some `h₁ = h` on `∂[-1,1]ʲ`
  (`c ≥ 3`, `j + 3 ≤ 2c`; from `TopComb.MW.R2.frOntoProdStmt`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, Prop. 5 and Lemma 6.
-/

noncomputable section

open Metric Set ContinuousMap Module Filter Topology TopComb.FrProd
open scoped unitInterval

namespace TopComb.HW

variable {U W V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The complement of `Sⁱ` in `Sᵏ` and its normal part -/

/-- The model of `Sᵏ − Sⁱ`: the unit sphere of `U × W` (sup norm) minus `U × 0`. -/
def SphCompl (U W : Type) [NormedAddCommGroup U] [NormedAddCommGroup W] : Set (U × W) :=
  sphere 0 1 ∩ {y | y.2 ≠ 0}

omit [NormedSpace ℝ U] [NormedSpace ℝ W] in
theorem mem_sphCompl {y : U × W} : y ∈ SphCompl U W ↔ ‖y‖ = 1 ∧ y.2 ≠ 0 := by
  simp [SphCompl]

/-- The normal part `Sᵏ − Sⁱ → W − 0`. -/
def normalPart : C(SphCompl U W, Punct W) where
  toFun y := ⟨(y : U × W).2, (mem_sphCompl.1 y.2).2⟩
  continuous_toFun := by fun_prop

/-- The normalization of a point of `U × W` off `U × 0`. -/
def unitize (y : U × W) : U × W := ‖y‖⁻¹ • y

omit [NormedSpace ℝ U] [NormedSpace ℝ W] in
theorem norm_ne_zero_of_snd {y : U × W} (hy : y.2 ≠ 0) : ‖y‖ ≠ 0 :=
  norm_ne_zero_iff.2 fun h => hy (by rw [h]; rfl)

theorem unitize_mem {y : U × W} (hy : y.2 ≠ 0) : unitize y ∈ SphCompl U W := by
  have hn := norm_ne_zero_of_snd hy
  refine mem_sphCompl.2 ⟨?_, ?_⟩
  · rw [unitize, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · change ‖y‖⁻¹ • y.2 ≠ 0
    exact smul_ne_zero (inv_ne_zero hn) hy

/-- The inclusion `W − 0 → Sᵏ − Sⁱ`, `w ↦ (0, w / ‖w‖)`. -/
def normalIncl : C(Punct W, SphCompl U W) where
  toFun w := ⟨unitize ((0 : U), (w : W)), unitize_mem (coe_ne_zero w)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ w : Punct W, ‖((0 : U), (w : W))‖ ≠ 0 := fun w =>
      norm_ne_zero_of_snd (coe_ne_zero w)
    exact ((continuous_norm.comp (by fun_prop)).inv₀ h).smul (by fun_prop)

omit [NormedSpace ℝ U] [NormedSpace ℝ W] in
theorem norm_zero_prod (w : W) : ‖((0 : U), w)‖ = ‖w‖ := by
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]

/-- `normalPart ∘ normalIncl` is homotopic to the identity of `W − 0`. -/
theorem normalPart_comp_normalIncl :
    ((normalPart (U := U)).comp (normalIncl (U := U) (W := W))).Homotopic (ContinuousMap.id _) := by
  refine (homotopic_of_pos (ContinuousMap.id _) _ (fun w => ‖((0 : U), (w : W))‖⁻¹)
    (fun w => inv_pos.2 (norm_pos_iff.2 fun h => coe_ne_zero w (by
      have := congrArg Prod.snd h; simpa using this))) fun w => rfl).symm

/-- `normalIncl ∘ normalPart` is homotopic to the identity of `Sᵏ − Sⁱ`. -/
theorem normalIncl_comp_normalPart :
    ((normalIncl (U := U) (W := W)).comp (normalPart (U := U))).Homotopic
      (ContinuousMap.id _) := by
  -- the straight line from `(0, w / ‖w‖)` to `(u, w)`, renormalized
  let seg : I × SphCompl U W → U × W := fun p =>
    (1 - (p.1 : ℝ)) • unitize ((0 : U), ((p.2 : U × W).2)) + (p.1 : ℝ) • (p.2 : U × W)
  have hseg2 : ∀ p : I × SphCompl U W, (seg p).2 ≠ 0 := by
    rintro ⟨s, y⟩
    obtain ⟨hy1, hy2⟩ := mem_sphCompl.1 y.2
    have hn : ‖((0 : U), (y : U × W).2)‖ = ‖(y : U × W).2‖ := norm_zero_prod _
    have hpos : 0 < ‖(y : U × W).2‖ := norm_pos_iff.2 hy2
    change (1 - (s : ℝ)) • (‖((0 : U), (y : U × W).2)‖⁻¹ • (y : U × W).2) +
      (s : ℝ) • (y : U × W).2 ≠ 0
    rw [hn, smul_smul, ← add_smul]
    have : 0 < (1 - (s : ℝ)) * ‖(y : U × W).2‖⁻¹ + s := by
      rcases eq_or_lt_of_le s.2.1 with h0 | h0
      · rw [← h0]; simp [hpos]
      · nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) (inv_pos.2 hpos).le]
    exact smul_ne_zero this.ne' hy2
  have hcont : Continuous seg := by
    have h : ∀ y : SphCompl U W, ‖((0 : U), (y : U × W).2)‖ ≠ 0 := fun y =>
      norm_ne_zero_of_snd (mem_sphCompl.1 y.2).2
    have hu : Continuous fun y : SphCompl U W => unitize ((0 : U), (y : U × W).2) :=
      ((continuous_norm.comp (by fun_prop)).inv₀ h).smul (by fun_prop)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hu.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  have hc : Continuous fun p => (⟨unitize (seg p), unitize_mem (hseg2 p)⟩ : SphCompl U W) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_norm.comp hcont).inv₀ fun p => norm_ne_zero_of_snd (hseg2 p)).smul hcont
  refine ⟨⟨⟨fun p => ⟨unitize (seg p), unitize_mem (hseg2 p)⟩, hc⟩, fun y => ?_, fun y => ?_⟩⟩
  · ext1
    change unitize (seg (0, y)) = unitize ((0 : U), (y : U × W).2)
    have h1 : seg (0, y) = unitize ((0 : U), (y : U × W).2) := by simp [seg]
    rw [h1]
    have hn : ‖unitize ((0 : U), (y : U × W).2)‖ = 1 :=
      (mem_sphCompl.1 (unitize_mem (y := ((0 : U), (y : U × W).2)) (mem_sphCompl.1 y.2).2)).1
    rw [unitize, hn, inv_one, one_smul]
  · ext1
    change unitize (seg (1, y)) = (y : U × W)
    have h1 : seg (1, y) = (y : U × W) := by simp [seg]
    rw [h1, unitize, (mem_sphCompl.1 y.2).1, inv_one, one_smul]

/-- **Maps into `Sᵏ − Sⁱ` are homotopic iff their normal parts are** (the normal part is a homotopy
equivalence `Sᵏ − Sⁱ ≃ W − 0`). -/
theorem homotopic_iff_normal {X : Type*} [TopologicalSpace X] {f g : C(X, SphCompl U W)} :
    f.Homotopic g ↔ ((normalPart (U := U)).comp f).Homotopic ((normalPart (U := U)).comp g) := by
  refine ⟨fun h => (Homotopic.refl _).comp h, fun h => ?_⟩
  have h' := (Homotopic.refl (normalIncl (U := U) (W := W))).comp h
  rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc] at h'
  have hf := (normalIncl_comp_normalPart (U := U) (W := W)).comp (Homotopic.refl f)
  have hg := (normalIncl_comp_normalPart (U := U) (W := W)).comp (Homotopic.refl g)
  rw [ContinuousMap.id_comp] at hf hg
  exact hf.symm.trans (h'.trans hg)

/-! ### The radial extension and the suspension -/

/-- The radial extension `v ↦ ‖v‖ f(v / ‖v‖)` (`0 ↦ 0`) of a map on the unit sphere. -/
def radE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V → F) (v : V) : F :=
  ‖v‖ • f (‖v‖⁻¹ • v)

theorem inv_norm_smul_mem_sphere {v : V} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem radE_of_mem_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V → F)
    {v : V} (hv : v ∈ sphere (0 : V) 1) : radE f v = f v := by
  rw [radE, mem_sphere_zero_iff_norm.1 hv, inv_one, one_smul, one_smul]

theorem norm_radE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F}
    (hf : ∀ v ∈ sphere (0 : V) 1, ‖f v‖ = 1) (v : V) : ‖radE f v‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radE]
  · rw [radE, norm_smul, norm_norm, hf _ (inv_norm_smul_mem_sphere hv), mul_one]

theorem continuous_radE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F}
    (hf : ∀ v ∈ sphere (0 : V) 1, ‖f v‖ = 1) (hfc : ContinuousOn f (sphere 0 1)) :
    Continuous (radE f) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, show radE f 0 = 0 by simp [radE], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radE hf]
    exact tendsto_norm_zero
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hN : ContinuousAt (fun w : V => ‖w‖⁻¹ • w) v :=
      (continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id
    have hS : ∀ᶠ w in 𝓝 v, ‖w‖⁻¹ • w ∈ sphere (0 : V) 1 := by
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      exact inv_norm_smul_mem_sphere hw
    have hgN : Tendsto (fun w : V => f (‖w‖⁻¹ • w)) (𝓝 v) (𝓝 (f (‖v‖⁻¹ • v))) :=
      (hfc _ (inv_norm_smul_mem_sphere hv)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hN, hS⟩)
    exact continuous_norm.continuousAt.smul hgN

/-- **The `r`-fold suspension in the complement** of `f : S(V) → Sᵏ − Sⁱ`:
`(x, v) ↦ (f̃(v).1, (−x, f̃(v).2))`, a map of the unit sphere of `ℝʳ × V` into the complement of
`Sⁱ = S(U) × 0` in the unit sphere of `U × (ℝʳ × W)`. -/
def suspCompl (r : ℕ) (f : V → U × W) (z : (Fin r → ℝ) × V) : U × ((Fin r → ℝ) × W) :=
  ((radE f z.2).1, (-z.1, (radE f z.2).2))

/-- The suspension is `f` on the equator. -/
theorem suspCompl_equator (r : ℕ) (f : V → U × W) {v : V} (hv : v ∈ sphere (0 : V) 1) :
    suspCompl r f (0, v) = ((f v).1, (0, (f v).2)) := by
  simp [suspCompl, radE_of_mem_sphere f hv]

/-- Hypotheses on `f : S(V) → Sᵏ − Sⁱ`: continuous on the sphere, into the complement. -/
structure IsComplMap (f : V → U × W) : Prop where
  cont : ContinuousOn f (sphere 0 1)
  mem : MapsTo f (sphere 0 1) (SphCompl U W)

omit [NormedSpace ℝ U] [NormedSpace ℝ W] [NormedSpace ℝ V] in
theorem IsComplMap.norm_eq {f : V → U × W} (hf : IsComplMap f) :
    ∀ v ∈ sphere (0 : V) 1, ‖f v‖ = 1 := fun _ hv => (mem_sphCompl.1 (hf.mem hv)).1

theorem IsComplMap.continuous_radE {f : V → U × W} (hf : IsComplMap f) : Continuous (radE f) :=
  HW.continuous_radE hf.norm_eq hf.cont

theorem continuous_suspCompl (r : ℕ) {f : V → U × W} (hf : IsComplMap f) :
    Continuous (suspCompl r f) := by
  have h := hf.continuous_radE
  unfold suspCompl
  fun_prop

theorem suspCompl_mem (r : ℕ) {f : V → U × W} (hf : IsComplMap f) :
    MapsTo (suspCompl r f) (sphere 0 1) (SphCompl U ((Fin r → ℝ) × W)) := by
  intro z hz
  rw [mem_sphere_zero_iff_norm, Prod.norm_def] at hz
  have hnorm : ‖radE f z.2‖ = ‖z.2‖ := norm_radE hf.norm_eq z.2
  refine mem_sphCompl.2 ⟨?_, ?_⟩
  · rw [suspCompl, Prod.norm_mk, Prod.norm_mk, norm_neg]
    have h1 : max ‖(radE f z.2).1‖ ‖(radE f z.2).2‖ = ‖z.2‖ := by
      rw [← Prod.norm_def, hnorm]
    rw [← hz, ← h1]
    simp only [max_comm, max_assoc]
  · intro h0
    have h1 : -z.1 = 0 := congrArg Prod.fst h0
    have hz1 : z.1 = 0 := neg_eq_zero.1 h1
    have hz2 : z.2 ∈ sphere (0 : V) 1 := by
      rw [hz1, norm_zero] at hz
      rw [mem_sphere_zero_iff_norm]
      rcases max_choice 0 ‖z.2‖ with h | h <;> rw [h] at hz
      · exact absurd hz zero_ne_one
      · exact hz
    have h2 : (radE f z.2).2 = 0 := congrArg Prod.snd h0
    rw [radE_of_mem_sphere f hz2] at h2
    exact (mem_sphCompl.1 (hf.mem hz2)).2 h2

/-- `f` as a map of the unit sphere into `Sᵏ − Sⁱ`. -/
def complMap {f : V → U × W} (hf : IsComplMap f) : C(sphere (0 : V) 1, SphCompl U W) where
  toFun v := ⟨f v, hf.mem v.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((hf.cont.mono subset_rfl).comp_continuous continuous_subtype_val fun v => v.2) _

theorem IsComplMap.suspCompl (r : ℕ) {f : V → U × W} (hf : IsComplMap f) :
    IsComplMap (HW.suspCompl r f) :=
  ⟨(continuous_suspCompl r hf).continuousOn, suspCompl_mem r hf⟩

/-- The normal part of the radial extension, an admissible map `V → W`. -/
def normalRad (f : V → U × W) (v : V) : W := (radE f v).2

theorem IsComplMap.adm {f : V → U × W} (hf : IsComplMap f) : Adm (normalRad f) where
  cont := (continuous_snd.comp hf.continuous_radE).continuousOn
  ne_zero v hv := by
    change (radE f v).2 ≠ 0
    rw [radE_of_mem_sphere f hv]
    exact (mem_sphCompl.1 (hf.mem hv)).2

/-- The normal class of `f` is that of `normalRad f`. -/
theorem normal_complMap {f : V → U × W} (hf : IsComplMap f) :
    (normalPart (U := U)).comp (complMap hf) = bd (normalRad f) hf.adm := by
  ext v
  change (f v).2 = (radE f v).2
  rw [radE_of_mem_sphere f v.2]

/-- **Weber's Prop. 5** (for the `r`-fold suspension): the normal part of the suspension of
`f : S(V) → Sᵏ − Sⁱ` in the complement of `Sⁱ` is the product suspension `prodMap r` of the
normal part of `f`. So its class is the `r`-fold suspension of the class of `f`
(`TopComb.FrProd.homotopic_comparison`: the product suspension is the radial suspension, whose
classes are those of the suspension homomorphism `E`). -/
theorem normal_suspCompl (r : ℕ) {f : V → U × W} (hf : IsComplMap f) :
    (normalPart (U := U)).comp (complMap (hf.suspCompl r)) =
      bd (prodMap r (normalRad f)) (hf.adm.prodMap r) :=
  ContinuousMap.ext fun _ => Subtype.ext rfl

/-- The suspension respects homotopy in the complement. -/
theorem homotopic_suspCompl [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {a b : ℕ}
    (hV : finrank ℝ V = a + 1) (hW : finrank ℝ W = b + 1) (r : ℕ) {f f' : V → U × W}
    (hf : IsComplMap f) (hf' : IsComplMap f') (H : (complMap hf).Homotopic (complMap hf')) :
    (complMap (hf.suspCompl r)).Homotopic (complMap (hf'.suspCompl r)) := by
  rw [homotopic_iff_normal, normal_suspCompl r hf, normal_suspCompl r hf']
  rw [homotopic_iff_normal, normal_complMap hf, normal_complMap hf'] at H
  exact homotopic_prodMap hV hW r hf.adm hf'.adm H

/-- **Freudenthal injectivity in the complement**: for `dim V = j + 1`, `dim W = b + 1`, `b ≥ 2`,
`j ≤ 2b − 2`, if the `r`-fold suspensions of `f, f' : S(V) → Sᵏ − Sⁱ` are homotopic in the
complement, then so are `f` and `f'`. -/
theorem homotopic_of_homotopic_suspCompl [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {a b : ℕ} (hV : finrank ℝ V = a + 1 + 1) (hW : finrank ℝ W = b + 1) (hb : 2 ≤ b)
    (hab : a + 1 ≤ 2 * b - 2) (r : ℕ) {f f' : V → U × W} (hf : IsComplMap f)
    (hf' : IsComplMap f')
    (H : (complMap (hf.suspCompl r)).Homotopic (complMap (hf'.suspCompl r))) :
    (complMap hf).Homotopic (complMap hf') := by
  rw [homotopic_iff_normal, normal_suspCompl r hf, normal_suspCompl r hf'] at H
  rw [homotopic_iff_normal, normal_complMap hf, normal_complMap hf']
  exact homotopic_of_homotopic_prodMap hV hW hb hab r hf.adm hf'.adm H

/-- A point of `W − 0` as a map into `Sᵏ − Sⁱ`: `w ↦ (0, w / ‖w‖)`. -/
def inclFn (h : V → W) (v : V) : U × W := unitize ((0 : U), h v)

omit [NormedSpace ℝ V] in
theorem isComplMap_inclFn {h : V → W} (hh : Adm h) : IsComplMap (U := U) (inclFn h) := by
  refine ⟨?_, fun v hv => unitize_mem (hh.ne_zero v hv)⟩
  have hc : ContinuousOn (fun v => ((0 : U), h v)) (sphere (0 : V) 1) :=
    continuousOn_const.prodMk (hh.cont.mono sphere_subset_closedBall)
  exact ((continuous_norm.comp_continuousOn hc).inv₀ fun v hv =>
    norm_ne_zero_of_snd (hh.ne_zero v hv)).smul hc

/-- **Freudenthal surjectivity in the complement**: for `dim V = j + 1`, `dim W = b + 1`, `b ≥ 2`,
`j ≤ 2b − 1`, every map of the unit sphere of `ℝʳ × V` into the complement of `Sⁱ` in the unit
sphere of `U × (ℝʳ × W)` is homotopic, in that complement, to the `r`-fold suspension of a map
`S(V) → Sᵏ − Sⁱ`. -/
theorem exists_homotopic_suspCompl [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {a b : ℕ}
    (hV : finrank ℝ V = a + 1 + 1) (hW : finrank ℝ W = b + 1) (hb : 2 ≤ b)
    (hab : a + 1 ≤ 2 * b - 1) (r : ℕ)
    (F : C(sphere (0 : (Fin r → ℝ) × V) 1, SphCompl U ((Fin r → ℝ) × W))) :
    ∃ (f : V → U × W) (hf : IsComplMap f), (complMap (hf.suspCompl r)).Homotopic F := by
  obtain ⟨h, hh, H⟩ := exists_homotopic_prodMap hV hW hb hab r ((normalPart (U := U)).comp F)
  have hf := isComplMap_inclFn (U := U) hh
  refine ⟨inclFn h, hf, ?_⟩
  rw [homotopic_iff_normal, normal_suspCompl r hf]
  refine Homotopic.trans ?_ H
  refine homotopic_prodMap (a := a + 1) hV hW r hf.adm hh ?_
  refine (homotopic_of_pos (bd h hh) _ (fun v => ‖((0 : U), h v)‖⁻¹)
    (fun v => inv_pos.2 (norm_pos_iff.2 fun h0 => hh.ne_zero v v.2 (by
      have := congrArg Prod.snd h0; simpa using this))) fun v => ?_).symm
  change (radE (inclFn (U := U) h) v).2 = ‖((0 : U), h v)‖⁻¹ • h v
  rw [radE_of_mem_sphere _ v.2]
  rfl

/-! ### The relative form in the cube model (Lemma 6) -/

/-- The `r`-fold suspension of a map of cubes into `ℝᵘ × ℝᶜ`, the new coordinates joined to the
normal side `ℝᶜ`. -/
def suspCube (r : ℕ) {j u c : ℕ} (h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ))
    (z : (Fin r → ℝ) × (Fin j → ℝ)) : (Fin u → ℝ) × ((Fin r → ℝ) × (Fin c → ℝ)) :=
  ((h z.2).1, (-z.1, (h z.2).2))

/-- **Prop. 5 with Freudenthal, rel boundary** (the form used in Weber's Lemma 6). Let
`h : [-1,1]ʲ → ℝᵘ × ℝᶜ` miss `ℝᵘ × 0`, and let `Θ` map `[-1,1]ʳ × [-1,1]ʲ` into the complement of
`ℝᵘ × 0` in `ℝᵘ × (ℝʳ × ℝᶜ)`, equal to the `r`-fold suspension of `h` on the boundary sphere. For
`c ≥ 3` and `j + 3 ≤ 2c` (the stable range) there is `h₁` missing `ℝᵘ × 0`, equal to `h` on
`∂[-1,1]ʲ`, such that `Θ` and the suspension of `h₁` are homotopic in the complement, with the
straight-line homotopy from `h` to `h₁`, suspended, on the boundary sphere. -/
theorem weberProp5_rel (r j u c : ℕ) (hc : 3 ≤ c) (hj : j + 3 ≤ 2 * c)
    (h : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ)) (hcont : ContinuousOn h (MW.R2.Cube j))
    (hN : ∀ s ∈ MW.R2.Cube j, (h s).2 ≠ 0)
    (Θ : (Fin r → ℝ) × (Fin j → ℝ) → (Fin u → ℝ) × ((Fin r → ℝ) × (Fin c → ℝ)))
    (hΘc : ContinuousOn Θ (closedBall 0 1))
    (hΘN : ∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, (Θ z).2 ≠ 0)
    (hΘe : EqOn Θ (suspCube r h) (sphere 0 1)) :
    ∃ h₁ : (Fin j → ℝ) → (Fin u → ℝ) × (Fin c → ℝ), ContinuousOn h₁ (MW.R2.Cube j) ∧
      (∀ s ∈ MW.R2.Cube j, (h₁ s).2 ≠ 0) ∧ EqOn h₁ h (MW.R2.CubeBd j) ∧
      MW.R2.AgreeAlong {y | y.2 ≠ 0} Θ (suspCube r h₁)
        (fun t => suspCube r (fun s => (1 - t) • h s + t • h₁ s)) := by
  have hNc : ContinuousOn (fun s => (h s).2) (MW.R2.Cube j) :=
    continuous_snd.comp_continuousOn hcont
  have hΘNc : ContinuousOn (fun z => (Θ z).2) (closedBall 0 1) :=
    continuous_snd.comp_continuousOn hΘc
  obtain ⟨h₁N, h₁c, h₁m, h₁e, G, hGc, hGm, hG0, hG1, hGb⟩ :=
    MW.R2.frOntoProdStmt r j c hc hj (fun s => (h s).2) hNc (fun s hs => hN s hs)
      (fun z => (Θ z).2) hΘNc (fun z hz => hΘN z hz) fun z hz => by
        change (Θ z).2 = (-z.1, (h z.2).2)
        rw [hΘe hz]; rfl
  have hsnd : ∀ z ∈ closedBall (0 : (Fin r → ℝ) × (Fin j → ℝ)) 1, z.2 ∈ MW.R2.Cube j :=
    fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      exact (norm_snd_le z).trans hz
  refine ⟨fun s => ((h s).1, h₁N s), (continuous_fst.comp_continuousOn hcont).prodMk h₁c,
    fun s hs => h₁m hs, fun s hs => ?_, ?_⟩
  · change ((h s).1, h₁N s) = h s
    rw [h₁e hs]
  refine ⟨fun t z => ((1 - t) • (Θ z).1 + t • (h z.2).1, G t z), ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.prodMk ?_ hGc
    have h1 : ContinuousOn (fun p : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) => (Θ p.2).1)
        (Icc 0 1 ×ˢ closedBall 0 1) :=
      (continuous_fst.comp_continuousOn hΘc).comp continuous_snd.continuousOn
        fun p hp => hp.2
    have h2 : ContinuousOn (fun p : ℝ × ((Fin r → ℝ) × (Fin j → ℝ)) => (h p.2.2).1)
        (Icc 0 1 ×ˢ closedBall 0 1) :=
      (continuous_fst.comp_continuousOn hcont).comp
        (continuous_snd.comp continuous_snd).continuousOn
        fun p hp => hsnd _ hp.2
    exact ((continuousOn_const.sub continuousOn_fst).smul h1).add (continuousOn_fst.smul h2)
  · intro t ht z hz
    exact hGm t ht hz
  · intro z hz
    change ((1 - 0) • (Θ z).1 + (0 : ℝ) • (h z.2).1, G 0 z) = Θ z
    rw [hG0 hz]
    simp
  · intro z hz
    change ((1 - 1) • (Θ z).1 + (1 : ℝ) • (h z.2).1, G 1 z) = ((h z.2).1, (-z.1, h₁N z.2))
    rw [hG1 hz]
    simp [MW.R2.prodMap]
  · intro t ht z hz
    have hΘz : (Θ z).1 = (h z.2).1 := by rw [hΘe hz]; rfl
    change ((1 - t) • (Θ z).1 + t • (h z.2).1, G t z) =
      (((1 - t) • h z.2 + t • ((h z.2).1, h₁N z.2)).1,
        (-z.1, ((1 - t) • h z.2 + t • ((h z.2).1, h₁N z.2)).2))
    rw [hGb t ht hz, hΘz]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, MW.R2.prodMap]

end TopComb.HW
