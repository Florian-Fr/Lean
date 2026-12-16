module

public import TopComb.ProjectiveConf.CircleBundle
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion

@[expose] public section

/-!
# The height of the circle bundle

Continues `ProjectiveConf/CircleBundle.lean`. With `t ∈ H¹(P̂)` the class of the circle bundle
`Ŝ → P̂ = P(ε ⊕ ℓ₁ ⊗ ℓ₂)`, `π : P̂ → Fl n` and `x = x₁ + x₂` restricted to `Fl n`:

* `ProjectiveConf.mono_tClass_succ`: `t^{m+1} = π^* x^m ⌣ t`, from `t ⌣ (t + π^* x) = 0`
  (`Height.prod_zero_of_cover` for the cover of `P̂` by `{α ≠ 0}` and `{X ≠ 0}`).
* `ProjectiveConf.exists_pull_UQ`: `{α ≠ 0}` retracts onto the section `(z, 1, 0)` up to homotopy,
  so its cohomology comes from `P̂`.
* The line bundle `ℓ₁ ⊗ ℓ₂ → Fl n` (`ProjectiveConf.LineFib`, the ranges of `projFl n`, a real
  vector bundle of rank one by `TauCeti.rangeVectorBundle`) maps to `P̂` by
  `(z, w) ↦ (z, ‖w‖²/(1 + ‖w‖²), w/(1 + ‖w‖²))` (`ProjectiveConf.lineToProj`), carrying the
  complement of the zero section into `{α ≠ 0}` and everything into `{X ≠ 0}`.
* `ProjectiveConf.cup_tClass_ne_zero`: **if `xᵈ ≠ 0` on `Fl n` with `d ≥ 1`, then
  `π^* xᵈ ⌣ t ≠ 0`**. Lift `t` to `û ∈ H¹(P̂, {α ≠ 0})`; if `π^* xᵈ ⌣ t = 0`, then
  `π^* xᵈ ⌣ û = 0` (exactness, and the cohomology of `{α ≠ 0}` comes from `P̂`). Pulled back to the
  Thom pair of the line bundle, `û = π^* c ⌣ u` for the mod-2 Thom class `u` and some
  `c ∈ H⁰(Fl n)`, and the Thom isomorphism for line bundles (`ThomLine.bijective_thomMap`) gives
  `xᵈ ⌣ c = 0`. On the zero section, `x = c ⌣ e` with `e` the Euler class, and `c ⌣ c = c`, so
  `xᵈ ⌣ c = xᵈ`.
* `ProjectiveConf.heightGE_circleBundle`: with the cut lemma, `ht Ŝ ≥ 2n − 1` for `n = 2ᵏ`,
  `k ≥ 1`; for `n = 1` the circle over one point gives `ht Ŝ ≥ 1`.
* `ProjectiveConf.toConf`: the eigenline map `Ŝ → Conf₂(ℝPⁿ)`, defined on representatives
  `(u, v, cos(θ/2), sin(θ/2))` as `([cos(θ/2) u + sin(θ/2) v], [−sin(θ/2) u + cos(θ/2) v])`;
  it takes the involution of `Ŝ` to the exchange of the two lines (`ProjectiveConf.toConf_neg`).
* `ProjectiveConf.heightGE_conf₂_rp`: **`ht Conf₂(ℝP^{2ᵏ}) ≥ 2^{k+1} − 1`** for every `k ≥ 0`,
  and `ProjectiveConf.not_exists_odd_conf₂_rp`: no continuous map `Conf₂(ℝP^{2ᵏ}) → S^{2^{k+1}−2}`
  is odd under the exchange.
-/

noncomputable section
open Set Topology Metric Bundle
open scoped RealInnerProductSpace

namespace TopComb.ProjectiveConf

open Examples Height Height.DoubleCover CategoryTheory MonoidalCategory TauCeti
open TopComb.Postnikov (pull)

/-! ### The relation `t² = π^* x ⌣ t` -/

/-- `t ⌣ t = π^* x ⌣ t`, as cup actions. -/
theorem cupAction_tClass_sq (n : ℕ) :
    cupAction (tClass n) * cupAction (tClass n) =
      cupAction (pull (projB n) R 1 (flClass n)) * cupAction (tClass n) := by
  have hprod := prod_zero_of_cover ![tClass n, tClass n + pull (projB n) R 1 (flClass n)]
    ![⟨UQ n, isOpen_UQ n⟩, ⟨VQ n, isOpen_VQ n⟩] (fun w => by
      by_cases h : w.1.2.1 = 0
      · exact ⟨1, show w.1.2.1 ≠ 1 by rw [h]; norm_num⟩
      · exact ⟨0, h⟩)
    (fun j => by
      fin_cases j
      · exact pull_tClass_UQ n
      · exact pull_tClass_add_VQ n)
  have h := congrArg cupAction hprod
  rw [cupAction_prod, cupAction_zero] at h
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one, cupAction_add,
    mul_add] at h
  have h2 : cupAction (tClass n) * cupAction (pull (projB n) R 1 (flClass n)) +
      cupAction (tClass n) * cupAction (pull (projB n) R 1 (flClass n)) = 0 := by
    rw [← two_mul, two_eq_zero_end, zero_mul]
  have h3 := add_right_cancel (h.trans h2.symm)
  rw [h3]
  exact (cupAction_commute _ _).eq

/-- **`t^{m+1} = π^* x^m ⌣ t`.** -/
theorem mono_tClass_succ (n m : ℕ) :
    mono (tClass n) (m + 1) = cup rfl (pull (projB n) R m (mono (flClass n) m)) (tClass n) := by
  apply cupAction_injective
  rw [cupAction_mono, cupAction_product, pull_mono, cupAction_mono]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_assoc, cupAction_tClass_sq, ← mul_assoc, ← pow_succ]

/-! ### The set `{α ≠ 0}` -/

/-- The section `z ↦ (z, 1, 0)`, inside `{α ≠ 0}`. -/
def sectionU (n : ℕ) : C(Fl n, UQ n) :=
  ⟨fun z => ⟨⟨(z, 1, 0), by simp⟩, by simp [UQ]⟩, by fun_prop⟩

/-- The slope `Y/a` on `{α ≠ 0}`. -/
def slopeU {n : ℕ} (w : UQ n) : Mat n := (w.1.1.2.1)⁻¹ • w.1.1.2.2

theorem continuous_slopeU (n : ℕ) : Continuous (slopeU (n := n)) :=
  ((continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp
    continuous_subtype_val))).inv₀ fun w => w.2).smul
    (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

/-- The point of `{α ≠ 0}` over `z` with slope `W ∈ ℓ₁ ⊗ ℓ₂`. -/
def ofSlope {n : ℕ} (z : Fl n) (W : Mat n) (hW : projFl n z W = W) : UQ n :=
  ⟨⟨(z, (1 + ‖W‖ ^ 2)⁻¹, (1 + ‖W‖ ^ 2)⁻¹ • W), by
      refine ⟨by rw [map_smul, hW], ?_⟩
      have h1 : (1 + ‖W‖ ^ 2) ≠ 0 := by positivity
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      ring⟩, by
    change (1 + ‖W‖ ^ 2)⁻¹ ≠ 0
    positivity⟩

theorem projFl_slopeU {n : ℕ} (w : UQ n) (t : ℝ) :
    projFl n w.1.1.1 (t • slopeU w) = t • slopeU w := by
  rw [slopeU, map_smul, map_smul, w.1.2.1]

/-- The homotopy of `{α ≠ 0}` onto the section, scaling the slope down to zero. -/
def shrinkU (n : ℕ) : C(unitInterval × UQ n, UQ n) :=
  ⟨fun p => ofSlope p.2.1.1.1 ((1 - (p.1 : ℝ)) • slopeU p.2) (projFl_slopeU p.2 _), by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hW : Continuous fun p : unitInterval × UQ n => (1 - (p.1 : ℝ)) • slopeU p.2 :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_slopeU n).comp continuous_snd)
    have hd : Continuous fun p : unitInterval × UQ n =>
        (1 + ‖(1 - (p.1 : ℝ)) • slopeU p.2‖ ^ 2)⁻¹ :=
      (continuous_const.add (hW.norm.pow 2)).inv₀ fun p =>
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    exact ((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_snd)))).prodMk (hd.prodMk (hd.smul hW))⟩

theorem shrinkU_zero {n : ℕ} (w : UQ n) : shrinkU n (0, w) = w := by
  obtain ⟨⟨⟨z, a, Y⟩, hY, hn⟩, ha⟩ := w
  change a ≠ 0 at ha
  have h1 : 1 + ‖a⁻¹ • Y‖ ^ 2 = a⁻¹ := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn]
    field_simp
    ring
  apply Subtype.ext; apply Subtype.ext
  simp only [shrinkU, ofSlope, slopeU, ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_smul]
  rw [h1, inv_inv, smul_smul, mul_inv_cancel₀ ha, one_smul]

theorem shrinkU_one {n : ℕ} (w : UQ n) : shrinkU n (1, w) = sectionU n (projB n w.1) := by
  apply Subtype.ext; apply Subtype.ext
  simp [shrinkU, ofSlope, sectionU, projB]

/-- **The cohomology of `{α ≠ 0}` comes from `P̂`**: `{α ≠ 0}` retracts onto the section. -/
theorem exists_pull_UQ {n d : ℕ} (y : H (UQ n) d) :
    ∃ y' : H (ProjBundle n) d, pull (ContinuousMap.subtypeVal (UQ n)) R d y' = y := by
  have hh : (ContinuousMap.id (UQ n)).Homotopic
      ((sectionU n).comp ((projB n).comp (ContinuousMap.subtypeVal (UQ n)))) :=
    ⟨⟨shrinkU n, fun w => shrinkU_zero w, fun w => shrinkU_one w⟩⟩
  refine ⟨pull (projB n) R d (pull (sectionU n) R d y), ?_⟩
  rw [← Postnikov.pull_comp, ← Postnikov.pull_comp, ← Postnikov.pull_homotopic hh,
    Postnikov.pull_id]

/-! ### The line bundle `ℓ₁ ⊗ ℓ₂` -/

theorem projFl_of_mem {n : ℕ} {z : Fl n} {w : Mat n} (hw : w ∈ (projFl n z).range) :
    projFl n z w = w := by
  obtain ⟨X, rfl⟩ := hw
  exact DFunLike.congr_fun (isIdempotentElem_projFl z) X

theorem range_projFl {n : ℕ} {z : Fl n} {a : Sphere n × Sphere n} (ha : proj₂ n a = z.1) :
    (projFl n z).range = ℝ ∙ tens (a.1 : Vec n) a.2 := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    change projLines n z.1 X ∈ _
    rw [← ha, projLines_proj₂, projOf_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨tens (a.1 : Vec n) a.2, ?_⟩
    change projLines n z.1 _ = _
    rw [← ha, projLines_proj₂, projOf_apply, inner_tens_self_sphere, one_smul]

theorem finrank_range_projFl {n : ℕ} (z : Fl n) : Module.finrank ℝ (projFl n z).range = 1 := by
  obtain ⟨a, ha⟩ := exists_rep z.1
  rw [range_projFl ha, finrank_span_singleton (tens_ne_zero a)]

theorem nonempty_equiv_range_projFl {n : ℕ} (z : Fl n) :
    Nonempty (ℝ ≃L[ℝ] (projFl n z).range) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self, finrank_range_projFl])⟩

/-- The line bundle `ℓ₁ ⊗ ℓ₂ → Fl n`, as the ranges of `projFl n` (`TauCeti.rangeFiberBundle`). -/
@[reducible] def lineFiberBundle (n : ℕ) : FiberBundle ℝ fun z : Fl n => (projFl n z).range :=
  rangeFiberBundle (continuous_projFl n) isIdempotentElem_projFl nonempty_equiv_range_projFl

theorem lineVectorBundle (n : ℕ) :
    letI := lineFiberBundle n
    VectorBundle ℝ ℝ fun z : Fl n => (projFl n z).range :=
  rangeVectorBundle (continuous_projFl n) isIdempotentElem_projFl nonempty_equiv_range_projFl

/-- The total space of `ℓ₁ ⊗ ℓ₂`. -/
abbrev LineTot (n : ℕ) := TotalSpace ℝ fun z : Fl n => (projFl n z).range

theorem continuous_lineTot (n : ℕ) :
    Continuous fun v : LineTot n => (v.proj, ((v.2 : Mat n))) :=
  (isEmbedding_totalSpace_range ℝ (projFl n)).continuous

theorem projFl_lineTot {n : ℕ} (v : LineTot n) (c : ℝ) :
    projFl n v.proj (c • (v.2 : Mat n)) = c • (v.2 : Mat n) := by
  rw [map_smul, projFl_of_mem v.2.2]

/-- `(z, w) ↦ (z, ‖w‖²/(1 + ‖w‖²), w/(1 + ‖w‖²))`, from the line bundle to `P̂`. -/
def lineToProj (n : ℕ) : C(LineTot n, ProjBundle n) :=
  ⟨fun v => ⟨(v.proj, ‖(v.2 : Mat n)‖ ^ 2 / (1 + ‖(v.2 : Mat n)‖ ^ 2),
      (1 + ‖(v.2 : Mat n)‖ ^ 2)⁻¹ • (v.2 : Mat n)), projFl_lineTot v _, by
      have h1 : (1 + ‖(v.2 : Mat n)‖ ^ 2) ≠ 0 := by positivity
      simp only
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      ring⟩, by
    have hv := continuous_lineTot n
    have hs : Continuous fun v : LineTot n => ‖(v.2 : Mat n)‖ ^ 2 :=
      (continuous_snd.comp hv).norm.pow 2
    have hd : Continuous fun v : LineTot n => (1 + ‖(v.2 : Mat n)‖ ^ 2) :=
      continuous_const.add hs
    refine Continuous.subtype_mk ((continuous_fst.comp hv).prodMk ((hs.div hd fun v => ?_).prodMk
      ((hd.inv₀ fun v => ?_).smul (continuous_snd.comp hv)))) _
    all_goals exact (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'⟩

theorem lineToProj_mem_UQ {n : ℕ} (v : LineTot n) (hv : v ∈ zeroSectionCompl ℝ _) :
    lineToProj n v ∈ UQ n := by
  have hv' : v.2 ≠ 0 := mem_zeroSectionCompl.mp hv
  have h : (v.2 : Mat n) ≠ 0 := fun h => hv' (Subtype.ext h)
  change ‖(v.2 : Mat n)‖ ^ 2 / (1 + ‖(v.2 : Mat n)‖ ^ 2) ≠ 0
  have : 0 < ‖(v.2 : Mat n)‖ := norm_pos_iff.mpr h
  positivity

theorem lineToProj_mem_VQ {n : ℕ} (v : LineTot n) : lineToProj n v ∈ VQ n := by
  change ‖(v.2 : Mat n)‖ ^ 2 / (1 + ‖(v.2 : Mat n)‖ ^ 2) ≠ 1
  rw [ne_eq, div_eq_one_iff_eq (by positivity)]
  linarith

/-- The zero section of the line bundle. -/
def zeroSec (n : ℕ) : C(Fl n, LineTot n) :=
  ⟨fun z => ⟨z, 0⟩, (isEmbedding_totalSpace_range ℝ (projFl n)).continuous_iff.mpr
    (continuous_id.prodMk continuous_const)⟩

/-- In characteristic two, `a + b = 0` gives `a = b`. -/
private theorem eq_of_add_eq_zero {X : Type} [TopologicalSpace X] {d : ℕ} {a b : H X d}
    (h : a + b = 0) : a = b := by
  have hn : -b = b := by
    calc -b = (-1 : F) • b := (neg_one_smul F b).symm
      _ = b := by rw [CharTwo.neg_eq, one_smul]
  rw [eq_neg_of_add_eq_zero_left h, hn]

/-- **The key step.** If `xᵈ ≠ 0` on `Fl n` with `d ≥ 1`, then `π^* xᵈ ⌣ t ≠ 0` on `P̂`. -/
theorem cup_tClass_ne_zero {n d : ℕ} (hd : 1 ≤ d) (hb : mono (flClass n) d ≠ 0) :
    cup rfl (pull (projB n) R d (mono (flClass n) d)) (tClass n) ≠ 0 := by
  intro h0
  apply hb
  set b := mono (flClass n) d with hbdef
  obtain ⟨û, hû⟩ := lift_one (UQ n) (tClass n) (pull_tClass_UQ n)
  replace hû : (pair (UQ n)).singularCohomologyπ (𝟙_ (ModuleCat F)) F (𝟙_ (ModuleCat F)) 1 û =
    tClass n := hû
  let g : (pair (UQ n)).fst ⟶ TopCat.of (Fl n) := TopCat.ofHom (projB n)
  -- Step 1: `π^* b ⌣ û = 0` in `H(P̂, {α ≠ 0})`.
  have hc₁ : (pair (UQ n)).pullbackCup R g 1 d (d + 1) rfl û b = 0 := by
    have hπ : (pair (UQ n)).singularCohomologyπ R F R (d + 1)
        ((pair (UQ n)).pullbackCup R g 1 d (d + 1) rfl û b) = 0 := by
      rw [TopPair.pullbackCup_apply, TopPair.singularCohomologyπ_singularCup, hû]
      exact (singularCup_rho _ _ _).trans h0
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      ((pair (UQ n)).singularCohomology_exact_relative R F R d (d + 1)) _ hπ
    obtain ⟨y', rfl⟩ := exists_pull_UQ y
    rw [← hy]
    exact ConcreteCategory.congr_hom
      ((pair (UQ n)).singularCohomologyMap_comp_singularCohomologyδ R F R d (d + 1)) y'
  -- Step 2: pull back to the Thom pair of the line bundle.
  let := lineFiberBundle n
  have := lineVectorBundle n
  let E : Fl n → Type := fun z => (projFl n z).range
  let φ : thomPair ℝ E ⟶ pair (UQ n) :=
    TopPair.ofSubsetMap (TopCat.ofHom (lineToProj n)) fun v hv => lineToProj_mem_UQ v hv
  have hφ : TopPair.Hom.fst φ = TopCat.ofHom (lineToProj n) := TopPair.ofSubsetMap_fst _ _
  have hg : TopPair.Hom.fst φ ≫ g = thomPairProj ℝ E ≫ 𝟙 _ := by
    rw [hφ, thomPairProj_def]
    exact TopCat.ext fun v => rfl
  have hnat := TopPair.pullbackCup_naturality φ (thomPairProj ℝ E) g (𝟙 _) hg
    (rfl : d + 1 = d + 1) û b
  rw [hc₁, map_zero, TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply] at hnat
  set u' := TopPair.singularCohomologyMap φ 1 û with hu'
  -- `j(u') = π^* x` on the total space.
  have h1 : pull (lineToProj n) R 1 (tClass n) =
      pull ((projB n).comp (lineToProj n)) R 1 (flClass n) := by
    rw [Postnikov.pull_comp]
    apply eq_of_add_eq_zero
    rw [← map_add]
    let l' : C(LineTot n, VQ n) := ⟨fun v => ⟨lineToProj n v, lineToProj_mem_VQ v⟩, by fun_prop⟩
    have : lineToProj n = (ContinuousMap.subtypeVal (VQ n)).comp l' := rfl
    rw [this, Postnikov.pull_comp, pull_tClass_add_VQ, map_zero]
  have h2 : (thomPair ℝ E).singularCohomologyπ R F R 1 u' = pull (lineToProj n) R 1 (tClass n) := by
    have := ConcreteCategory.congr_hom
      (TopPair.singularCohomologyπ_naturality (R := 𝟙_ (ModuleCat F)) (k := F)
        (M := 𝟙_ (ModuleCat F)) φ 1) û
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hû, hφ] at this
    exact this.symm
  -- Step 3: the Thom class, and `u' = π^* c ⌣ u`.
  obtain ⟨uL, huL, -⟩ := existsUnique_isThomClass_of_subsingleton_units (B := Fl n) (F := ℝ)
    (E := E) (ZMod 2)
  have hbij := fun p => ThomLine.bijective_thomMap (B := Fl n) (F := ℝ) (E := E) R
    (Module.finrank_self ℝ) huL (p := p) rfl
  clear huL
  revert uL hbij
  rw [Module.finrank_self]
  intro uL hbij
  obtain ⟨c, hc⟩ := (hbij 0).2 u'
  have hc' : (thomPair ℝ E).pullbackCup (ModuleCat.of F F) (thomPairProj ℝ E) 1 0 1 rfl uL c = u' :=
    by rw [thomMap_def] at hc; exact hc
  have key := TopPair.pullbackCup_pullbackCup (thomPair ℝ E) (thomPairProj ℝ E) (M := R)
    (p := d) (q := 0) (n := d) (r := 1) (s := 1) (m := d + 1) rfl rfl rfl rfl uL c b
  rw [hc', hnat] at key
  have hbc : cup (show d + 0 = d from rfl) b c = 0 := by
    rw [← singularCup_rho]
    apply (hbij d).1
    rw [map_zero, thomMap_def]
    exact key.symm
  -- Step 4: on the zero section, `x = c ⌣ e`.
  let pL : C(LineTot n, Fl n) := ⟨TotalSpace.proj, continuous_proj_totalSpace_range ℝ (projFl n)⟩
  let jU : H (LineTot n) 1 := (thomPair ℝ E).singularCohomologyπ R F R 1 uL
  have h3 : (thomPair ℝ E).singularCohomologyπ R F R 1 u' =
      cup (show 0 + 1 = 1 from rfl) (pull pL R 0 c) jU := by
    rw [← hc', TopPair.pullbackCup_apply, TopPair.singularCohomologyπ_singularCup,
      thomPairProj_def]
    exact singularCup_rho _ _ _
  have hx : flClass n = cup (show 0 + 1 = 1 from rfl) c (pull (zeroSec n) R 1 jU) := by
    have e1 : flClass n =
        pull (zeroSec n) R 1 (pull ((projB n).comp (lineToProj n)) R 1 (flClass n)) := by
      rw [← Postnikov.pull_comp]; exact (Postnikov.pull_id _).symm
    have e2 : pull (zeroSec n) R 0 (pull pL R 0 c) = c := by
      rw [← Postnikov.pull_comp]; exact Postnikov.pull_id _
    rw [e1, ← h1, ← h2, h3]
    conv_rhs => rw [← e2]
    exact (TopCat.singularCup_naturality (TopCat.ofHom (zeroSec n)) F (λ_ R).inv (λ_ R).hom
      0 1 1 rfl _ _).symm
  exact (mono_cup_of_eq hd hx).symm.trans hbc

/-! ### The height of the circle bundle -/

/-- **`ht Ŝ ≥ 2n − 1` for `n = 2ᵏ`, `k ≥ 1`**: `t^{2n−1} = π^*(x₁ + x₂)^{2n−2} ⌣ t ≠ 0`. -/
theorem heightGE_circleBundle {k : ℕ} (hk : 1 ≤ k) :
    Z2.HeightGE (CircleBundle (2 ^ k)) (2 * 2 ^ k - 1) := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  have htop : power (tClass (2 ^ k)) (2 * 2 ^ k - 2) ≠ 0 := by
    change mono (tClass (2 ^ k)) (2 * 2 ^ k - 2 + 1) ≠ 0
    rw [mono_tClass_succ]
    exact cup_tClass_ne_zero (by omega) (power_ne_zero_fl k)
  rw [Z2.heightGE_iff_of_cover (isQuotientCoveringMap_circleQuot (2 ^ k))]
  refine ⟨?_, fun j hj h0 => htop (persist _ h0 (by omega))⟩
  by_contra hne
  rw [not_nonempty_iff] at hne
  have : IsEmpty (ProjBundle (2 ^ k)) :=
    ⟨fun w => hne.false (circleQuot_surjective _ w).choose⟩
  have hs := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_isEmpty R F R (TopCat.of (ProjBundle (2 ^ k)))
      (2 * 2 ^ k - 2 + 1))
  exact htop (hs.elim _ _)

/-! ### The eigenline map `Ŝ → Conf₂(ℝPⁿ)` -/

theorem sq_add_sq_circle (w : Sphere 1) : (w : Vec 1) 0 ^ 2 + (w : Vec 1) 1 ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere w
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Representatives of points of `Ŝ`: orthonormal `u, v` and `(c, s) ∈ S¹`, standing for
`(([u], [v]), c² − s², 2cs u ⊗ v)`; the eigenlines are `[c u + s v]` and `[−s u + c v]`. -/
abbrev RepSpace (n : ℕ) :=
  {r : (Sphere n × Sphere n) × Sphere 1 // ⟪(r.1.1 : Vec n), (r.1.2 : Vec n)⟫ = 0}

instance (n : ℕ) : CompactSpace (RepSpace n) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (by fun_prop) continuous_const).isCompact

/-- `c u + s v` is a unit vector for orthonormal `u, v` and `c² + s² = 1`. -/
def unitComb {n : ℕ} (u v : Sphere n) (huv : ⟪(u : Vec n), (v : Vec n)⟫ = 0) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) : Sphere n :=
  ⟨c • (u : Vec n) + s • (v : Vec n), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_sphere, huv, real_inner_comm (u : Vec n), RCLike.conj_to_real]
    linear_combination hcs⟩

theorem inner_unitComb {n : ℕ} (u v : Sphere n) (huv : ⟪(u : Vec n), (v : Vec n)⟫ = 0)
    (c s c' s' : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hcs' : c' ^ 2 + s' ^ 2 = 1) :
    ⟪((unitComb u v huv c s hcs : Sphere n) : Vec n), (unitComb u v huv c' s' hcs' : Vec n)⟫ =
      c * c' + s * s' := by
  simp only [unitComb, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_self_sphere, huv, real_inner_comm (u : Vec n), RCLike.conj_to_real]
  ring

/-- The point of `Ŝ` of a representative. -/
def repToCircle (n : ℕ) : C(RepSpace n, CircleBundle n) :=
  ⟨fun r => ⟨(⟨proj₂ n r.1.1, by
      change cosSq n (proj₂ n r.1.1) = 0
      rw [cosSq_proj₂, r.2]; norm_num⟩,
      (r.1.2 : Vec 1) 0 ^ 2 - (r.1.2 : Vec 1) 1 ^ 2,
      (2 * (r.1.2 : Vec 1) 0 * (r.1.2 : Vec 1) 1) • tens (r.1.1.1 : Vec n) r.1.1.2), by
    refine ⟨?_, ?_⟩
    · change projLines n (proj₂ n r.1.1) _ = _
      rw [projLines_proj₂, map_smul, projOf_apply, inner_tens_self_sphere, one_smul]
    · rw [norm_smul, norm_tens_sphere, mul_one, Real.norm_eq_abs, sq_abs]
      have := sq_add_sq_circle r.1.2
      linear_combination (((r.1.2 : Vec 1) 0 ^ 2 + (r.1.2 : Vec 1) 1 ^ 2) + 1) * this⟩, by
    have hc : Continuous fun r : RepSpace n => (r.1.2 : Vec 1) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (by fun_prop)
    have hs : Continuous fun r : RepSpace n => (r.1.2 : Vec 1) 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (by fun_prop)
    have hu : Continuous fun r : RepSpace n => (r.1.1.1 : Vec n) := by fun_prop
    have hv : Continuous fun r : RepSpace n => (r.1.1.2 : Vec n) := by fun_prop
    have ht : Continuous fun r : RepSpace n => tens (r.1.1.1 : Vec n) (r.1.1.2 : Vec n) :=
      continuous_tens.comp (hu.prodMk hv)
    have hz : Continuous fun r : RepSpace n => proj₂ n r.1.1 :=
      (proj₂ n).continuous.comp (continuous_fst.comp continuous_subtype_val)
    exact Continuous.subtype_mk ((hz.subtype_mk _).prodMk (((hc.pow 2).sub (hs.pow 2)).prodMk
      (((continuous_const.mul hc).mul hs).smul ht))) _⟩

/-- `projection n a = projection n b` when `a = ±b`. -/
theorem projection_eq_of_smul {n : ℕ} {a b : Sphere n} {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (h : (a : Vec n) = δ • (b : Vec n)) : projection n a = projection n b := by
  rw [projection_eq_iff]
  rcases hδ with rfl | rfl
  · left; ext1; simpa using h
  · right; ext1; simpa using h

/-- The two eigenlines of a representative. -/
def repToConf (n : ℕ) : C(RepSpace n, Conf₂ (RP n)) :=
  ⟨fun r => ⟨(projection n (unitComb r.1.1.1 r.1.1.2 r.2 ((r.1.2 : Vec 1) 0)
      ((r.1.2 : Vec 1) 1) (sq_add_sq_circle r.1.2)),
    projection n (unitComb r.1.1.1 r.1.1.2 r.2 (-(r.1.2 : Vec 1) 1) ((r.1.2 : Vec 1) 0)
      (by rw [neg_sq, add_comm]; exact sq_add_sq_circle r.1.2))), by
    intro h
    have h0 := inner_unitComb r.1.1.1 r.1.1.2 r.2 ((r.1.2 : Vec 1) 0) ((r.1.2 : Vec 1) 1)
      (-(r.1.2 : Vec 1) 1) ((r.1.2 : Vec 1) 0) (sq_add_sq_circle r.1.2)
      (by rw [neg_sq, add_comm]; exact sq_add_sq_circle r.1.2)
    have hz : (r.1.2 : Vec 1) 0 * -(r.1.2 : Vec 1) 1 + (r.1.2 : Vec 1) 1 * (r.1.2 : Vec 1) 0 = 0 :=
      by ring
    rcases (projection_eq_iff _ _).mp h with h | h
    · rw [h, inner_self_sphere, hz] at h0; exact one_ne_zero h0
    · rw [h, coe_neg_sphere, inner_neg_left, inner_self_sphere, hz] at h0; norm_num at h0⟩,
    by
      have hc : Continuous fun r : RepSpace n => (r.1.2 : Vec 1) 0 :=
        (PiLp.continuous_apply 2 _ 0).comp (by fun_prop)
      have hs : Continuous fun r : RepSpace n => (r.1.2 : Vec 1) 1 :=
        (PiLp.continuous_apply 2 _ 1).comp (by fun_prop)
      have hu : Continuous fun r : RepSpace n => (r.1.1.1 : Vec n) := by fun_prop
      have hv : Continuous fun r : RepSpace n => (r.1.1.2 : Vec n) := by fun_prop
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (projection n).continuous.comp (Continuous.subtype_mk ((hc.smul hu).add
          (hs.smul hv)) _)
      · exact (projection n).continuous.comp (Continuous.subtype_mk ((hs.neg.smul hu).add
          (hc.smul hv)) _)⟩

@[simp] theorem coe_unitComb {n : ℕ} (u v : Sphere n) (huv : ⟪(u : Vec n), (v : Vec n)⟫ = 0)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ((unitComb u v huv c s hcs : Sphere n) : Vec n) = c • (u : Vec n) + s • (v : Vec n) := rfl

theorem tens_smul {n : ℕ} (a b : ℝ) (u v : Vec n) : tens (a • u) (b • v) = (a * b) • tens u v := by
  ext ij; simp [tens]; ring

/-- `(c, s) ∈ S¹` is determined up to sign by `(c² − s², c s)`. -/
private theorem half_angle_eq {c s c' s' : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (h2 : c' ^ 2 + s' ^ 2 = 1)
    (hα : c ^ 2 - s ^ 2 = c' ^ 2 - s' ^ 2) (hβ : c * s = c' * s') :
    (c' = c ∧ s' = s) ∨ (c' = -c ∧ s' = -s) := by
  have hc : c' ^ 2 = c ^ 2 := by linarith
  have hs : s' ^ 2 = s ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with hc | hc <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs
  · exact Or.inl ⟨hc, hs⟩
  · have : c * s = 0 := by rw [hc, hs] at hβ; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inr ⟨by rw [hc, h]; ring, hs⟩
    · exact Or.inl ⟨hc, by rw [hs, h]; ring⟩
  · have : c * s = 0 := by rw [hc, hs] at hβ; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl ⟨by rw [hc, h]; ring, hs⟩
    · exact Or.inr ⟨hc, by rw [hs, h]; ring⟩
  · exact Or.inr ⟨hc, hs⟩

private theorem exists_sign {n : ℕ} {a b : Sphere n} (h : a = b ∨ a = -b) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (a : Vec n) = ε • (b : Vec n) := by
  rcases h with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simp⟩
  · exact ⟨-1, Or.inr rfl, by simp⟩

/-- The eigenlines depend only on the point of `Ŝ`. -/
theorem repToConf_factors (n : ℕ) :
    Function.FactorsThrough (repToConf n) (repToCircle n) := by
  rintro ⟨⟨⟨u, v⟩, w⟩, huv⟩ ⟨⟨⟨u', v'⟩, w'⟩, huv'⟩ h
  have hz := congrArg (fun s : CircleBundle n => (s.1.1 : RP n × RP n)) h
  have hα := congrArg (fun s : CircleBundle n => s.1.2.1) h
  have hX := congrArg (fun s : CircleBundle n => s.1.2.2) h
  simp only [repToCircle, ContinuousMap.coe_mk] at hz hα hX
  obtain ⟨hu1, hv1⟩ := (proj₂_eq_iff (u, v) (u', v')).mp hz
  obtain ⟨ε₁, hε₁, hu⟩ := exists_sign hu1
  obtain ⟨ε₂, hε₂, hv⟩ := exists_sign hv1
  simp only at hu hv
  rw [hu, hv, tens_smul, smul_smul] at hX
  have hβ := smul_left_injective ℝ (tens_ne_zero (u', v')) hX
  have h1 := sq_add_sq_circle w
  have h2 := sq_add_sq_circle w'
  apply Subtype.ext
  simp only [repToConf, ContinuousMap.coe_mk]
  have hεε : (ε₁ * ε₂) ^ 2 = 1 := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num
  have key := half_angle_eq (c := (w : Vec 1) 0) (s := ε₁ * ε₂ * (w : Vec 1) 1)
    (c' := (w' : Vec 1) 0) (s' := (w' : Vec 1) 1)
    (by linear_combination h1 + (w : Vec 1) 1 ^ 2 * hεε) h2
    (by linear_combination hα - (w : Vec 1) 1 ^ 2 * hεε) (by linear_combination hβ / 2)
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
  · rcases key with ⟨hc, hs⟩ | ⟨hc, hs⟩ <;>
    refine Prod.ext ?_ ?_ <;>
    first
      | exact projection_eq_of_smul (Or.inl rfl)
          (by simp only [coe_unitComb, hu, hv, hc, hs]; module)
      | exact projection_eq_of_smul (Or.inr rfl)
          (by simp only [coe_unitComb, hu, hv, hc, hs]; module)

/-- Half angles: every `(α, β) ∈ S¹` is `(c² − s², 2cs)` for some `(c, s) ∈ S¹`. -/
private theorem exists_half_angle {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 - s ^ 2 = α ∧ 2 * c * s = β := by
  have hα1 : -1 ≤ α := by nlinarith [sq_nonneg β, sq_nonneg (α + 1)]
  have hα2 : α ≤ 1 := by nlinarith [sq_nonneg β, sq_nonneg (α - 1)]
  have hsq : Real.sqrt (1 - α ^ 2) = |β| := by
    rw [show 1 - α ^ 2 = β ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  obtain ⟨θ, hcos, hsin⟩ : ∃ θ, Real.cos θ = α ∧ Real.sin θ = β := by
    by_cases hb : 0 ≤ β
    · exact ⟨Real.arccos α, Real.cos_arccos hα1 hα2,
        by rw [Real.sin_arccos, hsq, abs_of_nonneg hb]⟩
    · exact ⟨-Real.arccos α, by rw [Real.cos_neg, Real.cos_arccos hα1 hα2],
        by rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (not_le.mp hb), neg_neg]⟩
  refine ⟨Real.cos (θ / 2), Real.sin (θ / 2), Real.cos_sq_add_sin_sq _, ?_, ?_⟩
  · have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos] at this
    linear_combination -this - Real.cos_sq_add_sin_sq (θ / 2)
  · have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hsin] at this
    linear_combination -this

/-- The point `(c, s)` of `S¹`. -/
def circlePt (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Sphere 1 :=
  ⟨WithLp.toLp 2 ![c, s], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [h]⟩

@[simp] theorem circlePt_zero (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ((circlePt c s h : Sphere 1) : Vec 1) 0 = c := rfl

@[simp] theorem circlePt_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ((circlePt c s h : Sphere 1) : Vec 1) 1 = s := rfl

theorem repToCircle_surjective (n : ℕ) : Function.Surjective (repToCircle n) := by
  rintro ⟨⟨z, α, X⟩, hX, hn⟩
  simp only at hX hn
  obtain ⟨a, ha⟩ := exists_rep z.1
  have huv : ⟪(a.1 : Vec n), (a.2 : Vec n)⟫ = 0 := by
    have h : cosSq n z.1 = 0 := z.2
    rw [← ha, cosSq_proj₂] at h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have hXe := eq_smul_of_projFl ha hX
  have hab : α ^ 2 + ⟪tens (a.1 : Vec n) a.2, X⟫ ^ 2 = 1 := by
    have h := congrArg norm hXe
    rw [norm_smul, norm_tens_sphere, mul_one, Real.norm_eq_abs] at h
    rw [h, sq_abs] at hn
    exact hn
  obtain ⟨c, s, hcs, hα, hβ⟩ := exists_half_angle hab
  refine ⟨⟨(a, circlePt c s hcs), huv⟩, ?_⟩
  apply Subtype.ext
  simp only [repToCircle, ContinuousMap.coe_mk]
  refine Prod.ext (Subtype.ext ha) (Prod.ext hα ?_)
  change (2 * c * s) • _ = X
  rw [hβ]
  exact hXe.symm

theorem isQuotientMap_repToCircle (n : ℕ) : IsQuotientMap (repToCircle n) :=
  (repToCircle n).continuous.isClosedMap.isQuotientMap (repToCircle n).continuous
    (repToCircle_surjective n)

/-- **The eigenline map** `Ŝ → Conf₂(ℝPⁿ)`: a point `(([u], [v]), cos θ, sin θ u ⊗ v)` goes to the
two eigenlines `[cos(θ/2) u + sin(θ/2) v]`, `[−sin(θ/2) u + cos(θ/2) v]` of the reflection
`cos θ (p₁ − p₂) + sin θ (u ⊗ v + v ⊗ u)` of the plane `ℓ₁ ⊕ ℓ₂`. -/
def toConf (n : ℕ) : C(CircleBundle n, Conf₂ (RP n)) :=
  (isQuotientMap_repToCircle n).lift (repToConf n) (repToConf_factors n)

theorem toConf_rep {n : ℕ} (r : RepSpace n) : toConf n (repToCircle n r) = repToConf n r :=
  DFunLike.congr_fun ((isQuotientMap_repToCircle n).lift_comp (repToConf n)
    (repToConf_factors n)) r

/-- The rotation of `(c, s)` by a quarter turn. -/
def repRot {n : ℕ} (r : RepSpace n) : RepSpace n :=
  ⟨(r.1.1, circlePt (-(r.1.2 : Vec 1) 1) ((r.1.2 : Vec 1) 0)
    (by rw [neg_sq, add_comm]; exact sq_add_sq_circle r.1.2)), r.2⟩

theorem repToCircle_rot {n : ℕ} (r : RepSpace n) :
    repToCircle n (repRot r) = circleNeg n (repToCircle n r) := by
  apply Subtype.ext
  simp only [repToCircle, repRot, circleNeg, ContinuousMap.coe_mk]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (-(r.1.2 : Vec 1) 1) ^ 2 - (r.1.2 : Vec 1) 0 ^ 2 = _
    ring
  · change (2 * -(r.1.2 : Vec 1) 1 * (r.1.2 : Vec 1) 0) • _ = -((2 * _ * _) • _)
    rw [← neg_smul]
    congr 1
    ring

theorem repToConf_rot {n : ℕ} (r : RepSpace n) :
    repToConf n (repRot r) = Conf₂.swap (repToConf n r) := by
  apply Subtype.ext
  simp only [repToConf, repRot, Conf₂.swap, ContinuousMap.coe_mk, Prod.swap_prod_mk]
  refine Prod.ext ?_ ?_
  · exact projection_eq_of_smul (Or.inl rfl) (by
      simp only [coe_unitComb, circlePt_zero, circlePt_one]; module)
  · exact projection_eq_of_smul (Or.inr rfl) (by
      simp only [coe_unitComb, circlePt_zero, circlePt_one]; module)

/-- **The eigenline map is equivariant**: `Φ(z, −α, −X) = swap Φ(z, α, X)`. -/
theorem toConf_neg {n : ℕ} (s : CircleBundle n) :
    toConf n (circleNeg n s) = Conf₂.swap (toConf n s) := by
  obtain ⟨r, rfl⟩ := repToCircle_surjective n s
  rw [← repToCircle_rot, toConf_rep, toConf_rep, repToConf_rot]

/-! ### The height of `Conf₂(ℝPⁿ)` -/

/-- A height bound for the circle bundle gives one for `Conf₂(ℝPⁿ)` with the exchange of the
two lines, through the eigenline map. -/
theorem heightGE_conf₂_of_circleBundle {n d : ℕ} (h : Z2.HeightGE (CircleBundle n) d) :
    letI := Z2.ofInvolution (Conf₂.swap (X := RP n)) (Conf₂.swap_involutive _)
    Z2.HeightGE (Conf₂ (RP n)) d := by
  let := Z2.ofInvolution (Conf₂.swap (X := RP n)) (Conf₂.swap_involutive _)
  have : ContinuousConstSMul ℤˣ (Conf₂ (RP n)) :=
    Z2.continuousConstSMul_ofInvolution _ (Conf₂.continuous_swap _)
  have : IsCancelSMul ℤˣ (Conf₂ (RP n)) := Z2.isCancelSMul_ofInvolution _ Conf₂.swap_ne
  refine h.map ⟨toConf n, fun g x => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [one_smul]
  · rw [circle_neg_one_smul, Z2.ofInvolution_neg_one_smul, toConf_neg]

/-- The pair of lines `([e₀], [e₁])` in `ℝ²`. -/
def flPoint : Fl 1 :=
  ⟨proj₂ 1 (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩), by
    change cosSq 1 _ = 0
    rw [cosSq_proj₂]
    simp⟩

/-- The circle over `([e₀], [e₁])`, as an equivariant map from `S¹`. -/
def circleOfSphere : C(Sphere 1, CircleBundle 1) :=
  ⟨fun w => ⟨(flPoint, (w : Vec 1) 0, (w : Vec 1) 1 •
      tens (EuclideanSpace.single 0 1 : Vec 1) (EuclideanSpace.single 1 1)), by
    have ht : projFl 1 flPoint (tens (EuclideanSpace.single 0 1 : Vec 1)
        (EuclideanSpace.single 1 1)) = tens (EuclideanSpace.single 0 1 : Vec 1)
        (EuclideanSpace.single 1 1) := by
      change projLines 1 (proj₂ 1 _) _ = _
      rw [projLines_proj₂, projOf_apply, inner_tens_self_sphere, one_smul]
    refine ⟨by rw [map_smul, ht], ?_⟩
    rw [norm_smul, norm_tens_sphere (⟨EuclideanSpace.single 0 1, by simp⟩,
      ⟨EuclideanSpace.single 1 1, by simp⟩), mul_one, Real.norm_eq_abs, sq_abs]
    exact sq_add_sq_circle w⟩, by
    have hc : Continuous fun w : Sphere 1 => (w : Vec 1) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have hs : Continuous fun w : Sphere 1 => (w : Vec 1) 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    exact Continuous.subtype_mk (continuous_const.prodMk (hc.prodMk (hs.smul continuous_const))) _⟩

/-- `ht Ŝ ≥ 1` for `n = 1`, from the circle over one point. -/
theorem heightGE_circleBundle_one : Z2.HeightGE (CircleBundle 1) 1 := by
  have h : Z2.HeightGE (Sphere 1) 1 := Z2.le_ht_iff.mp (Z2.ht_sphere 1).ge
  refine h.map ⟨circleOfSphere, fun g w => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [one_smul]
  · rw [circle_neg_one_smul, TauCeti.Sphere.neg_one_smul]
    apply Subtype.ext
    simp [circleOfSphere, circleNeg, neg_smul]

/-- **`ht Conf₂(ℝPⁿ) ≥ 2n − 1` for `n = 2ᵏ`**: the configuration space of two distinct lines in
`ℝ^{2ᵏ+1}`, with the exchange of the two lines, has Stiefel–Whitney height at least
`2^{k+1} − 1`. This is Haefliger's form of the obstruction `w̄_{n−1}(ℝPⁿ) ≠ 0` (Milnor–Stasheff,
*Characteristic Classes*, §11) behind Theorem 1.1 of arXiv:2511.07636. -/
theorem heightGE_conf₂_rp (k : ℕ) :
    letI := Z2.ofInvolution (Conf₂.swap (X := RP (2 ^ k))) (Conf₂.swap_involutive _)
    Z2.HeightGE (Conf₂ (RP (2 ^ k))) (2 ^ (k + 1) - 1) := by
  rcases k with _ | k
  · exact heightGE_conf₂_of_circleBundle heightGE_circleBundle_one
  · have h := heightGE_circleBundle (k := k + 1) (by omega)
    rw [show 2 * 2 ^ (k + 1) - 1 = 2 ^ (k + 1 + 1) - 1 by rw [pow_succ 2 (k + 1)]; ring_nf] at h
    exact heightGE_conf₂_of_circleBundle h

/-- **No odd map `Conf₂(ℝP^{2ᵏ}) → S^{2^{k+1}−2}`**: there is no continuous map from the ordered
pairs of distinct lines in `ℝ^{2ᵏ+1}` to the unit sphere of `ℝ^{2^{k+1}−1}` that is odd under the
exchange of the two lines. -/
theorem not_exists_odd_conf₂_rp (k : ℕ) :
    ¬ ∃ g : C(Conf₂ (RP (2 ^ k)),
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ (k + 1) - 1))) 1),
      ∀ z, g (Conf₂.swap z) = -g z := by
  let := Z2.ofInvolution (Conf₂.swap (X := RP (2 ^ k))) (Conf₂.swap_involutive _)
  have hH := heightGE_conf₂_rp k
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ (k + 1) - 1 = d + 1 :=
    ⟨2 ^ (k + 1) - 2, by have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega⟩
  have hlt : 2 ^ (k + 1) - 1 > d := by omega
  rw [hd]
  rintro ⟨g, hg⟩
  have hI : Z2.IndexLE (Conf₂ (RP (2 ^ k))) d := ⟨⟨fun z => (g z : EuclideanSpace ℝ (Fin (d + 1))),
    continuous_subtype_val.comp g.continuous⟩, fun z => mem_sphere_zero_iff_norm.mp (g z).2,
    fun z => by
      change ((g ((-1 : ℤˣ) • z) : EuclideanSpace ℝ (Fin (d + 1)))) = -(g z : _)
      rw [Z2.ofInvolution_neg_one_smul, hg, coe_neg_sphere]⟩
  exact absurd (hH.le_of_indexLE hI) (by omega)

end TopComb.ProjectiveConf
