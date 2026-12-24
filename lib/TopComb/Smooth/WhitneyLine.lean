module

public import TopComb.Smooth.WhitneyLift
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Differentiable structures on `ℝ/ℤ₂`

G. E. Bredon, *Introduction to Compact Transformation Groups*, Exercises VI.1 and VI.2 (p. 366).
The group `ℤ₂ = ℤˣ` acts on `ℝ` by `x ↦ -x`, with orbit space `TopComb.Whitney.LineQuot`. For
`r > 0` the map `x ↦ |x|^r` induces a homeomorphism `ψ_r : ℝ/ℤ₂ → ℝ₊`
(`TopComb.Whitney.powHomeomorph`, with `ℝ₊ = ℝ₊ × ℝ⁰` the half-space of `ℝ × Unit`), and
`TopComb.Whitney.powStructure r` is the functional structure on `ℝ/ℤ₂` making `ψ_r` a
diffeomorphism.

* `TopComb.Whitney.isNatural_iff`: Exercise VI.1: the structure is natural (every equivariant
  diffeomorphism of `ℝ` induces a diffeomorphism of `ℝ/ℤ₂`) iff `r = 2/n` for an integer `n`.
* `TopComb.Whitney.isLiftable_iff`: Exercise VI.2: the structure is liftable (every
  diffeomorphism of `ℝ/ℤ₂` is induced by an equivariant diffeomorphism of `ℝ`) iff `r = 2m` for an
  integer `m`.

The analytic input is `TopComb.Whitney.exists_nat_eq_of_contDiffAt`: a function smooth at `0`
that agrees with `t ^ a` for small `t > 0` has a natural exponent `a` (otherwise a derivative of
order above `a` is unbounded near `0`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function MulAction
open scoped ContDiff Manifold Nat

namespace TopComb.Whitney

/-! ### Powers smooth at the origin -/

theorem iteratedDeriv_eq_rpow_of_eqOn {h : ℝ → ℝ} {a δ t : ℝ}
    (hpow : ∀ s ∈ Ioo 0 δ, h s = s ^ a) (ht : t ∈ Ioo 0 δ) (k : ℕ) :
    iteratedDeriv k h t = (descPochhammer ℝ k).eval a * t ^ (a - k) := by
  have : h =ᶠ[𝓝 t] fun s => s ^ a := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hpow s hs
  rw [Filter.EventuallyEq.iteratedDeriv_eq k this, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const]

theorem continuousAt_iteratedDeriv_of_contDiffAt {h : ℝ → ℝ} {x : ℝ} (hh : ContDiffAt ℝ ∞ h x)
    (k : ℕ) : ContinuousAt (iteratedDeriv k h) x := by
  have : iteratedDeriv k h = fun y => iteratedFDeriv ℝ k h y (fun _ => 1) := by
    funext y; exact iteratedDeriv_eq_iteratedFDeriv
  rw [this]
  exact (continuous_eval_const (fun _ : Fin k => (1 : ℝ))).continuousAt.comp
    (hh.continuousAt_iteratedFDeriv (by exact_mod_cast le_top))

/-- **A power `t ^ a` agreeing near `0⁺` with a function smooth at `0` has a natural
exponent.** -/
theorem exists_nat_eq_of_contDiffAt {h : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hh : ContDiffAt ℝ ∞ h 0) (hpow : ∀ t ∈ Ioo 0 δ, h t = t ^ a) : ∃ n : ℕ, a = n := by
  by_contra hna
  push Not at hna
  set k := ⌈a⌉₊ + 1
  have hk : a - k < 0 := by
    have := Nat.le_ceil a
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith
  have hc : (descPochhammer ℝ k).eval a ≠ 0 := by
    rw [descPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hna i)
  have h1 : Tendsto (fun t => |iteratedDeriv k h t|) (𝓝[>] 0) (𝓝 |iteratedDeriv k h 0|) :=
    ((continuous_abs.tendsto _).comp
      (continuousAt_iteratedDeriv_of_contDiffAt hh k)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => |iteratedDeriv k h t|) (𝓝[>] 0) atTop := by
    have : Tendsto (fun t : ℝ => |(descPochhammer ℝ k).eval a| * t ^ (a - k)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero hk).const_mul_atTop (abs_pos.2 hc)
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [iteratedDeriv_eq_rpow_of_eqOn hpow ht, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
  exact not_tendsto_atTop_of_tendsto_nhds h1 h2

/-- **The `n`-th derivative at `0` of a smooth function agreeing near `0⁺` with `t ^ n`.** -/
theorem iteratedDeriv_eq_factorial_of_contDiffAt {h : ℝ → ℝ} {δ : ℝ} {n : ℕ} (hδ : 0 < δ)
    (hh : ContDiffAt ℝ ∞ h 0) (hpow : ∀ t ∈ Ioo 0 δ, h t = t ^ (n : ℝ)) :
    iteratedDeriv n h 0 = n ! := by
  have h1 : Tendsto (iteratedDeriv n h) (𝓝[>] 0) (𝓝 (iteratedDeriv n h 0)) :=
    (continuousAt_iteratedDeriv_of_contDiffAt hh n).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (iteratedDeriv n h) (𝓝[>] 0) (𝓝 (n ! : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [iteratedDeriv_eq_rpow_of_eqOn hpow ht, sub_self, Real.rpow_zero, mul_one,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
  exact tendsto_nhds_unique h1 h2

/-! ### Hadamard's lemma on the line -/

/-- The quotient `F(x)/x` for `F(0) = 0`, from Hadamard's lemma. -/
def divX (F : ℝ → ℝ) (x : ℝ) : ℝ := hadamardQuot (fun p : ℝ × Unit => F p.1) (x, ())

theorem contDiff_divX {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (divX F) :=
  (contDiff_hadamardQuot (hF.comp contDiff_fst)).comp (contDiff_id.prodMk contDiff_const)

theorem divX_spec {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (x : ℝ) : F x = F 0 + x * divX F x := by
  have := hadamardQuot_spec (u := fun p : ℝ × Unit => F p.1) (hF.comp contDiff_fst) (x, ())
  simp only [smul_eq_mul] at this
  exact this

/-! ### The orbit space `ℝ/ℤ₂` -/

/-- The orbit space `ℝ/ℤ₂` of `x ↦ -x`, with `ℤ₂ = ℤˣ`. -/
abbrev LineQuot := orbitRel.Quotient ℤˣ ℝ

theorem units_smul_eq (u : ℤˣ) (x : ℝ) : u • x = x ∨ u • x = -x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · left; simp
  · right; simp [Units.smul_def]

theorem lineQuot_mk_eq_iff {x y : ℝ} :
    (Quotient.mk _ x : LineQuot) = Quotient.mk _ y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Quotient.exact h
    change u • y = x at hu
    rcases units_smul_eq u y with h' | h'
    · left; rw [← hu, h']
    · right; rw [← hu, h']
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound ⟨-1, by simp [Units.smul_def]⟩

theorem lineQuot_mk_abs (x : ℝ) : (Quotient.mk _ |x| : LineQuot) = Quotient.mk _ x := by
  rw [lineQuot_mk_eq_iff]
  rcases le_total 0 x with h | h
  · left; exact abs_of_nonneg h
  · right; rw [abs_of_nonpos h]

/-- The function on `ℝ/ℤ₂` induced by an odd function on `ℝ`. -/
def liftOdd (F : ℝ → ℝ) (hF : ∀ x, F (-x) = -F x) : LineQuot → LineQuot :=
  Quotient.lift (fun x => (Quotient.mk _ (F x) : LineQuot)) fun x y hxy => by
    obtain ⟨u, hu⟩ := hxy
    change u • y = x at hu
    subst hu
    rcases units_smul_eq u y with h | h
    · rw [h]
    · rw [h, hF, lineQuot_mk_eq_iff]; right; rfl

theorem liftOdd_mk (F : ℝ → ℝ) (hF : ∀ x, F (-x) = -F x) (x : ℝ) :
    liftOdd F hF (Quotient.mk _ x) = Quotient.mk _ (F x) :=
  rfl

theorem continuous_liftOdd {F : ℝ → ℝ} (hF : ∀ x, F (-x) = -F x) (hc : Continuous F) :
    Continuous (liftOdd F hF) :=
  continuous_quot_lift _ (continuous_quot_mk.comp hc)

theorem symm_odd (F : ℝ ≃ₜ ℝ) (hF : ∀ x, F (-x) = -F x) (y : ℝ) : F.symm (-y) = -F.symm y := by
  apply F.injective
  rw [hF, F.apply_symm_apply, F.apply_symm_apply]

/-- **The homeomorphism of `ℝ/ℤ₂` induced by an odd homeomorphism of `ℝ`.** -/
def quotHomeomorph (F : ℝ ≃ₜ ℝ) (hF : ∀ x, F (-x) = -F x) : LineQuot ≃ₜ LineQuot where
  toFun := liftOdd F hF
  invFun := liftOdd F.symm (symm_odd F hF)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => simp [liftOdd_mk]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h x => simp [liftOdd_mk]
  continuous_toFun := continuous_liftOdd hF F.continuous
  continuous_invFun := continuous_liftOdd _ F.symm.continuous

/-! ### The structures `S_r` -/

/-- The point `(max t 0, ·)` of the half-space. -/
def toHalf (p : ℝ × Unit) : halfSpace Unit := ⟨(max p.1 0, p.2), mem_halfSpace.2 (le_max_right _ _)⟩

theorem toHalf_of_nonneg {p : ℝ × Unit} (hp : 0 ≤ p.1) : toHalf p = ⟨p, hp⟩ :=
  Subtype.ext (show ((max p.1 0, p.2) : ℝ × Unit) = p from Prod.ext (max_eq_left hp) rfl)

theorem toHalf_val (z : halfSpace Unit) : toHalf z.1 = z := toHalf_of_nonneg z.2

theorem continuous_toHalf : Continuous toHalf := by
  unfold toHalf
  exact ((continuous_fst.max continuous_const).prodMk continuous_snd).subtype_mk _

theorem halfUnit_ext {p q : halfSpace Unit} (h : (p : ℝ × Unit).1 = (q : ℝ × Unit).1) :
    p = q :=
  Subtype.ext (Prod.ext h (Subsingleton.elim _ _))

/-- `ψ_r[x] = |x|^r`. -/
def powToHalf (r : ℝ) : LineQuot → halfSpace Unit :=
  Quotient.lift (fun x : ℝ => (⟨(|x| ^ r, ()), Real.rpow_nonneg (abs_nonneg x) r⟩ :
      halfSpace Unit)) fun x y hxy => by
    obtain ⟨u, hu⟩ := hxy
    change u • y = x at hu
    subst hu
    rcases units_smul_eq u y with h | h <;> simp [h]

/-- `ψ_r⁻¹(t) = [t^{1/r}]`. -/
def halfToPow (r : ℝ) (p : halfSpace Unit) : LineQuot :=
  Quotient.mk _ ((p : ℝ × Unit).1 ^ r⁻¹)

/-- **The homeomorphism `ψ_r : ℝ/ℤ₂ → ℝ₊`, `[x] ↦ |x|^r`.** -/
def powHomeomorph (r : ℝ) (hr : 0 < r) : LineQuot ≃ₜ halfSpace Unit where
  toFun := powToHalf r
  invFun := halfToPow r
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change (Quotient.mk _ ((|x| ^ r) ^ r⁻¹) : LineQuot) = _
      rw [← Real.rpow_mul (abs_nonneg x), mul_inv_cancel₀ hr.ne', Real.rpow_one, lineQuot_mk_abs]
  right_inv p := by
    obtain ⟨⟨t, u⟩, ht⟩ := p
    apply halfUnit_ext
    change |t ^ r⁻¹| ^ r = t
    rw [abs_of_nonneg (Real.rpow_nonneg ht _), ← Real.rpow_mul ht, inv_mul_cancel₀ hr.ne',
      Real.rpow_one]
  continuous_toFun := continuous_quot_lift _
    ((((Real.continuous_rpow_const hr.le).comp continuous_abs).prodMk continuous_const).subtype_mk
      _)
  continuous_invFun := continuous_quot_mk.comp
    ((Real.continuous_rpow_const (inv_pos.2 hr).le).comp
      (continuous_fst.comp continuous_subtype_val))

theorem powHomeomorph_mk (r : ℝ) (hr : 0 < r) (x : ℝ) :
    ((powHomeomorph r hr (Quotient.mk _ x) : halfSpace Unit) : ℝ × Unit) = (|x| ^ r, ()) :=
  rfl

theorem powHomeomorph_symm_apply (r : ℝ) (hr : 0 < r) (p : halfSpace Unit) :
    (powHomeomorph r hr).symm p = Quotient.mk _ ((p : ℝ × Unit).1 ^ r⁻¹) :=
  rfl

/-- **The structure `S_r` on `ℝ/ℤ₂`** for which `ψ_r` is a diffeomorphism onto `ℝ₊` (with the
structure of Section VI.5). -/
def powStructure (r : ℝ) (hr : 0 < r) : FunctionalStructure LineQuot :=
  (halfSpaceStructure Unit).coinduced
    ⟨(powHomeomorph r hr).symm, (powHomeomorph r hr).symm.continuous⟩

/-- The function on `ℝ₊` corresponding under `ψ_r` to a function on `ℝ/ℤ₂` (values for `t < 0`
are those at `0`). -/
def halfConj (r : ℝ) (hr : 0 < r) (Φ : LineQuot → LineQuot) (p : ℝ × Unit) : ℝ × Unit :=
  (powHomeomorph r hr (Φ ((powHomeomorph r hr).symm (toHalf p))) : ℝ × Unit)

theorem halfConj_nonneg (r : ℝ) (hr : 0 < r) (Φ : LineQuot → LineQuot) (p : ℝ × Unit) :
    0 ≤ (halfConj r hr Φ p).1 :=
  (powHomeomorph r hr _).2

theorem halfConj_liftOdd {r : ℝ} (hr : 0 < r) (F : ℝ → ℝ) (hF : ∀ x, F (-x) = -F x)
    {p : ℝ × Unit} (hp : 0 ≤ p.1) :
    halfConj r hr (liftOdd F hF) p = (|F (p.1 ^ r⁻¹)| ^ r, ()) := by
  simp only [halfConj, toHalf_of_nonneg hp]
  rfl

/-- **A map of `ℝ/ℤ₂` is a morphism of `S_r` iff the corresponding function on `ℝ₊` is smooth.** -/
theorem isMorphism_powStructure_iff (r : ℝ) (hr : 0 < r) (Φ : C(LineQuot, LineQuot)) :
    (powStructure r hr).IsMorphism (powStructure r hr) Φ ↔ SmoothHalf (halfConj r hr Φ) := by
  set ψ := powHomeomorph r hr
  constructor
  · intro hΦ
    let f₀ : C((⊤ : TopologicalSpace.Opens LineQuot), ℝ) :=
      ⟨fun z => (ψ z.1 : ℝ × Unit).1,
        continuous_fst.comp
          (continuous_subtype_val.comp (ψ.continuous.comp continuous_subtype_val))⟩
    have hf₀ : f₀ ∈ (powStructure r hr).sections ⊤ := by
      intro p
      refine ⟨univ, univ_mem, Prod.fst, contDiffOn_fst, fun q _ => ?_⟩
      change (ψ (ψ.symm q) : ℝ × Unit).1 = _
      rw [ψ.apply_symm_apply]
    have h1 := hΦ ⊤ f₀ hf₀
    intro p _ hp
    obtain ⟨V, hV, g, hg, e⟩ := h1 ⟨⟨p, hp⟩, trivial⟩
    refine ⟨V, hV, fun q => (g q, ()), hg.prodMk contDiffOn_const, fun q hqV hq => ?_⟩
    have := e ⟨⟨q, hq⟩, trivial⟩ hqV
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    simp only [halfConj, toHalf_of_nonneg hq]
    exact this
  · intro hT U f hf
    rintro ⟨p, hp⟩
    have hp' : ψ.symm (ψ (Φ (ψ.symm p))) ∈ U := by rw [ψ.symm_apply_apply]; exact hp
    obtain ⟨W, hW, g₁, hg₁, e₁⟩ := hf ⟨ψ (Φ (ψ.symm p)), hp'⟩
    obtain ⟨V₁, hV₁, G, hG, eG⟩ := hT p.1 trivial p.2
    have hTp : halfConj r hr Φ p.1 = (ψ (Φ (ψ.symm p)) : ℝ × Unit) := by
      simp only [halfConj, toHalf_val]
      rfl
    have hGp : G p.1 = (ψ (Φ (ψ.symm p)) : ℝ × Unit) :=
      (eG p.1 (mem_of_mem_nhds hV₁) p.2).symm.trans hTp
    have hGc : ContinuousAt G p.1 := (hG.contDiffAt hV₁).continuousAt
    refine ⟨V₁ ∩ G ⁻¹' W, inter_mem hV₁ (hGc.preimage_mem_nhds (hGp ▸ hW)), g₁ ∘ G,
      hg₁.comp (hG.mono inter_subset_left) fun x hx => hx.2, ?_⟩
    rintro ⟨q, hq⟩ hqV
    have hq' : ψ.symm (ψ (Φ (ψ.symm q))) ∈ U := by rw [ψ.symm_apply_apply]; exact hq
    have hTq : halfConj r hr Φ q.1 = G q.1 := eG q.1 hqV.1 q.2
    have hTq' : halfConj r hr Φ q.1 = (ψ (Φ (ψ.symm q)) : ℝ × Unit) := by
      simp only [halfConj, toHalf_val]
      rfl
    have := e₁ ⟨ψ (Φ (ψ.symm q)), hq'⟩ (by rw [← hTq', hTq]; exact hqV.2)
    rw [Function.comp_apply, ← hTq, hTq', ← this]
    exact congrArg f (Subtype.ext (ψ.symm_apply_apply _).symm)

/-- **A homeomorphism of `ℝ/ℤ₂` is a diffeomorphism of `S_r` iff the corresponding functions on `ℝ₊`
are smooth.** -/
theorem isIso_powStructure_iff (r : ℝ) (hr : 0 < r) (e : LineQuot ≃ₜ LineQuot) :
    (powStructure r hr).IsIso (powStructure r hr) e ↔
      SmoothHalf (halfConj r hr e) ∧ SmoothHalf (halfConj r hr e.symm) :=
  and_congr (isMorphism_powStructure_iff r hr _) (isMorphism_powStructure_iff r hr _)

/-- **Natural structures** (Exercise VI.1): every equivariant diffeomorphism of `ℝ` induces a
diffeomorphism of `(ℝ/ℤ₂, S_r)`. -/
def IsNatural (r : ℝ) (hr : 0 < r) : Prop :=
  ∀ (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hF : ∀ x, F (-x) = -F x),
    (powStructure r hr).IsIso (powStructure r hr) (quotHomeomorph F.toHomeomorph hF)

/-- **Liftable structures** (Exercise VI.2): every diffeomorphism of `(ℝ/ℤ₂, S_r)` is induced by
an equivariant diffeomorphism of `ℝ`. -/
def IsLiftable (r : ℝ) (hr : 0 < r) : Prop :=
  ∀ e : LineQuot ≃ₜ LineQuot, (powStructure r hr).IsIso (powStructure r hr) e →
    ∃ (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hF : ∀ x, F (-x) = -F x),
      ∀ q, quotHomeomorph F.toHomeomorph hF q = e q

/-! ### Odd diffeomorphisms of `ℝ` -/

theorem contDiff_diffeo (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) : ContDiff ℝ ∞ F :=
  contMDiff_iff_contDiff.1 F.contMDiff

theorem deriv_diffeo_ne_zero (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (x : ℝ) : deriv F x ≠ 0 := by
  have h1 : HasDerivAt F (deriv F x) x :=
    ((contDiff_diffeo F).differentiable (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt F.symm (deriv F.symm (F x)) (F x) :=
    ((contDiff_diffeo F.symm).differentiable (by simp)).differentiableAt.hasDerivAt
  have h3 := h2.comp x h1
  have h4 : (F.symm ∘ F : ℝ → ℝ) = id := funext fun y => F.symm_apply_apply y
  rw [h4] at h3
  have := h3.unique (hasDerivAt_id x)
  intro h0
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- An odd diffeomorphism is `x u(x)` with `u` smooth, even and nowhere zero. -/
theorem odd_diffeo_divX (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hF : ∀ x, F (-x) = -F x) :
    ContDiff ℝ ∞ (divX F) ∧ (∀ x, F x = x * divX F x) ∧ (∀ x, divX F (-x) = divX F x) ∧
      ∀ x, divX F x ≠ 0 := by
  have hc := contDiff_diffeo F
  have h0 : F 0 = 0 := by have := hF 0; rw [neg_zero] at this; linarith
  have hspec : ∀ x, F x = x * divX F x := fun x => by rw [divX_spec hc x, h0, zero_add]
  refine ⟨contDiff_divX hc, hspec, fun x => ?_, fun x => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [neg_zero]
    · have := hF x
      rw [hspec, hspec] at this
      have : x * (divX F (-x) - divX F x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hx
      · linarith
  · rcases eq_or_ne x 0 with rfl | hx
    · intro hu
      have hd : HasDerivAt F (divX F 0) 0 := by
        have := (hasDerivAt_id (0 : ℝ)).mul
          ((contDiff_divX hc).differentiable (by simp) 0).hasDerivAt
        simp only [id, one_mul, zero_mul, add_zero] at this
        exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => hspec y)
      exact deriv_diffeo_ne_zero F 0 (hd.deriv.trans hu)
    · intro hu
      have : F x = F 0 := by rw [hspec x, hu, mul_zero, h0]
      exact hx (F.injective this)

/-! ### Exercise VI.1 -/

/-- For `r = 2/n` the function on `ℝ₊` induced by an odd diffeomorphism is smooth. -/
theorem smoothHalf_halfConj_of_odd {n : ℕ} (hn : 0 < n) (hr : 0 < (2 / n : ℝ))
    (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hF : ∀ x, F (-x) = -F x) :
    SmoothHalf (halfConj (2 / n) hr (liftOdd F hF)) := by
  obtain ⟨hu, hspec, heven, hne⟩ := odd_diffeo_divX F hF
  set u := divX F
  -- `u(x) = v(x²)` with `v` smooth
  have hsq : ContDiff ℝ ∞ fun q : ℝ × Unit => u √(q.1 ^ 2) := by
    have : (fun q : ℝ × Unit => u √(q.1 ^ 2)) = fun q => u q.1 := by
      funext q
      rw [Real.sqrt_sq_eq_abs]
      rcases le_total 0 q.1 with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, heven]
    rw [this]
    exact hu.comp contDiff_fst
  obtain ⟨v, hv, hvu⟩ := exists_contDiff_eqOn_of_contDiff_sq (f := fun p : ℝ × Unit => u √p.1) hsq
  have huv : ∀ s : ℝ, 0 ≤ s → u s = v (s ^ 2, ()) := by
    intro s hs
    have := hvu (s ^ 2, ()) (sq_nonneg s)
    simp only [Real.sqrt_sq hs] at this
    exact this
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (2 / n : ℝ)⁻¹ = n / 2 := by rw [inv_div]
  -- the smooth formula `t |v(tⁿ)|^{2/n}`
  set O : Set (ℝ × Unit) := {p | v (p.1 ^ n, ()) ≠ 0}
  have hO : IsOpen O :=
    isOpen_ne_fun (hv.continuous.comp ((continuous_fst.pow n).prodMk continuous_const))
      continuous_const
  have hpow : ∀ t : ℝ, 0 ≤ t → (t ^ (n / 2 : ℝ)) ^ 2 = t ^ n := by
    intro t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hOH : ∀ p : ℝ × Unit, 0 ≤ p.1 → p ∈ O := by
    intro p hp
    change v (p.1 ^ n, ()) ≠ 0
    rw [← hpow p.1 hp, ← huv _ (Real.rpow_nonneg hp _)]
    exact hne _
  let G : ℝ × Unit → ℝ × Unit := fun p => (p.1 * (v (p.1 ^ n, ()) ^ 2) ^ (1 / n : ℝ), ())
  have hG : ContDiffOn ℝ ∞ G O := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.prodMk ?_ contDiffAt_const
    refine contDiffAt_fst.mul (ContDiffAt.rpow_const_of_ne ?_ (pow_ne_zero 2 hp))
    exact ((hv.comp ((contDiff_fst.pow n).prodMk contDiff_const)).pow 2).contDiffAt
  intro p _ hp
  refine ⟨O, hO.mem_nhds (hOH p hp), G, hG, fun q _ hq => ?_⟩
  rw [halfConj_liftOdd hr F hF hq]
  refine Prod.ext ?_ rfl
  simp only [G]
  have ht : 0 ≤ q.1 := hq
  rw [hinv]
  have hs : 0 ≤ q.1 ^ (n / 2 : ℝ) := Real.rpow_nonneg ht _
  have hs2 : (q.1 ^ (n / 2 : ℝ)) ^ 2 = q.1 ^ n := hpow q.1 ht
  have hst : (q.1 ^ (n / 2 : ℝ)) ^ (2 / n : ℝ) = q.1 := by
    rw [← Real.rpow_mul ht, show (n / 2 : ℝ) * (2 / n) = 1 by field_simp, Real.rpow_one]
  rw [hspec, huv _ hs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg hs, hst,
    hs2]
  congr 1
  rw [← sq_abs, ← Real.rpow_natCast (|v (q.1 ^ n, ())|) 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  push_cast
  ring

/-- **The diffeomorphism `x ↦ x + x³` of `ℝ`.** -/
def cubeDiffeo : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  let hmono : StrictMono fun x : ℝ => x + x ^ 3 :=
    strictMono_id.add (Odd.strictMono_pow (by decide))
  have hc : Continuous fun x : ℝ => x + x ^ 3 := by fun_prop
  have htop : Tendsto (fun x : ℝ => x + x ^ 3) atTop atTop :=
    tendsto_id.atTop_add_atTop (tendsto_pow_atTop (by decide))
  have hbot : Tendsto (fun x : ℝ => x + x ^ 3) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ => -x + (-x) ^ 3) atBot atTop :=
      htop.comp tendsto_neg_atBot_atTop
    have h2 := tendsto_neg_atTop_atBot.comp h1
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply]
    ring
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ hmono (hc.surjective htop hbot)
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x + x ^ 3) (1 + 3 * x ^ 2) x := fun x => by
    convert (hasDerivAt_id' x).add (hasDerivAt_pow 3 x) using 1
  have hcd : ContDiff ℝ ∞ fun x : ℝ => x + x ^ 3 := by fun_prop
  { toEquiv := e.toEquiv
    contMDiff_toFun := contMDiff_iff_contDiff.2 hcd
    contMDiff_invFun := contMDiff_iff_contDiff.2 <|
      Homeomorph.contDiff_symm_deriv e.toHomeomorph (f' := fun x => 1 + 3 * x ^ 2)
        (fun x => by positivity) hd hcd }

theorem cubeDiffeo_apply (x : ℝ) : cubeDiffeo x = x + x ^ 3 :=
  rfl

theorem cubeDiffeo_odd (x : ℝ) : cubeDiffeo (-x) = -cubeDiffeo x := by
  simp only [cubeDiffeo_apply]
  ring

/-- **Naturality forces `r = 2/n`.** -/
theorem exists_nat_of_isNatural {r : ℝ} {hr : 0 < r} (h : IsNatural r hr) :
    ∃ n : ℕ, 0 < n ∧ r = 2 / n := by
  have hT := ((isIso_powStructure_iff r hr _).1 (h cubeDiffeo cubeDiffeo_odd)).1
  obtain ⟨G, hG, hGT⟩ := smoothHalf_iff_exists_contDiff.1 hT
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 2 * r⁻¹ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; positivity
  set g₀ : ℝ → ℝ := fun t => (G (t, ())).1
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_fst.comp (hG.comp (contDiff_id.prodMk contDiff_const))
  have hval : ∀ t : ℝ, 0 ≤ t → g₀ t = t * (1 + t ^ a) ^ r := by
    intro t ht
    have := hGT (t, ()) ht
    simp only [g₀, ← this]
    change (halfConj r hr (liftOdd cubeDiffeo cubeDiffeo_odd) (t, ())).1 = _
    rw [halfConj_liftOdd hr _ _ (show 0 ≤ (t, ()).1 from ht)]
    simp only [cubeDiffeo_apply]
    set s := t ^ r⁻¹
    have hs : 0 ≤ s := Real.rpow_nonneg ht _
    have hs2 : s ^ 2 = t ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht, ha_def]
      congr 1
      push_cast
      ring
    rw [show s + s ^ 3 = s * (1 + s ^ 2) by ring, hs2, abs_of_nonneg (by positivity),
      Real.mul_rpow hs (by positivity), ← Real.rpow_mul ht, inv_mul_cancel₀ hr.ne',
      Real.rpow_one]
  have h0 : g₀ 0 = 0 := by rw [hval 0 le_rfl]; simp
  set q := divX g₀
  have hq : ContDiff ℝ ∞ q := contDiff_divX hg₀
  have hqv : ∀ t : ℝ, 0 < t → q t = (1 + t ^ a) ^ r := by
    intro t ht
    have := divX_spec hg₀ t
    rw [h0, zero_add, hval t ht.le] at this
    exact (mul_left_cancel₀ ht.ne' this).symm
  have hq1 : 1 ≤ q 0 := by
    have hcl := (isClosed_le continuous_const hq.continuous).closure_subset_iff.2
      (show Ioi (0 : ℝ) ⊆ {t | 1 ≤ q t} from fun t (ht : 0 < t) => by
        change 1 ≤ q t
        rw [hqv t ht]
        exact Real.one_le_rpow (by linarith [Real.rpow_nonneg ht.le a]) hr.le)
    rw [closure_Ioi] at hcl
    exact hcl (le_refl (0 : ℝ))
  have hk : ContDiffAt ℝ ∞ (fun t => q t ^ r⁻¹ - 1) 0 :=
    (hq.contDiffAt.rpow_const_of_ne (by linarith)).sub contDiffAt_const
  obtain ⟨n, hn⟩ := exists_nat_eq_of_contDiffAt one_pos hk fun t ht => by
    rw [hqv t ht.1, ← Real.rpow_mul (by have := Real.rpow_nonneg ht.1.le a; linarith),
      mul_inv_cancel₀ hr.ne', Real.rpow_one]
    ring
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero] at hn; linarith
    · exact h0
  refine ⟨n, hnpos, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← hn, ha_def]
  field_simp

/-- **For `r = 2/n` the structure is natural.** -/
theorem isNatural_of_eq {n : ℕ} (hn : 0 < n) (hr : 0 < (2 / n : ℝ)) : IsNatural (2 / n) hr := by
  intro F hF
  rw [isIso_powStructure_iff]
  refine ⟨smoothHalf_halfConj_of_odd hn hr F hF, ?_⟩
  exact smoothHalf_halfConj_of_odd hn hr F.symm (symm_odd F.toHomeomorph hF)

/-- **Exercise VI.1**, Bredon, *Introduction to Compact Transformation Groups*, Exercise VI.1
(p. 366): the structure `S_r` on `ℝ/ℤ₂` is natural iff `r = 2/n` for an integer `n`. -/
theorem isNatural_iff (r : ℝ) (hr : 0 < r) : IsNatural r hr ↔ ∃ n : ℕ, 0 < n ∧ r = 2 / n := by
  refine ⟨exists_nat_of_isNatural, ?_⟩
  rintro ⟨n, hn, rfl⟩
  exact isNatural_of_eq hn hr

/-- **Exercise VI.1 with an integer `n`.** -/
theorem isNatural_iff_int (r : ℝ) (hr : 0 < r) : IsNatural r hr ↔ ∃ n : ℤ, r = 2 / n := by
  rw [isNatural_iff]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, by push_cast; rfl⟩
  · rintro ⟨n, rfl⟩
    have hn : (0 : ℝ) < n := by
      by_contra h
      push Not at h
      have := div_nonpos_of_nonneg_of_nonpos zero_le_two h
      linarith
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    refine ⟨n.toNat, by omega, ?_⟩
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn'.le).symm

/-! ### Exercise VI.2 -/

/-- **A homeomorphism of `ℝ₊ = ℝ₊ × ℝ⁰` fixes `0`.** -/
theorem halfHomeomorph_zero (h : halfSpace Unit ≃ₜ halfSpace Unit) :
    h ⟨(0, ()), mem_halfSpace.2 le_rfl⟩ = ⟨(0, ()), mem_halfSpace.2 le_rfl⟩ := by
  set z : halfSpace Unit := ⟨(0, ()), mem_halfSpace.2 le_rfl⟩
  by_contra hne
  set p := h z
  have hpos : ∀ w : halfSpace Unit, w ≠ z → 0 < (w : ℝ × Unit).1 := fun w hw =>
    lt_of_le_of_ne w.2 fun h0 => hw (halfUnit_ext h0.symm)
  have hp := hpos p hne
  set ι : ℝ → halfSpace Unit := fun t => toHalf (t, ())
  have hι : Continuous ι := continuous_toHalf.comp (continuous_id.prodMk continuous_const)
  set A := ι '' Ioi 0
  have hA : ∀ w : halfSpace Unit, w ≠ z → w ∈ A := fun w hw =>
    ⟨(w : ℝ × Unit).1, hpos w hw, by simp only [ι]; rw [toHalf_of_nonneg w.2]⟩
  have hAz : ∀ w ∈ A, w ≠ z := by
    rintro w ⟨t, ht, rfl⟩ hw
    have := congrArg (fun w : halfSpace Unit => (w : ℝ × Unit).1) hw
    simp only [ι, toHalf, z] at this
    rw [max_eq_left (le_of_lt ht)] at this
    exact (ne_of_gt ht) this
  set B := (fun w : halfSpace Unit => (w : ℝ × Unit).1) '' (h '' A)
  have hB : IsPreconnected B :=
    ((isPreconnected_Ioi.image ι hι.continuousOn).image h h.continuous.continuousOn).image _
      (continuous_fst.comp continuous_subtype_val).continuousOn
  have h0B : (0 : ℝ) ∈ B := by
    refine ⟨z, ⟨h.symm z, hA _ fun hz => hne ?_, h.apply_symm_apply z⟩, rfl⟩
    have := congrArg h hz
    rw [h.apply_symm_apply] at this
    exact this.symm
  have h1B : (p : ℝ × Unit).1 + 1 ∈ B := by
    set w := ι ((p : ℝ × Unit).1 + 1)
    have hw1 : (w : ℝ × Unit).1 = (p : ℝ × Unit).1 + 1 := max_eq_left (by linarith)
    refine ⟨w, ⟨h.symm w, hA _ fun hz => ?_, h.apply_symm_apply w⟩, hw1⟩
    have : w = p := by rw [← h.apply_symm_apply w, hz]
    rw [this] at hw1
    linarith
  obtain ⟨w, ⟨y, hyA, rfl⟩, hy⟩ :=
    hB.Icc_subset h0B h1B ⟨hp.le, by linarith⟩
  exact hAz y hyA (h.injective (halfUnit_ext hy))

/-- The homeomorphism of `ℝ₊` corresponding to a homeomorphism of `ℝ/ℤ₂`. -/
def halfHomeomorph (r : ℝ) (hr : 0 < r) (e : LineQuot ≃ₜ LineQuot) :
    halfSpace Unit ≃ₜ halfSpace Unit :=
  ((powHomeomorph r hr).symm.trans e).trans (powHomeomorph r hr)

theorem halfConj_eq (r : ℝ) (hr : 0 < r) (e : LineQuot ≃ₜ LineQuot) (p : ℝ × Unit) :
    halfConj r hr e p = (halfHomeomorph r hr e (toHalf p) : ℝ × Unit) :=
  rfl

/-- **A diffeomorphism of `(ℝ/ℤ₂, S_r)` as a diffeomorphism of `ℝ₊` fixing the boundary.** -/
def isoHalfDiffeo (r : ℝ) (hr : 0 < r) (e : LineQuot ≃ₜ LineQuot)
    (he : (powStructure r hr).IsIso (powStructure r hr) e) : HalfDiffeo Unit where
  toFun := halfConj r hr e
  invFun := halfConj r hr e.symm
  mapsTo_toFun _ _ := halfConj_nonneg r hr _ _
  mapsTo_invFun _ _ := halfConj_nonneg r hr _ _
  left_inv p hp := by
    simp only [halfConj, toHalf_val, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply,
      toHalf_of_nonneg hp]
  right_inv p hp := by
    simp only [halfConj, toHalf_val, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply,
      toHalf_of_nonneg hp]
  smooth_toFun := ((isIso_powStructure_iff r hr e).1 he).1
  smooth_invFun := ((isIso_powStructure_iff r hr e).1 he).2

theorem isoHalfDiffeo_fixesBoundary (r : ℝ) (hr : 0 < r) (e : LineQuot ≃ₜ LineQuot)
    (he : (powStructure r hr).IsIso (powStructure r hr) e) :
    (isoHalfDiffeo r hr e he).FixesBoundary := by
  intro y
  change halfConj r hr e (0, y) = (0, y)
  rw [halfConj_eq, toHalf_of_nonneg (show (0 : ℝ) ≤ (0, y).1 from le_rfl)]
  have := halfHomeomorph_zero (halfHomeomorph r hr e)
  rw [Subsingleton.elim y ()]
  exact congrArg Subtype.val this

/-- The odd function `x ↦ x c(x^{2m})^{1/(2m)}` lifting a diffeomorphism of `(ℝ/ℤ₂, S_{2m})`. -/
def liftFun (m : ℕ) (c : ℝ × Unit → ℝ) (x : ℝ) : ℝ :=
  x * c (x ^ (2 * m), ()) ^ ((2 * m : ℝ)⁻¹)

theorem liftFun_spec {m : ℕ} (hr : 0 < (2 * m : ℝ)) (e : LineQuot ≃ₜ LineQuot)
    (he : (powStructure (2 * m) hr).IsIso (powStructure (2 * m) hr) e) :
    ∃ c : ℝ × Unit → ℝ, ContDiff ℝ ∞ c ∧ (∀ p : ℝ × Unit, 0 ≤ p.1 → 0 < c p) ∧
      ∀ x, (Quotient.mk _ (liftFun m c x) : LineQuot) = e (Quotient.mk _ x) := by
  set f := isoHalfDiffeo _ hr e he
  have hf := isoHalfDiffeo_fixesBoundary _ hr e he
  obtain ⟨F, hF, hfF, c, hc, hcF⟩ := exists_quot_of_fixesBoundary f hf
  have hcpos := quot_pos f hf hfF hc hcF hF
  refine ⟨c, hc, hcpos, fun x => ?_⟩
  apply (powHomeomorph _ hr).injective
  apply halfUnit_ext
  rw [powHomeomorph_mk]
  have hx : |x| ^ (2 * m : ℝ) = x ^ (2 * m) := by
    rw [show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      Even.pow_abs ⟨m, by ring⟩]
  have h1 : (powHomeomorph _ hr (e (Quotient.mk _ x)) : ℝ × Unit) =
      f.toFun (|x| ^ (2 * m : ℝ), ()) := by
    change _ = halfConj _ hr e _
    rw [halfConj_eq, toHalf_of_nonneg (show 0 ≤ (|x| ^ (2 * m : ℝ), ()).1 from
      Real.rpow_nonneg (abs_nonneg x) _)]
    change _ = (powHomeomorph _ hr (e (halfToPow _ _)) : ℝ × Unit)
    simp only [halfToPow]
    rw [← Real.rpow_mul (abs_nonneg x), mul_inv_cancel₀ hr.ne', Real.rpow_one, lineQuot_mk_abs]
  rw [h1, hfF _ (Real.rpow_nonneg (abs_nonneg x) _), hcF, hx]
  simp only [liftFun]
  have hcp : 0 < c (x ^ (2 * m), ()) := hcpos _ (Even.pow_nonneg ⟨m, two_mul m⟩ x)
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hx,
    abs_of_pos (Real.rpow_pos_of_pos hcp _), ← Real.rpow_mul hcp.le, inv_mul_cancel₀ hr.ne',
    Real.rpow_one]

theorem contDiff_liftFun (m : ℕ) {c : ℝ × Unit → ℝ} (hc : ContDiff ℝ ∞ c)
    (hcpos : ∀ p : ℝ × Unit, 0 ≤ p.1 → 0 < c p) : ContDiff ℝ ∞ (liftFun m c) :=
  contDiff_id.mul ((hc.comp ((contDiff_id.pow _).prodMk contDiff_const)).rpow_const_of_ne
    fun x => (hcpos _ (Even.pow_nonneg ⟨m, two_mul m⟩ x)).ne')

theorem liftFun_odd (m : ℕ) (c : ℝ × Unit → ℝ) (x : ℝ) :
    liftFun m c (-x) = -liftFun m c x := by
  have he : Even (2 * m) := ⟨m, two_mul m⟩
  simp only [liftFun, he.neg_pow]
  ring

/-- **For `r = 2m` the structure is liftable.** -/
theorem isLiftable_of_eq {m : ℕ} (hr : 0 < (2 * m : ℝ)) :
    IsLiftable (2 * m) hr := by
  intro e he
  have he' : (powStructure (2 * m) hr).IsIso (powStructure (2 * m) hr) e.symm := ⟨he.2, he.1⟩
  obtain ⟨c, hc, hcpos, hce⟩ := liftFun_spec hr e he
  obtain ⟨c', hc', hcpos', hce'⟩ := liftFun_spec hr e.symm he'
  have hsign : ∀ (c : ℝ × Unit → ℝ), (∀ p : ℝ × Unit, 0 ≤ p.1 → 0 < c p) →
      ∀ x, ∃ k : ℝ, 0 < k ∧ liftFun m c x = x * k := fun c hcpos x =>
    ⟨_, Real.rpow_pos_of_pos (hcpos _ (Even.pow_nonneg ⟨m, two_mul m⟩ x)) _, rfl⟩
  have hinv : ∀ (c c' : ℝ × Unit → ℝ), (∀ p : ℝ × Unit, 0 ≤ p.1 → 0 < c p) →
      (∀ p : ℝ × Unit, 0 ≤ p.1 → 0 < c' p) →
      (∀ x, (Quotient.mk _ (liftFun m c' (liftFun m c x)) : LineQuot) = Quotient.mk _ x) →
      ∀ x, liftFun m c' (liftFun m c x) = x := by
    intro c c' hcpos hcpos' hq x
    rcases lineQuot_mk_eq_iff.1 (hq x) with h | h
    · exact h
    · obtain ⟨k, hk, hk'⟩ := hsign c hcpos x
      obtain ⟨k', hk2, hk2'⟩ := hsign c' hcpos' (liftFun m c x)
      rw [hk2', hk'] at h
      have : x * (k * k' + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · rw [h0]; simp only [liftFun]; simp
      · nlinarith [mul_pos hk hk2]
  have hl : ∀ x, liftFun m c' (liftFun m c x) = x := hinv c c' hcpos hcpos' fun x => by
    rw [hce', hce, e.symm_apply_apply]
  have hr' : ∀ x, liftFun m c (liftFun m c' x) = x := hinv c' c hcpos' hcpos fun x => by
    rw [hce, hce', e.apply_symm_apply]
  let F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := liftFun m c
      invFun := liftFun m c'
      left_inv := hl
      right_inv := hr'
      contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_liftFun m hc hcpos)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_liftFun m hc' hcpos') }
  refine ⟨F, liftFun_odd m c, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h x => exact hce x

/-- The diffeomorphism `t ↦ t + t²` of `ℝ₊ = ℝ₊ × ℝ⁰`. -/
def quadHalf : halfSpace Unit ≃ₜ halfSpace Unit where
  toFun p := ⟨((p : ℝ × Unit).1 + (p : ℝ × Unit).1 ^ 2, ()), by
    have := p.2; change 0 ≤ (p : ℝ × Unit).1 at this; change 0 ≤ _ + _; positivity⟩
  invFun p := ⟨((√(1 + 4 * (p : ℝ × Unit).1) - 1) / 2, ()), by
    have := p.2; change 0 ≤ (p : ℝ × Unit).1 at this
    change 0 ≤ (_ - _) / 2
    have : 1 ≤ √(1 + 4 * (p : ℝ × Unit).1) := Real.one_le_sqrt.2 (by linarith)
    linarith⟩
  left_inv p := by
    apply halfUnit_ext
    have hp : 0 ≤ (p : ℝ × Unit).1 := p.2
    change (√(1 + 4 * ((p : ℝ × Unit).1 + (p : ℝ × Unit).1 ^ 2)) - 1) / 2 = _
    rw [show 1 + 4 * ((p : ℝ × Unit).1 + (p : ℝ × Unit).1 ^ 2) =
      (1 + 2 * (p : ℝ × Unit).1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  right_inv p := by
    apply halfUnit_ext
    have hp : 0 ≤ (p : ℝ × Unit).1 := p.2
    change (√(1 + 4 * (p : ℝ × Unit).1) - 1) / 2 + ((√(1 + 4 * (p : ℝ × Unit).1) - 1) / 2) ^ 2 = _
    have := Real.sq_sqrt (show 0 ≤ 1 + 4 * (p : ℝ × Unit).1 by linarith)
    nlinarith [this]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_fst.comp continuous_subtype_val).add
      ((continuous_fst.comp continuous_subtype_val).pow 2)).prodMk continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((((continuous_const.add (continuous_const.mul
      (continuous_fst.comp continuous_subtype_val))).sqrt).sub continuous_const).div_const
        _).prodMk continuous_const

/-- **Liftability forces `r = 2m`.** -/
theorem exists_nat_of_isLiftable {r : ℝ} {hr : 0 < r} (h : IsLiftable r hr) :
    ∃ m : ℕ, 0 < m ∧ r = 2 * m := by
  set e : LineQuot ≃ₜ LineQuot :=
    ((powHomeomorph r hr).trans quadHalf).trans (powHomeomorph r hr).symm
  have hconj : ∀ p, halfConj r hr e p = (quadHalf (toHalf p) : ℝ × Unit) := fun p => by
    simp only [halfConj, e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  have hconj' : ∀ p, halfConj r hr e.symm p = (quadHalf.symm (toHalf p) : ℝ × Unit) := fun p => by
    simp only [halfConj, e, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
      Homeomorph.apply_symm_apply]
  have he : (powStructure r hr).IsIso (powStructure r hr) e := by
    rw [isIso_powStructure_iff]
    constructor
    · refine smoothHalf_of_exists_contDiff (g := fun p => (p.1 + p.1 ^ 2, ())) ?_ ?_
      · fun_prop
      · intro p hp
        rw [hconj, toHalf_of_nonneg hp]
        rfl
    · intro p _ hp
      set O : Set (ℝ × Unit) := {q | 0 < 1 + 4 * q.1}
      have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
      refine ⟨O, hO.mem_nhds (show 0 < 1 + 4 * p.1 by linarith), fun q =>
        ((√(1 + 4 * q.1) - 1) / 2, ()), ?_, fun q _ hq => ?_⟩
      · intro q hq
        refine ContDiffAt.contDiffWithinAt (ContDiffAt.prodMk ?_ contDiffAt_const)
        have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × Unit => 1 + 4 * q.1) q := by fun_prop
        exact ((h4.sqrt (ne_of_gt hq)).sub contDiffAt_const).div_const _
      · rw [hconj', toHalf_of_nonneg hq]
        rfl
  obtain ⟨F, hF, hFe⟩ := h e he
  have hFc := contDiff_diffeo F
  have hrel : ∀ x, |F x| ^ r = |x| ^ r + (|x| ^ r) ^ 2 := by
    intro x
    have := congrArg (fun q => ((powHomeomorph r hr q : halfSpace Unit) : ℝ × Unit).1)
      (hFe (Quotient.mk _ x))
    simp only [e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply] at this
    exact this
  obtain ⟨hu, hspec, heven, -⟩ := odd_diffeo_divX F hF
  set u := divX F
  have hux : ∀ x, x ≠ 0 → |u x| ^ r = 1 + |x| ^ r := by
    intro x hx
    have h1 := hrel x
    rw [hspec, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at h1
    have hxr : 0 < |x| ^ r := Real.rpow_pos_of_pos (abs_pos.2 hx) _
    have : |x| ^ r * (|u x| ^ r - (1 + |x| ^ r)) = 0 := by rw [mul_sub]; nlinarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hxr.ne'
    · linarith
  have hu0 : |u 0| ^ r = 1 := by
    have hc1 : Continuous fun x => |u x| ^ r :=
      (Real.continuous_rpow_const hr.le).comp (continuous_abs.comp hu.continuous)
    have hc2 : Continuous fun x : ℝ => 1 + |x| ^ r :=
      continuous_const.add ((Real.continuous_rpow_const hr.le).comp continuous_abs)
    have hcl := (isClosed_eq hc1 hc2).closure_subset_iff.2
      (show Ioi (0 : ℝ) ⊆ {x | |u x| ^ r = 1 + |x| ^ r} from fun x (hx : 0 < x) =>
        hux x hx.ne')
    rw [closure_Ioi] at hcl
    have := hcl (le_refl (0 : ℝ))
    simp only [Set.mem_ofPred_eq, abs_zero, Real.zero_rpow hr.ne', add_zero] at this
    exact this
  have hu0' : u 0 ≠ 0 := by
    intro h0
    rw [h0, abs_zero, Real.zero_rpow hr.ne'] at hu0
    exact zero_ne_one hu0
  set w : ℝ → ℝ := fun x => (u x ^ 2) ^ (r / 2) - 1
  have hwabs : ∀ x, w x = |u x| ^ r - 1 := fun x => by
    simp only [w]
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 2
    push_cast
    ring
  have hw : ContDiffAt ℝ ∞ w 0 :=
    ((hu.contDiffAt.pow 2).rpow_const_of_ne (pow_ne_zero 2 hu0')).sub contDiffAt_const
  have hwpow : ∀ t ∈ Ioo (0 : ℝ) 1, w t = t ^ r := fun t ht => by
    rw [hwabs, hux t ht.1.ne', abs_of_pos ht.1]
    ring
  obtain ⟨k, hk⟩ := exists_nat_eq_of_contDiffAt one_pos hw hwpow
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero] at hk; linarith
    · exact h0
  -- `k` is even, since `w` is even and its `k`-th derivative at `0` is `k!`
  have hfac := iteratedDeriv_eq_factorial_of_contDiffAt one_pos hw fun t ht => by
    rw [hwpow t ht, hk]
  have hweven : (fun x => w (-x)) = w := by
    funext x
    simp only [w, heven]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · refine ⟨m, by omega, ?_⟩
    rw [hk, hm]
    push_cast
    ring
  · exfalso
    have h1 := iteratedDeriv_comp_neg k w 0
    rw [hweven, neg_zero, hodd.neg_one_pow, neg_one_smul] at h1
    rw [hfac] at h1
    have : (k ! : ℝ) = 0 := by linarith
    exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)) this

/-- **Exercise VI.2**, Bredon, *Introduction to Compact Transformation Groups*, Exercise VI.2
(p. 366): the structure `S_r` on `ℝ/ℤ₂` is liftable iff `r = 2m` for an integer `m`. -/
theorem isLiftable_iff (r : ℝ) (hr : 0 < r) :
    IsLiftable r hr ↔ ∃ m : ℕ, 0 < m ∧ r = 2 * m := by
  refine ⟨exists_nat_of_isLiftable, ?_⟩
  rintro ⟨m, -, rfl⟩
  exact isLiftable_of_eq hr

/-- **Exercise VI.2 with an integer `m`.** -/
theorem isLiftable_iff_int (r : ℝ) (hr : 0 < r) : IsLiftable r hr ↔ ∃ m : ℤ, r = 2 * m := by
  rw [isLiftable_iff]
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, by push_cast; rfl⟩
  · rintro ⟨m, rfl⟩
    have hm : (0 : ℤ) < m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    refine ⟨m.toNat, by omega, ?_⟩
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hm.le).symm

end TopComb.Whitney
