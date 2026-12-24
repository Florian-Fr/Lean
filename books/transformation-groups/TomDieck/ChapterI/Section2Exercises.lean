module

public import TopComb.TransformationGroups.BasicExamples.BurnsideProducts
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceModels
public import TopComb.TransformationGroups.FixedPointSets
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.RepresentationTheory.Basic

/-!
# Chapter I, Section 2: exercises

Exercises 1–9 and 13 of (2.19) in Chapter I of T. tom Dieck, *Transformation Groups* (pp. 19–21).

Orbit spaces are `MulAction.orbitRel.Quotient G X`, and a fundamental domain is a subset which maps
bijectively onto the orbit space (`TopComb.IsOrbitFundamentalDomain`). The group `ℤ/2` is `ℤˣ`, and
`ℤ/m` in Exercise 3 is `Multiplicative (ZMod m)`.
-/

@[expose] public section

open Set Topology MulAction TensorProduct

namespace TomDieck

/-! ### Exercises 1–3: orbit spaces of actions on `ℝ` and `ℂ` -/

/-- **Exercise I.(2.19).1** (p. 19). The orbit space of the action `(±1, x) ↦ ±x` of `ℤ/2` on `ℝ`
is `[0, ∞[`, by the map `x ↦ |x|`, and `[0, ∞[ ⊆ ℝ` is a fundamental domain. -/
theorem exercise_I_2_19_1 :
    (∃ e : orbitRel.Quotient ℤˣ ℝ ≃ₜ Ici (0 : ℝ),
      ∀ x : ℝ, (e (Quotient.mk (orbitRel ℤˣ ℝ) x) : ℝ) = |x|) ∧
      TopComb.IsOrbitFundamentalDomain ℤˣ (Ici (0 : ℝ)) := by
  have h : ∀ x y : ℝ, |x| = |y| ↔ x ∈ orbit ℤˣ y := by
    intro x y
    rw [abs_eq_abs]
    constructor
    · rintro (rfl | rfl)
      · exact mem_orbit_self _
      · exact ⟨-1, by simp⟩
    · rintro ⟨u, rfl⟩
      obtain rfl | rfl := Int.units_eq_one_or u <;> simp
  let f : ℝ → Ici (0 : ℝ) := fun x => ⟨|x|, abs_nonneg x⟩
  have hf : IsQuotientMap f := .of_inverse (f := Subtype.val) continuous_subtype_val
    (continuous_abs.subtype_mk _) fun x => Subtype.ext (abs_of_nonneg x.2)
  refine ⟨⟨TopComb.orbitSpaceHomeomorph f hf fun x y => Subtype.ext_iff.trans (h x y),
    fun _ => rfl⟩, TopComb.isOrbitFundamentalDomain_iff.2 fun x =>
    ⟨|x|, ⟨abs_nonneg x, (h _ _).1 (abs_abs x)⟩, fun y hy => ?_⟩⟩
  rw [← (h _ _).2 hy.2, abs_of_nonneg hy.1]

/-- **Exercise I.(2.19).2** (p. 19). The orbit space of the action of `S¹` on `ℂ` by multiplication
is `[0, ∞[`, by the map `z ↦ |z|`, and the set of the real numbers `r ≥ 0` in `ℂ` is a fundamental
domain. -/
theorem exercise_I_2_19_2 :
    (∃ e : orbitRel.Quotient Circle ℂ ≃ₜ Ici (0 : ℝ),
      ∀ z : ℂ, (e (Quotient.mk (orbitRel Circle ℂ) z) : ℝ) = ‖z‖) ∧
      TopComb.IsOrbitFundamentalDomain Circle ((fun r : ℝ => (r : ℂ)) '' Ici 0) := by
  have h : ∀ x y : ℂ, ‖x‖ = ‖y‖ ↔ x ∈ orbit Circle y := by
    intro x y
    constructor
    · intro hxy
      by_cases hy : y = 0
      · subst hy
        rw [norm_zero, norm_eq_zero] at hxy
        rw [hxy]; exact mem_orbit_self _
      · refine ⟨⟨x / y, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, hxy, div_self (norm_ne_zero_iff.2 hy)])⟩, ?_⟩
        change (x / y) * y = x
        exact div_mul_cancel₀ x hy
    · rintro ⟨u, rfl⟩
      change ‖(u : ℂ) * y‖ = ‖y‖
      rw [norm_mul, Circle.norm_coe, one_mul]
  let f : ℂ → Ici (0 : ℝ) := fun x => ⟨‖x‖, norm_nonneg x⟩
  have hf : IsQuotientMap f := .of_inverse (f := fun r : Ici (0 : ℝ) => ((r : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp continuous_subtype_val) (continuous_norm.subtype_mk _)
    fun x => Subtype.ext (Complex.norm_of_nonneg x.2)
  refine ⟨⟨TopComb.orbitSpaceHomeomorph f hf fun x y => Subtype.ext_iff.trans (h x y),
    fun _ => rfl⟩, TopComb.isOrbitFundamentalDomain_iff.2 fun x =>
    ⟨(‖x‖ : ℂ), ⟨⟨_, norm_nonneg x, rfl⟩, (h _ _).1 (by simp)⟩, ?_⟩⟩
  rintro _ ⟨⟨r, hr, rfl⟩, hx⟩
  rw [← (h _ _).2 hx, Complex.norm_of_nonneg hr]

/-- The action of `ℤ/m` on `ℂ` by the powers of `ζ = exp(2πi/m)`, `(k, z) ↦ ζᵏ z`. -/
noncomputable abbrev rootOfUnityMulAction (m : ℕ) [NeZero m] :
    MulAction (Multiplicative (ZMod m)) ℂ :=
  MulAction.compHom ℂ (ZMod.stdAddChar (N := m)).toMonoidHom

/-- **Exercise I.(2.19).3** (pp. 19–20). For `m ≥ 1` and `ζ = exp(2πi/m)`, the orbit space of the
action `(k, z) ↦ ζᵏ z` of `ℤ/m` on `ℂ` is `ℂ`, and the orbit map `ℂ → ℂ` is `z ↦ zᵐ`. -/
theorem exercise_I_2_19_3 (m : ℕ) [NeZero m] :
    letI := rootOfUnityMulAction m
    (∀ (k : ℤ) (z : ℂ), Multiplicative.ofAdd (k : ZMod m) • z =
        Complex.exp (2 * Real.pi * Complex.I / m) ^ k * z) ∧
      ∃ e : orbitRel.Quotient (Multiplicative (ZMod m)) ℂ ≃ₜ ℂ,
        ∀ z : ℂ, e (Quotient.mk (orbitRel (Multiplicative (ZMod m)) ℂ) z) = z ^ m := by
  let := rootOfUnityMulAction m
  have hm : m ≠ 0 := NeZero.ne m
  have hsmul : ∀ (k : ℤ) (z : ℂ), Multiplicative.ofAdd (k : ZMod m) • z =
      Complex.exp (2 * Real.pi * Complex.I / m) ^ k * z := by
    intro k z
    change ZMod.stdAddChar (k : ZMod m) * z = _
    rw [ZMod.stdAddChar_coe, ← Complex.exp_int_mul]
    congr 2; ring
  have hprim := Complex.isPrimitiveRoot_exp m hm
  have h : ∀ x y : ℂ, x ^ m = y ^ m ↔ x ∈ orbit (Multiplicative (ZMod m)) y := by
    intro x y
    constructor
    · intro hxy
      by_cases hy : y = 0
      · subst hy
        rw [zero_pow hm] at hxy
        rw [pow_eq_zero_iff hm |>.1 hxy]; exact mem_orbit_self _
      · obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := x / y)
          (by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)])
        refine ⟨Multiplicative.ofAdd ((i : ℤ) : ZMod m), ?_⟩
        simp only [hsmul, zpow_natCast, hi]
        exact div_mul_cancel₀ x hy
    · rintro ⟨u, rfl⟩
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd u)
      have : u = Multiplicative.ofAdd (k : ZMod m) := by rw [hk]; rfl
      simp only [this, hsmul]
      rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast,
        hprim.pow_eq_one, one_zpow, one_mul]
  have hproper : IsProperMap fun z : ℂ => z ^ m := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨continuous_pow m, ?_⟩
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_pow_cobounded_cobounded hm
  have hq : IsQuotientMap fun z : ℂ => z ^ m := hproper.isClosedMap.isQuotientMap
    (continuous_pow m) fun w => IsAlgClosed.exists_pow_nat_eq w (Nat.pos_of_ne_zero hm)
  exact ⟨hsmul, TopComb.orbitSpaceHomeomorph _ hq h, fun _ => rfl⟩

/-! ### Exercises 4–7: finite `G`-sets and the Burnside ring -/

/-- **Exercise I.(2.19).4** (p. 20). For a subgroup `H` of a finite group `G`, `(G/H)ᴴ = NH/H`: the
points of `G/H` fixed by `H` are the cosets `n H` with `n ∈ NH`, and `n H ↦ n H` is a bijection of
the Weyl group `NH/H` with `(G/H)ᴴ`. -/
theorem exercise_I_2_19_4 {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (fixedPoints H (G ⧸ H) : Set (G ⧸ H)) =
      (fun g : G => (g : G ⧸ H)) '' (Subgroup.normalizer (H : Set G) : Set G) ∧
      ∃ e : TopComb.NormalizerQuotient H ≃ fixedPoints H (G ⧸ H),
        ∀ n : Subgroup.normalizer (H : Set G),
          (e (n : TopComb.NormalizerQuotient H) : G ⧸ H) = ((n : G) : G ⧸ H) := by
  refine ⟨?_, (Sylow.fixedPointsMulLeftCosetsEquivQuotient H).symm, fun n => rfl⟩
  ext q
  induction q using QuotientGroup.induction_on with | H g => ?_
  rw [Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer]
  refine ⟨fun h => ⟨g, h, rfl⟩, ?_⟩
  rintro ⟨n, hn, hng⟩
  rw [← Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer, ← hng]
  exact Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.2 hn

/-- **Exercise I.(2.19).5** (p. 20). In the Burnside ring of a finite abelian group `G`,
`[G/H] [G/K] = c [G/(H ∩ K)]` with `c = |G : H K|`. -/
theorem exercise_I_2_19_5 {G : Type*} [CommGroup G] [Finite G] (H K : Subgroup G) :
    (TopComb.BurnsideRing.classOf (G ⧸ H) * TopComb.BurnsideRing.classOf (G ⧸ K) :
        TopComb.BurnsideRing G) =
      (H ⊔ K).index • TopComb.BurnsideRing.classOf (G ⧸ (H ⊓ K)) :=
  TopComb.BurnsideRing.classOf_mul_classOf_of_comm H K

/-- **Exercise I.(2.19).6** (p. 20). For finite groups `G` and `H` of relatively prime orders,
`A(G) ⊗ A(H) ≅ A(G × H)` as rings; `[S] ⊗ [T]` corresponds to the class of `S × T` with the action
`(g, h) (s, t) = (g s, h t)`. -/
theorem exercise_I_2_19_6 {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (h : (Nat.card G).Coprime (Nat.card H)) :
    ∃ e : TopComb.BurnsideRing G ⊗[ℤ] TopComb.BurnsideRing H ≃+* TopComb.BurnsideRing (G × H),
      ∀ (S T : Type) [MulAction G S] [MulAction H T] [Finite S] [Finite T],
        letI : MulAction (G × H) (S × T) :=
          { smul := fun g p => (g.1 • p.1, g.2 • p.2)
            one_smul := fun p => Prod.ext (one_smul G p.1) (one_smul H p.2)
            mul_smul := fun g g' p => Prod.ext (mul_smul g.1 g'.1 p.1) (mul_smul g.2 g'.2 p.2) }
        e (TopComb.BurnsideRing.classOf S ⊗ₜ TopComb.BurnsideRing.classOf T) =
          TopComb.BurnsideRing.classOf (S × T) :=
  ⟨(TopComb.BurnsideRing.prodEquiv h).toRingEquiv,
    fun S T _ _ _ _ => TopComb.BurnsideRing.prodHom_classOf S T⟩

/-- **Exercise I.(2.19).7** (p. 20). The cokernel of the map `φ = (φ_H) : A(G) → ∏_{(H)} ℤ` of
(2.18), Proposition 2, has order `∏_{(H)} |WH|`. -/
theorem exercise_I_2_19_7 {G : Type*} [Group G] [Finite G]
    [Fintype (OrbitType G)] :
    Nat.card ((OrbitType G → ℤ) ⧸ (TopComb.BurnsideRing.ghostHom :
        TopComb.BurnsideRing G →+* (OrbitType G → ℤ)).toAddMonoidHom.range) =
      ∏ o : OrbitType G, o.weylCard :=
  TopComb.BurnsideRing.index_range_ghostHom

/-! ### Exercise 8: the group generated by two reflections of the line -/

section Reflections

/-- The group of homeomorphisms of `ℝ` generated by the reflections `x ↦ -x` and `x ↦ 2 - x` in `0`
and `1`. -/
def reflectionGroup : Subgroup (ℝ ≃ₜ ℝ) :=
  Subgroup.closure {Homeomorph.neg ℝ, Homeomorph.subLeft (2 : ℝ)}

theorem reflection_zpow_apply (n : ℤ) (x : ℝ) :
    ((Homeomorph.subLeft (2 : ℝ) * Homeomorph.neg ℝ) ^ n : ℝ ≃ₜ ℝ) x = x + 2 * n := by
  have h : ∀ n : ℕ, ∀ x : ℝ,
      ((Homeomorph.subLeft (2 : ℝ) * Homeomorph.neg ℝ) ^ n : ℝ ≃ₜ ℝ) x = x + 2 * n := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Homeomorph.mul_apply, ih]
      simp; ring
  obtain n | n := n
  · simpa using h n x
  · rw [zpow_negSucc]
    refine Homeomorph.injective ((Homeomorph.subLeft (2 : ℝ) * Homeomorph.neg ℝ) ^ (n + 1)) ?_
    rw [← Homeomorph.mul_apply, mul_inv_cancel, h]
    push_cast [Int.negSucc_eq]; simp; ring

/-- The elements of the group generated by the reflections in `0` and `1` are the maps
`x ↦ x + 2n` and `x ↦ -x + 2n` with `n ∈ ℤ`. -/
theorem mem_reflectionGroup_iff {f : ℝ ≃ₜ ℝ} :
    f ∈ reflectionGroup ↔ ∃ n : ℤ, (∀ x, f x = x + 2 * n) ∨ ∀ x, f x = -x + 2 * n := by
  have h0 : Homeomorph.neg ℝ ∈ reflectionGroup := Subgroup.subset_closure (by simp)
  have h1 : Homeomorph.subLeft (2 : ℝ) ∈ reflectionGroup := Subgroup.subset_closure (by simp)
  have ht := reflection_zpow_apply
  constructor
  · intro hf
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      obtain rfl | rfl := hf
      · exact ⟨0, .inr fun x => by simp⟩
      · exact ⟨1, .inr fun x => by simp; ring⟩
    | one => exact ⟨0, .inl fun x => by simp⟩
    | mul f g _ _ hf hg =>
      obtain ⟨n, hf⟩ := hf
      obtain ⟨m, hg⟩ := hg
      obtain hf | hf := hf <;> obtain hg | hg := hg
      · exact ⟨m + n, .inl fun x => by rw [Homeomorph.mul_apply, hf, hg]; push_cast; ring⟩
      · exact ⟨m + n, .inr fun x => by rw [Homeomorph.mul_apply, hf, hg]; push_cast; ring⟩
      · exact ⟨n - m, .inr fun x => by rw [Homeomorph.mul_apply, hf, hg]; push_cast; ring⟩
      · exact ⟨n - m, .inl fun x => by rw [Homeomorph.mul_apply, hf, hg]; push_cast; ring⟩
    | inv f _ hf =>
      obtain ⟨n, hf | hf⟩ := hf
      · refine ⟨-n, .inl fun x => f.injective ?_⟩
        rw [← Homeomorph.mul_apply, mul_inv_cancel, hf]; simp
      · refine ⟨n, .inr fun x => f.injective ?_⟩
        rw [← Homeomorph.mul_apply, mul_inv_cancel, hf]; simp
  · rintro ⟨n, h | h⟩
    · have : f = (Homeomorph.subLeft (2 : ℝ) * Homeomorph.neg ℝ) ^ n :=
        Homeomorph.ext fun x => by rw [h, ht]
      rw [this]
      exact zpow_mem (mul_mem h1 h0) n
    · have : f = (Homeomorph.subLeft (2 : ℝ) * Homeomorph.neg ℝ) ^ n * Homeomorph.neg ℝ :=
        Homeomorph.ext fun x => by rw [Homeomorph.mul_apply, h, ht]; simp
      rw [this]
      exact mul_mem (zpow_mem (mul_mem h1 h0) n) h0

/-- The homomorphism from `ℤ/2` which sends the generator to an element `s` with `s² = 1`. -/
def signHomOfInvolution {P : Type*} [Monoid P] (s : P) (hs : s * s = 1) : ℤˣ →* P where
  toFun u := if u = 1 then 1 else s
  map_one' := by simp
  map_mul' u v := by
    obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;>
      simp [hs]

/-- **Exercise I.(2.19).8** (p. 20), first part. The group `G` of homeomorphisms of `ℝ` generated by
the reflections in `0` and `1` is the free product `ℤ/2 * ℤ/2`; the generators of the two factors
correspond to the two reflections. -/
theorem exercise_I_2_19_8_freeProduct :
    ∃ e : Monoid.Coprod ℤˣ ℤˣ ≃* reflectionGroup,
      (∀ x, (e (.inl (-1)) : ℝ ≃ₜ ℝ) x = -x) ∧ ∀ x, (e (.inr (-1)) : ℝ ≃ₜ ℝ) x = 2 - x := by
  have h0 : Homeomorph.neg ℝ * Homeomorph.neg ℝ = 1 := Homeomorph.ext fun x => by simp
  have h1 : Homeomorph.subLeft (2 : ℝ) * Homeomorph.subLeft (2 : ℝ) = 1 :=
    Homeomorph.ext fun x => by simp
  let φ : Monoid.Coprod ℤˣ ℤˣ →* (ℝ ≃ₜ ℝ) := Monoid.Coprod.lift
    (signHomOfInvolution _ h0) (signHomOfInvolution _ h1)
  have φ0 : φ (.inl (-1)) = Homeomorph.neg ℝ := by simp [φ, signHomOfInvolution]
  have φ1 : φ (.inr (-1)) = Homeomorph.subLeft (2 : ℝ) := by simp [φ, signHomOfInvolution]
  let a : Monoid.Coprod ℤˣ ℤˣ := .inl (-1)
  let b : Monoid.Coprod ℤˣ ℤˣ := .inr (-1)
  have ha : a * a = 1 := by simp [a, ← map_mul]
  have hb : b * b = 1 := by simp [b, ← map_mul]
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have hconj : ∀ n : ℤ, a * (b * a) ^ n = (b * a) ^ (-n) * a := by
    intro n
    have : a * (b * a) ^ n * a⁻¹ = (a * (b * a) * a⁻¹) ^ n := conj_zpow.symm
    rw [ha', show a * (b * a) * a = (b * a)⁻¹ by
      rw [mul_inv_rev, ha', hb', mul_assoc, mul_assoc, ha, mul_one], inv_zpow', ← ha',
      mul_inv_eq_iff_eq_mul, ha'] at this
    exact this
  have hform : ∀ x : Monoid.Coprod ℤˣ ℤˣ, ∃ n : ℤ, x = (b * a) ^ n ∨ x = (b * a) ^ n * a := by
    have hla : ∀ x : Monoid.Coprod ℤˣ ℤˣ, (∃ n : ℤ, x = (b * a) ^ n ∨ x = (b * a) ^ n * a) →
        ∃ n : ℤ, a * x = (b * a) ^ n ∨ a * x = (b * a) ^ n * a := by
      rintro _ ⟨n, rfl | rfl⟩
      · exact ⟨-n, .inr (hconj n)⟩
      · exact ⟨-n, .inl (by rw [← mul_assoc, hconj, mul_assoc, ha, mul_one])⟩
    have hlb : ∀ x : Monoid.Coprod ℤˣ ℤˣ, (∃ n : ℤ, x = (b * a) ^ n ∨ x = (b * a) ^ n * a) →
        ∃ n : ℤ, b * x = (b * a) ^ n ∨ b * x = (b * a) ^ n * a := by
      intro x hx
      obtain ⟨n, hn⟩ := hla x hx
      have hbx : b * x = (b * a) * (a * x) := by rw [mul_assoc, ← mul_assoc a, ha, one_mul]
      refine ⟨1 + n, hn.imp (fun h => ?_) fun h => ?_⟩
      · rw [hbx, h, zpow_add, zpow_one]
      · rw [hbx, h, zpow_add, zpow_one, mul_assoc (b * a)]
    intro x
    induction x using Monoid.Coprod.induction_on' with
    | one => exact ⟨0, .inl (by simp)⟩
    | inl_mul u x hx =>
      obtain rfl | rfl := Int.units_eq_one_or u
      · simpa using hx
      · exact hla x hx
    | inr_mul u x hx =>
      obtain rfl | rfl := Int.units_eq_one_or u
      · simpa using hx
      · exact hlb x hx
  have hφ : ∀ (n : ℤ) (x : ℝ), φ ((b * a) ^ n) x = x + 2 * n := by
    intro n x
    rw [map_zpow, map_mul, φ0, φ1, reflection_zpow_apply]
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun x hx => by
    obtain ⟨n, rfl | rfl⟩ := hform x
    · have h := congrArg (fun f : ℝ ≃ₜ ℝ => f 0) hx
      simp only [hφ, Homeomorph.one_apply] at h
      have : n = 0 := by exact_mod_cast (by linarith : (n : ℝ) = 0)
      simp [this]
    · exfalso
      have h : ∀ y : ℝ, -y + 2 * n = y := fun y => by
        have := congrArg (fun f : ℝ ≃ₜ ℝ => f y) hx
        rw [map_mul, Homeomorph.mul_apply, hφ, φ0] at this
        simpa using this
      linarith [h 0, h 1]
  have hrange : φ.range = reflectionGroup := by
    refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨n, rfl | rfl⟩ := hform x
      · exact mem_reflectionGroup_iff.2 ⟨n, .inl (hφ n)⟩
      · refine mem_reflectionGroup_iff.2 ⟨n, .inr fun y => ?_⟩
        rw [map_mul, Homeomorph.mul_apply, hφ, φ0]; simp
    · rintro _ (rfl | rfl)
      · exact ⟨_, φ0⟩
      · exact ⟨_, φ1⟩
  refine ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange), fun x => ?_,
    fun x => ?_⟩
  · change φ (.inl (-1)) x = _
    rw [φ0]; rfl
  · change φ (.inr (-1)) x = _
    rw [φ1]; rfl

/-- **Exercise I.(2.19).8** (p. 20), second part. The translations in the group `G` generated by the
reflections in `0` and `1` form a normal subgroup of index `2` which is isomorphic to `ℤ`; the
integer `n` corresponds to the translation `x ↦ x + 2n`. -/
theorem exercise_I_2_19_8_translations :
    ∃ N : Subgroup reflectionGroup, N.Normal ∧ N.index = 2 ∧
      (∀ f : reflectionGroup, f ∈ N ↔ ∃ c : ℝ, ∀ x, (f : ℝ ≃ₜ ℝ) x = x + c) ∧
      ∃ e : Multiplicative ℤ ≃* N, ∀ (n : ℤ) (x : ℝ),
        ((e (Multiplicative.ofAdd n) : reflectionGroup) : ℝ ≃ₜ ℝ) x = x + 2 * n := by
  let t : reflectionGroup := ⟨Homeomorph.subLeft (2 : ℝ) * Homeomorph.neg ℝ,
    mem_reflectionGroup_iff.2 ⟨1, .inl fun x => by simp; ring⟩⟩
  let N : Subgroup reflectionGroup := (zpowersHom reflectionGroup t).range
  have ht : ∀ (n : ℤ) (x : ℝ), ((t ^ n : reflectionGroup) : ℝ ≃ₜ ℝ) x = x + 2 * n := fun n x => by
    rw [Subgroup.coe_zpow, reflection_zpow_apply]
  have hN : ∀ f : reflectionGroup, f ∈ N ↔ ∃ c : ℝ, ∀ x, (f : ℝ ≃ₜ ℝ) x = x + c := by
    intro f
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨_, ht (Multiplicative.toAdd n)⟩
    · rintro ⟨c, hc⟩
      obtain ⟨n, h | h⟩ := mem_reflectionGroup_iff.1 f.2
      · exact ⟨Multiplicative.ofAdd n,
          Subtype.ext (Homeomorph.ext fun x => (ht n x).trans (h x).symm)⟩
      · exfalso
        linarith [h 0, h 1, hc 0, hc 1]
  have hidx : N.index = 2 := by
    let s : reflectionGroup := ⟨Homeomorph.neg ℝ, Subgroup.subset_closure (by simp)⟩
    refine Subgroup.index_eq_two_iff.2 ⟨s, fun f => ?_⟩
    rw [hN, hN]
    have hs : ∀ x, ((f * s : reflectionGroup) : ℝ ≃ₜ ℝ) x = (f : ℝ ≃ₜ ℝ) (-x) := fun x => rfl
    obtain ⟨n, h | h⟩ := mem_reflectionGroup_iff.1 f.2
    · refine .inr ⟨⟨_, h⟩, ?_⟩
      rintro ⟨c, hc⟩
      linarith [hc 0, hc 1, hs 0, hs 1, h (-0), h (-1)]
    · refine .inl ⟨⟨2 * n, fun x => by rw [hs, h, neg_neg]⟩, ?_⟩
      rintro ⟨c, hc⟩
      linarith [hc 0, hc 1, h 0, h 1]
  have hinj : Function.Injective (zpowersHom reflectionGroup t) :=
    (injective_iff_map_eq_one _).2 fun n hn => by
      have h := ht (Multiplicative.toAdd n) 0
      have h' : ((t ^ (Multiplicative.toAdd n) : reflectionGroup) : ℝ ≃ₜ ℝ) 0 = 0 :=
        congrArg (fun f : reflectionGroup => (f : ℝ ≃ₜ ℝ) 0) hn
      rw [h'] at h
      have : Multiplicative.toAdd n = 0 := by
        exact_mod_cast (by linarith : ((Multiplicative.toAdd n : ℤ) : ℝ) = 0)
      exact this
  exact ⟨N, Subgroup.normal_of_index_eq_two hidx, hidx, hN, MonoidHom.ofInjective hinj, ht⟩

/-- **Exercise I.(2.19).8** (p. 20), third part. The interval `[0, 1]` is a fundamental domain for
the group of homeomorphisms of `ℝ` generated by the reflections in `0` and `1`. -/
theorem exercise_I_2_19_8_fundamentalDomain :
    TopComb.IsOrbitFundamentalDomain reflectionGroup (Icc (0 : ℝ) 1) := by
  have horb : ∀ x y : ℝ, y ∈ orbit reflectionGroup x ↔
      ∃ n : ℤ, y = x + 2 * n ∨ y = -x + 2 * n := by
    intro x y
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨n, h | h⟩ := mem_reflectionGroup_iff.1 f.2
      · exact ⟨n, .inl (h x)⟩
      · exact ⟨n, .inr (h x)⟩
    · rintro ⟨n, rfl | rfl⟩
      · exact ⟨⟨Homeomorph.addRight (2 * n : ℝ),
          mem_reflectionGroup_iff.2 ⟨n, .inl fun x => rfl⟩⟩, rfl⟩
      · exact ⟨⟨(Homeomorph.neg ℝ).trans (Homeomorph.addRight (2 * n : ℝ)),
          mem_reflectionGroup_iff.2 ⟨n, .inr fun x => rfl⟩⟩, rfl⟩
  refine TopComb.isOrbitFundamentalDomain_iff.2 fun x => ?_
  have hex : ∃ c, c ∈ Icc (0 : ℝ) 1 ∧ c ∈ orbit reflectionGroup x := by
    have h1 := Int.floor_le ((x + 1) / 2)
    have h2 := Int.lt_floor_add_one ((x + 1) / 2)
    by_cases h : 0 ≤ x - 2 * ⌊(x + 1) / 2⌋
    · exact ⟨x - 2 * ⌊(x + 1) / 2⌋, ⟨h, by linarith⟩,
        (horb _ _).2 ⟨-⌊(x + 1) / 2⌋, .inl (by push_cast; ring)⟩⟩
    · exact ⟨-x + 2 * ⌊(x + 1) / 2⌋, ⟨by linarith, by linarith⟩, (horb _ _).2 ⟨_, .inr rfl⟩⟩
  obtain ⟨c, hc, hcx⟩ := hex
  refine ⟨c, ⟨hc, hcx⟩, fun d ⟨hd, hdx⟩ => ?_⟩
  have hdc : d ∈ orbit reflectionGroup c := by
    rwa [orbit_eq_iff.2 hcx]
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨hd0, hd1⟩ := hd
  obtain ⟨n, h | h⟩ := (horb _ _).1 hdc
  · have h1 : (n : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    have : n = 0 := by lia
    simp [h, this]
  · have h1 : (n : ℝ) < 2 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have h1' : n < 2 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
    · norm_num at h; linarith
    · norm_num at h; linarith

end Reflections

/-! ### Exercise 9: fixed points in Grassmann manifolds -/

/-- **Exercise I.(2.19).9** (p. 20). Let `V` be a representation of `G`. The fixed points of the
induced action `(g, W) ↦ g W` of `G` on the set `G_k(V)` of the `k`-dimensional subspaces of `V` are
the `k`-dimensional subrepresentations of `V`. -/
theorem exercise_I_2_19_9 {G 𝕜 V : Type*} [Group G] [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (ρ : Representation 𝕜 G V) (k : ℕ) :
    ∃ _ : MulAction G {W : Submodule 𝕜 V // Module.finrank 𝕜 W = k},
      (∀ (g : G) (W : {W : Submodule 𝕜 V // Module.finrank 𝕜 W = k}),
        ((g • W : {W : Submodule 𝕜 V // Module.finrank 𝕜 W = k}) : Submodule 𝕜 V) =
          (W : Submodule 𝕜 V).map (ρ g)) ∧
      ∀ W : {W : Submodule 𝕜 V // Module.finrank 𝕜 W = k},
        W ∈ fixedPoints G {W : Submodule 𝕜 V // Module.finrank 𝕜 W = k} ↔
          ∀ g : G, ∀ w ∈ (W : Submodule 𝕜 V), ρ g w ∈ (W : Submodule 𝕜 V) := by
  have hinj : ∀ g : G, Function.Injective (ρ g) := fun g =>
    Function.LeftInverse.injective (g := ρ g⁻¹) fun v => by simp
  let act : MulAction G {W : Submodule 𝕜 V // Module.finrank 𝕜 W = k} :=
    { smul := fun g W => ⟨(W : Submodule 𝕜 V).map (ρ g),
        (Submodule.equivMapOfInjective _ (hinj g) W).finrank_eq.symm.trans W.2⟩
      one_smul := fun W => Subtype.ext (by
        change (W : Submodule 𝕜 V).map (ρ 1) = W
        rw [map_one]; exact Submodule.map_id _)
      mul_smul := fun g h W => Subtype.ext (by
        change (W : Submodule 𝕜 V).map (ρ (g * h)) = ((W : Submodule 𝕜 V).map (ρ h)).map (ρ g)
        rw [map_mul]; exact Submodule.map_comp _ _ _) }
  refine ⟨act, fun _ _ => rfl, fun W => ?_⟩
  rw [mem_fixedPoints]
  constructor
  · intro h g w hw
    have : (W : Submodule 𝕜 V).map (ρ g) = W := congrArg Subtype.val (h g)
    rw [← this]
    exact Submodule.mem_map_of_mem hw
  · refine fun h g => Subtype.ext (le_antisymm (Submodule.map_le_iff_le_comap.2 (h g)) ?_)
    exact fun w hw => ⟨ρ g⁻¹ w, h _ _ hw, by simp⟩

/-! ### Exercise 13: symmetric matrices -/

section Symmetric

open Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The action `(A, B) ↦ A B Aᵗ` of `GL(n, ℝ)` on the symmetric real matrices. -/
noncomputable abbrev congruenceMulAction :
    MulAction (GL n ℝ) {B : Matrix n n ℝ // B.IsSymm} where
  smul A B := ⟨(A : Matrix n n ℝ) * B.1 * (A : Matrix n n ℝ)ᵀ, by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, B.2, Matrix.mul_assoc]⟩
  one_smul B := Subtype.ext (by
    change (1 : Matrix n n ℝ) * B.1 * (1 : Matrix n n ℝ)ᵀ = B.1
    simp)
  mul_smul A A' B := Subtype.ext (by
    change ((A * A' : GL n ℝ) : Matrix n n ℝ) * B.1 * ((A * A' : GL n ℝ) : Matrix n n ℝ)ᵀ =
      (A : Matrix n n ℝ) * ((A' : Matrix n n ℝ) * B.1 * (A' : Matrix n n ℝ)ᵀ) *
        (A : Matrix n n ℝ)ᵀ
    simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc])

variable {n}

/-- Every symmetric real matrix `B` is of the form `A D Aᵗ` with `A ∈ GL(n, ℝ)` and a diagonal
matrix `D` with entries `-1`, `0`, `1`. -/
theorem exists_eq_mul_diagonal_signType_mul (B : Matrix n n ℝ) (hB : B.IsSymm) :
    ∃ (A : GL n ℝ) (u : n → SignType),
      B = (A : Matrix n n ℝ) * diagonal (fun i => (u i : ℝ)) * (A : Matrix n n ℝ)ᵀ := by
  have hH : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hB
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let l : n → ℝ := hH.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    have := mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hB' : B = U * diagonal l * Uᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← conjTranspose_eq_transpose_of_trivial U]
    rfl
  let d : n → ℝ := fun i => if l i = 0 then 1 else √|l i|
  have hd : ∀ i, d i ≠ 0 := fun i => by
    by_cases h : l i = 0
    · simp [d, h]
    · simp [d, h]
  have hdet : (U * diagonal d).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    refine mul_ne_zero (fun h => ?_) (Finset.prod_ne_zero_iff.2 fun i _ => hd i)
    have := congrArg det hUU
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, fun i => SignType.sign (l i), ?_⟩
  change B = U * diagonal d * diagonal (fun i => ((SignType.sign (l i) : SignType) : ℝ)) *
    (U * diagonal d)ᵀ
  have hl : diagonal l =
      diagonal d * diagonal (fun i => ((SignType.sign (l i) : SignType) : ℝ)) * diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : l i = 0
    · simp [h]
    · simp only [d, h, ite_false]
      rw [mul_right_comm, Real.mul_self_sqrt (abs_nonneg _), abs_mul_sign]
  rw [transpose_mul, diagonal_transpose, hB', hl]
  simp only [Matrix.mul_assoc]

/-- **Exercise I.(2.19).13** (p. 21). The orbit space of the action `(A, B) ↦ A B Aᵗ` of `GL(n, ℝ)`
on the space of the symmetric real `(n, n)`-matrices is finite. -/
theorem exercise_I_2_19_13 :
    letI := congruenceMulAction n
    Finite (orbitRel.Quotient (GL n ℝ) {B : Matrix n n ℝ // B.IsSymm}) := by
  let := congruenceMulAction n
  let f : (n → SignType) → orbitRel.Quotient (GL n ℝ) {B : Matrix n n ℝ // B.IsSymm} := fun u =>
    Quotient.mk _ ⟨diagonal fun i => (u i : ℝ), isSymm_diagonal _⟩
  refine Finite.of_surjective f fun q => ?_
  induction q using Quotient.inductionOn with | h B =>
  obtain ⟨A, u, h⟩ := exists_eq_mul_diagonal_signType_mul B.1 B.2
  exact ⟨u, (Quotient.sound (orbitRel_apply.2 ⟨A, Subtype.ext h.symm⟩)).symm⟩

end Symmetric

end TomDieck
