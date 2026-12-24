module

public import TopComb.Cohomology.RestrictionSurjectivity.TripleCollapse
public import TopComb.Cohomology.RestrictionSurjectivity.Torsion
public import TopComb.Cohomology.RestrictionSurjectivity.TautContraction
public import TopComb.Cohomology.BorelInvolution.ClassifyingSpace
public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TopComb.TransformationGroups.LashofLog

/-!
# The restriction to the singular set is not surjective for integral coefficients

Let `G = ℤ/3` act on the space `X` of the triples `(l, w, y)` of
`TopComb.Cohomology.RestrictionSurjectivity.TripleCollapse` for a space `B` by the multiplication of
`y` with the third roots of unity. The action is free on the part `y ≠ 0`, and the subspace
`F : y = 0` is fixed. For `B = Bℤ/2` we have `Hⁱ(X; ℤ) = 0` for `i ≥ 3` and
`H³_G(F; ℤ) ⊇ H³(F; ℤ) = H²(B; ℤ) ≠ 0`. This group has elements of order two, hence the restriction
`H³_G(X; ℤ) → H³_G(F; ℤ)` is not surjective. The space `X` is a Hausdorff space, `F` is an invariant
strong deformation retract of a neighbourhood and `X ∖ F` has a finite covering by open invariant
sets with equivariant maps to `G`.

In T. tom Dieck, *Transformation Groups* (de Gruyter 1987), p. 199, the surjectivity in III.(4.9)
and the vanishing in III.(4.10) are derived from the fact that `H_G^*(F; M)` is a free module over
`H^*(BG)`. The example shows that for `M = ℤ` such a condition on `F` is needed; the criterion of
`TopComb.PeriodicExtensions.cyclic_surjective_iff` gives a necessary and sufficient one.

* `TopComb.TripleCollapse.zeroSet`: the subspace `y = 0`;
* `TopComb.TripleCollapse.singularIsotropy_eq`: it is the set `F` of (4.9);
* `TopComb.TripleCollapse.isBorelTautSubset_zeroSet`, `TopComb.TripleCollapse.finite_type`;
* `TopComb.TripleCollapse.not_surjective_restriction`: the restriction in degree three;
* `TopComb.TripleCollapse.not_subsingleton_zeroSet`: `H³(F; ℤ) ≠ 0`;
* `TopComb.TripleCollapse.exists_not_surjective`: the example.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti AlgebraicTopology
open TopComb.PairLocalization (H R pull rel forget)
open TopComb.CirclePower
open TopComb.Volovikov.Periodicity (Cg)
open TopComb.PeriodicExtensions
open scoped unitInterval

namespace TopComb.TripleCollapse

variable {B : Type} [TopologicalSpace B]

/-- The integers as a coefficient module. -/
abbrev ints : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-! ### The action -/

omit [TopologicalSpace B] in
/-- The characters of `ℤ/3` are third roots of unity. -/
theorem rotHom_pow (g : Cg 3) : (rotHom 3 g : ℂ) ^ 3 = 1 := by
  have h : g ^ 3 = 1 := by
    have := pow_card_eq_one' (x := g)
    rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at this
  rw [← Circle.coe_pow, ← map_pow, h, map_one, Circle.coe_one]

/-- The action of `ℤ/3` on `X` by the multiplication of `y` with third roots of unity. -/
instance : MulAction (Cg 3) (TripleCollapse B) where
  smul g x := ⟨(x.cone, x.angle, rotHom 3 g * x.root), by
    dsimp only
    rw [mul_pow, rotHom_pow, one_mul, norm_mul, Circle.norm_coe, one_mul, root_pow], fun h ↦
      x.cone_pos ((mul_eq_zero.1 h).resolve_left (Circle.coe_ne_zero _))⟩
  one_smul x := ext rfl rfl (by
    change ((rotHom 3 1 : Circle) : ℂ) * x.root = x.root
    rw [map_one, Circle.coe_one, one_mul])
  mul_smul g h x := ext rfl rfl (by
    change ((rotHom 3 (g * h) : Circle) : ℂ) * x.root = rotHom 3 g * (rotHom 3 h * x.root)
    rw [map_mul, Circle.coe_mul, mul_assoc])

omit [TopologicalSpace B] in
theorem root_smul (g : Cg 3) (x : TripleCollapse B) : (g • x).root = rotHom 3 g * x.root := rfl

instance : ContinuousConstSMul (Cg 3) (TripleCollapse B) where
  continuous_const_smul _ := Continuous.subtype_mk
    (continuous_cone.prodMk (continuous_angle.prodMk (continuous_const.mul continuous_root))) _

/-- The subspace `y = 0`. -/
def zeroSet (B : Type) : SubMulAction (Cg 3) (TripleCollapse B) where
  carrier := {x | x.root = 0}
  smul_mem' g x hx := by
    change (g • x).root = 0
    rw [root_smul, show x.root = 0 from hx, mul_zero]

theorem isClosed_zeroSet : IsClosed (zeroSet B : Set (TripleCollapse B)) :=
  isClosed_eq continuous_root continuous_const

/-- The homomorphism `ℤ/3 → S¹` is injective. -/
theorem injective_rotHom : Function.Injective (rotHom 3) := fun _ _ h ↦
  Multiplicative.toAdd.injective (ZMod.injective_toCircle h)

/-- The order of a subgroup is invertible on `ℤ` only for the trivial subgroup. -/
theorem isInvertibleOn_ints_iff (S : Subgroup (Cg 3)) :
    IsInvertibleOn 3 ints S ↔ Nat.card S = 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.2 (1 : ℤ)
    have h1 : ((Nat.card S : ℕ) : ℤ) * x = 1 := (nsmul_eq_mul _ _).symm.trans hx
    exact Int.natCast_inj.1 (Int.eq_one_of_mul_eq_one_right (by positivity) h1)
  · intro h
    change Function.Bijective fun x : ints ↦ Nat.card S • x
    rw [h]
    simp only [one_smul]
    exact Function.bijective_id

omit [TopologicalSpace B] in
/-- **The set `F`** of the points whose isotropy group has an order that is not invertible on `ℤ` is
the subspace `y = 0`. -/
theorem singularIsotropy_eq : singularIsotropy 3 (TripleCollapse B) ints = zeroSet B := by
  refine SetLike.ext fun x ↦ ?_
  change ¬ IsInvertibleOn 3 ints (stabilizer (Cg 3) x) ↔ x.root = 0
  rw [isInvertibleOn_ints_iff, not_iff_comm, Subgroup.card_eq_one, eq_bot_iff]
  constructor
  · intro hx g hg
    have h1 : (rotHom 3 g : ℂ) * x.root = x.root := congrArg root (mem_stabilizer_iff.1 hg)
    exact injective_rotHom (Circle.ext ((mul_eq_right₀ hx).1 h1) |>.trans (map_one _).symm)
  · intro h hx
    have h1 : (Multiplicative.ofAdd 1 : Cg 3) ∈ stabilizer (Cg 3) x := by
      refine mem_stabilizer_iff.2 (ext rfl rfl ?_)
      rw [root_smul, hx, mul_zero]
    exact absurd (Subgroup.mem_bot.1 (h h1)) (by decide)

/-! ### Tautness and finite type -/

/-- The neighbourhood of `y = 0` as an invariant subset. -/
def nearSet (B : Type) : SubMulAction (Cg 3) (TripleCollapse B) where
  carrier := near B
  smul_mem' _ _ hx := hx

/-- **The subspace `y = 0` is taut.** -/
theorem isBorelTautSubset_zeroSet {K : Type} [CommRing K] (M : ModuleCat.{0} K) :
    IsBorelTautSubset M (zeroSet B) := by
  refine isBorelTautSubset_of_deformation M (zeroSet B) (nearSet B) (fun x hx ↦ x.cone_pos hx)
    isOpen_near ⟨fun z ↦ ⟨z.2.1.scale z.2.1.cone z.1 z.1.2.1 fun _ ↦ z.2.2, z.2.2⟩, ?_⟩
    (fun x ↦ ?_) (fun x ↦ ?_) (fun t x hx ↦ ?_) fun t g x ↦ ?_
  · refine (Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      (Continuous.prodMk (by fun_prop) ?_)) _).subtype_mk _
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)
  · exact (congrArg (· * x.1.root) Complex.ofReal_zero).trans (zero_mul x.1.root)
  · refine Subtype.ext (ext rfl rfl ?_)
    exact (congrArg (· * x.1.root) Complex.ofReal_one).trans (one_mul x.1.root)
  · refine Subtype.ext (ext rfl rfl ?_)
    have h1 : x.1.root = 0 := hx
    change ((t : ℝ) : ℂ) * x.1.root = x.1.root
    rw [h1, mul_zero]
  · refine Subtype.ext (ext rfl rfl ?_)
    change ((t : ℝ) : ℂ) * (rotHom 3 g * x.1.root) = rotHom 3 g * (((t : ℝ) : ℂ) * x.1.root)
    ring

/-- A continuous third root of `y³` on the numbers `y` for which `s y³`, `s = ±1`, is not a real
number `≤ 0`. -/
def principalRoot (s y : ℂ) : ℂ := s * Complex.exp (Complex.log (s * y ^ 3) / 3)

theorem principalRoot_pow {s y : ℂ} (hs : s ^ 2 = 1) (h : s * y ^ 3 ∈ Complex.slitPlane) :
    principalRoot s y ^ 3 = y ^ 3 := by
  rw [principalRoot, mul_pow, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (Complex.log (s * y ^ 3) / 3) = Complex.log (s * y ^ 3) by
      push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero h)]
  linear_combination (s ^ 2 + 1) * y ^ 3 * hs

theorem principalRoot_ne_zero {s y : ℂ} (hs : s ^ 2 = 1) : principalRoot s y ≠ 0 :=
  mul_ne_zero (fun h ↦ by simp [h] at hs) (Complex.exp_ne_zero _)

/-- The element `g` of `ℤ/3` such that `y` is the product of the third root of unity of `g` and the
principal third root of `y³`. -/
theorem exists_rotHom_mul {s y : ℂ} (hs : s ^ 2 = 1) (h : s * y ^ 3 ∈ Complex.slitPlane) :
    ∃ g : Cg 3, y = rotHom 3 g * principalRoot s y := by
  have h0 := principalRoot_ne_zero (y := y) hs
  have h1 : (y / principalRoot s y) ^ 3 = 1 := by
    rw [div_pow, principalRoot_pow hs h, div_self]
    exact right_ne_zero_of_mul (Complex.slitPlane_ne_zero h)
  have h2 : ‖y / principalRoot s y‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 (by rw [← norm_pow, h1, norm_one])
  let c : Circle := ⟨y / principalRoot s y, mem_sphere_zero_iff_norm.2 h2⟩
  obtain ⟨g, -, hg⟩ := exists_mem_rotHom_eq 3 (⊤ : Subgroup (Cg 3)) (c := c) (by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact Circle.ext ((Circle.coe_pow _ _).trans (h1.trans Circle.coe_one.symm)))
  refine ⟨g, ?_⟩
  rw [hg]
  exact (div_mul_cancel₀ y h0).symm

/-- The sign belonging to an index. -/
def sign (j : Fin 2) : ℂ := if j = 0 then 1 else -1

theorem sign_sq (j : Fin 2) : sign j ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

/-- The invariant part of `y ≠ 0` where `± y³` is not a real number `≤ 0`. -/
def slitPart (B : Type) (j : Fin 2) : SubMulAction (Cg 3) (subMulActionCompl (zeroSet B)) where
  carrier := {x | sign j * x.1.root ^ 3 ∈ Complex.slitPlane}
  smul_mem' g x hx := by
    change sign j * (rotHom 3 g * x.1.root) ^ 3 ∈ Complex.slitPlane
    rw [mul_pow, rotHom_pow, one_mul]
    exact hx

/-- **The complement of `y = 0` is of finite type** for the trivial subgroup. -/
theorem finite_type : IsFiniteInvertibleType 3 ints (subMulActionCompl (zeroSet B)) := by
  refine ⟨2, slitPart B, fun _ ↦ ⊥, fun j ↦ ?_, fun x ↦ ?_, fun _ ↦ ?_, fun j ↦ ?_⟩
  · exact Complex.isOpen_slitPlane.preimage (continuous_const.mul
      ((continuous_root.comp continuous_subtype_val).pow 3))
  · have hx : x.1.root ≠ 0 := x.2
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane (pow_ne_zero 3 hx) with h | h
    · refine ⟨0, ?_⟩
      change sign 0 * x.1.root ^ 3 ∈ Complex.slitPlane
      rwa [sign, ite_eq_left rfl, one_mul]
    · refine ⟨1, ?_⟩
      change sign 1 * x.1.root ^ 3 ∈ Complex.slitPlane
      rwa [sign, ite_eq_right (by decide), neg_one_mul]
  · exact (isInvertibleOn_ints_iff ⊥).2 (Subgroup.card_bot)
  · let φ : slitPart B j → Cg 3 := fun x ↦ (exists_rotHom_mul (sign_sq j) x.2).choose
    have hφ (x : slitPart B j) : x.1.1.root = rotHom 3 (φ x) * principalRoot (sign j) x.1.1.root :=
      (exists_rotHom_mul (sign_sq j) x.2).choose_spec
    have hroot : Continuous fun x : slitPart B j ↦ x.1.1.root :=
      continuous_root.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hc : Continuous φ := by
      have he : IsClosedEmbedding (rotHom 3) :=
        (rotHom 3).continuous_toFun.isClosedEmbedding injective_rotHom
      refine he.isEmbedding.continuous_iff.2 (continuous_induced_rng.2 ?_)
      have h1 : Continuous fun x : slitPart B j ↦ principalRoot (sign j) x.1.1.root :=
        continuous_const.mul (Complex.continuous_exp.comp
          (((continuous_const.mul (hroot.pow 3)).clog fun x ↦ x.2).div_const 3))
      refine (hroot.div h1 fun x ↦ principalRoot_ne_zero (sign_sq j)).congr fun x ↦ ?_
      exact (div_eq_iff (principalRoot_ne_zero (sign_sq j))).2 (hφ x)
    refine ⟨⟨⟨fun x ↦ QuotientGroup.mk (φ x), continuous_quotient_mk'.comp hc⟩, fun g x ↦ ?_⟩⟩
    refine congrArg QuotientGroup.mk (injective_rotHom ?_)
    have h1 := hφ (g • x)
    have h2 : (g • x).1.1.root = rotHom 3 g * x.1.1.root := rfl
    have h3 : principalRoot (sign j) (g • x).1.1.root = principalRoot (sign j) x.1.1.root := by
      unfold principalRoot
      rw [h2, mul_pow (rotHom 3 g : ℂ), rotHom_pow, one_mul]
    rw [h3, h2] at h1
    refine Circle.ext (mul_right_cancel₀ (principalRoot_ne_zero (y := x.1.1.root) (sign_sq j)) ?_)
    rw [← h1]
    change _ = ((rotHom 3 (g * φ x) : Circle) : ℂ) * _
    rw [map_mul, Circle.coe_mul, mul_assoc, ← hφ x]

/-! ### The restriction in degree three -/

/-- The coordinates on the subspace `y = 0`. -/
def zeroCoord : C(zeroSet B, Cyl B) :=
  ⟨fun x ↦ (circleSphere x.1.angle, x.1.cone.fst (x.1.cone_pos x.2)),
    (circleSphere.continuous.comp (by fun_prop)).prodMk
      (PairJoin.fst_comp (by fun_prop) fun x : zeroSet B ↦ x.1.cone_pos x.2)⟩

/-- The coordinates on the Borel construction of the subspace `y = 0`. -/
def borelCoord : C(BorelQuotient (Cg 3) (zeroSet B), Cyl B) where
  toFun := Quotient.lift (fun z ↦ zeroCoord z.2) (by rintro _ z ⟨g, rfl⟩; rfl)
  continuous_toFun := (zeroCoord.continuous.comp continuous_snd).quotient_lift _

/-- A fibre of the Borel construction of the subspace `y = 0`. -/
def borelPoint (e : MilnorJoin (Cg 3)) : C(Cyl B, BorelQuotient (Cg 3) (zeroSet B)) where
  toFun p := Quotient.mk _ (e, ⟨zeroPoint p.2 (circleSphere.symm p.1), rfl⟩)
  continuous_toFun := continuous_quotient_mk'.comp (continuous_const.prodMk
    ((continuous_zeroPoint.comp (continuous_snd.prodMk
      (circleSphere.symm.continuous.comp continuous_fst))).subtype_mk _))

theorem borelCoord_borelPoint (e : MilnorJoin (Cg 3)) :
    (borelCoord (B := B)).comp (borelPoint e) = .id _ :=
  ContinuousMap.ext fun p ↦ Prod.ext (circleSphere.apply_symm_apply p.1) rfl

/-- The points of the subspace `y = 0`. -/
def zeroIncl : C(Cyl B, zeroSet B) :=
  ⟨fun p ↦ ⟨zeroPoint p.2 (circleSphere.symm p.1), rfl⟩, (continuous_zeroPoint.comp
    (continuous_snd.prodMk (circleSphere.symm.continuous.comp continuous_fst))).subtype_mk _⟩

/-- **The cohomology of `F` in degree three** is not zero if `H²(B; ℤ)` has a nonzero element `x`
with `2 x = 0`. -/
theorem not_subsingleton_zeroSet {x : H ints (TopCat.of B) 2} (hx : x ≠ 0) (h2 : 2 • x = 0) :
    ¬ Subsingleton (H ints (TopCat.of (zeroSet B)) 3) := fun h ↦ by
  obtain ⟨y, hy, -⟩ := exists_prod_class (B := TopCat.of B) (n := 2) (k := 2) hx h2
  let y' : H ints (TopCat.of (Cyl B)) 3 := y
  have h1 : (zeroCoord (B := B)).comp zeroIncl = .id _ :=
    ContinuousMap.ext fun p ↦ Prod.ext (circleSphere.apply_symm_apply p.1) rfl
  refine hy (((pull_pull ints h1 3 y').trans (Postnikov.pull_id y')).symm.trans ?_)
  exact (congrArg _ (h.elim (pull ints (TopCat.ofHom zeroCoord) 3 y') 0)).trans (map_zero _)

/-- For an empty subspace the relative cohomology is the cohomology of the space. -/
theorem bijective_forget {K : Type} [CommRing K] (M : ModuleCat.{0} K) (P : TopPair.{0})
    [IsEmpty P.snd] (n : ℕ) : Function.Bijective (forget M P n) :=
  ConcreteCategory.bijective_of_isIso (P.singularCohomologyπ (ModuleCat.of K K) K M n)

/-- The part of a Borel construction over the empty subset is empty. -/
theorem isEmpty_borelPart_bot (X : Type) [MulAction (Cg 3) X] :
    IsEmpty (borelPart (⊥ : SubMulAction (Cg 3) X)) := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_⟩
  induction z using Quotient.inductionOn with | _ z
  exact mk_mem_borelPart.1 hz

/-- **The restriction to `F` is not surjective in degree three** although `Hⁱ(X; ℤ) = 0` for
`i ≥ 3`, if the integer two annihilates the integral cohomology of `B` in positive degrees and
`H²(B; ℤ) ≠ 0`. -/
theorem not_surjective_restriction (b₀ : B)
    (hB : ∀ n, ∀ x : H ints (TopCat.of B) (n + 1), 2 • x = 0) {x : H ints (TopCat.of B) 2}
    (hx : x ≠ 0) :
    ¬ Function.Surjective (pairRestrict ints (singularIsotropy 3 (TripleCollapse B) ints) ⊥ 3) := by
  rw [singularIsotropy_eq]
  have hK (S : Subgroup (Cg 3)) (hS : IsInvertibleOn 3 ints S) : IsUnit (Nat.card S : ℤ) := by
    rw [(isInvertibleOn_ints_iff S).1 hS]
    exact isUnit_one
  have hX (i : ℕ) (hi : 2 < i) : Subsingleton
      (R ints (RelativeDouble.pair
        ((⊥ : SubMulAction (Cg 3) (TripleCollapse B)) : Set (TripleCollapse B))) i) := by
    have : IsEmpty (RelativeDouble.pair ((⊥ : SubMulAction (Cg 3) (TripleCollapse B)) :
      Set (TripleCollapse B))).snd := ⟨fun x ↦ x.2⟩
    have h := subsingleton_cohomology hB b₀ hi
    exact @Function.Injective.subsingleton _ _ _ (bijective_forget ints _ i).1 h
  have : IsEmpty (⊥ : SubMulAction (Cg 3) (TripleCollapse B)) := ⟨fun x ↦ x.2⟩
  obtain ⟨y, hy, hy2⟩ := exists_prod_class (B := TopCat.of B) (n := 2) (k := 2) hx (hB 1 x)
  let y' : H ints (TopCat.of (Cyl B)) 3 := y
  let z := pull ints (TopCat.ofHom borelCoord) 3 y'
  have hz : z ≠ 0 := fun h ↦ hy (by
    have := Lashof.contractible (Cg 3)
    obtain ⟨e⟩ : Nonempty (MilnorJoin (Cg 3)) := inferInstance
    have h1 := pull_pull ints (borelCoord_borelPoint e) 3 y'
    refine ((h1.trans (Postnikov.pull_id y')).symm.trans ?_)
    exact (congrArg _ h).trans (map_zero _))
  have hz2 : 2 • z = 0 := (map_nsmul (pull ints (TopCat.ofHom borelCoord) 3) 2 y').symm.trans
    ((congrArg _ hy2).trans (map_zero _))
  have : IsEmpty (RelativeDouble.pair (borelPart (restrictPart (zeroSet B) ⊥))).snd :=
    ⟨fun w ↦ (isEmpty_borelPart_bot (TripleCollapse B)).false
      ⟨_, mapsTo_borelInclusion (zeroSet B) ⊥ w.2⟩⟩
  have hf := bijective_forget ints (RelativeDouble.pair (borelPart (restrictPart (zeroSet B) ⊥))) 3
  obtain ⟨v, hv⟩ := hf.2 z
  refine cyclic_not_surjective_of_torsion 3 ints ⊥ hK hX isClosed_zeroSet
    (isBorelTautSubset_zeroSet ints) (isBorelTautSubset_of_isEmpty ints _) finite_type
    (p := 2) (x := v) (by norm_num) (by decide) (fun h ↦ hz ?_) (hf.1 ?_)
  · exact hv.symm.trans ((congrArg _ h).trans (map_zero _))
  · refine (map_nsmul _ 2 v).trans (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (2 • ·) hv).trans hz2

/-- **The example**: there are a Hausdorff space `X` with an action of `G = ℤ/3` and an integer `n`
which satisfy all hypotheses of the theorem on the restriction to the set `F` for `M = ℤ`, the
condition `Hⁱ(X; ℤ) = 0` for `i > n` included, and the restriction `H^r_G(X; ℤ) → H^r_G(F; ℤ)` is
not surjective in the degree `r = n + 1`. Moreover `Hⁿ⁺¹(F; ℤ) ≠ 0`. -/
theorem exists_not_surjective : ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (Cg 3) X)
    (_ : ContinuousConstSMul (Cg 3) X) (n : ℕ), T2Space X ∧
      (∀ i, n < i → Subsingleton (H ints (TopCat.of X) i)) ∧
      IsBorelTautSubset ints (singularIsotropy 3 X ints) ∧
      IsFiniteInvertibleType 3 ints (subMulActionCompl (singularIsotropy 3 X ints)) ∧
      ¬ Function.Surjective (pairRestrict ints (singularIsotropy 3 X ints) ⊥ (n + 1)) ∧
      ¬ Subsingleton (H ints (TopCat.of (singularIsotropy 3 X ints)) (n + 1)) := by
  let B : Type := classifyingSpace (Cg 2)
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  have hB (n : ℕ) (x : H ints (TopCat.of B) (n + 1)) : 2 • x = 0 :=
    BorelInvolution.two_nsmul_eq_zero (R := ℤ) x
  have : Nontrivial (CyclicCohomologyRing.Coh 2 1) := (Module.finrank_pos_iff (R := ZMod 2)).1
    (by rw [CyclicCohomologyRing.finrank_coh]; omega)
  obtain ⟨s, hs⟩ := exists_ne (0 : CyclicCohomologyRing.Coh 2 1)
  have hx := BorelInvolution.classT_ne_zero intResidueTwo hs
  refine ⟨TripleCollapse B, inferInstance, inferInstance, inferInstance, 2, inferInstance,
    fun i hi ↦ subsingleton_cohomology hB b₀ hi, ?_, ?_,
    not_surjective_restriction b₀ hB (x := BorelInvolution.classT _ s) hx, ?_⟩
  · rw [singularIsotropy_eq]
    exact isBorelTautSubset_zeroSet ints
  · rw [singularIsotropy_eq]
    exact finite_type
  · rw [singularIsotropy_eq]
    exact not_subsingleton_zeroSet (x := BorelInvolution.classT _ s) hx (hB 1 _)

end TopComb.TripleCollapse
