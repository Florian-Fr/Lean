module

public import TopComb.ClassifyingSpaces.Circle.ChernAdditive
public import TopComb.Cohomology.BorelLocalizationCyclic
public import TopComb.Cohomology.CircleRelativeTrivial

/-!
# The localization theorem for circle actions

For a space `X` with an action of the circle let `X_{S¹} = (ES¹ × X)/S¹` be the Borel construction
with Milnor's countable join, and `t ∈ H²(X_{S¹}; K)` the pullback of the generator `c ∈ H²(BS¹;
K)`. We prove the localization theorem for the powers of `t` over a field of characteristic zero
(T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(3.6), for the circle).

* `TopComb.CircleBorel.baseChern`: the class `t`;
* `TopComb.CircleBorel.nsmul_baseChern_eq_zero`: `m t = 0` if `X` has a map `f` to the circle with
  `f (g x) = gᵐ f(x)`;
* `TopComb.CircleBorel.IsFiniteSubgroupType`: `X` has a finite open invariant cover by sets with
  equivariant maps to orbits `S¹/H`, `H` finite;
* `TopComb.CircleBorel.IsCircleTaut`: tautness of an invariant subset for Borel cohomology;
* `TopComb.CircleBorel.circleLocalization`: for `A ⊆ X` closed, invariant and taut with `X ∖ A` of
  finite subgroup type, the restriction `H^*(X_{S¹}) → H^*(A_{S¹})` is bijective after inverting
  `t`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti DirectSum

namespace TopComb.CircleBorel

open CircleRelative (incl incl_embedding mem_total_iff totalIncl)

/-- A homotopy of maps on the total space whose composition with a map `q` is invariant descends to
the orbit space. -/
theorem homotopic_of_orbits {G S Y Z : Type*} [Group G] [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G S] [ContinuousConstSMul G S]
    (q : C(Y, Z)) {P : C(S, Y) → Prop}
    {F₀ F₁ : C(S, Y)} {f₀ f₁ : C(orbitRel.Quotient G S, Z)}
    (h₀ : ∀ x, f₀ (Quotient.mk _ x) = q (F₀ x)) (h₁ : ∀ x, f₁ (Quotient.mk _ x) = q (F₁ x))
    (H : F₀.HomotopicWith F₁ P) (hP : ∀ p, P p → ∀ (g : G) x, q (p (g • x)) = q (p x)) :
    f₀.Homotopic f₁ := by
  obtain ⟨H⟩ := H
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G S)) := isOpenQuotientMap_quotientMk
  have hQ : IsQuotientMap (Prod.map id (Quotient.mk (orbitRel G S)) :
      unitInterval × S → unitInterval × orbitRel.Quotient G S) :=
    (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
  let K (z : unitInterval × orbitRel.Quotient G S) : Z :=
    Quotient.lift (fun x ↦ q (H (z.1, x))) (by
      rintro x y ⟨g, rfl⟩
      exact hP _ (H.prop' z.1) g y) z.2
  refine ⟨⟨⟨K, hQ.continuous_iff.2 (q.continuous.comp H.continuous)⟩, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · induction y using Quotient.inductionOn with | _ x
    exact (congrArg q (H.apply_zero x)).trans (h₀ x).symm
  · induction y using Quotient.inductionOn with | _ x
    exact (congrArg q (H.apply_one x)).trans (h₁ x).symm

/-- Two maps `S → ES¹` that are equivariant along the `m`-th power map of the circle are homotopic
through such maps. -/
theorem homotopicWith_pow_smul {S : Type*} [TopologicalSpace S] [MulAction Circle S] (m : ℕ)
    (l₀ l₁ : C(S, MilnorJoin Circle)) (h₀ : ∀ (g : Circle) x, l₀ (g • x) = g ^ m • l₀ x)
    (h₁ : ∀ (g : Circle) x, l₁ (g • x) = g ^ m • l₁ x) :
    l₀.HomotopicWith l₁ fun p ↦ ∀ (g : Circle) x, p (g • x) = g ^ m • p x := by
  let : MulAction Circle Circle := MulAction.compHom Circle (powMonoidHom m)
  exact MilnorJoin.equivariant_homotopy (K := Circle) (L := Circle) h₀ h₁

section Class

variable (K : Type) [CommRing K] (X : Type) [TopologicalSpace X] [MulAction Circle X]

/-- The projection `X_{S¹} → BS¹` of the Borel construction. -/
def baseProj : C(Base X, MilnorJoin.Base Circle) :=
  MilnorJoin.onOrbits (ContinuousMap.fst : C(MilnorJoin Circle × X, _)) fun (_ : Circle) _ ↦ rfl

/-- **The class** `t ∈ H²(X_{S¹}; K)`: the pullback of the generator `c ∈ H²(BS¹; K)`. -/
def baseChern : CohomologyGroup K (TopCat.of (Base X)) 2 :=
  cohomologyMap (TopCat.ofHom (baseProj X)) 2 (circleChern K)

/-- The class `t` as an element of the cohomology ring of the Borel construction. -/
def baseClass : CohomologyRing K (TopCat.of (Base X)) := cohomologyOf 2 (baseChern K X)

variable {X}

/-- The class `t` commutes with all classes. -/
theorem commute_baseClass (x : CohomologyRing K (TopCat.of (Base X))) :
    Commute (baseClass K X) x :=
  (commute_of_even even_two (baseChern K X) x).symm

/-- The class `t` is natural for the inclusion of an invariant subset. -/
theorem cohomologyMap_incl_baseChern (A : SubMulAction Circle X) :
    cohomologyMap (TopCat.ofHom (incl A)) 2 (baseChern K X) = baseChern K A := by
  rw [baseChern, ← cohomologyMap_comp]
  exact congrArg (fun f ↦ cohomologyMap f 2 (circleChern K))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- Restriction to an invariant subset maps `t` to `t`. -/
theorem cohomologyRingMap_incl_baseClass (A : SubMulAction Circle X) :
    cohomologyRingMap (TopCat.ofHom (incl A)) (baseClass K X) = baseClass K A := by
  rw [baseClass, cohomologyRingMap_of, cohomologyMap_incl_baseChern]
  rfl

variable [ContinuousConstSMul Circle X]

/-- **Torsion on spaces over a finite orbit.** If `f : X → S¹` satisfies `f (g x) = gᵐ f(x)`, then
`m t = 0` in `H²(X_{S¹}; K)`. -/
theorem nsmul_baseChern_eq_zero (m : ℕ) (f : C(X, Circle))
    (hf : ∀ (g : Circle) x, f (g • x) = g ^ m * f x) : m • baseChern K X = 0 := by
  have := Lashof.contractible Circle
  obtain ⟨e₀⟩ : Nonempty (MilnorJoin Circle) := inferInstance
  let φ : Circle →ₜ* Circle := (ContinuousMonoidHom.id Circle) ^ m
  have hφ (g : Circle) : φ g = g ^ m := ContinuousMonoidHom.pow_apply _ _ _
  let l₀ : C(MilnorJoin Circle × X, MilnorJoin Circle) := (MilnorJoin.mapHom φ).comp .fst
  let l₁ : C(MilnorJoin Circle × X, MilnorJoin Circle) :=
    ⟨fun z ↦ f z.2 • e₀, (f.continuous.comp continuous_snd).smul continuous_const⟩
  have H : l₀.HomotopicWith l₁ fun p ↦ ∀ (g : Circle) x, p (g • x) = g ^ m • p x := by
    have h₀ (g : Circle) (x : MilnorJoin Circle × X) : l₀ (g • x) = g ^ m • l₀ x :=
      (MilnorJoin.mapHom_smul φ g x.1).trans (by rw [hφ]; rfl)
    have h₁ (g : Circle) (x : MilnorJoin Circle × X) : l₁ (g • x) = g ^ m • l₁ x := by
      change f (g • x.2) • e₀ = _
      rw [hf, mul_smul]
      rfl
    exact homotopicWith_pow_smul m l₀ l₁ h₀ h₁
  let f₀ : C(Base X, MilnorJoin.Base Circle) := (classifyingMap φ).comp (baseProj X)
  let f₁ : C(Base X, MilnorJoin.Base Circle) := ContinuousMap.const _ (Quotient.mk _ e₀)
  have hh : f₀.Homotopic f₁ := homotopic_of_orbits (G := Circle)
    (⟨Quotient.mk _, continuous_quotient_mk'⟩ : C(MilnorJoin Circle, MilnorJoin.Base Circle))
    (fun _ ↦ rfl) (fun x ↦ Quotient.sound ⟨(f x.2)⁻¹, inv_smul_smul _ _⟩) H
    fun p hp g x ↦ by
      rw [hp g x]
      exact Quotient.sound ⟨g ^ m, rfl⟩
  have h₀ : cohomologyMap (TopCat.ofHom f₀) 2 (circleChern K) = m • baseChern K X := by
    change cohomologyMap (TopCat.ofHom (baseProj X) ≫ TopCat.ofHom (classifyingMap φ)) 2 _ = _
    rw [cohomologyMap_comp]
    have := characterChern_pow K (ContinuousMonoidHom.id Circle) m
    rw [characterChern_id] at this
    exact (congrArg _ this).trans (map_nsmul _ _ _)
  have h₁ : cohomologyMap (TopCat.ofHom f₁) 2 (circleChern K) = 0 := by
    have hs := subsingleton_cohomologyGroup_of_contractible K (TopCat.of PUnit.{1}) two_ne_zero
    let p : C(Base X, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
    let i : C(PUnit.{1}, MilnorJoin.Base Circle) := ContinuousMap.const _ (Quotient.mk _ e₀)
    change cohomologyMap (TopCat.ofHom p ≫ TopCat.ofHom i) 2 _ = 0
    rw [cohomologyMap_comp, Subsingleton.elim (cohomologyMap (TopCat.ofHom i) 2 (circleChern K)) 0,
      map_zero]
  rw [← h₀, ← h₁]
  obtain ⟨H⟩ := hh
  exact ConcreteCategory.congr_hom (TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom f₀) (g := TopCat.ofHom f₁) H (ModuleCat.of K K) K (ModuleCat.of K K) 2) _

end Class

/-! ### Spaces of finite subgroup type -/

/-- **Finite subgroup type.** The space `X` is covered by finitely many open invariant sets `U j`
with equivariant maps to orbits `S¹/H j` for finite subgroups `H j`. For the powers of `t` and a
field of characteristic zero this is the finite `S`-type of T. tom Dieck, *Transformation Groups*,
III.(3.2). -/
def IsFiniteSubgroupType (X : Type) [TopologicalSpace X] [MulAction Circle X] : Prop :=
  ∃ (r : ℕ) (U : Fin r → SubMulAction Circle X) (H : Fin r → Subgroup Circle),
    (∀ j, IsOpen (U j : Set X)) ∧ (∀ x : X, ∃ j, x ∈ U j) ∧ (∀ j, Finite (H j)) ∧
      ∀ j, Nonempty (EquivariantMap Circle (U j) (Circle ⧸ H j))

section Vanishing

variable (K : Type) [Field K] [CharZero K] {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- Over a field of characteristic zero the class `t` vanishes on a space with an equivariant map to
`S¹/H`, `H` finite. -/
theorem baseChern_eq_zero_of_orbit [ContinuousConstSMul Circle X] {H : Subgroup Circle} [Finite H]
    (f : EquivariantMap Circle X (Circle ⧸ H)) : baseChern K X = 0 := by
  let m := Nat.card H
  have hm : m ≠ 0 := Nat.card_pos.ne'
  let p : C(Circle ⧸ H, Circle) :=
    ⟨Quotient.lift (fun z : Circle ↦ z ^ m) fun a b h ↦ by
      have h' : (a⁻¹ * b) ^ m = 1 := by
        have hab : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 h
        exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨a⁻¹ * b, hab⟩ : H)))
      rw [mul_pow, inv_pow, inv_mul_eq_one] at h'
      exact h', (continuous_pow m).quotient_lift _⟩
  have hp (g : Circle) (z : Circle ⧸ H) : p (g • z) = g ^ m * p z :=
    Quotient.inductionOn z fun z ↦ mul_pow g z m
  have h := nsmul_baseChern_eq_zero K m (p.comp ⟨f, f.continuous_toFun⟩) fun g x ↦
    (congrArg p (f.map_smul' g x)).trans (hp g _)
  rw [← Nat.cast_smul_eq_nsmul K] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hm)

/-- The power `tʳ ∈ H²ʳ(X_{S¹}; K)`. -/
def baseChernPow (K : Type) [CommRing K] (X : Type) [TopologicalSpace X] [MulAction Circle X]
    (r : ℕ) : CohomologyGroup K (TopCat.of (Base X)) (2 * r) :=
  Volovikov.cupProd (TopCat.of (Base X)) 2 r fun _ ↦ baseChern K X

/-- The class `tʳ` is the `r`-th power of `t` in the cohomology ring. -/
theorem cohomologyOf_baseChernPow (K : Type) [CommRing K] (X : Type) [TopologicalSpace X]
    [MulAction Circle X] (r : ℕ) :
    cohomologyOf (2 * r) (baseChernPow K X r) = baseClass K X ^ r := by
  induction r with
  | zero => exact cohomologyOf_one.trans (pow_zero _).symm
  | succ r ih =>
    rw [pow_succ', ← ih, baseClass, cohomologyOf_mul (show 2 + 2 * r = 2 * (r + 1) by ring)]
    rfl

/-- The powers of `t` are natural for inclusions. -/
theorem cohomologyMap_incl_baseChernPow (K : Type) [CommRing K] (A : SubMulAction Circle X)
    (r : ℕ) : cohomologyMap (TopCat.ofHom (incl A)) (2 * r) (baseChernPow K X r) =
      baseChernPow K A r := by
  refine (Volovikov.singularCohomologyMap_cupProd (TopCat.ofHom (incl A)) 2 r _).trans ?_
  exact congrArg _ (funext fun _ ↦ cohomologyMap_incl_baseChern K A)

variable [ContinuousSMul Circle X]

/-- The Borel construction of an open invariant subset is an open subspace. -/
theorem isOpenEmbedding_incl (A : SubMulAction Circle X) (hA : IsOpen (A : Set X)) :
    IsOpenEmbedding (incl A) := by
  refine ⟨incl_embedding A, ?_⟩
  refine (isQuotientMap_quotient_mk'
    (s := orbitRel Circle (MilnorJoin Circle × X))).isOpen_preimage.1 ?_
  have h : Quotient.mk (orbitRel Circle (MilnorJoin Circle × X)) ⁻¹' range (incl A) =
      Prod.snd ⁻¹' (A : Set X) := by
    ext z
    refine (mem_total_iff A z).symm.trans ⟨?_, fun hz ↦ ⟨(z.1, ⟨z.2, hz⟩), rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact y.2.2
  exact h ▸ hA.preimage continuous_snd

/-- **Vanishing on spaces of finite subgroup type**: some power of `t` is zero. -/
theorem exists_baseChernPow_eq_zero (hX : IsFiniteSubgroupType X) :
    ∃ r, baseChernPow K X r = 0 := by
  obtain ⟨r, U, H, hU, hcov, hH, hf⟩ := hX
  refine ⟨r, Volovikov.cupProd_eq_zero_of_iUnion_eq_univ _ (fun j ↦ range (incl (U j)))
    (fun j ↦ (isOpenEmbedding_incl _ (hU j)).isOpen_range) (eq_univ_of_forall fun z ↦ ?_)
    fun j ↦ ?_⟩
  · induction z using Quotient.inductionOn with | _ z
    obtain ⟨j, hj⟩ := hcov z.2
    exact mem_iUnion.2 ⟨j, Quotient.mk _ (z.1, ⟨z.2, hj⟩), rfl⟩
  · refine singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
      (isOpenEmbedding_incl _ (hU j)) _ ?_
    have := hH j
    exact (cohomologyMap_incl_baseChern K (U j)).trans (baseChern_eq_zero_of_orbit K (hf j).some)

end Vanishing

/-! ### The localization theorem -/

section Localization

variable (K : Type) [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- The inclusion `A_{S¹} → V_{S¹}` for invariant subsets `A ⊆ V`. -/
def inclOfLE {A V : SubMulAction Circle X} (h : A ≤ V) : C(Base A, Base V) :=
  MilnorJoin.borelMap (G := Circle) ⟨fun a ↦ ⟨a, h a.2⟩, by fun_prop⟩ fun _ _ ↦ rfl

/-- The inclusions of Borel constructions compose. -/
theorem incl_comp_inclOfLE {A V : SubMulAction Circle X} (h : A ≤ V) :
    (incl V).comp (inclOfLE h) = incl A :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- Restriction to `V` and then to `A ⊆ V` is restriction to `A`. -/
theorem cohomologyMap_incl_inclOfLE {A V : SubMulAction Circle X} (h : A ≤ V) (n : ℕ)
    (x : CohomologyGroup K (TopCat.of (Base X)) n) :
    cohomologyMap (TopCat.ofHom (inclOfLE h)) n (cohomologyMap (TopCat.ofHom (incl V)) n x) =
      cohomologyMap (TopCat.ofHom (incl A)) n x := by
  rw [← cohomologyMap_comp, ← TopCat.ofHom_comp, incl_comp_inclOfLE]

/-- **Tautness** for the circle (T. tom Dieck, *Transformation Groups*, III.(3.5), in the absolute
form): the map `colim_V H^*(V_{S¹}; K) → H^*(A_{S¹}; K)` over the open invariant neighbourhoods `V`
of `A` is bijective. Elementwise: every class of `A_{S¹}` extends to some `V_{S¹}`, and a class of
`V_{S¹}` that vanishes on `A_{S¹}` vanishes on `V'_{S¹}` for some smaller `V'`. -/
def IsCircleTaut (A : SubMulAction Circle X) : Prop :=
  (∀ n (y : CohomologyGroup K (TopCat.of (Base A)) n), ∃ (V : SubMulAction Circle X) (hAV : A ≤ V),
    IsOpen (V : Set X) ∧ ∃ x, cohomologyMap (TopCat.ofHom (inclOfLE hAV)) n x = y) ∧
  ∀ (V : SubMulAction Circle X) (hAV : A ≤ V), IsOpen (V : Set X) →
    ∀ n (x : CohomologyGroup K (TopCat.of (Base V)) n),
      cohomologyMap (TopCat.ofHom (inclOfLE hAV)) n x = 0 →
      ∃ (V' : SubMulAction Circle X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
        cohomologyMap (TopCat.ofHom (inclOfLE hV'V)) n x = 0

variable {K} [ContinuousSMul Circle X] {A : SubMulAction Circle X}

/-- **Localization with a vanishing power.** If `A` is closed and taut and `tʳ = 0` on the Borel
construction of `X ∖ A`, then `tʳ` annihilates the kernel and the cokernel of
`H^*(X_{S¹}) → H^*(A_{S¹})`, degree by degree. -/
theorem localization_of_pow_eq_zero (hA : IsClosed (A : Set X)) (htaut : IsCircleTaut K A) {r : ℕ}
    (hr : baseChernPow K (subMulActionCompl A) r = 0) (n : ℕ) :
    (∀ x : CohomologyGroup K (TopCat.of (Base X)) n, cohomologyMap (TopCat.ofHom (incl A)) n x = 0 →
      cohomologyCup rfl (baseChernPow K X r) x = 0) ∧
    ∀ y : CohomologyGroup K (TopCat.of (Base A)) n, ∃ x,
      cohomologyMap (TopCat.ofHom (incl A)) (2 * r + n) x =
        cohomologyCup rfl (baseChernPow K A r) y := by
  let W : Set (Base X) := range (incl (subMulActionCompl A))
  have hWo : IsOpen W := (isOpenEmbedding_incl _ hA.isOpen_compl).isOpen_range
  have hc : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal W)) (2 * r)
      (baseChernPow K X r) = 0 :=
    singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
      (isOpenEmbedding_incl _ hA.isOpen_compl) _
      ((cohomologyMap_incl_baseChernPow K (subMulActionCompl A) r).trans hr)
  have hcov (V : SubMulAction Circle X) (hAV : A ≤ V) : range (incl V) ∪ W = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    induction z using Quotient.inductionOn with | _ z
    by_cases hz : z.2 ∈ A
    · exact Or.inl ⟨Quotient.mk _ (z.1, ⟨z.2, hAV hz⟩), rfl⟩
    · exact Or.inr ⟨Quotient.mk _ (z.1, ⟨z.2, hz⟩), rfl⟩
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨V, hAV, hV, hVo, h⟩ := htaut.2 ⊤ le_top isOpen_univ n
      (cohomologyMap (TopCat.ofHom (incl ⊤)) n x) ((cohomologyMap_incl_inclOfLE K _ n x).trans hx)
    rw [cohomologyMap_incl_inclOfLE] at h
    exact singularCup_eq_zero_of_union (ModuleCat.of K K) hWo
      (isOpenEmbedding_incl V hVo).isOpen_range
      ((union_comm _ _).trans (hcov V hAV)) rfl _ x hc
      (singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
        (isOpenEmbedding_incl V hVo) x h)
  · obtain ⟨V, hAV, hVo, z, rfl⟩ := htaut.1 n y
    obtain ⟨x, hx⟩ := exists_singularCohomologyMap_eq_singularCup (ModuleCat.of K K)
      (isOpenEmbedding_incl V hVo) hWo (hcov V hAV) rfl (baseChernPow K X r) hc z
    refine ⟨x, ?_⟩
    have hx' : cohomologyMap (TopCat.ofHom (incl V)) (2 * r + n) x = cohomologyCup rfl
        (cohomologyMap (TopCat.ofHom (incl V)) (2 * r) (baseChernPow K X r)) z := hx
    rw [← cohomologyMap_incl_inclOfLE K hAV, hx', cohomologyMap_cup, cohomologyMap_incl_inclOfLE,
      cohomologyMap_incl_baseChernPow]

variable (K) in
/-- **The localization property** of an invariant subset `A ⊆ X`: some power of `t` annihilates the
kernel and the cokernel of the restriction `H^*(X_{S¹}; K) → H^*(A_{S¹}; K)` of cohomology rings. -/
def IsCircleLocalIso (A : SubMulAction Circle X) : Prop :=
  ∃ r, (∀ x, cohomologyRingMap (K := K) (TopCat.ofHom (incl A)) x = 0 → baseClass K X ^ r * x = 0) ∧
    ∀ y, ∃ x, cohomologyRingMap (K := K) (TopCat.ofHom (incl A)) x = baseClass K A ^ r * y

/-- If `A` is closed and taut and a power of `t` vanishes on the Borel construction of `X ∖ A`, then
the localization property holds for `A`. -/
theorem isCircleLocalIso_of_pow_eq_zero (hA : IsClosed (A : Set X)) (htaut : IsCircleTaut K A)
    {r : ℕ} (hr : baseChernPow K (subMulActionCompl A) r = 0) : IsCircleLocalIso K A := by
  classical
  refine ⟨r, fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [← cohomologyOf_baseChernPow, ← DirectSum.sum_support_of x, Finset.mul_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have h₁ : cohomologyMap (TopCat.ofHom (incl A)) n (x n) = 0 := by
      rw [← cohomologyRingMap_apply, hx]
      rfl
    refine (cohomologyOf_mul rfl (baseChernPow K X r) (x n)).trans ?_
    rw [(localization_of_pow_eq_zero hA htaut hr n).1 _ h₁, map_zero]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [map_zero, mul_zero]⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb, mul_add]⟩
    | of n y =>
      obtain ⟨x, hx⟩ := (localization_of_pow_eq_zero hA htaut hr n).2 y
      refine ⟨cohomologyOf _ x, ?_⟩
      rw [cohomologyRingMap_of, hx, ← cohomologyOf_baseChernPow]
      exact (cohomologyOf_mul rfl _ _).symm

/-- **The localization theorem for circle actions** (T. tom Dieck, *Transformation Groups*,
III.(3.6), for `G = S¹`, a field of characteristic zero and the powers of `t`). Let `A ⊆ X` be
closed, invariant and taut, and let `X ∖ A` be of finite subgroup type. Then `H^*(X_{S¹}; K) →
H^*(A_{S¹}; K)` is an isomorphism after inverting `t`. -/
theorem circleLocalization {K : Type} [Field K] [CharZero K] (hA : IsClosed (A : Set X))
    (htaut : IsCircleTaut K A) (hXA : IsFiniteSubgroupType (subMulActionCompl A)) :
    IsCircleLocalIso K A := by
  obtain ⟨r, hr⟩ := exists_baseChernPow_eq_zero K hXA
  exact isCircleLocalIso_of_pow_eq_zero hA htaut hr

end Localization

end TopComb.CircleBorel
