module

public import TopComb.AdditiveInvariant.RetractsOver.RetractGroup
public import TopComb.BurnsideRingLie.Restriction.BalancedProducts

/-!
# The groups `U(G, H)` for compact Lie groups

Let `G` and `H` be compact Lie groups. The group `U(G, H)`, here `rightFreeClasses G H`, consists of
the classes in `U'(G × H)` of the compact `(G × H)`-ENRs on which `H` acts freely (T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), IV.(8.14), Exercise 4 (p. 278)). We show:

* `rightFree_quotient_iff_continuous`: for a closed subgroup `L` of `G × H` the orbit `(G × H)/L` is
  free over `H` if and only if `L` is the graph of a continuous homomorphism `φ : K → H` on a closed
  subgroup `K` of `G`; it is then the `(G, H)`-bundle `G ×_K H` over the homogeneous space `G/K`;
* `rightFreeClassBasis`: the classes of these bundles are a `ℤ`-basis of `U(G, H)`;
* `RightFreeInvariant`, `existsUnique_rightFreeInvariant`: `Z ↦ [Z]` is the universal additive
  invariant of the finite `(G, H)`-complexes with free action of `H`, and
  `exists_rightFree_complex`: every element of `U(G, H)` is the class of such a complex;
* `balancedHom_mem_rightFreeClasses`: the composition restricts to
  `U(G, H) × U(H, K) → U(G, K)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory

universe u v

namespace TopComb

open BurnsideRing GlobalMackey

namespace LieMackey

open EulerClassGroup

/-! ### Graphs of continuous homomorphisms -/

/-- For a closed subgroup `L` of `G × H` the orbit `(G × H)/L` is free over `H` if and only if `L`
is the graph of a continuous homomorphism `φ : K → H` on a closed subgroup `K` of `G`. -/
theorem rightFree_quotient_iff_continuous {G H : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [Group H] [TopologicalSpace H] [CompactSpace H]
    {L : Subgroup (G × H)} (hL : IsClosed (L : Set (G × H))) :
    RightFree G H ((G × H) ⧸ L) ↔ ∃ (K : Subgroup G) (φ : K →* H), IsClosed (K : Set G) ∧
      Continuous φ ∧ L = graphSubgroup K φ := by
  refine ⟨fun h => ?_, fun ⟨K, φ, _, _, h⟩ => rightFree_quotient_iff.2 ⟨K, φ, h⟩⟩
  obtain ⟨K, φ, rfl⟩ := rightFree_quotient_iff.1 h
  have hc : CompactSpace (graphSubgroup K φ) := isCompact_iff_compactSpace.1 hL.isCompact
  have hK : (K : Set G) = Prod.fst '' (graphSubgroup K φ : Set (G × H)) := by
    ext g
    constructor
    · exact fun hg => ⟨(g, φ ⟨g, hg⟩), mem_graphSubgroup.2 ⟨⟨g, hg⟩, rfl, rfl⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨k, hk, -⟩ := mem_graphSubgroup.1 ha
      exact hk ▸ k.2
  refine ⟨K, φ, by rw [hK]; exact (hL.isCompact.image continuous_fst).isClosed, ?_, rfl⟩
  let e : graphSubgroup K φ ≃ K :=
    { toFun := fun a => ⟨a.1.1, by
        obtain ⟨k, hk, -⟩ := mem_graphSubgroup.1 a.2
        exact hk ▸ k.2⟩
      invFun := fun k => ⟨(k, φ k), mem_graphSubgroup.2 ⟨k, rfl, rfl⟩⟩
      left_inv := fun a => by
        obtain ⟨k, hk, hk'⟩ := mem_graphSubgroup.1 a.2
        refine Subtype.ext (Prod.ext rfl ?_)
        rw [← hk']
        exact congrArg φ (Subtype.ext hk.symm)
      right_inv := fun _ => rfl }
  have he : Continuous e := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  exact (continuous_snd.comp continuous_subtype_val).comp
    (Continuous.homeoOfEquivCompactToT2 (f := e) he).symm.continuous

/-- The graph of a continuous homomorphism on a closed subgroup is closed. -/
theorem isClosed_graphSubgroup {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [T2Space G] [Group H] [TopologicalSpace H] [T2Space H] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {φ : K →* H} (hφ : Continuous φ) :
    IsClosed (graphSubgroup K φ : Set (G × H)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have h : (graphSubgroup K φ : Set (G × H)) = range fun k : K => ((k : G), φ k) := rfl
  rw [h]
  exact (isCompact_range (continuous_subtype_val.prodMk hφ)).isClosed

/-! ### The group `U(G, H)` -/

variable (G H : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [Group H] [TopologicalSpace H]
  [CompactSpace H] [hH : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]

/-- **The group `U(G, H)`** of the classes of compact `(G × H)`-ENRs on which `H` acts freely, a
subgroup of the group `U'(G × H)` of all compact `(G × H)`-ENRs. -/
def rightFreeClasses : AddSubgroup (EulerClassGroup (G × H)) where
  carrier := {x | ∃ X : CompactGENR (G × H), RightFree G H X ∧ of X = x}
  zero_mem' := ⟨.empty, fun _ x => PEmpty.elim x, rfl⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    refine ⟨X.sum (isFiniteDimRealLieGroup_prod hG.out hH.out) Y, ?_, (of_add_of X Y).symm⟩
    rintro h (x | y) hz
    · exact hX h x (Sum.inl_injective hz)
    · exact hY h y (Sum.inr_injective hz)
  neg_mem' := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨X.neg (isFiniteDimRealLieGroup_prod hG.out hH.out),
      fun h x hx => hX h x.1 (congrArg Prod.fst hx), (neg_of X).symm⟩

/-- The conjugacy classes `(L)` of closed subgroups of `G × H` for which `(G × H)/L` is free over
`H`. -/
def closedFreeTypes : Type u := {o : ClosedOrbitType (G × H) // o.1 ∈ freeTypes G H}

variable {G H}

theorem of_mem_rightFreeClasses {X : CompactGENR (G × H)} (hX : RightFree G H X) :
    of X ∈ rightFreeClasses G H := ⟨X, hX, rfl⟩

omit [CompactSpace G] hG [CompactSpace H] hH [TopologicalSpace G] [TopologicalSpace H] in
/-- The orbit types of a space with free action of `H` are of the form `(L)` with `(G × H)/L` free
over `H`. -/
theorem orbitTypeOf_mem_freeTypes {X : Type*} [MulAction (G × H) X] (hX : RightFree G H X) (x : X) :
    orbitTypeOf (G × H) x ∈ freeTypes G H :=
  mk_mem_freeTypes_iff.2 (rightFree_quotient fun h hh => hX h x hh)

theorem orbitClass_mem_rightFreeClasses {o : ClosedOrbitType (G × H)} (ho : o.1 ∈ freeTypes G H) :
    orbitClass o ∈ rightFreeClasses G H :=
  of_mem_rightFreeClasses (X := .orbit (isFiniteDimRealLieGroup_prod hG.out hH.out) o.1.out o.2) ho

/-- The classes of compact `(G × H)`-ENRs with free action of `H` are combinations of classes of
orbits with free action of `H`. -/
theorem mem_span_of_rightFree {X : CompactGENR (G × H)} (hX : RightFree G H X) :
    of X ∈ Submodule.span ℤ (range fun o : closedFreeTypes G H => orbitClass o.1) := by
  rw [(of_eq_finsum X).2]
  refine finsum_induction (· ∈ Submodule.span ℤ
    (range fun o : closedFreeTypes G H => orbitClass o.1)) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) fun o => ?_
  by_cases ho : o.1 ∈ freeTypes G H
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨o, ho⟩, rfl⟩)
  · rw [orbitTypeEulerChar_eq_zero X fun x hx => lt_of_le_not_ge hx fun hle => ho ?_, zero_smul]
    · exact Submodule.zero_mem _
    have := (isFiniteDimRealLieGroup_prod hG.out hH.out).isTopologicalGroup
    have := X.isGENR.continuousSMul
    have := X.isGENR.isENR.metrizableSpace
    have h : orbitTypeOf (G × H) x = o.1 := by
      rw [← OrbitType.mk_out o.1] at hx hle ⊢
      exact orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul x) hle hx
    exact h ▸ orbitTypeOf_mem_freeTypes hX x

variable (G H) in
/-- **The basis of `U(G, H)`** which consists of the classes of the orbits `(G × H)/L` with free
action of `H`, that is, of the `(G, H)`-bundles over homogeneous spaces of `G`. -/
def rightFreeClassBasis : Module.Basis (closedFreeTypes G H) ℤ (rightFreeClasses G H) :=
  .mk (v := fun o => ⟨orbitClass o.1, orbitClass_mem_rightFreeClasses o.2⟩)
    (.of_comp (rightFreeClasses G H).subtype.toIntLinearMap
      ((linearIndependent_orbitClass (G × H)).comp (Subtype.val : closedFreeTypes G H → _)
        Subtype.val_injective)) (by
      rintro ⟨x, X, hX, rfl⟩ -
      have h := mem_span_of_rightFree hX
      have h' : Submodule.span ℤ (range fun o : closedFreeTypes G H => orbitClass o.1) =
          (Submodule.span ℤ (range fun o : closedFreeTypes G H =>
            (⟨orbitClass o.1, orbitClass_mem_rightFreeClasses o.2⟩ : rightFreeClasses G H))).map
              (rightFreeClasses G H).subtype.toIntLinearMap := by
        rw [Submodule.map_span, ← range_comp]
        rfl
      rw [h'] at h
      obtain ⟨y, hy, hyx⟩ := h
      have : y = ⟨of X, X, hX, rfl⟩ := Subtype.ext hyx
      exact this ▸ hy)

theorem coe_rightFreeClassBasis (o : closedFreeTypes G H) :
    (rightFreeClassBasis G H o : EulerClassGroup (G × H)) = orbitClass o.1 := by
  rw [rightFreeClassBasis, Module.Basis.mk_apply]

/-! ### Finite complexes -/

/-- **Every element of `U(G, H)` is the class of a finite `(G × H)`-complex with free action of
`H`.** -/
theorem exists_rightFree_complex (x : rightFreeClasses G H) :
    ∃ Z : FiniteGComplex (G × H), RightFree G H Z.space ∧ ofComplex Z = x.1 := by
  have := hG.out.isTopologicalGroup
  have := hH.out.isTopologicalGroup
  have := hG.out.t2Space
  have := hH.out.t2Space
  let S : AddSubgroup (EulerClassGroup (G × H)) :=
    { carrier := {x | ∃ Z : FiniteGComplex (G × H), RightFree G H Z.space ∧ ofComplex Z = x}
      add_mem' := by
        rintro _ _ ⟨Y, hY, rfl⟩ ⟨Z, hZ, rfl⟩
        refine ⟨Y.sum Z, ?_, of_eq_of_iff.2 fun K _ =>
          fixedOrbitEulerChar_congr K (Homeomorph.refl _) fun _ y => by cases y <;> rfl⟩
        rintro h (y | z) hx
        · exact hY h y (Sum.inl_injective hx)
        · exact hZ h z (Sum.inr_injective hx)
      zero_mem' := ⟨FiniteGComplex.emptyComplex (G × H), fun _ x => isEmptyElim
          (α := (FiniteGComplex.emptyComplex (G × H)).space) x, ext_eulerHom fun K hK => by
        rw [map_zero]
        have : IsEmpty (CompactGENR.ofFiniteGComplex
            (isFiniteDimRealLieGroup_prod hG.out hH.out) (FiniteGComplex.emptyComplex (G × H))) :=
          inferInstanceAs (IsEmpty (FiniteGComplex.emptyComplex (G × H)).space)
        exact fixedOrbitEulerChar_of_isEmpty K⟩
      neg_mem' := by
        rintro _ ⟨Y, hY, rfl⟩
        let _ : MulAction (G × H) negComplex.{u}.space :=
          { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
        refine ⟨Y.prodTrivial negComplex, fun h y hy => ?_, of_eq_of_iff.2 fun K _ => ?_⟩
        · refine hY h (Y.prodTrivialHomeomorph negComplex y).1 ?_
          have h₁ := Y.prodTrivialHomeomorph_smul negComplex ((1 : G), h) y
          rw [hy] at h₁
          exact (congrArg Prod.fst h₁).symm
        · exact fixedOrbitEulerChar_congr K (Y.prodTrivialHomeomorph negComplex) fun g y =>
            Y.prodTrivialHomeomorph_smul negComplex g y }
  obtain ⟨X, hX, hx⟩ := x.2
  have h : Submodule.span ℤ (range fun o : closedFreeTypes G H => orbitClass o.1) ≤
      AddSubgroup.toIntSubmodule S := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    exact ⟨FiniteGComplex.orbit o.1.1.out o.1.2, o.2, rfl⟩
  rw [← hx]
  exact h (mem_span_of_rightFree hX)

variable (G H) in
/-- **An additive invariant of the finite `(G, H)`-complexes** with free action of `H`, with values
in an abelian group: homotopy invariance, additivity for pushouts along cofibrations, and the value
`0` on the empty complex. -/
structure RightFreeInvariant (M : Type v) [AddCommGroup M] where
  /-- The value on a finite complex with free action of `H`. -/
  toFun : ∀ Z : FiniteGComplex (G × H), RightFree G H Z.space → M
  /-- (i) Homotopy invariance. -/
  congr' : ∀ {Z₀ Z₁ : FiniteGComplex (G × H)} (h₀ : RightFree G H Z₀.space)
    (h₁ : RightFree G H Z₁.space) (σ : Z₀.space ⟶ Z₁.space), GSpaceCat.IsGHomotopyEquiv σ →
      toFun Z₀ h₀ = toFun Z₁ h₁
  /-- (ii) Additivity for pushouts along `(G × H)`-cofibrations. -/
  pushout' : ∀ {Z₀ Z₁ Z₂ Z : FiniteGComplex (G × H)} (h₀ : RightFree G H Z₀.space)
    (h₁ : RightFree G H Z₁.space) (h₂ : RightFree G H Z₂.space) (h : RightFree G H Z.space)
    {k : Z₀.space ⟶ Z₁.space} {l : Z₀.space ⟶ Z₂.space} {j₁ : Z₁.space ⟶ Z.space}
    {j₂ : Z₂.space ⟶ Z.space}, GSpaceCat.IsGCofibration k → IsPushout k l j₁ j₂ →
      toFun Z h + toFun Z₀ h₀ = toFun Z₁ h₁ + toFun Z₂ h₂
  /-- (iii) The value on the empty space. -/
  empty' : ∀ (Z : FiniteGComplex (G × H)) (h : RightFree G H Z.space), IsEmpty Z.space →
    toFun Z h = 0

variable {M : Type v} [AddCommGroup M]

omit [CompactSpace G] hG [CompactSpace H] hH in
/-- A space over a space with free action of `H` has a free action of `H`. -/
theorem rightFree_of_hom {Z X : GSpaceCat.{u} (G × H)} (hX : RightFree G H X) (f : Z ⟶ X) :
    RightFree G H Z := hX.of_injective f.toFun f.map_smul

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]

omit [T2Space G] [T2Space H] [CompactSpace G] hG [CompactSpace H] hH in
/-- An additive invariant of the complexes with free action of `H` is an additive invariant of the
complexes over a fixed space with free action of `H`. -/
def RightFreeInvariant.over (b : RightFreeInvariant G H M) {X : GSpaceCat.{u} (G × H)}
    (hX : RightFree G H X) : FiniteAdditiveInvariantOver X M where
  toFun Z f := b.toFun Z (rightFree_of_hom hX f)
  congr' σ hσ _ := b.congr' _ _ σ hσ
  pushout' hk hP _ := b.pushout' _ _ _ _ hk hP
  empty' Z _ h := b.empty' Z _ h

omit hG hH [T2Space G] [T2Space H] in
/-- The value of an additive invariant on an orbit depends only on the conjugacy class of the
isotropy group. -/
theorem RightFreeInvariant.orbit_congr (b : RightFreeInvariant G H M) {K L : Subgroup (G × H)}
    (hK : IsClosed (K : Set (G × H))) (hL : IsClosed (L : Set (G × H)))
    (h : OrbitType.mk K = OrbitType.mk L) (hK' : RightFree G H ((G × H) ⧸ K))
    (hL' : RightFree G H ((G × H) ⧸ L)) :
    b.toFun (.orbit K hK) hK' = b.toFun (.orbit L hL) hL' := by
  have := hK
  have := hL
  let e := quotientEquivOfIsConjugate (OrbitType.mk_eq_mk_iff.1 h)
  have he : Continuous e.toEquiv := by
    refine (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel K)).continuous_iff.2 ?_
    have h₁ : (e.toEquiv ∘ Quotient.mk' (s := QuotientGroup.leftRel K)) =
        fun g : G × H => g • e ((1 : G × H) : (G × H) ⧸ K) := funext fun g => by
      rw [← e.map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      rfl
    rw [h₁]
    exact continuous_id.smul continuous_const
  let e' : (FiniteGComplex.orbit K hK).space ≃ₜ (FiniteGComplex.orbit L hL).space :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he : (G × H) ⧸ K ≃ₜ (G × H) ⧸ L)
  obtain ⟨σ, hσ⟩ := GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph e' fun g x => e.map_smul g x
  exact b.congr' _ _ σ hσ

end LieMackey

/-- **The class of a complex over `X` in `U'(Γ)`**: the homomorphism `U(Γ; X) → U'(Γ)` with
`[Z → X] ↦ [Z]`. -/
theorem UniversalAdditiveGroupOver.exists_toEulerClassGroup {Γ : Type u} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [hΓ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] [FiniteFixedOrbits Γ]
    (X : GSpaceCat.{u} Γ) :
    ∃ F : UniversalAdditiveGroupOver X →+ EulerClassGroup Γ,
      ∀ (Z : FiniteGComplex Γ) (f : Z.space ⟶ X), F (.mk f) = EulerClassGroup.ofComplex Z := by
  let _ : MulAction Γ PUnit.{u + 1} :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul Γ PUnit.{u + 1} := ⟨continuous_const⟩
  let P : GSpaceCat.{u} Γ := ⟨PUnit.{u + 1}⟩
  have : Unique P := inferInstanceAs (Unique PUnit)
  let φ : X ⟶ P := ⟨⟨fun _ => PUnit.unit, continuous_const⟩, fun _ _ => rfl⟩
  refine ⟨((EulerClassGroup.universalEquiv Γ).symm.toAddMonoidHom.comp
    (pointEquiv P).toAddMonoidHom).comp (map φ), fun Z f => ?_⟩
  change (EulerClassGroup.universalEquiv Γ).symm (pointEquiv P (map φ (mk f))) = _
  rw [map_mk, pointEquiv_mk, AddEquiv.symm_apply_eq, EulerClassGroup.universalEquiv_ofComplex]

namespace LieMackey

open EulerClassGroup

variable {G H : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [Group H] [TopologicalSpace H]
  [CompactSpace H] [hH : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
  {M : Type v} [AddCommGroup M]

/-- **`Z ↦ [Z] ∈ U(G, H)` is the universal additive invariant** of the finite `(G, H)`-complexes
with free action of `H`: every additive invariant is `f [Z]` for exactly one homomorphism `f`. -/
theorem existsUnique_rightFreeInvariant (b : RightFreeInvariant G H M) :
    ∃! f : rightFreeClasses G H →+ M, ∀ (Z : FiniteGComplex (G × H))
      (hZ : RightFree G H Z.space), f ⟨ofComplex Z, of_mem_rightFreeClasses hZ⟩ = b.toFun Z hZ := by
  classical
  have : FiniteFixedOrbits (G × H) :=
    .of_isFiniteDimRealLieGroup (isFiniteDimRealLieGroup_prod hG.out hH.out)
  let t : ClosedOrbitType (G × H) → M := fun o =>
    if h : o.1 ∈ freeTypes G H then b.toFun (.orbit o.1.out o.2) h else 0
  let f : EulerClassGroup (G × H) →+ M := ((basis (G × H)).constr ℤ t).toAddMonoidHom
  have hf : ∀ (L : Subgroup (G × H)) (hL : IsClosed (L : Set (G × H)))
      (hL' : RightFree G H ((G × H) ⧸ L)),
      f (ofComplex (.orbit L hL)) = b.toFun (.orbit L hL) hL' := by
    intro L hL hL'
    have h₁ : ofComplex (.orbit L hL) = basis (G × H) (.mk L hL) :=
      (of_orbit hL).trans (EulerClassGroup.basis_apply _).symm
    have h₂ : (ClosedOrbitType.mk L hL).1 ∈ freeTypes G H := mk_mem_freeTypes_iff.2 hL'
    rw [h₁]
    refine ((basis (G × H)).constr_basis ℤ t _).trans ((dite_eq_left h₂).trans ?_)
    exact b.orbit_congr _ hL (OrbitType.mk_out _) _ _
  have key : ∀ (Z : FiniteGComplex (G × H)) (hZ : RightFree G H Z.space),
      f (ofComplex Z) = b.toFun Z hZ := by
    intro Z hZ
    obtain ⟨F, hF⟩ := UniversalAdditiveGroupOver.exists_toEulerClassGroup Z.space
    have h : f.comp F = UniversalAdditiveGroupOver.lift (b.over hZ) := by
      refine UniversalAdditiveGroupOver.hom_ext_orbitClass fun c => ?_
      obtain ⟨K, hK, x, hx, rfl⟩ := c.exists_eq_ofPoint
      rw [UniversalAdditiveGroupOver.orbitClass_ofPoint, UniversalAdditiveGroupOver.lift_mk,
        AddMonoidHom.comp_apply, hF]
      exact hf K hK _
    have h' := DFunLike.congr_fun h (.mk (𝟙 Z.space))
    rw [UniversalAdditiveGroupOver.lift_mk, AddMonoidHom.comp_apply, hF] at h'
    exact h'
  refine ⟨f.comp (rightFreeClasses G H).subtype, fun Z hZ => key Z hZ, fun f' hf' => ?_⟩
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨Z, hZ, hx⟩ := exists_rightFree_complex x
  have hx' : x = ⟨ofComplex Z, of_mem_rightFreeClasses hZ⟩ := Subtype.ext hx.symm
  rw [hx', hf' Z hZ]
  exact (key Z hZ).symm

/-! ### Composition -/

variable {K : Type u} [Group K] [TopologicalSpace K] [CompactSpace K]
  [hK : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)] [IsTopologicalGroup K] [T2Space K]

omit [T2Space H] in
/-- **The composition restricts to `U(G, H) × U(H, K) → U(G, K)`.** -/
theorem balancedHom_mem_rightFreeClasses {x : EulerClassGroup (G × H)}
    (hx : x ∈ rightFreeClasses G H) {y : EulerClassGroup (H × K)} (hy : y ∈ rightFreeClasses H K) :
    balancedHom x y ∈ rightFreeClasses G K := by
  obtain ⟨X, hX, rfl⟩ := hx
  obtain ⟨Y, hY, rfl⟩ := hy
  rw [balancedHom_of]
  exact of_mem_rightFreeClasses (hX.balanced hY)

end LieMackey

end TopComb
