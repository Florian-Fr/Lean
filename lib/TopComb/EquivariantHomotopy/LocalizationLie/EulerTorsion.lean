module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.EulerTorsion
public import TopComb.EquivariantHomotopy.LocalizationLie.ExactFunctors
public import TopComb.EquivariantHomotopy.LocalizationLie.LocalizationTheorem
public import TopComb.EquivariantHomotopy.StableTheoryLie.Additivity

/-!
# Elements annihilated by Euler classes, for theories over a class of representations

Let `h` be a stable equivariant homology theory over the class `𝒜` of complex representations of
the group `G`, and `S` a class of representations, closed under direct sums. The kernel of the
canonical map `h_a(X) → S⁻¹h_*(X)` consists of the elements which are annihilated by the Euler class
of a representation of `𝒜` which belongs to `S` (`StableHomologyTheoryOver.eulerTorsion`). The
condition `S⁻¹h_*(X) = 0` is `StableHomologyTheoryOver.IsEulerAcyclic`. As in
`TopComb.EquivariantHomotopy.LocalizationFamilies.EulerTorsion`, where the group is finite, it is
shown following T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.3, pp. 194–195:

* `IsEulerAcyclic.of_map`: `F⁺ ∧ X` has this property if there is a `G`-map `F → V ∖ {0}` for a
  representation `V` of `S`; compare III.(3.10);
* `IsEulerAcyclic.line`, `IsEulerAcyclic.cone`: the property passes to suspensions and to mapping
  cones;
* `IsEulerAcyclic.of_fibres`: for additive theories the property passes from the summands of a
  disjoint union `F = ⨆ F_n` to `F`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps IsConeExact IsFamilyStable
open StableHomologyTheory (coneInclHom coneToLineHom sigmaPieceHom halfHom
  suspension_zeroSection_comp_suspensionTwist zeroSection_relSmash_homotopic_const)

namespace StableHomologyTheoryOver

/-! ### The functors of a theory are exact -/

section Exact

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- The functors `h_a` of a stable homology theory are homotopy invariant and exact on the sequences
of mapping cones. -/
theorem isConeExact (a : A) : IsConeExact (T.h a) := ⟨T.homotopy_invariance a, T.exact a⟩

variable {T} in
/-- The functors `h_a` of an additive stable homology theory take wedges to direct sums. -/
theorem IsAdditive.isWedgeAdditive (hT : T.IsAdditive) (a : A) : IsWedgeAdditive (T.h a) :=
  T.isAdditive_iff.1 hT a

end Exact

/-! ### Torsion -/

section Torsion

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] [DecidableEq A] (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
  (hC : IsSuspensionStable C) (S : AddSubmonoid (ComplexRepClass G))

/-- The elements of `h_a(X)` which are zero in the localization `S⁻¹h_*(X)`, that is, which are
annihilated by the Euler class of a representation of the class `S`. -/
def eulerTorsion (X : C.FullSubcategory) (a : A) : AddSubgroup ((T.h a).obj X) :=
  (T.toLocalized hC S X a).ker

variable {T S}

/-- An element is annihilated by an Euler class if and only if it is mapped to zero by the zero
section of a representation which belongs to `𝒜` and `S`. -/
theorem mem_eulerTorsion_iff {X : C.FullSubcategory} {a : A} {x : (T.h a).obj X} :
    x ∈ T.eulerTorsion hC S X a ↔ ∃ V : ComplexRep G, V ∈ 𝒜 ∧ ComplexRepClass.mk V ∈ S ∧
      (T.h a).map (zeroHom hC V X) x = 0 := by
  refine (T.toLocalized_eq_zero_iff hC X a x).trans (exists_congr fun V ↦ Iff.trans
    (exists_congr fun hV ↦ and_congr_right fun _ ↦ ?_) exists_prop)
  have h1 := T.isIso_σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property
  have h2 : ((T.σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property) (T.eulerMap hC hV a X x))
    =
      (eqToHom (congrArg T.h (sub_add_cancel a (T.ρ (classOf hV))).symm)).app _
        ((T.h a).map (zeroHom hC V X) x) :=
    ConcreteCategory.congr_hom (T.eulerMap_comp_σRep hC hV a X) x
  rw [← map_eq_zero_iff (T.σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property).hom
    (ConcreteCategory.bijective_of_isIso
      (T.σRep V hV (a - T.ρ (classOf hV)) X (hC.obj V X).property)).1]
  refine (iff_of_eq (congrArg (· = 0) h2)).trans ?_
  exact map_eq_zero_iff ((eqToHom (congrArg T.h
    (sub_add_cancel a (T.ρ (classOf hV))).symm)).app (hC.obj V X)).hom
    (ConcreteCategory.bijective_of_isIso _).1

/-- An element is annihilated by an Euler class if and only if an operator of `S` maps it to zero
in the direct sum of the groups `h_a(X)`. -/
theorem mem_eulerTorsion_iff_op {X : C.FullSubcategory} {a : A} {x : (T.h a).obj X} :
    x ∈ T.eulerTorsion hC S X a ↔
      ∃ s : S.within 𝒜, (T.eulerAction hC X).op (s : 𝒜.toAddSubmonoid) (.of _ a x) = 0 :=
  (T.eulerAction hC X).frac_eq_zero_iff

/-- Induced maps preserve the elements which are annihilated by Euler classes. -/
theorem map_mem_eulerTorsion {X Y : C.FullSubcategory} (f : X ⟶ Y) {a : A} {x : (T.h a).obj X}
    (hx : x ∈ T.eulerTorsion hC S X a) : (T.h a).map f x ∈ T.eulerTorsion hC S Y a := by
  obtain ⟨V, hV, hVS, h⟩ := (mem_eulerTorsion_iff hC).1 hx
  refine (mem_eulerTorsion_iff hC).2 ⟨V, hV, hVS, ?_⟩
  rw [← map_apply_comp, zeroHom_naturality, map_apply_comp, h]
  exact map_zero ((T.h a).map _).hom

variable (T S) in
/-- The condition `S⁻¹h_*(X) = 0`: each element of a group `h_a(X)` is annihilated by the Euler
class of a representation of the class `S`. -/
def IsEulerAcyclic (X : C.FullSubcategory) : Prop :=
  ∀ (a : A) (x : (T.h a).obj X), x ∈ T.eulerTorsion hC S X a

/-- The localization of a space of this kind is zero. -/
theorem IsEulerAcyclic.subsingleton_localized {X : C.FullSubcategory}
    (h : T.IsEulerAcyclic hC S X) : Subsingleton (T.Localized hC S X) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨x, s, rfl⟩ := GradedMonoidAction.exists_frac _ z
  induction x using DirectSum.induction_on with
  | zero => exact GradedMonoidAction.frac_zero _ s
  | of a x =>
    exact (GradedMonoidAction.frac_eq_zero_iff _).2 ((mem_eulerTorsion_iff_op hC).1 (h a x))
  | add x y hx hy => rw [GradedMonoidAction.frac_add, hx, hy, add_zero]

/-- The property passes to retracts up to homotopy. -/
theorem IsEulerAcyclic.of_retract {X Y : C.FullSubcategory} (h : T.IsEulerAcyclic hC S Y)
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : Homotopic (i ≫ r).hom (𝟙 X.obj)) :
    T.IsEulerAcyclic hC S X := fun a x ↦ by
  have h1 : (T.h a).map r ((T.h a).map i x) = x := by
    rw [← map_apply_comp, T.homotopy_invariance a (i ≫ r) (𝟙 X) hir, map_apply_id]
  exact h1 ▸ map_mem_eulerTorsion hC r (h a _)

/-- The Euler maps in the notation of the graded action preserve the degree up to a shift. -/
theorem exists_op_of (X : C.FullSubcategory) (s : 𝒜.toAddSubmonoid) (a : A) (x : (T.h a).obj X) :
    ∃ (b : A) (y : (T.h b).obj X), (T.eulerAction hC X).op s (.of _ a x) =
      .of (fun a ↦ (T.h a).obj X) b y :=
  ⟨_, (T.eulerAction hC X).homogeneous s a x⟩

/-- Exact sequences: if `h_a(X) → h_a(Y) → h_a(Z)` is exact for all `a`, and if the localization of
`h_*(X)` is zero, then `y ∈ h_a(Y)` is annihilated by an Euler class if its image in `h_a(Z)` is. -/
theorem mem_eulerTorsion_of_exact {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : ∀ a, Function.Exact ((T.h a).map f) ((T.h a).map g)) (hX : T.IsEulerAcyclic hC S X)
    {a : A} {y : (T.h a).obj Y} (hy : (T.h a).map g y ∈ T.eulerTorsion hC S Z a) :
    y ∈ T.eulerTorsion hC S Y a := by
  obtain ⟨s, hs⟩ := (mem_eulerTorsion_iff_op hC).1 hy
  obtain ⟨b, y', hy'⟩ := exists_op_of hC Y s a y
  have h1 : (T.h b).map g y' = 0 := by
    refine DirectSum.of_injective (β := fun a ↦ (T.h a).obj Z) b ?_
    rw [map_zero, ← T.push_of, ← hy', T.push_op, T.push_of]
    exact hs
  obtain ⟨x, hx⟩ := (hfg b y').1 h1
  obtain ⟨t, ht⟩ := (mem_eulerTorsion_iff_op hC).1 (hX b x)
  refine (mem_eulerTorsion_iff_op hC).2 ⟨t + s, ?_⟩
  rw [AddSubmonoid.coe_add, GradedMonoidAction.op_add, hy', ← hx, ← T.push_of, ← T.push_op, ht,
    map_zero]

/-- Exact sequences: the property passes from the outer terms to the middle term. -/
theorem IsEulerAcyclic.of_exact {X Y Z : C.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : ∀ a, Function.Exact ((T.h a).map f) ((T.h a).map g)) (hX : T.IsEulerAcyclic hC S X)
    (hZ : T.IsEulerAcyclic hC S Z) : T.IsEulerAcyclic hC S Y := fun a _ ↦
  mem_eulerTorsion_of_exact hC f g hfg hX (hZ a _)

/-- **The property passes to the suspension `S¹ ∧ X`.** -/
theorem IsEulerAcyclic.line {X : C.FullSubcategory} (h : T.IsEulerAcyclic hC S X)
    (hX : C ((suspension (TrivialRep G 1)).obj X.obj))
    (hV : ∀ V : ComplexRep G, C ((suspension (TrivialRep G 1)).obj ((suspension V).obj X.obj))) :
    T.IsEulerAcyclic hC S ⟨_, hX⟩ := by
  intro b y
  obtain ⟨a, rfl⟩ : ∃ a, b = a + T.ι 1 := ⟨b - T.ι 1, (sub_add_cancel _ _).symm⟩
  have := T.isIso_σ a X hX
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (T.σ a X hX)).2 y
  obtain ⟨V, hV', hVS, hx⟩ := (mem_eulerTorsion_iff hC).1 (h a x)
  refine (mem_eulerTorsion_iff hC).2 ⟨V, hV', hVS, ?_⟩
  let tw : (⟨_, hV V⟩ : C.FullSubcategory) ⟶ hC.obj V ⟨_, hX⟩ :=
    ObjectProperty.homMk (suspensionTwist V X.obj)
  let z : (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hV V⟩ :=
    ObjectProperty.homMk ((suspension (TrivialRep G 1)).map (zeroHom hC V X).hom)
  have h1 : zeroHom hC V ⟨_, hX⟩ = z ≫ tw :=
    ObjectProperty.hom_ext _ (suspension_zeroSection_comp_suspensionTwist V X.obj).symm
  have h2 : (T.h _).map z (T.σ a X hX x) =
      T.σ a (hC.obj V X) (hV V) ((T.h a).map (zeroHom hC V X) x) :=
    (ConcreteCategory.congr_hom (T.σ_naturality a (zeroHom hC V X) hX (hV V)) x).symm
  rw [h1, map_apply_comp, h2, hx, map_zero (T.σ a (hC.obj V X) (hV V)).hom]
  exact map_zero ((T.h _).map tw).hom

end Torsion

section Families

variable {G : Type u} [Group G] [TopologicalSpace G]
  {𝒜 : AdmissibleReps G} {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  [DecidableEq A] {T : StableHomologyTheoryOver.{u, u, w} 𝒜 C A} (hC : IsFamilyStable C)
  {S : AddSubmonoid (ComplexRepClass G)}

/-- **The property passes to mapping cones.** -/
theorem IsEulerAcyclic.cone {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (hX : T.IsEulerAcyclic hC.suspension S X) (hY : T.IsEulerAcyclic hC.suspension S Y) :
    T.IsEulerAcyclic hC.suspension S (hC.coneObj f) :=
  .of_exact hC.suspension (coneInclHom hC f) (coneToLineHom hC f)
    (fun a ↦ (T.isConeExact a).exact_coneIncl_collapse hC f) hY
    (hX.line hC.suspension _ fun V ↦ hC.line _ (hC.suspension.obj V X).property)

/-- **If there is a `G`-map `F → V ∖ {0}` for a representation `V` of the class `S`, then
`S⁻¹h_*(F⁺ ∧ X) = 0`** (compare T. tom Dieck, *Transformation Groups*, III.(3.10), p. 194). -/
theorem IsEulerAcyclic.of_map (F : Type u) [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] (X : C.FullSubcategory) {V : ComplexRep G}
    (hV : V ∈ 𝒜) (hVS : ComplexRepClass.mk V ∈ S) (u : EquivariantMap G F V) (hu : ∀ f, u f ≠ 0) :
    T.IsEulerAcyclic hC.suspension S (hC.halfObj F X) := fun a x ↦
  (mem_eulerTorsion_iff hC.suspension).2 ⟨V, hV, hVS, (T.isConeExact a).map_apply_eq_zero hC
    (zeroSection_relSmash_homotopic_const V F X.obj u hu) x⟩

/-- **Disjoint unions.** Let `h` be additive, and let `F` be the disjoint union of the open
invariant subspaces `F_n = κ⁻¹(n)` of a locally constant function `κ : F → ℕ`. If the localizations
of `h_*(F_n⁺ ∧ X)` are zero, then so is the localization of `h_*(F⁺ ∧ X)`. -/
theorem IsEulerAcyclic.of_fibres (hT : T.IsAdditive) (F : Type u) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (X : C.FullSubcategory) (κ : F → ℕ)
    (hκ : IsLocallyConstant κ) (hκG : ∀ (g : G) f, κ (g • f) = κ f)
    (h : ∀ n, ∃ V : ComplexRep G, V ∈ 𝒜 ∧ ComplexRepClass.mk V ∈ S ∧ ∃ u : F → V,
      ContinuousOn u (κ ⁻¹' {n}) ∧ (∀ (g : G) f, u (g • f) = g • u f) ∧ ∀ f, κ f = n → u f ≠ 0) :
    T.IsEulerAcyclic hC.suspension S (hC.halfObj F X) := by
  let P : ULift.{u} ℕ → SubMulAction G F := fun n ↦
    ⟨κ ⁻¹' {n.down}, fun g f hf ↦ (hκG g f).trans hf⟩
  have hP : ∀ n, T.IsEulerAcyclic hC.suspension S (hC.halfObj (P n) X) := fun n ↦ by
    obtain ⟨V, hV, hVS, u, hu, huG, hu0⟩ := h n.down
    exact .of_map hC (P n) X hV hVS ⟨⟨fun f ↦ u f, continuousOn_iff_continuous_domRestrict.1 hu⟩,
      fun g f ↦ huG g f⟩ fun f ↦ hu0 f f.2
  have hsum : T.IsEulerAcyclic hC.suspension S (hC.halfObj (Σ n, P n) X) := fun a ↦
    (hT.isWedgeAdditive a).sigma_induction hC X _ fun j y ↦
      map_mem_eulerTorsion hC.suspension (sigmaPieceHom hC (fun n ↦ P n) X j) (hP j a y)
  let i₀ : F → Σ n, P n := fun f ↦ ⟨⟨κ f⟩, ⟨f, rfl⟩⟩
  have hi₀ : ∀ n (f : P n), i₀ f = ⟨n, f⟩ := by
    rintro ⟨n⟩ ⟨f, hf⟩
    obtain rfl : κ f = n := hf
    rfl
  let i : EquivariantMap G F (Σ n, P n) := ⟨⟨i₀, by
    refine continuous_iff_continuousAt.2 fun f ↦ ?_
    have hO : IsOpen (κ ⁻¹' {κ f}) := hκ.isOpen_fiber _
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨f, rfl⟩)).1 ?_
    have h1 : Continuous fun f' : P ⟨κ f⟩ ↦ (⟨⟨κ f⟩, f'⟩ : Σ n, P n) :=
      @continuous_sigmaMk _ (fun n ↦ P n) _ _
    exact (h1.congr fun f' ↦ (hi₀ ⟨κ f⟩ f').symm).continuousAt⟩, fun g f ↦
      hi₀ ⟨κ f⟩ (g • (⟨f, rfl⟩ : P ⟨κ f⟩))⟩
  let r : EquivariantMap G (Σ n, P n) F :=
    ⟨⟨fun p ↦ p.2, continuous_sigma fun n ↦ continuous_subtype_val⟩, fun _ _ ↦ rfl⟩
  exact hsum.of_retract hC.suspension (halfHom hC i X) (halfHom hC r X)
    (.of_eq (RelSmash.hom_ext fun _ _ ↦ rfl))

end Families

end StableHomologyTheoryOver

end TopComb
