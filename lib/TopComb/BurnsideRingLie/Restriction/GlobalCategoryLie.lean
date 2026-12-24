module

public import TopComb.BurnsideRingLie.Restriction.RightFreeClasses
public import TopComb.Mackey.GlobalCategory

/-!
# The global induction category of compact Lie groups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), IV.(8.14), Exercises 5 and 6 (p. 278).
The objects of the category `CompactLieGroup` are the compact Lie groups, the morphisms from `G` to
`H` are the elements of `U(G, H)`, and the composition is given by the balanced product
`(X, Y) ↦ X ×_H Y`. Contravariant additive functors from this category to abelian groups are global
Mackey functors: the basis elements of `U(G, H)` are composites of an induction and a restriction
along a continuous homomorphism (`LieMackey.bundleHom_eq_comp`).

The group `U(G)` is the example `LieMackey.globalClasses`: a compact `(G, H)`-ENR `E` induces the
homomorphism `U(H) → U(G)`, `[X] ↦ [E ×_H X]` (`tensorHom_of`). For the bundle `E = G ×_K H` over
`G/K` which belongs to a continuous homomorphism `φ : K → H` this is `[X] ↦ [G ×_K φ^*X]`
(`tensorHom_graph`), the restriction along `φ` followed by the induction from `K` to `G`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory

universe u

namespace TopComb

open BurnsideRing GlobalMackey

/-- The trivial group is a compact Lie group. -/
instance fact_isFiniteDimRealLieGroup_punit :
    Fact (TopologicalGroup.IsFiniteDimRealLieGroup PUnit.{u + 1}) :=
  ⟨isFiniteDimRealLieGroup_punit⟩

/-- An equivariant map out of a homogeneous space into a space with continuous action is
continuous. -/
theorem continuous_of_map_smul_quotient {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {L : Subgroup G} {f : G ⧸ L → Y}
    (hf : ∀ (g : G) x, f (g • x) = g • f x) : Continuous f := by
  refine (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel L)).continuous_iff.2 ?_
  have h : (f ∘ Quotient.mk' (s := QuotientGroup.leftRel L)) =
      fun g : G => g • f ((1 : G) : G ⧸ L) := funext fun g => by
    rw [← hf, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact continuous_id.smul continuous_const

section Groups

variable {G H K : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [Group H] [TopologicalSpace H]
  [CompactSpace H] [hH : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)] [Group K]
  [TopologicalSpace K] [CompactSpace K] [hK : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]

/-- **The `G`-space `E ×_H X`** for a compact `(G × H)`-ENR `E` and a compact `H`-ENR `X`: the
quotient of `E × X` by the action `h (e, x) = (e h⁻¹, h x)` of `H`. -/
def CompactGENR.tensor (E : CompactGENR (G × H)) (X : CompactGENR H) : CompactGENR G :=
  (E.balanced (X.restrictAlong (MonoidHom.fst H PUnit.{u + 1}) continuous_fst)).restrictAlong
    (MonoidHom.inl G PUnit.{u + 1}) (continuous_id.prodMk continuous_const)

/-- **The `G`-space `G ×_L X`** for a closed subgroup `L` of `G` and a compact `L`-ENR `X`. -/
def CompactGENR.induced {L : Subgroup G} (hL : IsClosed (L : Set G)) (X : CompactGENR L) :
    CompactGENR G :=
  have := hG.out.isTopologicalGroup
  ⟨TwistedProduct L X, IsGENR.twistedProduct hG.out hL X.isGENR⟩

namespace LieMackey

open EulerClassGroup

/-! ### The action of `U(G, H)` on `U(H)` -/

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
  [IsTopologicalGroup K] [T2Space K]

omit [TopologicalSpace G] [CompactSpace G] hG [IsTopologicalGroup G] [T2Space G] in
theorem inl_punit_surjective : Function.Surjective (MonoidHom.inl G PUnit.{u + 1}) :=
  fun p => ⟨p.1, rfl⟩

/-- **An element of `U'(G × H)` induces a homomorphism `U'(H) → U'(G)`**, with
`[E] : [X] ↦ [E ×_H X]`, see `tensorHom_of`. -/
def tensorHom : EulerClassGroup (G × H) →+ EulerClassGroup H →+ EulerClassGroup G :=
  (AddMonoidHom.compHom (inflate (φ := MonoidHom.inl G PUnit.{u + 1})
    (continuous_id.prodMk continuous_const) inl_punit_surjective).toAddMonoidHom).comp
      ((AddMonoidHom.compHom.flip (inflate (φ := MonoidHom.fst H PUnit.{u + 1}) continuous_fst
        Prod.fst_surjective).toAddMonoidHom).comp balancedHom)

omit [T2Space H] in
theorem tensorHom_apply (e : EulerClassGroup (G × H)) (x : EulerClassGroup H) :
    tensorHom e x = inflate (φ := MonoidHom.inl G PUnit.{u + 1})
      (continuous_id.prodMk continuous_const) inl_punit_surjective
        (balancedHom e (inflate (φ := MonoidHom.fst H PUnit.{u + 1}) continuous_fst
          Prod.fst_surjective x)) := rfl

omit [T2Space H] in
/-- **`[E] : [X] ↦ [E ×_H X]`** for all compact `(G × H)`-ENRs `E` and compact `H`-ENRs `X`. -/
theorem tensorHom_of (E : CompactGENR (G × H)) (X : CompactGENR H) :
    tensorHom (of E) (of X) = of (E.tensor X) := by
  have h₁ := inflate_of (φ := MonoidHom.fst H PUnit.{u + 1}) continuous_fst Prod.fst_surjective X
  rw [tensorHom_apply, h₁, balancedHom_of]
  exact inflate_of _ _ _

/-- The identity morphism induces the identity. -/
theorem tensorHom_one (x : EulerClassGroup G) : tensorHom (of (.translation G)) x = x := by
  rw [tensorHom_apply, balancedHom_one_left]
  obtain ⟨X, rfl⟩ := of_surjective x
  have h₁ := inflate_of (φ := MonoidHom.fst G PUnit.{u + 1}) continuous_fst Prod.fst_surjective X
  rw [h₁]
  exact inflate_of _ _ _

/-- Composites of morphisms induce composites, in the opposite order. -/
theorem tensorHom_comp (e : EulerClassGroup (G × H)) (f : EulerClassGroup (H × K))
    (x : EulerClassGroup K) : tensorHom (balancedHom e f) x = tensorHom e (tensorHom f x) := by
  have h : ∀ y : EulerClassGroup (H × PUnit.{u + 1}),
      inflate (φ := MonoidHom.fst H PUnit.{u + 1}) continuous_fst Prod.fst_surjective
        (inflate (φ := MonoidHom.inl H PUnit.{u + 1}) (continuous_id.prodMk continuous_const)
          inl_punit_surjective y) = y := by
    intro y
    obtain ⟨Y, rfl⟩ := of_surjective y
    have h₁ := inflate_of (φ := MonoidHom.inl H PUnit.{u + 1})
      (continuous_id.prodMk continuous_const) inl_punit_surjective Y
    rw [h₁]
    exact inflate_of _ _ _
  rw [tensorHom_apply, tensorHom_apply, tensorHom_apply, h, balancedHom_assoc]

/-! ### Bundles over homogeneous spaces -/

/-- The class in `U'(G × H)` of the bundle `G ×_L H = (G × H)/graph(φ)` over `G/L` which belongs to
a continuous homomorphism `φ : L → H` on a closed subgroup `L` of `G`. -/
def bundleClass {L : Subgroup G} (hL : IsClosed (L : Set G)) {φ : L →* H} (hφ : Continuous φ) :
    EulerClassGroup (G × H) :=
  of (.orbit (isFiniteDimRealLieGroup_prod hG.out hH.out) (graphSubgroup L φ)
    (isClosed_graphSubgroup hL hφ))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem bundleClass_mem {L : Subgroup G} (hL : IsClosed (L : Set G)) {φ : L →* H}
    (hφ : Continuous φ) : bundleClass hL hφ ∈ rightFreeClasses G H :=
  of_mem_rightFreeClasses (X := .orbit (isFiniteDimRealLieGroup_prod hG.out hH.out) _ _)
    (rightFree_quotient_iff.2 ⟨L, φ, rfl⟩)

/-- For the bundle `E = G ×_L H` over `G/L` which belongs to `φ : L → H`, the map
`E × X → G ×_L φ^*X` with `([g, h], x) ↦ [g, h⁻¹ x]`. -/
def tensorGraphFun {L : Subgroup G} {φ : L →* H} (hφ : Continuous φ) (X : CompactGENR H)
    (e : (G × H) ⧸ graphSubgroup L φ) (x : X) : TwistedProduct L (X.restrictAlong φ hφ) :=
  Quotient.lift (fun a : G × H => TwistedProduct.mk (A := X.restrictAlong φ hφ) a.1 (a.2⁻¹ • x))
    (fun a b hab => by
      obtain ⟨k, rfl⟩ := mk_graph_eq_iff.mp (Quotient.sound hab)
      change _ = TwistedProduct.mk (A := X.restrictAlong φ hφ) (a.1 * (k : G)) ((a.2 * φ k)⁻¹ • x)
      refine Eq.trans ?_ (TwistedProduct.mk_mul_smul (A := X.restrictAlong φ hφ) a.1 k _).symm
      refine congrArg (TwistedProduct.mk (A := X.restrictAlong φ hφ) a.1) ?_
      change _ = φ k • (a.2 * φ k)⁻¹ • x
      rw [smul_smul, mul_inv_rev, mul_inv_cancel_left]) e

omit [CompactSpace G] hG [CompactSpace H] hH [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [T2Space H] in
theorem tensorGraphFun_mk {L : Subgroup G} {φ : L →* H} (hφ : Continuous φ) (X : CompactGENR H)
    (a : G × H) (x : X) : tensorGraphFun hφ X (a : (G × H) ⧸ graphSubgroup L φ) x =
      TwistedProduct.mk (A := X.restrictAlong φ hφ) a.1 (a.2⁻¹ • x) := rfl

omit [CompactSpace G] hG [CompactSpace H] hH [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [T2Space H] in
theorem tensorGraphFun_smul {L : Subgroup G} {φ : L →* H} (hφ : Continuous φ) (X : CompactGENR H)
    (h : H) (e : (G × H) ⧸ graphSubgroup L φ) (x : X) :
    tensorGraphFun hφ X (((1 : G), h) • e) (h • x) = tensorGraphFun hφ X e x := by
  induction e using QuotientGroup.induction_on with | H a =>
  change TwistedProduct.mk (A := X.restrictAlong φ hφ) (1 * a.1) ((h * a.2)⁻¹ • h • x) = _
  rw [one_mul, smul_smul, mul_inv_rev, inv_mul_cancel_right]
  rfl

/-- For the bundle `E = G ×_L H` over `G/L` which belongs to `φ : L → H`, the map
`E ×_H X → G ×_L φ^*X` with `[[g, h], x] ↦ [g, h⁻¹ x]`. -/
def tensorGraphMap {L : Subgroup G} (hL : IsClosed (L : Set G)) {φ : L →* H} (hφ : Continuous φ)
    (X : CompactGENR H) :
    (CompactGENR.orbit (isFiniteDimRealLieGroup_prod hG.out hH.out) (graphSubgroup L φ)
      (isClosed_graphSubgroup hL hφ)).tensor X → (X.restrictAlong φ hφ).induced hL :=
  Balanced.map (G := G) (H := H) (K := PUnit.{u + 1}) (X := (G × H) ⧸ graphSubgroup L φ)
    (Y := X.restrictAlong (MonoidHom.fst H PUnit.{u + 1}) continuous_fst)
    (Z := TwistedProduct L (X.restrictAlong φ hφ)) (tensorGraphFun hφ X)
    (tensorGraphFun_smul hφ X)

/-- **The homomorphism of a bundle over a homogeneous space**: for the bundle `E = G ×_L H` over
`G/L` which belongs to a continuous homomorphism `φ : L → H`, one has `[E] : [X] ↦ [G ×_L φ^*X]`,
the restriction along `φ` followed by the induction from `L` to `G`. -/
theorem tensorHom_bundleClass {L : Subgroup G} (hL : IsClosed (L : Set G)) {φ : L →* H}
    (hφ : Continuous φ) (X : CompactGENR H) :
    tensorHom (bundleClass hL hφ) (of X) = of ((X.restrictAlong φ hφ).induced hL) := by
  have := X.isGENR.continuousSMul
  let Y : CompactGENR (H × PUnit.{u + 1}) := X.restrictAlong (MonoidHom.fst H PUnit) continuous_fst
  have hb : Function.Bijective (tensorGraphMap hL hφ X) := by
    constructor
    · intro p q hpq
      obtain ⟨e, x, rfl⟩ : ∃ (e : (G × H) ⧸ graphSubgroup L φ) (x : X),
        Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y) e x = p := Balanced.exists_mk p
      obtain ⟨e', y, rfl⟩ : ∃ (e : (G × H) ⧸ graphSubgroup L φ) (x : X),
        Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y) e x = q := Balanced.exists_mk q
      induction e using QuotientGroup.induction_on with | H a =>
      induction e' using QuotientGroup.induction_on with | H b =>
      replace hpq : TwistedProduct.mk (A := X.restrictAlong φ hφ) a.1 (a.2⁻¹ • x) =
        TwistedProduct.mk (A := X.restrictAlong φ hφ) b.1 (b.2⁻¹ • y) := hpq
      obtain ⟨k, h₁, h₂⟩ := (TwistedProduct.mk_eq_mk_iff (A := X.restrictAlong φ hφ)).1 hpq
      replace h₂ : a.2⁻¹ • x = φ k • b.2⁻¹ • y := h₂
      refine Balanced.mk_eq_iff.2 ⟨b.2 * (φ k)⁻¹ * a.2⁻¹, mk_graph_eq_iff.2 ⟨k⁻¹, ?_⟩, ?_⟩
      · refine Prod.ext ?_ ?_
        · change 1 * a.1 = b.1 * ((k⁻¹ : L) : G)
          rw [h₁]
          simp
        · change b.2 * (φ k)⁻¹ * a.2⁻¹ * a.2 = b.2 * φ k⁻¹
          rw [map_inv, inv_mul_cancel_right]
      · change y = (b.2 * (φ k)⁻¹ * a.2⁻¹) • x
        rw [mul_smul, h₂, smul_smul, smul_smul]
        simp
    · intro z
      obtain ⟨g, x, rfl⟩ : ∃ (g : G) (x : X),
        TwistedProduct.mk (A := X.restrictAlong φ hφ) g x = z := TwistedProduct.mk_surjective z
      refine ⟨Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y)
        (((g, (1 : H)) : G × H) : (G × H) ⧸ graphSubgroup L φ) x, ?_⟩
      change TwistedProduct.mk (A := X.restrictAlong φ hφ) g ((1 : H)⁻¹ • x) = _
      rw [inv_one, one_smul]
  refine (tensorHom_of _ X).trans (of_eq_of_gSetEquiv
    { Equiv.ofBijective _ hb with map_smul' := fun g z => ?_ } ?_)
  · obtain ⟨e, x, rfl⟩ : ∃ (e : (G × H) ⧸ graphSubgroup L φ) (x : X),
      Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y) e x = z := Balanced.exists_mk z
    induction e using QuotientGroup.induction_on with | H a =>
    change TwistedProduct.mk (A := X.restrictAlong φ hφ) (g * a.1)
      (((1 : H) * a.2)⁻¹ • (1 : H) • x) =
        g • TwistedProduct.mk (A := X.restrictAlong φ hφ) a.1 (a.2⁻¹ • x)
    rw [one_mul, one_smul]
    exact (TwistedProduct.smul_mk _ _ _).symm
  · refine Balanced.isQuotientMap_proj.continuous_iff.2 ?_
    have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : G × H → (G × H) ⧸ graphSubgroup L φ)
      (id : X → X)) := QuotientGroup.isOpenQuotientMap_mk.prodMap .id
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have h₁ : Continuous fun p : (G × H) × X => (p.1.1, p.1.2⁻¹ • p.2) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).inv.smul continuous_snd)
    exact (TwistedProduct.continuous_mk' (H := L) (A := X.restrictAlong φ hφ)).comp h₁

omit [CompactSpace G] hG [CompactSpace H] hH [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] in
/-- The graph of a continuous homomorphism is closed. -/
theorem isClosed_graph {φ : G →* H} (hφ : Continuous φ) : IsClosed (φ.graph : Set (G × H)) :=
  isClosed_eq (hφ.comp continuous_fst) continuous_snd

/-- The class in `U'(G × H)` of the group `H` with the action of `G` by left translation along the
continuous homomorphism `φ : G → H` and the action of `H` by right translation. -/
def graphClass {φ : G →* H} (hφ : Continuous φ) : EulerClassGroup (G × H) :=
  of (.orbit (isFiniteDimRealLieGroup_prod hG.out hH.out) φ.graph (isClosed_graph hφ))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] in
theorem graphClass_mem {φ : G →* H} (hφ : Continuous φ) :
    graphClass hφ ∈ rightFreeClasses G H :=
  of_mem_rightFreeClasses (X := .orbit (isFiniteDimRealLieGroup_prod hG.out hH.out) _ _)
    (rightFree_quotient_iff.2 ⟨_, _, graph_eq_graphSubgroup φ⟩)

/-- The map `H ×_H X → φ^*X` with `[[g, h], x] ↦ φ(g) h⁻¹ x`, on pairs. -/
def tensorRestrictFun {φ : G →* H} {X : Type*} [MulAction H X] (e : (G × H) ⧸ φ.graph) (x : X) :
    X :=
  Quotient.lift (fun a : G × H => φ a.1 • a.2⁻¹ • x) (fun a b hab => by
    have h : φ (a.1⁻¹ * b.1) = a.2⁻¹ * b.2 :=
      MonoidHom.mem_graph.mp (QuotientGroup.leftRel_apply.mp hab)
    have h' : φ b.1 = φ a.1 * (a.2⁻¹ * b.2) := by rw [← h]; simp
    change φ a.1 • a.2⁻¹ • x = φ b.1 • b.2⁻¹ • x
    rw [smul_smul, smul_smul, h', mul_assoc, mul_inv_cancel_right]) e

/-- **The homomorphism of a restriction morphism**: the class of `H` with the action of `G` by left
translation along a continuous homomorphism `φ : G → H` induces `[X] ↦ [φ^*X]`. -/
theorem tensorHom_graphClass {φ : G →* H} (hφ : Continuous φ) (X : CompactGENR H) :
    tensorHom (graphClass hφ) (of X) = of (X.restrictAlong φ hφ) := by
  have := X.isGENR.continuousSMul
  let Y : CompactGENR (H × PUnit.{u + 1}) := X.restrictAlong (MonoidHom.fst H PUnit) continuous_fst
  let f : Balanced (G := G) (K := PUnit.{u + 1}) H ((G × H) ⧸ φ.graph) Y → X :=
    Balanced.map (fun e (x : X) => tensorRestrictFun e x) fun h e (x : X) => by
      induction e using QuotientGroup.induction_on with | H a =>
      change φ (1 * a.1) • (h * a.2)⁻¹ • h • x = φ a.1 • a.2⁻¹ • x
      rw [one_mul, smul_smul (h * a.2)⁻¹, mul_inv_rev, inv_mul_cancel_right]
  have hmk : ∀ (a : G × H) (x : X), Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y)
      (a : (G × H) ⧸ φ.graph) x = Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y)
        ((1 : G × H) : (G × H) ⧸ φ.graph) (φ a.1 • a.2⁻¹ • x) := by
    intro a x
    refine Balanced.mk_eq_iff.2 ⟨φ a.1 * a.2⁻¹, QuotientGroup.eq.2 (MonoidHom.mem_graph.2 ?_), ?_⟩
    · change φ (1⁻¹ * (1 * a.1)) = 1⁻¹ * (φ a.1 * a.2⁻¹ * a.2)
      simp
    · exact smul_smul (φ a.1) a.2⁻¹ x
  have hb : Function.Bijective f := by
    constructor
    · intro p q hpq
      obtain ⟨e, x, rfl⟩ : ∃ (e : (G × H) ⧸ φ.graph) (x : X),
        Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y) e x = p := Balanced.exists_mk p
      obtain ⟨e', y, rfl⟩ : ∃ (e : (G × H) ⧸ φ.graph) (x : X),
        Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y) e x = q := Balanced.exists_mk q
      induction e using QuotientGroup.induction_on with | H a =>
      induction e' using QuotientGroup.induction_on with | H b =>
      replace hpq : φ a.1 • a.2⁻¹ • x = φ b.1 • b.2⁻¹ • y := hpq
      rw [hmk a x, hmk b y, hpq]
    · intro x
      refine ⟨Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y)
        ((1 : G × H) : (G × H) ⧸ φ.graph) x, ?_⟩
      change φ 1 • (1 : H)⁻¹ • x = x
      rw [map_one, inv_one, one_smul, one_smul]
  refine (tensorHom_of _ X).trans (of_eq_of_gSetEquiv
    { Equiv.ofBijective f hb with map_smul' := fun g z => ?_ } ?_)
  · obtain ⟨e, x, rfl⟩ : ∃ (e : (G × H) ⧸ φ.graph) (x : X),
      Balanced.mk (G := G) (H := H) (K := PUnit.{u + 1}) (Y := Y) e x = z := Balanced.exists_mk z
    induction e using QuotientGroup.induction_on with | H a =>
    change φ (g * a.1) • ((1 : H) * a.2)⁻¹ • (1 : H) • x = φ g • φ a.1 • a.2⁻¹ • x
    rw [one_mul, one_smul, map_mul, mul_smul]
  · refine Balanced.isQuotientMap_proj.continuous_iff.2 ?_
    have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : G × H → (G × H) ⧸ φ.graph)
      (id : X → X)) := QuotientGroup.isOpenQuotientMap_mk.prodMap .id
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have h₁ : Continuous fun p : (G × H) × X => φ p.1.1 • p.1.2⁻¹ • p.2 :=
      (hφ.comp (continuous_fst.comp continuous_fst)).smul
        ((continuous_snd.comp continuous_fst).inv.smul continuous_snd)
    exact h₁

/-- **Factorization of the bundles**: the class of the bundle `G ×_L H` over `G/L` which belongs to
`φ : L → H` is the composite of the class of `G` with the actions of `G` and `L` by translation, and
the class of `H` with the action of `L` by `φ`. -/
theorem bundleClass_eq_balancedHom {L : Subgroup G} [CompactSpace L]
    [hL' : Fact (TopologicalGroup.IsFiniteDimRealLieGroup L)] (hL : IsClosed (L : Set G))
    {φ : L →* H} (hφ : Continuous φ) :
    bundleClass hL hφ =
      balancedHom (bundleClass hL (φ := MonoidHom.id L) continuous_id) (graphClass hφ) := by
  refine ((balancedHom_of _ _).trans (of_eq_of_gSetEquiv (graphFactorization L φ) ?_)).symm
  refine Balanced.isQuotientMap_proj.continuous_iff.2 ?_
  have hq : IsOpenQuotientMap (Prod.map
      (QuotientGroup.mk : G × L → (G × L) ⧸ graphSubgroup L (MonoidHom.id L))
      (QuotientGroup.mk : L × H → (L × H) ⧸ φ.graph)) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have h₁ : Continuous fun p : (G × L) × (L × H) =>
      ((p.1.1 * (p.1.2 : G)⁻¹, p.2.2 * (φ p.2.1)⁻¹) : G × H) := by fun_prop
  exact (QuotientGroup.continuous_mk (N := graphSubgroup L φ)).comp h₁

end LieMackey

end Groups

/-! ### The category -/

/-- **The objects of the global induction category**: the compact Lie groups. -/
structure CompactLieGroup : Type (u + 1) where
  /-- The underlying type of the group. -/
  carrier : Type u
  /-- The group structure. -/
  [group : Group carrier]
  /-- The topology. -/
  [topology : TopologicalSpace carrier]
  /-- The group is compact. -/
  [compact : CompactSpace carrier]
  /-- The group is a Lie group. -/
  [lie : Fact (TopologicalGroup.IsFiniteDimRealLieGroup carrier)]

namespace CompactLieGroup

attribute [instance] CompactLieGroup.group CompactLieGroup.topology CompactLieGroup.compact
  CompactLieGroup.lie

instance (G : CompactLieGroup.{u}) : IsTopologicalGroup G.carrier := G.lie.out.isTopologicalGroup

instance (G : CompactLieGroup.{u}) : T2Space G.carrier := G.lie.out.t2Space

/-- A closed subgroup of a compact Lie group is a compact Lie group. -/
def ofSubgroup (G : CompactLieGroup.{u}) (L : Subgroup G.carrier)
    (hL : IsClosed (L : Set G.carrier)) : CompactLieGroup.{u} :=
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have : Fact (TopologicalGroup.IsFiniteDimRealLieGroup L) :=
    ⟨isFiniteDimRealLieGroup_subgroup_of_isClosed G.lie.out L hL⟩
  ⟨L⟩

open LieMackey EulerClassGroup

theorem of_translation_mem (G : CompactLieGroup.{u}) :
    of (.translation G.carrier) ∈ rightFreeClasses G.carrier G.carrier :=
  of_mem_rightFreeClasses (X := .translation G.carrier) rightFree_translation

/-- **The global induction category `Ω` of compact Lie groups**: the morphisms from `G` to `H` are
the elements of `U(G, H)`, and the composition is the balanced product. -/
instance : Category.{u + 1} CompactLieGroup.{u} where
  Hom G H := rightFreeClasses G.carrier H.carrier
  id G := ⟨of (.translation G.carrier), of_translation_mem G⟩
  comp x y := ⟨balancedHom x.1 y.1, balancedHom_mem_rightFreeClasses x.2 y.2⟩
  id_comp x := Subtype.ext (balancedHom_one_left x.1)
  comp_id x := Subtype.ext (balancedHom_one_right x.1)
  assoc x y z := Subtype.ext (balancedHom_assoc x.1 y.1 z.1)

/-- The morphism groups of the global induction category are the groups `U(G, H)`, and the
composition is biadditive. -/
instance : Preadditive CompactLieGroup.{u} where
  homGroup G H := inferInstanceAs (AddCommGroup (rightFreeClasses G.carrier H.carrier))
  add_comp _ _ _ x x' y := Subtype.ext (by
    change balancedHom (x.1 + x'.1) y.1 = balancedHom x.1 y.1 + balancedHom x'.1 y.1
    rw [map_add, AddMonoidHom.add_apply])
  comp_add _ _ _ x y y' := Subtype.ext (map_add (balancedHom x.1) y.1 y'.1)

/-- The class of the bundle `G ×_L H` over `G/L` as a morphism from `G` to `H`. -/
def bundleHom {G H : CompactLieGroup.{u}} {L : Subgroup G.carrier}
    (hL : IsClosed (L : Set G.carrier)) {φ : L →* H.carrier} (hφ : Continuous φ) : G ⟶ H :=
  ⟨bundleClass hL hφ, bundleClass_mem hL hφ⟩

/-- **The induction morphism** from `G` to a closed subgroup `L`: the group `G` with the actions of
`G` and `L` by translation. -/
def inductionHom (G : CompactLieGroup.{u}) {L : Subgroup G.carrier}
    (hL : IsClosed (L : Set G.carrier)) : G ⟶ G.ofSubgroup L hL :=
  bundleHom (H := G.ofSubgroup L hL) hL (φ := MonoidHom.id L) continuous_id

/-- **The restriction morphism** of a continuous homomorphism `φ : G → H`: the group `H` with the
action of `G` by left translation along `φ` and the action of `H` by right translation. -/
def restrictionHom {G H : CompactLieGroup.{u}} {φ : G.carrier →* H.carrier} (hφ : Continuous φ) :
    G ⟶ H := ⟨graphClass hφ, graphClass_mem hφ⟩

/-- **The basis elements of `U(G, H)` are composites of an induction morphism and a restriction
morphism.** Hence a contravariant additive functor on the category is determined by its values on
compact Lie groups, by restrictions along continuous homomorphisms and by inductions from closed
subgroups. -/
theorem bundleHom_eq_comp {G H : CompactLieGroup.{u}} {L : Subgroup G.carrier}
    (hL : IsClosed (L : Set G.carrier)) {φ : L →* H.carrier} (hφ : Continuous φ) :
    bundleHom hL hφ = G.inductionHom hL ≫
      restrictionHom (G := G.ofSubgroup L hL) (φ := φ) hφ :=
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have : Fact (TopologicalGroup.IsFiniteDimRealLieGroup L) :=
    ⟨isFiniteDimRealLieGroup_subgroup_of_isClosed G.lie.out L hL⟩
  Subtype.ext (bundleClass_eq_balancedHom hL hφ)

/-- **The functor `M(G) = U(G)`** (tom Dieck, IV.(8.14), Exercise 6): the group of compact `G`-ENRs
as a contravariant functor on the global induction category, with `M([E]) : [X] ↦ [E ×_H X]`. -/
def globalClasses : CompactLieGroup.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj G := AddCommGrpCat.of (EulerClassGroup G.unop.carrier)
  map f := AddCommGrpCat.ofHom (LieMackey.tensorHom f.unop.1)
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => tensorHom_one x)
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    tensorHom_comp g.unop.1 f.unop.1 x)

instance : globalClasses.{u}.Additive where
  map_add {_ _ f g} := AddCommGrpCat.hom_ext (map_add LieMackey.tensorHom f.unop.1 g.unop.1)

end CompactLieGroup

end TopComb
