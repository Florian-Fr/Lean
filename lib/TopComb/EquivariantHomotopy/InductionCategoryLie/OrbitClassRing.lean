module

public import TopComb.EquivariantHomotopy.InductionCategoryLie.HomotopyOrbitCategory

/-!
# The rings `U(G; G/H)` and the functor of the induction category

Let `G` be a compact Lie group with the induction category `Ω(G)` (`TopComb.RetractSpans G`). For
an object `H` the group `U(G; G/H)` of compact `G`-ENRs over `G/H` is
`TopComb.RetractSpans.OrbitClasses H`.

* `TopComb.RetractSpans.pointHomEquiv`: the isomorphism of `U(G; G/H)` with the morphism group
  `U(G; G/H × G/G)` from `G/H` to `G/G`.
* `TopComb.RetractSpans.orbitAct f`: the homomorphism `U(G; G/K) → U(G; G/H)` of a morphism
  `f : G/H → G/K`, the composition with `f`. For an ordinary morphism `β` it is given by the
  pullback along `β` (`orbitAct_ordinary_of`), for a transfer morphism `α^!` by the composition
  with `α` (`orbitAct_transfer_of`).
* The commutative ring `U(G; G/H)`: the product is the fibre product over `G/H`
  (`orbitClasses_of_mul_of`).
* `TopComb.RetractSpans.delta H`: the homomorphism of rings `U(G; G/H) → End(G/H)`,
  `[f] ↦ [(f, f)]`, with its relations to ordinary morphisms and transfers (`ordinary_comp_delta`,
  `delta_comp_transfer`, `delta_map`).
* The relations of the products with the `β^*` and `α_*` (`orbitAct_ordinary_mul`,
  `mul_orbitAct_transfer`, `orbitAct_transfer_mul`).

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.10), (8.11), pp. 275–277.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

namespace RetractSpans

open RetractClassGroupOver

/-! ### The functor -/

variable (G) in
/-- The object `G/G` of the induction category. -/
def point : RetractSpans G := ⟨.mk ⊤ isClosed_univ⟩

omit [CompactSpace G] [T2Space G] hG in
/-- The group `U(G; G/H)` of the classes of compact `G`-ENRs over `G/H`. -/
abbrev OrbitClasses (H : RetractSpans G) : Type 1 := RetractClassGroupOver H.orbit

omit hG in
instance uniqueOrbitPoint : Unique (point G).orbit where
  default := ((1 : G) : G ⧸ (⊤ : Subgroup G))
  uniq _ := QuotientGroup.subsingleton_quotient_top.elim _ _

omit hG in
/-- The map `X → G/G`. -/
def toPointOrbit (X : GSpaceCat.{0} G) : X ⟶ (point G).orbit :=
  ⟨ContinuousMap.const _ default, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- **The isomorphism** `U(G; G/H) ≅ U(G; G/H × G/G)` with the group of the morphisms from `G/H` to
`G/G` (tom Dieck, *Transformation Groups*, IV, p. 275). -/
def pointHomEquiv (H : RetractSpans G) : OrbitClasses H ≃+ (H ⟶ point G) :=
  have : T2Space (orbitProduct H.subgroup.toSubgroup (point G).orbit) :=
    inferInstanceAs (T2Space (H.orbit × (point G).orbit))
  AddEquiv.ofBijective (RetractClassGroupOver.map (orbitProduct.lift (𝟙 _) (toPointOrbit _)))
    (bijective_map_of_bijective (X' := orbitProduct H.subgroup.toSubgroup (point G).orbit) _
      ⟨fun _ _ h ↦ congrArg Prod.fst h, fun p ↦ ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩)

/-- The isomorphism maps the class of `f : X → G/H` to the morphism of the diagram `G/H ← X → G/G`.
-/
theorem pointHomEquiv_of {H : RetractSpans G} (X : CompactGENROver H.orbit) :
    pointHomEquiv H (of X) = homOf (X.comp (orbitProduct.lift (𝟙 _) (toPointOrbit _))) :=
  map_of _ _

/-- **The homomorphism** `U(G; G/K) → U(G; G/H)` of a morphism `f : G/H → G/K` of the induction
category: the composition of morphisms, where `U(G; G/K)` is considered as the group of morphisms
from `G/K` to `G/G` (tom Dieck, *Transformation Groups*, IV, p. 275). -/
def orbitAct {H K : RetractSpans G} : (H ⟶ K) →+ OrbitClasses K →+ OrbitClasses H :=
  AddMonoidHom.mk' (fun f ↦ AddMonoidHom.mk'
    (fun x ↦ (pointHomEquiv H).symm (f ≫ pointHomEquiv K x)) fun x y ↦ by
      rw [map_add, Preadditive.comp_add, map_add]) fun f f' ↦ AddMonoidHom.ext fun x ↦ by
    change (pointHomEquiv H).symm ((f + f') ≫ _) = _
    rw [Preadditive.add_comp, map_add]
    rfl

/-- Under the isomorphism with the morphisms to `G/G`, the action of `f` is the composition with
`f`. -/
theorem pointHomEquiv_orbitAct {H K : RetractSpans G} (f : H ⟶ K) (x : OrbitClasses K) :
    pointHomEquiv H (orbitAct f x) = f ≫ pointHomEquiv K x := AddEquiv.apply_symm_apply _ _

/-- The identity morphism acts as the identity. -/
theorem orbitAct_id (H : RetractSpans G) (x : OrbitClasses H) : orbitAct (𝟙 H) x = x :=
  (pointHomEquiv H).injective (by rw [pointHomEquiv_orbitAct, Category.id_comp])

/-- The action is compatible with the composition of morphisms. -/
theorem orbitAct_comp {H K J : RetractSpans G} (f : H ⟶ K) (g : K ⟶ J) (x : OrbitClasses J) :
    orbitAct (f ≫ g) x = orbitAct f (orbitAct g x) :=
  (pointHomEquiv H).injective (by simp only [pointHomEquiv_orbitAct, Category.assoc])

/-- **The action on representatives**: if `P` has the properties of the pullback of `Z → G/K` and
`X → G/K`, then the morphism of `G/H ← Z → G/K` maps the class of `X → G/K` to the class of
`P → Z → G/H`. -/
theorem orbitAct_of_eq {H K : RetractSpans G}
    {Z : CompactGENROver (orbitProduct H.subgroup.toSubgroup K.orbit)}
    {X : CompactGENROver K.orbit} {P : CompactGENROver H.orbit} (p : P.space ⟶ Z.space)
    (q : P.space ⟶ X.space) (h : ∀ x, (Z.map.toFun (p.toFun x)).2 = X.map.toFun (q.toFun x))
    (hi : ∀ x y, p.toFun x = p.toFun y → q.toFun x = q.toFun y → x = y)
    (hs : ∀ z w, (Z.map.toFun z).2 = X.map.toFun w → ∃ x, p.toFun x = z ∧ q.toFun x = w)
    (hP : ∀ x, P.map.toFun x = (Z.map.toFun (p.toFun x)).1) :
    orbitAct (homOf Z) (of X) = of P := by
  refine (pointHomEquiv H).injective ?_
  rw [pointHomEquiv_orbitAct, pointHomEquiv_of, pointHomEquiv_of]
  exact homOf_comp_eq p q h hi hs fun x ↦ Prod.ext (hP x) rfl

omit [CompactSpace G] [T2Space G] hG in
/-- The diagonal `G/H → G/H × G/H`. -/
def orbitDiagonal (H : RetractSpans G) :
    H.orbit ⟶ orbitProduct H.subgroup.toSubgroup H.orbit := orbitProduct.lift (𝟙 _) (𝟙 _)

/-- **The pullback** `G/L ×_{G/K} X → G/L` of `f : X → G/K` along `β : G/L → G/K`. The points are
the pairs `(q, x)` with `β(q) = f(x)`. -/
def orbitPullback {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit) (X : CompactGENROver K.orbit) :
    CompactGENROver L.orbit :=
  ((orbitOver (𝟙 _) β).spanPullback K.subgroup.isClosed_toSubgroup
    (X.comp (orbitDiagonal K))).comp (orbitProduct.fst _ _)

/-- **Ordinary morphisms act by pullbacks**: `β^*[f] = [F]` for the pullback `F` of `f : X → G/K`
along `β : G/L → G/K` (tom Dieck, *Transformation Groups*, IV, p. 275). -/
theorem orbitAct_ordinary_of {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit)
    (X : CompactGENROver K.orbit) :
    orbitAct (ordinary β) (of X) = of (orbitPullback β X) := by
  have hc : Continuous fun p : (orbitPullback β X).space ↦ (p.1 : L.orbit × X.space) :=
    continuous_subtype_val
  exact orbitAct_of_eq (P := orbitPullback β X)
    ⟨⟨fun p : (orbitPullback β X).space ↦ p.1.1, continuous_fst.comp hc⟩, fun _ _ ↦ rfl⟩
    ⟨⟨fun p : (orbitPullback β X).space ↦ p.1.2, continuous_snd.comp hc⟩, fun _ _ ↦ rfl⟩
    (fun p ↦ p.2) (fun _ _ h h' ↦ Subtype.ext (Prod.ext h h'))
    (fun z w h ↦ ⟨⟨(z, w), h⟩, rfl, rfl⟩) fun _ ↦ rfl

/-- **Transfer morphisms act by composition**: `α_*[f] = [α f]` for `f : X → G/L` and
`α : G/L → G/H` (tom Dieck, *Transformation Groups*, IV, p. 275). -/
theorem orbitAct_transfer_of {L H : RetractSpans G} (α : L.orbit ⟶ H.orbit)
    (X : CompactGENROver L.orbit) : orbitAct (transfer α) (of X) = of (X.comp α) :=
  orbitAct_of_eq (P := X.comp α) X.map (𝟙 _) (fun _ ↦ rfl) (fun _ _ _ h ↦ h)
    (fun _ w h ↦ ⟨w, h.symm, rfl⟩) fun _ ↦ rfl

/-- The action of `α^!` is the homomorphism induced by the composition with `α`. -/
theorem orbitAct_transfer {L H : RetractSpans G} (α : L.orbit ⟶ H.orbit) (x : OrbitClasses L) :
    orbitAct (transfer α) x = RetractClassGroupOver.map α x := by
  obtain ⟨X, rfl⟩ := of_surjective x
  rw [orbitAct_transfer_of, map_of]

/-! ### The homomorphism `δ` and the product -/

/-- **The homomorphism** `δ : U(G; G/H) → U(G; G/H × G/H)`, `[f] ↦ [(f, f)]` (tom Dieck,
*Transformation Groups*, IV, p. 276). -/
def delta (H : RetractSpans G) : OrbitClasses H →+ (H ⟶ H) :=
  RetractClassGroupOver.map (orbitDiagonal H)

/-- `δ` maps the class of `f : X → G/H` to the class of `(f, f) : X → G/H × G/H`. -/
theorem delta_of {H : RetractSpans G} (X : CompactGENROver H.orbit) :
    delta H (of X) = homOf (X.comp (orbitDiagonal H)) := map_of _ _

instance (H : RetractSpans G) : Mul (OrbitClasses H) := ⟨fun x y ↦ orbitAct (delta H x) y⟩

instance (H : RetractSpans G) : One (OrbitClasses H) :=
  ⟨of ⟨H.orbit, 𝟙 _, (CompactGENR.orbit hG.out _ H.subgroup.isClosed_toSubgroup).isGENR⟩⟩

/-- The product `x y` is the action of the morphism `δ(x)` on `y`. -/
theorem orbitClasses_mul_def {H : RetractSpans G} (x y : OrbitClasses H) :
    x * y = orbitAct (delta H x) y := rfl

omit [T2Space G] in
/-- The unit of `U(G; G/H)` is the class of the identity of `G/H`. -/
theorem orbitClasses_one_def (H : RetractSpans G) : (1 : OrbitClasses H) =
    of ⟨H.orbit, 𝟙 _, (CompactGENR.orbit hG.out _ H.subgroup.isClosed_toSubgroup).isGENR⟩ := rfl

/-- **The product on representatives**: if `P` has the properties of the pullback of `X → G/H` and
`Y → G/H`, then the product of the classes of `X` and `Y` is the class of `P → G/H`. -/
theorem orbitClasses_mul_eq {H : RetractSpans G} {X Y P : CompactGENROver H.orbit}
    (p : P.space ⟶ X.space) (q : P.space ⟶ Y.space)
    (h : ∀ x, X.map.toFun (p.toFun x) = Y.map.toFun (q.toFun x))
    (hi : ∀ x y, p.toFun x = p.toFun y → q.toFun x = q.toFun y → x = y)
    (hs : ∀ z w, X.map.toFun z = Y.map.toFun w → ∃ x, p.toFun x = z ∧ q.toFun x = w)
    (hP : ∀ x, P.map.toFun x = X.map.toFun (p.toFun x)) :
    (of X * of Y : OrbitClasses H) = of P := by
  rw [orbitClasses_mul_def, delta_of]
  exact orbitAct_of_eq p q h hi hs hP

/-- **The fibre product** `X ×_{G/H} Y → G/H`. The points are the pairs `(x, y)` with
`f(x) = h(y)`, for `f : X → G/H` and `h : Y → G/H`. -/
def orbitFibreProduct {H : RetractSpans G} (X Y : CompactGENROver H.orbit) :
    CompactGENROver H.orbit :=
  ((X.comp (orbitDiagonal H)).spanPullback H.subgroup.isClosed_toSubgroup
    (Y.comp (orbitDiagonal H))).comp (orbitProduct.fst _ _)

omit [T2Space G] in
/-- The inclusion of the fibre product in the product is continuous. -/
theorem continuous_orbitFibreProduct {H : RetractSpans G} (X Y : CompactGENROver H.orbit) :
    Continuous fun p : (orbitFibreProduct X Y).space ↦ (p.1 : X.space × Y.space) :=
  continuous_subtype_val

/-- The projection of the fibre product to the first factor. -/
def orbitFibreProduct.fst {H : RetractSpans G} (X Y : CompactGENROver H.orbit) :
    (orbitFibreProduct X Y).space ⟶ X.space :=
  ⟨⟨fun p : (orbitFibreProduct X Y).space ↦ p.1.1,
    continuous_fst.comp (continuous_orbitFibreProduct X Y)⟩, fun _ _ ↦ rfl⟩

/-- The projection of the fibre product to the second factor. -/
def orbitFibreProduct.snd {H : RetractSpans G} (X Y : CompactGENROver H.orbit) :
    (orbitFibreProduct X Y).space ⟶ Y.space :=
  ⟨⟨fun p : (orbitFibreProduct X Y).space ↦ p.1.2,
    continuous_snd.comp (continuous_orbitFibreProduct X Y)⟩, fun _ _ ↦ rfl⟩

/-- **The product of `U(G; G/H)` is the fibre product over `G/H`** (tom Dieck, *Transformation
Groups*, IV, p. 276). -/
theorem orbitClasses_of_mul_of {H : RetractSpans G} (X Y : CompactGENROver H.orbit) :
    (of X * of Y : OrbitClasses H) = of (orbitFibreProduct X Y) :=
  orbitClasses_mul_eq (orbitFibreProduct.fst X Y) (orbitFibreProduct.snd X Y) (fun p ↦ p.2)
    (fun _ _ h h' ↦ Subtype.ext (Prod.ext h h')) (fun z w h ↦ ⟨⟨(z, w), h⟩, rfl, rfl⟩) fun _ ↦ rfl

/-- `δ` maps products to composites. -/
theorem delta_mul {H : RetractSpans G} (x y : OrbitClasses H) :
    delta H (x * y) = delta H x ≫ delta H y := by
  obtain ⟨X, rfl⟩ := of_surjective x
  obtain ⟨Y, rfl⟩ := of_surjective y
  rw [orbitClasses_of_mul_of, delta_of, delta_of, delta_of]
  exact (homOf_comp_eq (Z := X.comp (orbitDiagonal H)) (W := Y.comp (orbitDiagonal H))
    (P := (orbitFibreProduct X Y).comp (orbitDiagonal H))
    (orbitFibreProduct.fst X Y) (orbitFibreProduct.snd X Y) (fun p ↦ p.2)
    (fun _ _ h h' ↦ Subtype.ext (Prod.ext h h')) (fun z w h ↦ ⟨⟨(z, w), h⟩, rfl, rfl⟩)
    fun p ↦ Prod.ext rfl p.2).symm

/-- `δ` maps the unit to the identity. -/
theorem delta_one (H : RetractSpans G) : delta H 1 = 𝟙 H :=
  (delta_of _).trans (ordinary_id H)

/-- The product of `U(G; G/H)` is commutative. -/
theorem orbitClasses_mul_comm {H : RetractSpans G} (x y : OrbitClasses H) : x * y = y * x := by
  obtain ⟨X, rfl⟩ := of_surjective x
  obtain ⟨Y, rfl⟩ := of_surjective y
  rw [orbitClasses_of_mul_of Y X]
  exact orbitClasses_mul_eq (orbitFibreProduct.snd Y X) (orbitFibreProduct.fst Y X)
    (fun p ↦ p.2.symm) (fun _ _ h h' ↦ Subtype.ext (Prod.ext h' h))
    (fun z w h ↦ ⟨⟨(w, z), h.symm⟩, rfl, rfl⟩) fun p ↦ p.2

/-- **The ring** `U(G; G/H)` with the fibre product over `G/H` as multiplication (tom Dieck,
*Transformation Groups*, IV, pp. 275–276). -/
instance (H : RetractSpans G) : CommRing (OrbitClasses H) :=
  have hone (x : OrbitClasses H) : 1 * x = x := by
    rw [orbitClasses_mul_def, delta_one, orbitAct_id]
  have hadd (x y z : OrbitClasses H) : (x + y) * z = x * z + y * z := by
    simp only [orbitClasses_mul_def, map_add, AddMonoidHom.add_apply]
  have hzero (x : OrbitClasses H) : 0 * x = 0 := by
    simp only [orbitClasses_mul_def, map_zero, AddMonoidHom.zero_apply]
  { (inferInstance : AddCommGroup (OrbitClasses H)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun x y z ↦ by
      change (x * y) * z = x * (y * z)
      rw [orbitClasses_mul_def (x * y), delta_mul, orbitAct_comp]
      rfl
    one_mul := hone
    mul_one := fun x ↦ (orbitClasses_mul_comm x 1).trans (hone x)
    left_distrib := fun x y z ↦ map_add (orbitAct (delta H x)) y z
    right_distrib := hadd
    zero_mul := hzero
    mul_zero := fun x ↦ (orbitClasses_mul_comm x 0).trans (hzero x)
    mul_comm := orbitClasses_mul_comm }

/-- **The homomorphism of rings** `δ : U(G; G/H) → End(G/H)` (tom Dieck, *Transformation Groups*,
Proposition IV.(8.11), p. 277). The product `u * v` in the endomorphism ring is the composite `v`
followed by `u`; since `U(G; G/H)` is commutative, `δ` is also a homomorphism for the opposite
order. -/
def deltaRingHom (H : RetractSpans G) : OrbitClasses H →+* End H :=
  { toFun := fun x ↦ .of (delta H x)
    map_zero' := congrArg End.of (map_zero (delta H))
    map_add' := fun x y ↦ congrArg End.of (map_add (delta H) x y)
    map_one' := congrArg End.of (delta_one H)
    map_mul' := fun x y ↦ congrArg End.of
      ((congrArg (delta H) (mul_comm x y)).trans (delta_mul y x)) }

/-- The homomorphism of rings has the values `δ(x)`. -/
theorem deltaRingHom_apply {H : RetractSpans G} (x : OrbitClasses H) :
    (deltaRingHom H x).asHom = delta H x := rfl

/-! ### Relations -/

/-- The morphisms `δ(x)` are self-dual. -/
theorem dual_delta {H : RetractSpans G} (x : OrbitClasses H) : dual (delta H x) = delta H x := by
  obtain ⟨X, rfl⟩ := of_surjective x
  rw [delta_of, dual_homOf]
  rfl

/-- **The composite of an ordinary morphism `β : G/L → G/K` with `δ(x)`** is `δ(β^* x)` followed by
`β`. -/
theorem ordinary_comp_delta {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit) (x : OrbitClasses K) :
    ordinary β ≫ delta K x = delta L (orbitAct (ordinary β) x) ≫ ordinary β := by
  obtain ⟨X, rfl⟩ := of_surjective x
  rw [orbitAct_ordinary_of, delta_of, delta_of]
  have hc : Continuous fun p : (orbitPullback β X).space ↦ (p.1 : L.orbit × X.space) :=
    continuous_subtype_val
  let p : (orbitPullback β X).space ⟶ L.orbit :=
    ⟨⟨fun p : (orbitPullback β X).space ↦ p.1.1, continuous_fst.comp hc⟩, fun _ _ ↦ rfl⟩
  let q : (orbitPullback β X).space ⟶ X.space :=
    ⟨⟨fun p : (orbitPullback β X).space ↦ p.1.2, continuous_snd.comp hc⟩, fun _ _ ↦ rfl⟩
  refine (homOf_comp_eq (Z := orbitOver (𝟙 _) β) (W := X.comp (orbitDiagonal K))
    (P := (orbitPullback β X).comp (orbitProduct.lift (𝟙 _) β)) p q
    (fun p ↦ p.2) (fun _ _ h h' ↦ Subtype.ext (Prod.ext h h'))
    (fun z w h ↦ ⟨⟨(z, w), h⟩, rfl, rfl⟩) fun p ↦ Prod.ext rfl p.2).trans ?_
  exact (homOf_comp_eq (Z := (orbitPullback β X).comp (orbitDiagonal L))
    (W := orbitOver (𝟙 _) β) (P := (orbitPullback β X).comp (orbitProduct.lift (𝟙 _) β)) (𝟙 _) p
    (fun _ ↦ rfl) (fun _ _ h _ ↦ h) (fun z _ h ↦ ⟨z, rfl, h⟩) fun _ ↦ rfl).symm

/-- **The composite of `δ(x)` with a transfer morphism `α^!`**, `α : G/L → G/K`, is `α^!` followed
by `δ(α^* x)`. -/
theorem delta_comp_transfer {L K : RetractSpans G} (α : L.orbit ⟶ K.orbit) (x : OrbitClasses K) :
    delta K x ≫ transfer α = transfer α ≫ delta L (orbitAct (ordinary α) x) := by
  have h := congrArg dual (ordinary_comp_delta α x)
  rwa [dual_comp, dual_comp, dual_ordinary, dual_delta, dual_delta] at h

/-- `δ(α_* y)` is the composite of `α^!`, `δ(y)` and `α`, for `α : G/L → G/K`. -/
theorem delta_map {L K : RetractSpans G} (α : L.orbit ⟶ K.orbit) (y : OrbitClasses L) :
    delta K (orbitAct (transfer α) y) = transfer α ≫ delta L y ≫ ordinary α := by
  obtain ⟨Y, rfl⟩ := of_surjective y
  rw [orbitAct_transfer_of, delta_of, delta_of]
  have h1 : homOf (Y.comp (orbitDiagonal L)) ≫ ordinary α =
      homOf (Y.comp (orbitProduct.lift (𝟙 _) α)) :=
    homOf_comp_eq (Z := Y.comp (orbitDiagonal L)) (W := orbitOver (𝟙 _) α)
      (P := Y.comp (orbitProduct.lift (𝟙 _) α)) (𝟙 _) Y.map (fun _ ↦ rfl)
      (fun _ _ h _ ↦ h) (fun z _ h ↦ ⟨z, rfl, h⟩) fun _ ↦ rfl
  rw [h1]
  exact (homOf_comp_eq (Z := orbitOver α (𝟙 _)) (W := Y.comp (orbitProduct.lift (𝟙 _) α))
    (P := (Y.comp α).comp (orbitDiagonal K)) Y.map (𝟙 _) (fun _ ↦ rfl)
    (fun _ _ _ h ↦ h) (fun _ w h ↦ ⟨w, h.symm, rfl⟩) fun _ ↦ rfl).symm

/-- `β^*(x y) = β^*(x) β^*(y)` for `β : G/L → G/K`. -/
theorem orbitAct_ordinary_mul {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit)
    (x y : OrbitClasses K) : orbitAct (ordinary β) (x * y) =
      orbitAct (ordinary β) x * orbitAct (ordinary β) y := by
  simp only [orbitClasses_mul_def, ← orbitAct_comp, ordinary_comp_delta]

/-- `x α_*(y) = α_*(α^*(x) y)` for `α : G/L → G/K`. -/
theorem mul_orbitAct_transfer {L K : RetractSpans G} (α : L.orbit ⟶ K.orbit) (x : OrbitClasses K)
    (y : OrbitClasses L) : x * orbitAct (transfer α) y =
      orbitAct (transfer α) (orbitAct (ordinary α) x * y) := by
  simp only [orbitClasses_mul_def, ← orbitAct_comp, delta_comp_transfer]

/-- `α_*(x) y = α_*(x α^*(y))` for `α : G/L → G/K`. -/
theorem orbitAct_transfer_mul {L K : RetractSpans G} (α : L.orbit ⟶ K.orbit) (x : OrbitClasses L)
    (y : OrbitClasses K) : orbitAct (transfer α) x * y =
      orbitAct (transfer α) (x * orbitAct (ordinary α) y) := by
  simp only [orbitClasses_mul_def, ← orbitAct_comp, delta_map]

end RetractSpans

end TopComb
