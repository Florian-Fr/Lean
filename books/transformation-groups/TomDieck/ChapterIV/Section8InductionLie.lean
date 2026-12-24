module

public import TopComb.EquivariantHomotopy.InductionCategoryLie.OrbitClassGroups
public import TopComb.EquivariantHomotopy.InductionCategoryLie.UniversalGreenFunctor

/-!
# Chapter IV, Section 8: Mackey functors for a compact Lie group

T. tom Dieck, *Transformation Groups*, IV (8.4)–(8.13), pp. 273–277, for compact Lie groups `G`.

`TopComb.RetractSpans G` is the induction category `Ω(G)`: the objects are the homogeneous spaces
`G/H` of the closed subgroups `H`, and the morphisms from `G/H` to `G/K` are the elements of
`U(G; G/H × G/K)`. The composite of `a : G/H → G/K` and `b : G/K → G/J` is written `a ≫ b`.

* `TopComb.HomotopyOrbitCat G` is the homotopy category `π₀ Or(G)` of the orbit category.
* `TopComb.OrbitMackeyFunctor G R` is the category of Mackey functors, the contravariant additive
  functors from `Ω(G)` to the category of modules over the commutative ring `R`. For a morphism `a`
  of `Ω(G)` the homomorphism `M(a)` is `M.act a`; for a `G`-map `f` the homomorphisms `M^*(f)` and
  `M_*(f)` are `M.pull f` and `M.push f`.
* `TopComb.OrbitMackeyPairing`, `TopComb.OrbitGreenFunctor` and `TopComb.OrbitGreenModule` are the
  pairings (8.9), the Green functors and the left modules over a Green functor.
* `TopComb.orbitClassGreen G` is the universal Green functor `U`, with the values
  `U(G/H) = U(G; G/H)`, the ring `TopComb.RetractSpans.OrbitClasses H`. On morphisms it is defined
  by the composition with the group `U(G; G/H × G/G)` of the morphisms from `G/H` to `G/G`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb TopComb.RetractClassGroupOver TopComb.RetractSpans

universe v v₁ v₂ v₃ w

namespace TomDieck

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **IV(8.4) Proposition** (p. 273) **for compact Lie groups**: `U(G; G/H × G/K)` is the free
abelian group on the equivalence classes of the diagrams `G/H ← G/L → G/K` with closed subgroups
`L`: there is a basis which is indexed by the equivalence classes, and the basis element of the
class of a diagram is the element which is represented by `G/L → G/H × G/K`. Two diagrams are
equivalent if there is an isomorphism `σ : G/L → G/L'` which makes the diagram commutative up to
`G`-homotopy. Two diagrams represent the same element if and only if they are equivalent. -/
theorem proposition_IV_8_4_lie (H K : RetractSpans G) :
    (∃ b : Module.Basis (Quotient (OrbitDiagram.diagramSetoid H K)) ℤ (H ⟶ K),
      ∀ d : OrbitDiagram H K, b (Quotient.mk _ d) = homOf (orbitOver d.left d.right)) ∧
    (∀ d d' : OrbitDiagram H K, homOf (orbitOver d.left d.right) =
      homOf (orbitOver d'.left d'.right) ↔ d ≈ d') ∧
    ∀ d d' : OrbitDiagram H K, d ≈ d' ↔ ∃ σ : d.vertex.orbit ≅ d'.vertex.orbit,
      GSpaceCat.GHomotopic (σ.hom ≫ d'.left) d.left ∧
        GSpaceCat.GHomotopic (σ.hom ≫ d'.right) d.right := by
  refine ⟨⟨diagramBasis H K, diagramBasis_mk⟩, fun d d' ↦ ?_, fun _ _ ↦ Iff.rfl⟩
  refine Iff.trans ?_ Quotient.eq
  refine Iff.trans (Eq.congr ?_ ?_) (diagramBasis H K).injective.eq_iff
  · exact (diagramBasis_mk d).symm
  · exact (diagramBasis_mk d').symm

/-- **IV(8.5)** (pp. 273–274) **for compact Lie groups**: the transfer morphisms, the diagrams
`G/H ← G/L = G/L` of the `G`-maps `α : G/L → G/H`, give a contravariant functor from the homotopy
category `π₀ Or(G)` to `Ω(G)`. The functor is the identity on the homogeneous spaces. In particular
`(α' α)^! = α'^! α^!`, first `α'^!` and then `α^!`, and homotopic maps have the same transfer
morphism. -/
theorem display_IV_8_5_lie :
    (∀ H : OrbitCat G, (HomotopyOrbitCat.transferFunctor G).obj (.op (.of H)) = H.toSpans) ∧
    (∀ {L H : OrbitCat G} (α : L ⟶ H), (HomotopyOrbitCat.transferFunctor G).map
      (HomotopyOrbitCat.homMk α).op = homOf (orbitOver (OrbitCat.toGMap α) (𝟙 _))) ∧
    (∀ {L H J : RetractSpans G} (α : L.orbit ⟶ H.orbit) (α' : H.orbit ⟶ J.orbit),
      transfer (α ≫ α') = transfer α' ≫ transfer α) ∧
    ∀ {L H : RetractSpans G} (α α' : L.orbit ⟶ H.orbit), GSpaceCat.GHomotopic α α' →
      transfer α = transfer α' :=
  ⟨fun _ ↦ rfl, HomotopyOrbitCat.transferFunctor_map, transfer_comp,
    fun _ _ h ↦ (transfer_congr h.symm)⟩

/-- **IV(8.6)** (pp. 273–274) **for compact Lie groups**: the ordinary morphisms, the diagrams
`G/L = G/L → G/K` of the `G`-maps `β : G/L → G/K`, give a covariant functor from the homotopy
category `π₀ Or(G)` to `Ω(G)`. The functor is the identity on the homogeneous spaces. -/
theorem display_IV_8_6_lie :
    (∀ H : OrbitCat G, (HomotopyOrbitCat.ordinaryFunctor G).obj (.of H) = H.toSpans) ∧
    (∀ {L K : OrbitCat G} (β : L ⟶ K), (HomotopyOrbitCat.ordinaryFunctor G).map
      (HomotopyOrbitCat.homMk β) = homOf (orbitOver (𝟙 _) (OrbitCat.toGMap β))) ∧
    (∀ {L K J : RetractSpans G} (β : L.orbit ⟶ K.orbit) (β' : K.orbit ⟶ J.orbit),
      ordinary (β ≫ β') = ordinary β ≫ ordinary β') ∧
    ∀ {L K : RetractSpans G} (β β' : L.orbit ⟶ K.orbit), GSpaceCat.GHomotopic β β' →
      ordinary β = ordinary β' :=
  ⟨fun _ ↦ rfl, HomotopyOrbitCat.ordinaryFunctor_map, ordinary_comp,
    fun _ _ h ↦ (ordinary_congr h.symm)⟩

/-- **IV(8.7)** (pp. 273–274) **for compact Lie groups**: the morphism of a diagram
`G/H ← G/L → G/K` with the maps `α` and `β` is the transfer morphism `α^! : G/H → G/L` followed by
the ordinary morphism `β : G/L → G/K`. -/
theorem display_IV_8_7_lie {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit)
    (β : L.orbit ⟶ K.orbit) :
    homOf (orbitOver α β) = transfer α ≫ ordinary β := span_eq_transfer_comp_ordinary α β

/-- **IV(8.8) Remark** (p. 274) **for compact Lie groups**: the interchange of the factors of
`G/H × G/K` is an isomorphism of `Ω(G)` with the dual category: an additive functor which is the
identity on objects, which maps the class of `(α, β) : Z → G/H × G/K` to the class of
`(β, α) : Z → G/K × G/H`, and for which both composites with the functor of the dual categories are
the identity functors. It interchanges the ordinary morphism and the transfer morphism of a
`G`-map. -/
theorem remark_IV_8_8_lie :
    (∀ H : RetractSpans G, (dualFunctor G).obj H = .op H) ∧
    (∀ {H K : RetractSpans G}
      (Z : CompactGENROver (orbitProduct H.subgroup.toSubgroup K.orbit)),
      (dualFunctor G).map (homOf Z) =
        (homOf (Z.comp (orbitProduct.lift (orbitProduct.snd _ _) (orbitProduct.fst _ _)))).op) ∧
    (∀ {H K : RetractSpans G} (a b : H ⟶ K),
      (dualFunctor G).map (a + b) = (dualFunctor G).map a + (dualFunctor G).map b) ∧
    dualFunctor G ⋙ (dualFunctor G).leftOp = 𝟭 _ ∧
    (dualFunctor G).leftOp ⋙ dualFunctor G = 𝟭 _ ∧
    ∀ {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit),
      (dualFunctor G).map (ordinary β) = (transfer β).op ∧
        (dualFunctor G).map (transfer β) = (ordinary β).op :=
  ⟨fun _ ↦ rfl, fun Z ↦ congrArg Quiver.Hom.op (dual_homOf Z),
    fun a b ↦ congrArg Quiver.Hom.op (dual_add a b), dualFunctor_comp_leftOp,
    leftOp_comp_dualFunctor, fun β ↦ ⟨congrArg Quiver.Hom.op (dual_ordinary β),
      congrArg Quiver.Hom.op (dual_transfer β)⟩⟩

/-- **Mackey functors for compact Lie groups** (pp. 274–275): for a Mackey functor `M` the
homomorphisms `f^* = M(f)` and `f_* = M(f^!)` of the `G`-maps `f` between homogeneous spaces are a
contravariant and a covariant functor on the homotopy category of the orbit category, and the
morphism of a diagram `G/H ← G/L → G/K` with the maps `α` and `β` has the value `α_* β^*`. -/
theorem definition_IV_8_mackey_lie {R : Type w} [CommRing R] (M : OrbitMackeyFunctor.{v} G R) :
    (∀ {H K : OrbitCat G} (f : H ⟶ K) (m : M.value K.toSpans),
      (M.contravariant.map (HomotopyOrbitCat.homMk f).op).hom m = M.pull (OrbitCat.toGMap f) m) ∧
    (∀ {H K : OrbitCat G} (f : H ⟶ K) (m : M.value H.toSpans),
      (M.covariant.map (HomotopyOrbitCat.homMk f)).hom m = M.push (OrbitCat.toGMap f) m) ∧
    ∀ {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit) (m : M.value K),
      M.act (homOf (orbitOver α β)) m = M.push α (M.pull β m) :=
  ⟨fun f m ↦ congrArg (fun a ↦ M.act a m) (HomotopyOrbitCat.ordinaryFunctor_map f),
    fun f m ↦ congrArg (fun a ↦ M.act a m) (HomotopyOrbitCat.transferFunctor_map f), M.act_span⟩

/-- **IV(8.9)** (p. 275) **for compact Lie groups**: the relations of a pairing `M × N → L` of
Mackey functors for a `G`-map `f : G/H → G/K`. -/
theorem definition_IV_8_9_lie {R : Type w} [CommRing R] {M : OrbitMackeyFunctor.{v₁} G R}
    {N : OrbitMackeyFunctor.{v₂} G R} {L : OrbitMackeyFunctor.{v₃} G R}
    (P : OrbitMackeyPairing M N L) {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit) :
    (∀ x y, L.pull f (P.mul K x y) = P.mul H (M.pull f x) (N.pull f y)) ∧
    (∀ x y, P.mul K x (N.push f y) = L.push f (P.mul H (M.pull f x) y)) ∧
    ∀ x y, P.mul K (M.push f x) y = L.push f (P.mul H x (N.pull f y)) :=
  ⟨P.pull_mul f, P.mul_push f, P.push_mul f⟩

/-- **Green functors for compact Lie groups** (p. 275): the values of a Green functor `U` are
associative `R`-algebras with unit, and the homomorphisms `f^*` are homomorphisms of algebras. -/
theorem definition_IV_8_green_lie {R : Type w} [CommRing R] (U : OrbitGreenFunctor.{v} G R) :
    (∀ (H : RetractSpans G) (x y : U.Value H), x * y = U.pairing.mul H x y) ∧
    ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
      ∃ φ : U.Value K →ₐ[R] U.Value H, ∀ x, φ x = U.functor.pull f x :=
  ⟨fun _ _ _ ↦ rfl, fun f ↦ ⟨U.pullAlgHom f, fun _ ↦ rfl⟩⟩

/-- **The functor `U` on the basic morphisms** (p. 275) **for compact Lie groups**: for
`β : G/L → G/K` the homomorphism `β^* : U(G; G/K) → U(G; G/L)` maps the class of `f : X → G/K` to
the class of the pullback of `f` along `β`, and for `α : G/L → G/H` the homomorphism
`α_* : U(G; G/L) → U(G; G/H)` maps the class of `f : X → G/L` to the class of `α f`. -/
theorem display_IV_8_10_basic_lie {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit)
    (β : L.orbit ⟶ K.orbit) :
    (∀ X : CompactGENROver K.orbit,
      (orbitClassGreen G).functor.pull β (of X) = of (orbitPullback β X)) ∧
    ∀ X : CompactGENROver L.orbit,
      (orbitClassGreen G).functor.push α (of X) = of (X.comp α) :=
  ⟨orbitAct_ordinary_of β, orbitAct_transfer_of α⟩

/-- **IV(8.10) Proposition** (p. 276) **for compact Lie groups**: `U` is a Green functor with values
in the category of abelian groups. The value at `G/H` is the ring `U(G; G/H)`, in which the product
is given by the fibre product over `G/H` and the unit is the class of the identity of `G/H`. The
relations (8.9) are stated for the elements of these rings. -/
theorem proposition_IV_8_10_lie :
    (∀ (H : RetractSpans G) (x y : OrbitClasses H),
      (orbitClassGreen G).pairing.mul H x y = (x * y : OrbitClasses H)) ∧
    (∀ (H : RetractSpans G) (X Y : CompactGENROver H.orbit),
      (of X * of Y : OrbitClasses H) = of (orbitFibreProduct X Y)) ∧
    (∀ H : RetractSpans G, (1 : OrbitClasses H) = of
      ⟨H.orbit, 𝟙 _, (CompactGENR.orbit hG.out _ H.subgroup.isClosed_toSubgroup).isGENR⟩) ∧
    ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
      (∀ x y : OrbitClasses K, orbitAct (ordinary f) (x * y) =
        orbitAct (ordinary f) x * orbitAct (ordinary f) y) ∧
      (∀ (x : OrbitClasses K) (y : OrbitClasses H), x * orbitAct (transfer f) y =
        orbitAct (transfer f) (orbitAct (ordinary f) x * y)) ∧
      (∀ (x : OrbitClasses H) (y : OrbitClasses K), orbitAct (transfer f) x * y =
        orbitAct (transfer f) (x * orbitAct (ordinary f) y)) ∧
      orbitAct (ordinary f) 1 = 1 := by
  refine ⟨fun _ ↦ orbitClassGreen_mul, fun _ ↦ orbitClasses_of_mul_of, orbitClasses_one_def,
    fun f ↦ ?_⟩
  exact ⟨orbitAct_ordinary_mul f, mul_orbitAct_transfer f, orbitAct_transfer_mul f,
    orbitAct_ordinary_one f⟩

/-- **The isomorphism `U(G; G/H) ≅ U(H)`** (pp. 275–276) **for compact Lie groups**: an isomorphism
of rings, which maps the class of `f : X → G/H` to the class of the `H`-space `f⁻¹(eH)`, with the
inverse `[X] ↦ [G ×_H X → G/H]`. Under these isomorphisms

* for `β : G/L → G/K` with `β(eL) = g K` the homomorphism `β^* : U(K) → U(L)` maps the class of the
  `K`-space `X` to the class of `X` with the action `(l, x) ↦ g⁻¹ l g x` of `L`,
* for `α : G/L → G/H` with `α(eL) = u H` the homomorphism `α_* : U(L) → U(H)` maps the class of the
  `L`-space `X` to the class of `H ×_{u⁻¹Lu} X_u`, where `X_u` is the space `X` with the action
  `(u⁻¹ l u, x) ↦ l x` of `u⁻¹ L u`. -/
theorem proposition_IV_8_10_iso_lie (H : RetractSpans G) :
    ∃ e : ∀ H : RetractSpans G, OrbitClasses H ≃+* EulerClassGroup H.subgroup.toSubgroup,
    (∀ X : CompactGENROver H.orbit, e H (of X) = EulerClassGroup.of (unitFibre X)) ∧
    (∀ X : CompactGENR H.subgroup.toSubgroup,
      (e H).symm (EulerClassGroup.of X) = of (orbitInduced X)) ∧
    (∀ {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit) (g : G)
      (hβ : β.toFun ((1 : G) : G ⧸ L.subgroup.toSubgroup) = (g : G ⧸ K.subgroup.toSubgroup))
      (X : CompactGENR K.subgroup.toSubgroup),
      e L (orbitAct (ordinary β) ((e K).symm (EulerClassGroup.of X))) =
        EulerClassGroup.of (X.res (conjHom g (conj_mem_of_map_one β hβ))
          (continuous_conjHom g (conj_mem_of_map_one β hβ)))) ∧
    ∀ {L : RetractSpans G} (α : L.orbit ⟶ H.orbit) (u : G)
      (hα : α.toFun ((1 : G) : G ⧸ L.subgroup.toSubgroup) = (u : G ⧸ H.subgroup.toSubgroup))
      (X : CompactGENR L.subgroup.toSubgroup),
      e H (orbitAct (transfer α) ((e L).symm (EulerClassGroup.of X))) =
        EulerClassGroup.of (CompactGENR.ind (conjSubgroup u (conj_mem_of_map_one α hα))
          (conjSpace u (conj_mem_of_map_one α hα) X)) :=
  ⟨orbitClassEquiv, orbitClassEquiv_of, orbitClassEquiv_symm_of,
    fun β _ hβ X ↦ orbitClassEquiv_ordinary β hβ X,
    fun α _ hα X ↦ orbitClassEquiv_transfer α hα X⟩

/-- **IV(8.11) Proposition** (p. 277) **for compact Lie groups**:
`δ : U(G; G/H) → Hom_Ω(G/H, G/H)`, `[f : X → G/H] ↦ [(f, f) : X → G/H × G/H]`, is a homomorphism of
rings. The product `x y` is mapped to the composite `δ(x) ≫ δ(y)`, and also to `δ(y) ≫ δ(x)`, since
`U(G; G/H)` is commutative. So `δ` is a homomorphism of rings for both orders of the multiplication
in the endomorphism ring; `End` has the multiplication `u * v`, first `v` and then `u`. -/
theorem proposition_IV_8_11_lie (H : RetractSpans G) :
    (∀ X : CompactGENROver H.orbit,
      delta H (of X) = homOf (X.comp (orbitProduct.lift (𝟙 _) (𝟙 _)))) ∧
    (∀ x y : OrbitClasses H, delta H (x + y) = delta H x + delta H y) ∧
    (∀ x y : OrbitClasses H, delta H (x * y) = delta H x ≫ delta H y) ∧
    (∀ x y : OrbitClasses H, delta H (x * y) = delta H y ≫ delta H x) ∧
    delta H 1 = 𝟙 H ∧
    ∃ φ : OrbitClasses H →+* End H, ∀ x, (φ x).asHom = delta H x :=
  ⟨delta_of, map_add (delta H), delta_mul,
    fun x y ↦ (congrArg (delta H) (mul_comm x y)).trans (delta_mul y x), delta_one H,
    deltaRingHom H, fun _ ↦ rfl⟩

/-- **IV(8.12) Proposition** (p. 277) **for compact Lie groups**: every Mackey functor `M` with
values in the category of abelian groups is a left module over the Green functor `U` with the
pairing `U(G; G/H) × M(G/H) → M(G/H)`, `(x, m) ↦ M(δ(x))(m)`. -/
theorem proposition_IV_8_12_lie (M : OrbitMackeyFunctor.{v} G ℤ) :
    ∃ A : OrbitGreenModule (orbitClassGreen G) M, ∀ {H : RetractSpans G} (x : OrbitClasses H)
      (m : M.value H), A.pairing.mul H x m = M.act (delta H x) m :=
  ⟨M.classModule, fun _ _ ↦ rfl⟩

/-- **IV(8.12) Proposition** (p. 277) **for compact Lie groups and Mackey functors with values in
the category of `R`-modules**: `(x, m) ↦ x · m = M(δ(x))(m)` is a homomorphism of rings from
`U(G; G/H)` to the endomorphisms of the `R`-module `M(G/H)`, and the relations (8.9) hold for it. -/
theorem proposition_IV_8_12_modules_lie {R : Type w} [CommRing R]
    (M : OrbitMackeyFunctor.{v} G R) :
    ∃ A : ∀ H : RetractSpans G, OrbitClasses H →+* Module.End R (M.value H),
      (∀ (H : RetractSpans G) (x : OrbitClasses H) (m : M.value H),
        A H x m = M.act (delta H x) m) ∧
      ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
        (∀ x m, M.pull f (A K x m) = A H (orbitAct (ordinary f) x) (M.pull f m)) ∧
        (∀ x m, A K x (M.push f m) = M.push f (A H (orbitAct (ordinary f) x) m)) ∧
        ∀ x m, A K (orbitAct (transfer f) x) m = M.push f (A H x (M.pull f m)) :=
  ⟨M.classAct, fun _ _ _ ↦ rfl, fun f ↦ ⟨M.pull_classAct f, M.classAct_push f,
    M.classAct_transfer f⟩⟩

/-- **IV(8.13) Proposition** (p. 277) **for compact Lie groups**: for a Green functor `V` with
values in the category of `R`-modules, the maps `h : U(G; G/H) → V(G/H)`, `x ↦ V(δ(x))(1)`, are
homomorphisms of rings, and they commute with the homomorphisms of all morphisms of `Ω(G)`, in
particular with `f^*` and `f_*`. -/
theorem proposition_IV_8_13_lie {R : Type w} [CommRing R] (V : OrbitGreenFunctor.{v} G R) :
    ∃ h : ∀ H : RetractSpans G, OrbitClasses H →+* V.Value H,
      (∀ (H : RetractSpans G) (x : OrbitClasses H),
        h H x = V.functor.act (delta H x) (V.one H)) ∧
      (∀ {H K : RetractSpans G} (a : H ⟶ K) (x : OrbitClasses K),
        h H (orbitAct a x) = V.functor.act a (h K x)) ∧
      ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
        (∀ x, h H (orbitAct (ordinary f) x) = V.functor.pull f (h K x)) ∧
          ∀ x, h K (orbitAct (transfer f) x) = V.functor.push f (h H x) :=
  ⟨V.unitHom, fun _ _ ↦ rfl, V.unitHom_act, fun f ↦ ⟨V.unitHom_pull f, V.unitHom_push f⟩⟩

/-- **The universal Green functor** (pp. 275 and 277) **for compact Lie groups**: for a Green
functor `V` with values in the category of abelian groups, `h` is the only natural transformation
of Green functors from `U` to `V`. -/
theorem proposition_IV_8_13_universal_lie (V : OrbitGreenFunctor.{v} G ℤ) :
    ∃ h : OrbitGreenHom (orbitClassGreen G) V,
      (∀ (H : RetractSpans G) (x : OrbitClasses H),
        h.app H x = V.functor.act (delta H x) (V.one H)) ∧
      ∀ t : OrbitGreenHom (orbitClassGreen G) V, t = h :=
  ⟨V.unitGreenHom, fun _ _ ↦ rfl, fun t ↦ Unique.eq_default t⟩

end TomDieck
