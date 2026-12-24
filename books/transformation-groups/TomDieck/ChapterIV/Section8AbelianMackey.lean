module

public import TopComb.EquivariantHomotopy.InductionCategoryLie.AbelianMackeyFunctors

/-!
# Chapter IV, Section 8: Mackey functors with values in an abelian category

T. tom Dieck, *Transformation Groups*, IV §8, p. 274: in the definition of a Mackey functor, any
abelian category can be used instead of the category of `R`-modules. The definitions and the
statements hold for every preadditive category `𝒜`, in particular for abelian categories; the
category of Mackey functors is abelian if `𝒜` is abelian.

`TopComb.OrbitMackeyFunctorIn G 𝒜` is the category of Mackey functors with values in `𝒜`, the
contravariant additive functors from the induction category `Ω(G)` (`TopComb.RetractSpans G`) to
`𝒜`, for a compact Lie group `G`. The notation is that of `TomDieck/ChapterIV/Section8InductionLie`:
`M.act a` is the morphism `M(a)`, and `M.pull f`, `M.push f` are `f^* = M^*(f)` and `f_* = M_*(f)`.
In the category `𝒜` the composite `u ≫ v` is first `u` and then `v`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopComb TopComb.RetractSpans TopComb.OrbitMackeyFunctorIn

universe v u v' u' w

namespace TomDieck

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]

/-- **Mackey functors with values in an abelian category** (pp. 274–275), for compact Lie groups `G`
and preadditive, in particular abelian, categories `𝒜`. A Mackey functor `M` is a contravariant
functor from `Ω(G)` to `𝒜` which is a homomorphism of abelian groups on the morphism sets.

* The morphisms `f^*` of the `G`-maps `f` between homogeneous spaces are a contravariant functor on
  the homotopy category of the orbit category.
* The morphisms `f_*` are a covariant functor on this category.
* The morphism of a diagram `G/H ← G/L → G/K` with the maps `α` and `β` has the value `α_* β^*`,
  first `β^*` and then `α_*`. -/
theorem definition_IV_8_mackey_abelian (M : OrbitMackeyFunctorIn G 𝒜) :
    ((∀ H : RetractSpans G, M.act (𝟙 H) = 𝟙 (M.value H)) ∧
      (∀ {H K J : RetractSpans G} (a : H ⟶ K) (b : K ⟶ J), M.act (a ≫ b) = M.act b ≫ M.act a) ∧
      ∀ {H K : RetractSpans G} (a b : H ⟶ K), M.act (a + b) = M.act a + M.act b) ∧
    (∀ {H K : OrbitCat G} (f : H ⟶ K),
      M.contravariant.map (HomotopyOrbitCat.homMk f).op = M.pull (OrbitCat.toGMap f)) ∧
    (∀ {H K : OrbitCat G} (f : H ⟶ K),
      M.covariant.map (HomotopyOrbitCat.homMk f) = M.push (OrbitCat.toGMap f)) ∧
    ∀ {L H K : RetractSpans G} (α : L.orbit ⟶ H.orbit) (β : L.orbit ⟶ K.orbit),
      M.act (homOf (orbitOver α β)) = M.pull β ≫ M.push α :=
  ⟨⟨M.act_id, M.act_comp, M.act_add⟩, M.contravariant_map, M.covariant_map, M.act_span⟩

/-- **The two types of induced morphisms** (pp. 274–275): a family of morphisms `M(G/H) → N(G/H)` is
a morphism of Mackey functors if and only if it commutes with the morphisms `f^*` and `f_*` of all
`G`-maps `f` between homogeneous spaces. -/
theorem definition_IV_8_mackey_abelian_hom {M N : OrbitMackeyFunctorIn G 𝒜}
    (t : ∀ H : RetractSpans G, M.value H ⟶ N.value H) :
    (∃ T : M ⟶ N, ∀ H, OrbitMackeyFunctorIn.app T H = t H) ↔
      ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
        M.pull f ≫ t H = t K ≫ N.pull f ∧ M.push f ≫ t K = t H ≫ N.push f := by
  refine ⟨?_, fun h ↦ ⟨homOfPullPush t (fun f ↦ (h f).1) fun f ↦ (h f).2, fun _ ↦ rfl⟩⟩
  rintro ⟨T, hT⟩ H K f
  rw [← hT, ← hT]
  exact ⟨pull_app T f, push_app T f⟩

/-- **The case of `R`-modules** (p. 274): for the category `𝒜` of modules over the commutative ring
`R`, the category of Mackey functors with values in `𝒜` is the category
`TopComb.OrbitMackeyFunctor G R`, and the homomorphisms `M(a)`, `f^*` and `f_*` agree. -/
theorem definition_IV_8_mackey_abelian_modules (R : Type w) [CommRing R] :
    OrbitMackeyFunctorIn G (ModuleCat.{v} R) = OrbitMackeyFunctor.{v} G R ∧
    ∀ M : OrbitMackeyFunctor.{v} G R,
      (∀ {H K : RetractSpans G} (a : H ⟶ K),
        (OrbitMackeyFunctorIn.act M a).hom = OrbitMackeyFunctor.act M a) ∧
      ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
        (OrbitMackeyFunctorIn.pull M f).hom = OrbitMackeyFunctor.pull M f ∧
          (OrbitMackeyFunctorIn.push M f).hom = OrbitMackeyFunctor.push M f :=
  ⟨rfl, fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- **IV(8.12) Proposition** (p. 277) **for Mackey functors with values in an abelian category**:
`x ↦ M(δ(x))` is a homomorphism of rings from `U(G; G/H)` to the endomorphism ring of the object
`M(G/H)`, and the relations (8.9) hold. For a `G`-map `f : G/H → G/K` they are

* `f^*(x · m) = f^*(x) · f^*(m)`,
* `x · f_*(m) = f_*(f^*(x) · m)`,
* `f_*(x) · m = f_*(x · f^*(m))`,

written as equalities of morphisms of `𝒜` in the variable `m`. The action commutes with the
morphisms of Mackey functors. -/
theorem proposition_IV_8_12_abelian (M : OrbitMackeyFunctorIn G 𝒜) :
    ∃ A : ∀ H : RetractSpans G, OrbitClasses H →+* End (M.value H),
      (∀ (H : RetractSpans G) (x : OrbitClasses H), (A H x).asHom = M.act (delta H x)) ∧
      ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
        (∀ x, (A K x).asHom ≫ M.pull f = M.pull f ≫ (A H (orbitAct (ordinary f) x)).asHom) ∧
        (∀ x, M.push f ≫ (A K x).asHom = (A H (orbitAct (ordinary f) x)).asHom ≫ M.push f) ∧
        ∀ x, (A K (orbitAct (transfer f) x)).asHom = M.pull f ≫ (A H x).asHom ≫ M.push f :=
  ⟨M.classAct, fun _ _ ↦ rfl, fun f ↦ ⟨M.classAct_comp_pull f, M.push_comp_classAct f,
    M.classAct_transfer f⟩⟩

/-- **IV(8.12)** (p. 277), **naturality**: the morphisms `t` of Mackey functors with values in `𝒜`
commute with the action of the rings `U(G; G/H)`. -/
theorem proposition_IV_8_12_abelian_natural {M N : OrbitMackeyFunctorIn G 𝒜} (t : M ⟶ N)
    (H : RetractSpans G) (x : OrbitClasses H) :
    M.act (delta H x) ≫ OrbitMackeyFunctorIn.app t H =
      OrbitMackeyFunctorIn.app t H ≫ N.act (delta H x) :=
  act_app t _

/-- **IV(8.12) Proposition** (p. 277) **with the pairing**: let `M` be a Mackey functor with values
in an abelian category `𝒜` and `A` an object of `𝒜`. The abelian groups `Hom(A, M(G/H))` are a
Mackey functor with values in the category of abelian groups, on which a morphism `a` of `Ω(G)` acts
by the composition with `M(a)`. This Mackey functor is a left module over the Green functor `U` with
the pairing `(x, m) ↦ M(δ(x)) m`. -/
theorem proposition_IV_8_12_abelian_hom (M : OrbitMackeyFunctorIn G 𝒜) (A : 𝒜) :
    (∀ {H K : RetractSpans G} (a : H ⟶ K) (m : A ⟶ M.value K),
      (M.homFrom ℤ A).act a m = m ≫ M.act a) ∧
    ∃ P : OrbitGreenModule (orbitClassGreen G) (M.homFrom ℤ A),
      ∀ {H : RetractSpans G} (x : OrbitClasses H) (m : A ⟶ M.value H),
        P.pairing.mul H x m = m ≫ M.act (delta H x) :=
  ⟨M.homFrom_act ℤ A, (M.homFrom ℤ A).classModule, fun _ _ ↦ rfl⟩

/-- **The change of the abelian category**: for an additive functor `F : 𝒜 → ℬ` and a Mackey functor
`M` with values in `𝒜`, the composite `F ∘ M` is a Mackey functor with values in `ℬ`, with the
morphisms `F(f^*)` and `F(f_*)`, and the element `x` of `U(G; G/H)` acts on `F(M(G/H))` by the image
of its action on `M(G/H)`. -/
theorem mackey_IV_8_abelian_target {ℬ : Type u'} [Category.{v'} ℬ] [Preadditive ℬ] (F : 𝒜 ⥤ ℬ)
    [F.Additive] (M : OrbitMackeyFunctorIn G 𝒜) :
    ((mapTarget F).obj M).obj = M.obj ⋙ F ∧
      (∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
        ((mapTarget F).obj M).pull f = F.map (M.pull f) ∧
          ((mapTarget F).obj M).push f = F.map (M.push f)) ∧
      ∀ (H : RetractSpans G) (x : OrbitClasses H),
        (((mapTarget F).obj M).classAct H x).asHom = F.map (M.classAct H x).asHom :=
  ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl⟩

/-- **IV(8.8) and the opposite category** (p. 274): the duality of `Ω(G)` gives an equivalence of
the category of Mackey functors with values in the opposite category `𝒜ᵒᵖ`, which is abelian if `𝒜`
is abelian, with the opposite category of the Mackey functors with values in `𝒜`. It keeps the
objects `M(G/H)` and interchanges `f^*` and `f_*`. -/
theorem remark_IV_8_8_abelian :
    ∃ D : (OrbitMackeyFunctorIn G 𝒜)ᵒᵖ ≌ OrbitMackeyFunctorIn G 𝒜ᵒᵖ,
      ∀ M : OrbitMackeyFunctorIn G 𝒜, D.functor.obj (op M) = M.opposite ∧
        (∀ H : RetractSpans G, M.opposite.value H = op (M.value H)) ∧
        ∀ {H K : RetractSpans G} (f : H.orbit ⟶ K.orbit),
          M.opposite.pull f = (M.push f).op ∧ M.opposite.push f = (M.pull f).op :=
  ⟨oppositeEquivalence G 𝒜, fun M ↦ ⟨rfl, fun _ ↦ rfl,
    fun f ↦ ⟨M.opposite_pull f, M.opposite_push f⟩⟩⟩

section Abelian

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

/-- **The category of Mackey functors with values in an abelian category** `𝒞` is abelian. -/
theorem abelian_IV_8_mackey : Nonempty (Abelian (OrbitMackeyFunctorIn G 𝒞)) :=
  ⟨OrbitMackeyFunctorIn.abelian G 𝒞⟩

/-- **Exact sequences of Mackey functors** with values in an abelian category `𝒞`: a sequence
`M' → M → M''` is exact, respectively a short exact sequence, if and only if for every homogeneous
space `G/H` the sequence `M'(G/H) → M(G/H) → M''(G/H)` is. -/
theorem abelian_IV_8_mackey_exact (S : ShortComplex (OrbitMackeyFunctorIn G 𝒞)) :
    (S.Exact ↔ ∀ H : RetractSpans G,
      (S.map (additiveEvaluation (RetractSpans G)ᵒᵖ 𝒞 (op H))).Exact) ∧
    (S.ShortExact ↔ ∀ H : RetractSpans G,
      (S.map (additiveEvaluation (RetractSpans G)ᵒᵖ 𝒞 (op H))).ShortExact) ∧
    ∀ H : RetractSpans G, S.map (additiveEvaluation (RetractSpans G)ᵒᵖ 𝒞 (op H)) =
      .mk (OrbitMackeyFunctorIn.app S.f H) (OrbitMackeyFunctorIn.app S.g H)
        (S.map (additiveEvaluation (RetractSpans G)ᵒᵖ 𝒞 (op H))).zero :=
  ⟨OrbitMackeyFunctorIn.exact_iff S, OrbitMackeyFunctorIn.shortExact_iff S, fun _ ↦ rfl⟩

end Abelian

end TomDieck
