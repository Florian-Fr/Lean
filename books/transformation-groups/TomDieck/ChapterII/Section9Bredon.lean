module

public import TopComb.Mackey.BredonHomology.ZeroDegree
public import TopComb.Mackey.BredonHomology.ExcisionCondition

/-!
# Chapter II, Section 9: Bredon homology with coefficients in a Mackey functor

T. tom Dieck, *Transformation Groups*, II §9, (9.1), (9.4)–(9.6), pp. 160–164.

* Pairs `(X, A)` of `G`-spaces are the objects of `TopComb.GSpacePair G`, for a discrete group `G`;
  the `G`-maps of pairs are the morphisms. `(absSub G).obj P` is `(A, ∅)`, `(absSpace G).obj P` is
  `(X, ∅)`, and `(setProd.obj S).obj P` is `(S × X, S × A)` for a finite `G`-set `S`, an object of
  Mathlib's category `Action FintypeCat G`. Abelian groups are objects of `ModuleCat ℤ`.
* The equivariant homology and cohomology theories (9.1) are `TopComb.EquivariantHomologyTheory G`
  and `TopComb.EquivariantCohomologyTheory G`, with the dimension axiom `IsOrdinary`.
* The chain functor `S ↦ C_*(Hom_G(S, X), Hom_G(S, A))` of p. 162 is
  `(TopComb.bredonSystem G).obj P`; `Hom_G(S, X)` carries the topology of pointwise convergence.
  The tensor product over `ℤĜ` of I (11.6) is `TopComb.functorTensor`, over all finite `G`-sets.
  The groups (9.4), (9.5) are `M.bredonHomology n` and `M.bredonCohomology n`, and in all integral
  degrees `M.bredonHomologyTheory.h` and `M.bredonCohomologyTheory.h`.
* Mackey structures (p. 163) are `EquivariantHomologyTheory.MackeyStructure` and
  `EquivariantCohomologyTheory.MackeyStructure`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite TopComb TopComb.GSpacePair

namespace TomDieck

universe u w

variable {G : Type u} [Group G]

/-- **(9.1)** (pp. 160–161), the axioms of an equivariant homology theory `(h_q | q ∈ ℤ)` with
`δ : h_{q+1}(X, A) → h_q(A, ∅)`: the exact sequence of a pair, homotopy invariance and excision.
Excision is stated for `A` with closure in the interior of `U`; see `remark_II_9_1_excision`. -/
theorem definition_II_9_1 (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ) :
    (∀ P : GSpacePair G,
      Function.Exact ((E.δ q).app P) ((E.h q).map ((subToSpace G).app P)) ∧
      Function.Exact ((E.h q).map ((subToSpace G).app P)) ((E.h q).map ((spaceToPair G).app P)) ∧
      Function.Exact ((E.h (q + 1)).map ((spaceToPair G).app P)) ((E.δ q).app P)) ∧
    (∀ {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}, GHomotopic f₀ f₁ →
      (E.h q).map f₀ = (E.h q).map f₁) ∧
    ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
      closure A ⊆ interior P.sub → Function.Bijective ((E.h q).map (P.exciseIncl A hA)) :=
  ⟨fun P => ⟨E.exact_sub q P, E.exact_space q P, E.exact_pair q P⟩, E.homotopy q, E.excision q⟩

/-- **(9.1)** (p. 161), the dual axioms of an equivariant cohomology theory. -/
theorem definition_II_9_1_cohomology (E : EquivariantCohomologyTheory.{u, w} G) (q : ℤ) :
    (∀ P : GSpacePair G,
      Function.Exact ((E.δ q).app (op P)) ((E.h (q + 1)).map ((spaceToPair G).app P).op) ∧
      Function.Exact ((E.h q).map ((spaceToPair G).app P).op)
        ((E.h q).map ((subToSpace G).app P).op) ∧
      Function.Exact ((E.h q).map ((subToSpace G).app P).op) ((E.δ q).app (op P))) ∧
    (∀ {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}, GHomotopic f₀ f₁ →
      (E.h q).map f₀.op = (E.h q).map f₁.op) ∧
    ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
      closure A ⊆ interior P.sub → Function.Bijective ((E.h q).map (P.exciseIncl A hA).op) :=
  ⟨fun P => ⟨E.exact_pair q P, E.exact_space q P, E.exact_sub q P⟩, E.homotopy q, E.excision q⟩

/-- **The dimension axiom** (p. 161): a theory is ordinary if `h_q(G/H) = 0` for `q ≠ 0`. -/
theorem definition_II_9_1_ordinary (E : EquivariantHomologyTheory.{u, w} G) :
    E.IsOrdinary ↔
      ∀ (q : ℤ) (H : Subgroup G), q ≠ 0 → Subsingleton ((E.h q).obj (discrete (G ⧸ H))) :=
  Iff.rfl

/-- **On the excision axiom of (9.1)** (p. 161). The page asks for excision for `Ā ⊂ U`. For a
subspace `U` whose interior does not contain `Ā` this is a strong condition: if it holds for all
such `A ⊂ U ⊂ X`, then `h_q` vanishes on a point (use `X = [0, 1]`, `A = U = {0}`). -/
theorem remark_II_9_1_excision (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)
    (h : ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
      closure A ⊆ P.sub → Function.Bijective ((E.h q).map (P.exciseIncl A hA))) :
    Subsingleton ((E.h q).obj (discrete PUnit.{u + 1})) :=
  E.subsingleton_point_of_excision q fun P A hA hc => (h P A hA hc).1

/-- **(9.4)** (p. 162). The complex of functors `S ↦ C_*(Hom_G(S, X), Hom_G(S, A))` consists of the
relative singular chain complexes of the fixed point pairs, the chain complex (9.4) is its tensor
product with `M_*` over the category of finite `G`-sets, and `H_n(X, A; M)` is its homology. -/
theorem definition_II_9_4 (M : MackeyFunctor.{u, u, u} G) (P : GSpacePair G) :
    (∀ S : Action FintypeCat.{u} G,
      (((evaluation _ _).obj (op S)).mapHomologicalComplex _).obj ((bredonSystem G).obj P) =
        (fixedPairObj S P).singularChainComplex TopPair.intCoeff.{u}) ∧
    M.bredonChains.obj P =
      ((functorTensor M.covariantModule).mapHomologicalComplex _).obj ((bredonSystem G).obj P) ∧
    ∀ n, (M.bredonHomology n).obj P = (M.bredonChains.obj P).homology n :=
  ⟨fun _ => rfl, rfl, fun _ => rfl⟩

/-- **The tensor product in (9.4)**: a homomorphism out of `A ⊗ M_*` is a family of biadditive
maps `β_S : A(S) × M(S) → B` with `β_S(x f, m) = β_T(x, f_* m)` for `f : S → T`. -/
theorem definition_II_9_4_tensor (M : MackeyFunctor.{u, u, u} G)
    (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ) {B : Type*} [AddCommGroup B]
    (β : ∀ S : Action FintypeCat.{u} G, A.obj (op S) →+ M.obj S →+ B)
    (hβ : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x : A.obj (op T)) (m : M.obj S),
      β S (A.map f.op x) m = β T x (M.push f m)) :
    ∃! φ : FunctorTensor A M.covariantModule →+ B,
      ∀ S x m, φ (M.tensorMk A S x m) = β S x m :=
  ⟨M.tensorLift A β hβ, M.tensorLift_mk A β hβ, fun _ hψ => MackeyFunctor.tensor_ext
    fun S x m => (hψ S x m).trans (M.tensorLift_mk A β hβ S x m).symm⟩

/-- **(9.5)** (pp. 162–163). The group of `n`-cochains is the group of natural transformations from
the functor `S ↦ C_n(Hom_G(S, X), Hom_G(S, A))` to `M^*`, the coboundary is the composition with the
boundary, and `H^n(X, A; M)` is the cohomology of this complex. -/
theorem definition_II_9_5 (M : MackeyFunctor.{u, u, u} G) (P : GSpacePair G) :
    (∀ n, (M.bredonCochains.obj (op P)).X n =
      ModuleCat.of ℤ (((bredonSystem G).obj P).X n ⟶ M.contravariantModule)) ∧
    (∀ (n : ℕ) (c : ((bredonSystem G).obj P).X n ⟶ M.contravariantModule),
      (M.bredonCochains.obj (op P)).d n (n + 1) c = ((bredonSystem G).obj P).d (n + 1) n ≫ c) ∧
    ∀ n, (M.bredonCohomology n).obj (op P) = (M.bredonCochains.obj (op P)).homology n :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **The groups (9.4), (9.5) over the homogeneous spaces**: the tensor product and the group of
natural transformations are the same over the category of transitive finite `G`-sets. -/
theorem remark_II_9_4_orbits [Finite G] (M : MackeyFunctor.{u, u, u} G)
    (A : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ) :
    Function.Bijective (FunctorTensor.restrict A M.covariantModule (orbitInclusion G)) ∧
    Function.Bijective fun φ : A ⟶ M.contravariantModule =>
      Functor.whiskerLeft (orbitInclusion G).op φ :=
  ⟨(M.tensorOrbitEquiv A).bijective, (M.homOrbitEquiv A).bijective⟩

/-- **Exercise (9.16.1)** and the claim on p. 163. For a finite group `G` and a Mackey functor `M`,
the groups `H_*(X, A; M)`, extended by zero to negative degrees, are an ordinary equivariant
homology theory in the sense of (9.1), and `H^*(X, A; M)` an ordinary equivariant cohomology
theory. -/
theorem exercise_II_9_16_1 [Finite G] (M : MackeyFunctor.{u, u, u} G) :
    (∃ E : EquivariantHomologyTheory.{u, u + 1} G, E.IsOrdinary ∧
      ∀ n : ℕ, E.h n = M.bredonHomology n) ∧
    ∃ E : EquivariantCohomologyTheory.{u, u + 1} G, E.IsOrdinary ∧
      ∀ n : ℕ, E.h n = M.bredonCohomology n :=
  ⟨⟨M.bredonHomologyTheory, M.isOrdinary_bredonHomologyTheory, fun _ => rfl⟩,
    ⟨M.bredonCohomologyTheory, M.isOrdinary_bredonCohomologyTheory, fun _ => rfl⟩⟩

/-- **`H_0(?; M) : Ĝ → ℤ-Mod` is naturally equivalent to `M_*`** (p. 163), and dually `H^0(?; M)` is
naturally equivalent to `M^*`. -/
theorem display_II_9_zero (M : MackeyFunctor.{u, u, u} G) :
    (∃ e : ∀ S, (M.bredonHomology 0).obj ((discreteFunctor G).obj S) ≃+ M.obj S,
      ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x),
        e T ((M.bredonHomology 0).map ((discreteFunctor G).map f) x) = M.push f (e S x)) ∧
    ∃ e : ∀ S, (M.bredonCohomology 0).obj (op ((discreteFunctor G).obj S)) ≃+ M.obj S,
      ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (x),
        e S ((M.bredonCohomology 0).map ((discreteFunctor G).map f).op x) = M.pull f (e T x) :=
  ⟨⟨M.bredonHomologyDiscreteEquiv, M.bredonHomologyDiscreteEquiv_push⟩,
    ⟨M.bredonCohomologyDiscreteEquiv, M.bredonCohomologyDiscreteEquiv_pull⟩⟩

/-- **A Mackey structure on a homology theory** (p. 163): for each `n` and `(X, A)` the groups
`h_n(S × X, S × A)` with the maps induced by `f × id` and the maps `f^!` form a Mackey functor. -/
def definition_II_9_mackeyStructure {E : EquivariantHomologyTheory.{u, w} G}
    (μ : E.MackeyStructure) (n : ℤ) (P : GSpacePair G) : MackeyFunctor.{u, w, u} G :=
  μ.mackeyFunctor n P

/-- **A Mackey structure on a cohomology theory** (p. 163), dually. -/
def definition_II_9_mackeyStructure_cohomology {E : EquivariantCohomologyTheory.{u, w} G}
    (μ : E.MackeyStructure) (n : ℤ) (P : GSpacePair G) : MackeyFunctor.{u, w, u} G :=
  μ.mackeyFunctor n P

/-- **(9.6) Proposition** (p. 163), first part. For a Mackey functor `M` of a finite group,
`H_*(−; M)` carries a Mackey structure such that `H_0(−; M)` and `H_0^!(−; M)` are, as functors on
finite `G`-sets, naturally equivalent to `M`. -/
theorem proposition_II_9_6 [Finite G] (M : MackeyFunctor.{u, u, u} G) :
    ∃ μ : M.bredonHomologyTheory.MackeyStructure,
      Nonempty ((μ.mackeyFunctor 0 (point G)).NatEquiv M) :=
  ⟨M.bredonHomologyMackeyStructure, ⟨M.bredonHomologyZeroNatEquiv⟩⟩

/-- **(9.6) Proposition** (p. 163), second part. For a Mackey functor `M` of a finite group,
`H^*(−; M)` carries a Mackey structure such that `H^0(−; M)` and `H^0_!(−; M)` are, as functors on
finite `G`-sets, naturally equivalent to `M`. -/
theorem proposition_II_9_6_cohomology [Finite G] (M : MackeyFunctor.{u, u, u} G) :
    ∃ μ : M.bredonCohomologyTheory.MackeyStructure,
      Nonempty ((μ.mackeyFunctor 0 (point G)).NatEquiv M) :=
  ⟨M.bredonCohomologyMackeyStructure, ⟨M.bredonCohomologyZeroNatEquiv⟩⟩

/-- **Exercise (9.16.2)** and the construction on p. 164. A simplex `α : V → Sing_n (T × X)` is a
pair of `G`-maps `α₁ : V → T` and `γ : V → Sing_n X` (`pairSimplex`). For the pullback `F : U → V`,
`β₁ : U → S` of `α₁` and `f : S → T`, the map `f^!` sends `α ⊗ m` to `β ⊗ F^* m` with
`β = (β₁, γ F)`, and `(f_! c)(α) = F_* c(β)` for a cochain `c`. Both maps commute with the
(co)boundary, and on homology and cohomology they induce the Mackey structures of (9.6). -/
theorem exercise_II_9_16_2 [Finite G] (M : MackeyFunctor.{u, u, u} G)
    {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    (∀ {U V : Action FintypeCat.{u} G} {α₁ : V ⟶ T} {F : U ⟶ V} {β₁ : U ⟶ S},
      IsPullback F β₁ α₁ f → ∀ (γ : V.V →[G] P.Simplex n),
        (∀ m : M.obj V, M.chainTransfer f P n (M.prodClass α₁ γ m) =
          M.prodClass β₁ (γ.comp (BurnsideCat.toHom F)) (M.pull F m)) ∧
        ∀ c : M.CochainGroup (prodObj S P) n,
          MackeyFunctor.cochainValue α₁ γ (M.cochainTransfer f P n c) =
            M.push F (MackeyFunctor.cochainValue β₁ (γ.comp (BurnsideCat.toHom F)) c)) ∧
    (∀ x, (M.bredonChains.obj (prodObj S P)).d (n + 1) n (M.chainTransfer f P (n + 1) x) =
      M.chainTransfer f P n ((M.bredonChains.obj (prodObj T P)).d (n + 1) n x)) ∧
    (∀ c, (M.bredonCochains.obj (op (prodObj T P))).d n (n + 1) (M.cochainTransfer f P n c) =
      M.cochainTransfer f P (n + 1) ((M.bredonCochains.obj (op (prodObj S P))).d n (n + 1) c)) ∧
    (M.bredonHomologyMackeyStructure.transfer n f).app P =
      HomologicalComplex.homologyMap (M.chainTransferHom f P) n ∧
    M.bredonCohomologyMackeyStructure.transfer n f = M.cohomologyTransfer f n :=
  ⟨fun h γ => ⟨M.chainTransfer_class h γ, MackeyFunctor.cochainTransfer_value h γ⟩,
    M.chainTransfer_d f P n, M.cochainTransfer_d f P n, rfl, rfl⟩

end TomDieck
