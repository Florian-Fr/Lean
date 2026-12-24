module

public import TomDieck.ChapterI.Section11Admissible
public import TomDieck.ChapterI.Section11KTheory
public import TomDieck.ChapterI.Section11Restriction
public import TopComb.Algebra.CategoryModuleProducts.BurnsideComparison
public import TopComb.Algebra.CategoryModuleProducts.ProjectiveCriteria
public import TopComb.TransformationGroups.OrbitCategoryOrder.SimplyConnectedFixedPoints

/-!
# Chapter I, Section 11: exercises

Exercises of (11.44) of Chapter I of T. tom Dieck, *Transformation Groups* (p. 92), on modules over
categories. As in the book an `RΓ`-module is a contravariant functor from `Γ` to `R`-modules.

* `exercise_I_11_44_2`, `exercise_I_11_44_2_finite`, `exercise_I_11_44_2_sum`: projective modules;
  `exercise_I_11_44_2_iii` concerns the printed form of condition (iii);
* `exercise_I_11_44_3`: induction;
* `exercise_I_11_44_5`, `exercise_I_11_44_5_index`: the discrete fundamental category for simply
  connected fixed point sets;
* `exercise_I_11_44_6`, `exercise_I_11_44_6_matrices`: induction and restriction on `K`-groups;
* `exercise_I_11_44_8`: the additive group of the Burnside ring.
-/

public section

noncomputable section

open TopComb CategoryTheory Opposite Limits MulAction
open TopComb.DiscreteFundamental

universe u

namespace TomDieck

section Modules

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] {Λ : Type u} [SmallCategory Λ]

/-- **Exercise I.(11.44) 2** (p. 92), first part. For an `RΓ`-module `P` the following are
equivalent: (i) `P` is projective; (ii) each exact sequence `0 → M → N → P → 0` splits;
(iii) `Hom_Γ(P, ?)` is exact; (iv) `P` is a direct summand of a free `RΓ`-module. -/
theorem exercise_I_11_44_2 (P : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    List.TFAE [Projective P,
      ∀ S : ShortComplex (Γᵒᵖ ⥤ ModuleCat.{u} R), S.ShortExact → Nonempty (S.X₃ ≅ P) →
        Nonempty S.Splitting,
      ∀ S : ShortComplex (Γᵒᵖ ⥤ ModuleCat.{u} R), S.ShortExact →
        (S.map (preadditiveCoyoneda.obj (op P))).ShortExact,
      ∃ F Q : Γᵒᵖ ⥤ ModuleCat.{u} R, IsFreeCategoryModule F ∧ Nonempty (P ⊞ Q ≅ F)] := by
  tfae_have 1 ↔ 2 := projective_iff_forall_splitting
  tfae_have 1 ↔ 3 := projective_iff_forall_hom_shortExact
  tfae_have 1 ↔ 4 := projective_iff_exists_free_summand
  tfae_finish

/-- **Exercise I.(11.44) 2** (p. 92), on condition (iii). It is printed as "`Hom_Γ(?, P)` is exact";
this functor of the first variable need not be exact for a projective module `P`: there are `Γ`,
a projective `ℤΓ`-module `P` and a monomorphism `f : P → P` for which `g ↦ g ∘ f` is not
surjective on `Hom_Γ(P, P)`. -/
theorem exercise_I_11_44_2_iii :
    ∃ (P : (Discrete PUnit.{1})ᵒᵖ ⥤ ModuleCat.{0} ℤ) (f : P ⟶ P), Projective P ∧ Mono f ∧
      ¬ Function.Surjective fun g : P ⟶ P => f ≫ g :=
  exists_projective_not_exact_hom_to

/-- **Exercise I.(11.44) 2** (p. 92), second part. An `RΓ`-module is finitely generated and
projective if and only if it is a direct summand of a finitely generated free `RΓ`-module. -/
theorem exercise_I_11_44_2_finite (P : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    IsFinitelyGeneratedCategoryModule P ∧ Projective P ↔
      ∃ F Q : Γᵒᵖ ⥤ ModuleCat.{u} R, IsFreeCategoryModule F ∧ IsFinitelyGeneratedCategoryModule F ∧
        Nonempty (P ⊞ Q ≅ F) :=
  finitelyGenerated_projective_iff

/-- **Exercise I.(11.44) 2** (p. 92), third part, for direct sums. If `M` and `N` are finitely
generated, free or projective, then so is `M ⊕ N`. -/
theorem exercise_I_11_44_2_sum (M N : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (IsFinitelyGeneratedCategoryModule M → IsFinitelyGeneratedCategoryModule N →
      IsFinitelyGeneratedCategoryModule (M ⊞ N)) ∧
    (IsFreeCategoryModule M → IsFreeCategoryModule N → IsFreeCategoryModule (M ⊞ N)) ∧
    (Projective M → Projective N → Projective (M ⊞ N)) :=
  ⟨fun h k => h.biprod k, fun h k => h.biprod k, fun _ _ => inferInstance⟩

/-- **Exercise I.(11.44) 3** (p. 92). Induction along a functor `F : Γ → Λ` maps finitely generated,
free and projective modules to modules of the same kind. -/
theorem exercise_I_11_44_3 (F : Γ ⥤ Λ) (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (IsFinitelyGeneratedCategoryModule M →
      IsFinitelyGeneratedCategoryModule ((inductionFunctor R F).obj M)) ∧
    (IsFreeCategoryModule M → IsFreeCategoryModule ((inductionFunctor R F).obj M)) ∧
    (Projective M → Projective ((inductionFunctor R F).obj M)) :=
  have h := induction_preservesFreeGenerators R F
  ⟨h.finitelyGenerated, h.free, h.projective⟩

variable [IsEICategory Γ] [IsEICategory Λ]

variable (R) in
/-- **Exercise I.(11.44) 6** (p. 92), first part. Existence of (11.41) and (11.42): for each of the
`K`-groups, a functor `F` induces a homomorphism by induction of modules, and an admissible functor
`F` induces a homomorphism in the other direction by restriction of modules. -/
theorem exercise_I_11_44_6 (k : EIKKind) (F : Γ ⥤ Λ) :
    (∃ f : EIKGroup k R Γ →+ EIKGroup k R Λ, ∀ A,
      f (EIKGroup.cls A) = EIKGroup.cls (A.map (induction_preservesFreeGenerators R F))) ∧
    ∀ h : KAdmissible F, ∃ f : EIKGroup k R Λ →+ EIKGroup k R Γ, ∀ A,
      f (EIKGroup.cls A) = EIKGroup.cls (A.restrict h) :=
  ⟨display_I_11_41 R k F, display_I_11_42 R k⟩

/-- **Exercise I.(11.44) 6** (p. 92), second part: Proposition (11.43). Let `v` and `w` be
representatives of the isomorphism classes of `Γ` and `Λ`. Under the splittings of (11.29) the
homomorphism (11.41) is given by the matrix whose column `i` is induction along `F` from `v i` to
`w (d i) ≅ F (v i)`, and (11.42) by the matrix with the entries of (11.37), the tensor products
with the modules of irreducible morphisms. -/
theorem exercise_I_11_44_6_matrices (k : EIKKind) (F : Γ ⥤ Λ)
    {ι κ : Type u} [DecidableEq ι] [DecidableEq κ] (v : ι → Γ) (w : κ → Λ)
    (d : ι → κ) (e : ∀ i, F.obj (v i) ≅ w (d i))
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z))
    (hw : ∀ i j, Nonempty (w i ≅ w j) → i = j) (sw : ∀ z : Λ, ∃ i, Nonempty (w i ≅ z)) :
    (∀ a : EIKGroup k R Γ,
      (EIKGroup.extensionEquiv k R w hw sw).symm (EIKGroup.inductionMap k R F a) =
        EIKGroup.inductionMatrix k R F v w d e ((EIKGroup.extensionEquiv k R v hv sv).symm a)) ∧
    ∀ (h : KAdmissible F) (a : EIKGroup k R Λ),
      (EIKGroup.extensionEquiv k R v hv sv).symm (EIKGroup.restrictionMap k R h a) =
        EIKGroup.restrictionMatrix k R h v w hv sv
          ((EIKGroup.extensionEquiv k R w hw sw).symm a) ∧
      ∀ i j b, EIKGroup.restrictionMatrix k R h v w hv sv
          (DirectSum.of (fun l => EIKGroup k R (PointCat (w l))) j b) i =
        EIKGroup.restrictionEntry k R h (v i) (w j) b :=
  ⟨proposition_I_11_43_induction F v w d e hv sv hw sw,
    fun h => proposition_I_11_43_restriction h v w hv sv hw sw⟩

end Modules

section Fundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {H : Subgroup G} [CompactSpace H]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E H] [ChartedSpace F G]

/-- **Exercise I.(11.44) 5** (p. 92), first part. As in (11.40) let `H ≤ G` be compact groups which
are manifolds of the same dimension. Let the fixed point sets `X^K` of the closed subgroups `K` of
`G` be simply connected, and let `α : H/K → X` and `β : G/L → X` be objects of `π₁ᵈ(H, res_H X)` and
`π₁ᵈ(G, X)`. There are a bijection `Φ` of `Irr(α, β)` with the set `Mono_H(H/K, res_H G/L)` of
`H`-homotopy classes of maps `H/K → G/L` which have injective representatives, and isomorphisms of
`π₀(Aut_G(G/L))` with `Aut(β)` and of `π₀(Aut_H(H/K))` with `Aut(α)`, for which `Φ` is compatible
with the left action by composition with automorphisms of `G/L` and with the right action by
composition with automorphisms of `H/K`. -/
theorem exercise_I_11_44_5 (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hX : ∀ K : Subgroup G, IsClosed (K : Set G) →
      SimplyConnectedSpace {a : X // ∀ g ∈ K, g • a = a})
    (α : DiscreteFundamental H X) (β : DiscreteFundamental G X) :
    ∃ (Φ : irreducibleArrows (manifoldChange X H hdim) α β ≃
        {c : EquivariantHomotopyClasses H (H ⧸ α.sub) (G ⧸ β.sub) //
          ∃ a : EquivariantMap H (H ⧸ α.sub) (G ⧸ β.sub),
            Function.Injective a ∧ EquivariantHomotopyClasses.mk a = c})
      (eβ : AutoComponents G (G ⧸ β.sub) ≃* Aut β) (eα : AutoComponents H (H ⧸ α.sub) ≃* Aut α),
      (∀ (σ : equivariantHomeomorphSubgroup G (G ⧸ β.sub)) u,
        (Φ (irrPost (manifoldChange X H hdim) α β (eβ σ).asIso.hom u)).1 =
          EquivariantHomotopyClasses.postcomp ((autoMap σ).restrictSubgroup H) (Φ u).1) ∧
      ∀ (τ : equivariantHomeomorphSubgroup H (H ⧸ α.sub)) u,
        (Φ (irrPre (manifoldChange X H hdim) α β (eα τ).asIso.hom u)).1 =
          EquivariantHomotopyClasses.precomp (autoMap τ) (Φ u).1 := by
  have h := isOpen_subgroup_of_finrank_eq H hdim
  have : IsClosed (H : Set G) := H.isClosed_of_isOpen h
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen h
  exact exists_irreducibleEquiv_equivariant α β hX

/-- **Exercise I.(11.44) 5** (p. 92), second part. Under the same assumptions `index(α, β)` is the
number of `H`-orbits of `G/L` which contain a point with isotropy group `K`, that is, the number
of orbits of type `H/K` in `res_H(G/L)`. -/
theorem exercise_I_11_44_5_index (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hX : ∀ K : Subgroup G, IsClosed (K : Set G) →
      SimplyConnectedSpace {a : X // ∀ g ∈ K, g • a = a})
    (α : DiscreteFundamental H X) (β : DiscreteFundamental G X) :
    irreducibleIndex (manifoldChange X H hdim) α β =
      Cardinal.mk {ω : orbitRel.Quotient H (G ⧸ β.sub) // ∃ t : G ⧸ β.sub,
        Quotient.mk (orbitRel H (G ⧸ β.sub)) t = ω ∧ stabilizer H t = α.sub} := by
  have h := isOpen_subgroup_of_finrank_eq H hdim
  have : IsClosed (H : Set G) := H.isClosed_of_isOpen h
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen h
  have : SimplyConnectedSpace {a : X // ∀ g ∈ α.sub.map H.subtype, g • a = a} :=
    hX _ (DiscreteSubgroup.indObj α).obj.closed
  exact index_of_simplyConnected α β

end Fundamental

/-- **Exercise I.(11.44) 8** (p. 92). Let `G` be a finite group.

* There is an isomorphism `e` of `K₀(ℤOr(G), free)` with the additive group of the Burnside ring
  `A(G)` which maps the class of `ℤ Hom(?, G/H)` to `[G/H]`.
* The splitting (11.29) has the summands `K₀(ℤ[G/H], free)`, one for each conjugacy class `(H)`, and
  the rank is an isomorphism of `K₀(ℤ[G/H], free)` with `ℤ`. Its component at `G/H` is the
  coefficient of `[G/H]` in `A(G)`: the splitting is the decomposition of `A(G)` as the free abelian
  group on the `[G/H]`.
* For a finite `G`-set `S` the component of `[S]` at `G/H` is the number of orbits of type
  `G/H`. -/
theorem exercise_I_11_44_8 (G : Type) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] :
    ∃ e : categoryFreeKZero ℤ (OrbitCat G) ≃+ BurnsideRing G,
      (∀ H : Subgroup G, e (EIKGroup.cls (EIKGroup.yonedaGen .free ℤ (discreteOrbit H))) =
        BurnsideRing.classOf (G ⧸ H)) ∧
      (∀ H : Subgroup G,
        Function.Bijective (EIKGroup.freeRank ℤ (PointCat (discreteOrbit H)))) ∧
      (∀ (a : categoryFreeKZero ℤ (OrbitCat G)) (H : Subgroup G),
        EIKGroup.freeRank ℤ (PointCat (discreteOrbit H))
            (EIKGroup.splitAt .free ℤ (discreteOrbit H) a) =
          BurnsideRing.coeff (e a) (OrbitType.mk H)) ∧
      ∀ (S : Type) [MulAction G S] [Finite S] (H : Subgroup G),
        EIKGroup.freeRank ℤ (PointCat (discreteOrbit H))
            (EIKGroup.splitAt .free ℤ (discreteOrbit H) (e.symm (BurnsideRing.classOf S))) =
          Nat.card {ω : orbitRel.Quotient G S //
            OrbitType.mk (stabilizer G ω.out) = OrbitType.mk H} :=
  ⟨orbitCatFreeKZeroEquiv ℤ G, orbitCatFreeKZeroEquiv_yoneda ℤ G,
    fun H => EIKGroup.freeRank_pointCat_bijective ℤ (discreteOrbit H),
    fun a H => (coeff_orbitCatFreeKZeroEquiv ℤ G a H).symm,
    fun S _ _ H => rankAt_orbitCatFreeKZeroEquiv_symm ℤ G S H⟩

end TomDieck
