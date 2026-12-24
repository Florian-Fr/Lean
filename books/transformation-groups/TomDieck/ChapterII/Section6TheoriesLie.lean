module

public import TomDieck.ChapterII.Section6Induction
public import TomDieck.ChapterII.Section6LieStable
public import TomDieck.ChapterII.Section6Theories
public import TomDieck.ChapterII.Section7
public import TopComb.EquivariantHomotopy.StableTheoryLie.FiniteTheories
public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedGraded
public import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationRing
public import TopComb.EquivariantHomotopy.StableTheoryLie.SuspensionLinearity

/-!
# tom Dieck, Chapter II: stable equivariant theories for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987.

* (6.8), p. 144–146: the definition of a stable equivariant homology or cohomology theory for a
  compact Lie group `G`; stable equivariant homotopy and cohomotopy are such theories, and stable
  equivariant homotopy is additive.
* p. 146 and p. 150: the groups `ω_nᴳ(X, A)` form an additive homology theory on the pairs of
  `G`-spaces, to which Proposition (7.1) applies.
* (6.9), p. 146: the isomorphism `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` for a closed subgroup `H` of a
  compact Lie group, its naturality in `X` and `Y`, and its form for the groups `ω_n`.
* (8.13), Exercise 9, p. 160: `ω₀ᴳ(X; Y)` and the groups of a stable equivariant homology or
  cohomology theory are modules over `ω₀ᴳ`, hence over the Burnside ring `A(G)`.

The stable groups are formed over the class `TopComb.AdmissibleReps.continuous G` of the continuous
complex representations of `G`, as in `TomDieck.ChapterII.Section6LieStable`.

* The degrees of a theory use the group `(continuous G).RepGroup`, the Grothendieck group of the
  isomorphism classes of continuous complex representations; `representationRing_II_6_8_lie`
  identifies it with the additive group of the representation ring `R(G)`. The class of a
  representation `V` is `classOf hV`, where `hV` states that `V` is continuous.
* A theory is defined on a full subcategory `C` of the category of pointed `G`-spaces. In Exercise 9
  `C` is closed under suspensions with continuous representations, wedges `X ∨ X` and mapping cones,
  and contains the points (`TopComb.IsActionStable`); all pointed `G`-spaces form such a category
  (`TopComb.isActionStable_top`).
* Of a compact Lie group (6.8) uses the topology only, the theory on pairs that `G` is compact, and
  (6.9) that `G` is compact and Hausdorff.

The case of a finite group is in `TomDieck.ChapterII.Section6Theories`,
`TomDieck.ChapterII.Section6Induction` and `TomDieck.ChapterII.Section9StableTheories`. The
statements for spaces `G₊ ∧_H Y` in the second variable, (6.12)–(6.14), are not in this module.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory OnePoint TauCeti TopComb TopComb.PointedGSpace TopComb.AdmissibleReps
open GTopPair

namespace TomDieck

universe u v w t

/-! ### Stable equivariant homology theories, p. 144–146 -/

section Definitions

variable {G : Type v} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type t} [AddCommGroup A]

/-- **The representation ring in (6.8)**, p. 144, for a topological group `G`, in particular for a
compact Lie group: the additive group of the ring `R(G)` of the continuous complex representations
is the group which is used for the degrees of the theories. -/
def representationRing_II_6_8_lie : contRepRing ℂ G ≃+ (continuous G).RepGroup :=
  contRepRingEquiv

/-- The isomorphism `representationRing_II_6_8_lie` carries the class of a representation to its
class. -/
theorem representationRing_II_6_8_lie_class {V : ComplexRep G} (hV : V ∈ continuous G) :
    representationRing_II_6_8_lie (SplitK0.of (toContFDRep hV)) = classOf hV :=
  contRepRingEquiv_of_toContFDRep hV

variable (C A) in
/-- **Definition II(6.8)**, p. 144–145, for a topological group `G`, in particular for a compact Lie
group: a (stable) equivariant homology theory graded over the abelian group `A` with homomorphisms
`R(G) → A` and `ℤ → A`. -/
abbrev definition_II_6_8_lie := StableHomologyTheoryOver.{u, v, w} (continuous G) C A

variable (C A) in
/-- **A (stable) equivariant cohomology theory**, p. 145, the dual of Definition (6.8), for a
topological group `G`, in particular for a compact Lie group. -/
abbrev definition_II_6_8_cohomology_lie := StableCohomologyTheoryOver.{u, v, w} (continuous G) C A

/-- **Axiom (i) of II(6.8)**, p. 144: for each `a ∈ A` the functors `h_{a+n}`, `n ∈ ℤ`, form an
unstable homology theory. -/
def definition_II_6_8_unstable_lie (T : definition_II_6_8_lie.{u, v, w} C A) (a : A) :
    definition_II_6_7.{u, v, w} C :=
  T.unstable a

/-- **Axiom (i) for cohomology**, p. 145: for each `a ∈ A` the functors `h^{a+n}`, `n ∈ ℤ`, form an
unstable cohomology theory. -/
def definition_II_6_8_cohomology_unstable_lie (T : definition_II_6_8_cohomology_lie.{u, v, w} C A)
    (a : A) : definition_II_6_7_cohomology.{u, v, w} C :=
  T.unstable a

/-- **The comparison for finite groups**: for a finite discrete group each stable homology theory in
the sense of `TomDieck.definition_II_6_8` is a theory in the sense of
`TomDieck.definition_II_6_8_lie` with the same functors, and conversely. -/
theorem comparison_II_6_8_lie [Finite G] [DiscreteTopology G] :
    (∀ S : definition_II_6_8.{u, v, w} C A, ∃ T : definition_II_6_8_lie.{u, v, w} C A,
      T.h = S.h ∧ T.ι = S.ι ∧ T.ρ = S.ρ.comp (toRepRing _)) ∧
    ∀ T : definition_II_6_8_lie.{u, v, w} C A, ∃ S : definition_II_6_8.{u, v, w} C A,
      S.h = T.h ∧ S.ι = T.ι ∧ T.ρ = S.ρ.comp (toRepRing _) := by
  refine ⟨fun S ↦ ⟨S.over _, rfl, rfl, rfl⟩, ?_⟩
  have h : ∀ 𝒜 : AdmissibleReps G, 𝒜 = ⊤ → ∀ T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A,
      ∃ S : definition_II_6_8.{u, v, w} C A,
        S.h = T.h ∧ S.ι = T.ι ∧ T.ρ = S.ρ.comp 𝒜.toRepRing := by
    rintro _ rfl T
    exact ⟨T.ofTop, rfl, rfl, AddMonoidHom.ext fun x ↦
      (congrArg T.ρ (topRepGroupEquiv.symm_apply_apply x)).symm⟩
  exact h _ continuous_eq_top

/-- **The comparison for finite groups, for cohomology.** -/
theorem comparison_II_6_8_cohomology_lie [Finite G] [DiscreteTopology G] :
    (∀ S : StableCohomologyTheory.{u, v, w} C A,
      ∃ T : definition_II_6_8_cohomology_lie.{u, v, w} C A,
        T.h = S.h ∧ T.ι = S.ι ∧ T.ρ = S.ρ.comp (toRepRing _)) ∧
    ∀ T : definition_II_6_8_cohomology_lie.{u, v, w} C A,
      ∃ S : StableCohomologyTheory.{u, v, w} C A,
        S.h = T.h ∧ S.ι = T.ι ∧ T.ρ = S.ρ.comp (toRepRing _) := by
  refine ⟨fun S ↦ ⟨S.over _, rfl, rfl, rfl⟩, ?_⟩
  have h : ∀ 𝒜 : AdmissibleReps G, 𝒜 = ⊤ → ∀ T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A,
      ∃ S : StableCohomologyTheory.{u, v, w} C A,
        S.h = T.h ∧ S.ι = T.ι ∧ T.ρ = S.ρ.comp 𝒜.toRepRing := by
    rintro _ rfl T
    exact ⟨T.ofTop, rfl, rfl, AddMonoidHom.ext fun x ↦
      (congrArg T.ρ (topRepGroupEquiv.symm_apply_apply x)).symm⟩
  exact h _ continuous_eq_top

end Definitions

/-! ### Stable equivariant homotopy and cohomotopy, p. 144–146 -/

section StableHomotopy

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- **Stable equivariant homotopy is a stable equivariant homology theory**, (6.8), for a
topological group `G`, in particular for a compact Lie group: the groups `ω_aᴳ(K; X)`,
`a ∈ R(G) × ℤ`, for a pointed `G`-space `K`. -/
def theory_II_6_8_lie (C : ObjectProperty (PointedGSpace.{u} G)) (K : PointedGSpace.{u} G) :
    definition_II_6_8_lie.{u, v, max u v} C ((continuous G).RepGroup × ℤ) :=
  stableHomotopyTheoryOver (continuous G) C K

/-- **Stable equivariant cohomotopy is a stable equivariant cohomology theory**, p. 145, for a
topological group `G`, in particular for a compact Lie group: the groups `ω_Gᵃ(X; Y)`,
`a ∈ R(G) × ℤ`, for a pointed `G`-space `Y`. For `Y = S⁰` it is the theory `ω_Gᵃ(X)`. -/
def cohomotopy_II_6_8_lie (C : ObjectProperty (PointedGSpace.{u} G)) (Y : PointedGSpace.{u} G) :
    definition_II_6_8_cohomology_lie.{u, v, max u v} C ((continuous G).RepGroup × ℤ) :=
  stableCohomotopyTheoryOver (continuous G) C Y

variable {C : ObjectProperty (PointedGSpace.{u} G)} (K : PointedGSpace.{u} G)

/-- The homomorphisms `R(G) → R(G) × ℤ` and `ℤ → R(G) × ℤ` of the two theories are the
inclusions. -/
theorem theory_II_6_8_degrees_lie :
    ((theory_II_6_8_lie C K).ρ = AddMonoidHom.inl _ _ ∧
      (theory_II_6_8_lie C K).ι = AddMonoidHom.inr _ _) ∧
    (cohomotopy_II_6_8_lie C K).ρ = AddMonoidHom.inl _ _ ∧
      (cohomotopy_II_6_8_lie C K).ι = AddMonoidHom.inr _ _ :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **The groups of the homology theory**: for `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ` with continuous
representations `U₀`, `V₀` the group in the degree `(U₀ - V₀, m - n)` is isomorphic to
`ω₀ᴳ(S^U ∧ K; S^V ∧ X)`. -/
def theory_II_6_8_groups_lie {U₀ V₀ : ComplexRep G} (hU : U₀ ∈ continuous G)
    (hV : V₀ ∈ continuous G) (m n : ℕ) (X : C.FullSubcategory) :
    ((theory_II_6_8_lie C K).h (classOf hU - classOf hV, (m : ℤ) - n)).obj X ≃+
      stableGroup_II_6_lie (suspBase (U₀ × TrivialRep G m) K.smul_pt)
        (suspBase (V₀ × TrivialRep G n) X.obj.smul_pt) :=
  stableHomotopyTheoryOverEquiv K (⟨⟨U₀, m⟩, hU⟩, ⟨⟨V₀, n⟩, hV⟩) rfl X

/-- The isomorphisms `theory_II_6_8_groups_lie` are natural in `X`: the map of `f : X → Y`
corresponds to the map of `id ∧ f : S^V ∧ X → S^V ∧ Y`. -/
theorem theory_II_6_8_groups_lie_map {U₀ V₀ : ComplexRep G} (hU : U₀ ∈ continuous G)
    (hV : V₀ ∈ continuous G) (m n : ℕ) {X Y : C.FullSubcategory} (f : X ⟶ Y)
    (z : ((theory_II_6_8_lie C K).h (classOf hU - classOf hV, (m : ℤ) - n)).obj X) :
    theory_II_6_8_groups_lie K hU hV m n Y (((theory_II_6_8_lie C K).h _).map f z) =
      StableClassesOver.mapHom (.id G Smash.base)
        (repSmashMap X.obj.smul_pt Y.obj.smul_pt (V₀ × TrivialRep G n) (map f.hom))
          (theory_II_6_8_groups_lie K hU hV m n X z) :=
  stableHomotopyTheoryOverEquiv_map K (⟨⟨U₀, m⟩, hU⟩, ⟨⟨V₀, n⟩, hV⟩) rfl f z

/-- The degree of the pair `(U₀ ⊕ ℝᵐ, V₀ ⊕ ℝⁿ)` in homology is the negative of
`(V₀ - U₀, n - m)`. -/
theorem cohomotopy_II_6_8_degree_lie {U₀ V₀ : ComplexRep G} (hU : U₀ ∈ continuous G)
    (hV : V₀ ∈ continuous G) (m n : ℕ) :
    DegreePairOver.degree (𝒜 := continuous G) (⟨⟨U₀, m⟩, hU⟩, ⟨⟨V₀, n⟩, hV⟩) =
      -(classOf hV - classOf hU, (n : ℤ) - m) :=
  Prod.ext (neg_sub (classOf hV) (classOf hU)).symm (neg_sub (n : ℤ) m).symm

/-- **The groups of the cohomology theory**: for `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ` with continuous
representations `U₀`, `V₀` the group in the degree `(V₀ - U₀, n - m)` is isomorphic to
`ω₀ᴳ(S^U ∧ X; S^V ∧ Y)`. -/
def cohomotopy_II_6_8_groups_lie {U₀ V₀ : ComplexRep G} (hU : U₀ ∈ continuous G)
    (hV : V₀ ∈ continuous G) (m n : ℕ) (X : C.FullSubcategory) :
    ((cohomotopy_II_6_8_lie C K).h (classOf hV - classOf hU, (n : ℤ) - m)).obj (.op X) ≃+
      stableGroup_II_6_lie (suspBase (U₀ × TrivialRep G m) X.obj.smul_pt)
        (suspBase (V₀ × TrivialRep G n) K.smul_pt) :=
  stableCohomotopyTheoryOverEquiv K (⟨⟨U₀, m⟩, hU⟩, ⟨⟨V₀, n⟩, hV⟩)
    (cohomotopy_II_6_8_degree_lie hU hV m n) X

/-- The isomorphisms `cohomotopy_II_6_8_groups_lie` are natural in `X`: the map of `f : X → X'`
corresponds to the map of `id ∧ f : S^U ∧ X → S^U ∧ X'`. -/
theorem cohomotopy_II_6_8_groups_lie_map {U₀ V₀ : ComplexRep G} (hU : U₀ ∈ continuous G)
    (hV : V₀ ∈ continuous G) (m n : ℕ) {X X' : C.FullSubcategory} (f : X ⟶ X')
    (z : ((cohomotopy_II_6_8_lie C K).h (classOf hV - classOf hU, (n : ℤ) - m)).obj (.op X')) :
    cohomotopy_II_6_8_groups_lie K hU hV m n X (((cohomotopy_II_6_8_lie C K).h _).map f.op z) =
      StableClassesOver.mapHom
        (repSmashMap X.obj.smul_pt X'.obj.smul_pt (U₀ × TrivialRep G m) (map f.hom))
          (.id G Smash.base) (cohomotopy_II_6_8_groups_lie K hU hV m n X' z) :=
  stableCohomotopyTheoryOverEquiv_map K (⟨⟨U₀, m⟩, hU⟩, ⟨⟨V₀, n⟩, hV⟩)
    (cohomotopy_II_6_8_degree_lie hU hV m n) f z

/-- **The integral degrees of the homology theory**: the group in the degree `(0, n)` is
`ω_nᴳ(K; X)`, p. 140–141, naturally in `X`. -/
theorem theory_II_6_8_integral_lie (n : ℤ) : ∃ θ : ∀ X : C.FullSubcategory,
    gradedGroup_II_6_lie K.smul_pt X.obj.smul_pt n ≃+
      ((theory_II_6_8_lie C K).h ((theory_II_6_8_lie C K).ι n)).obj X,
    ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) z,
      θ Y (functoriality_II_6_lie (.id G K.pt) (map f.hom) n z) =
        ((theory_II_6_8_lie C K).h ((theory_II_6_8_lie C K).ι n)).map f (θ X z) :=
  ⟨stableHomotopyTheoryOverIntEquiv K n, stableHomotopyTheoryOverIntEquiv_map n⟩

/-- **The integral degrees of the cohomology theory**: the group in the degree `(0, n)` is
`ω_Gⁿ(X; Y) = ω_{-n}ᴳ(X; Y)`, p. 141, naturally in `X`. -/
theorem cohomotopy_II_6_8_integral_lie (n : ℤ) : ∃ θ : ∀ X : C.FullSubcategory,
    gradedGroup_II_6_lie X.obj.smul_pt K.smul_pt (-n) ≃+
      ((cohomotopy_II_6_8_lie C K).h ((cohomotopy_II_6_8_lie C K).ι n)).obj (.op X),
    ∀ {X X' : C.FullSubcategory} (f : X ⟶ X') z,
      θ X (functoriality_II_6_lie (map f.hom) (.id G K.pt) (-n) z) =
        ((cohomotopy_II_6_8_lie C K).h ((cohomotopy_II_6_8_lie C K).ι n)).map f.op (θ X' z) :=
  ⟨stableCohomotopyTheoryOverIntEquiv K n, stableCohomotopyTheoryOverIntEquiv_map n⟩

end StableHomotopy

/-! ### Additivity and the theory on pairs, p. 146 and p. 150 -/

section Pairs

/-- **Stable equivariant homotopy is additive in the variable `X`**, p. 146, for a topological group
`G`, in particular for a compact Lie group: for a compact space `K` the inclusions induce
isomorphisms `⨁ ω_aᴳ(K; X_j) ≅ ω_aᴳ(K; ⋁ X_j)`. -/
theorem additive_II_6_lie {G : Type u} [Group G] [TopologicalSpace G]
    (C : ObjectProperty (PointedGSpace.{u} G)) (K : PointedGSpace.{u} G) [CompactSpace K] :
    (theory_II_6_8_lie C K).IsAdditive :=
  isAdditive_stableHomotopyTheoryOver (continuous G) C K

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The stable homotopy groups as a homology theory on pairs**, p. 150: the theory
`ω_nᴳ(X, A) = ω_nᴳ(C(A⁺ → X⁺))`, `n ∈ ℤ`, on the pairs of `G`-spaces, for a compact group `G`, in
particular for a compact Lie group. -/
def stableHomology_II_7_lie : GHomologyTheory.{u} G := stableHomotopyPairs G

/-- The groups of the theory on pairs are the stable groups `ω_nᴳ(S⁰; C(A⁺ → X⁺))` of the mapping
cones, for the pointed `G`-space `S⁰` with two points and trivial action. -/
theorem stableHomology_II_7_lie_obj (n : ℤ) (P : GTopPair G) :
    ((stableHomology_II_7_lie G).h n).obj P =
      .of (gradedGroup_II_6_lie (pointedZeroSphere G).smul_pt P.coneSpace.smul_pt n) := rfl

/-- **The homology theory `ω_*ᴳ` on pairs is additive**, p. 150, for a compact group `G`, in
particular for a compact Lie group. -/
theorem isAdditive_stableHomology_II_7_lie : (stableHomology_II_7_lie G).IsAdditive :=
  isAdditive_stableHomotopyPairs G

variable {G}

/-- **The groups of a space**, p. 146 and p. 150: `ω_nᴳ(X⁺) ≅ ω_nᴳ(X, ∅)`, naturally in the
`G`-space `X`. -/
theorem stableHomology_II_7_space_lie (n : ℤ) :
    ∃ e : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
      gradedGroup_II_6_lie (pointedZeroSphere G).smul_pt
          (addBasepoint X : PointedGSpace.{u} G).smul_pt n ≃+
        ((stableHomology_II_7_lie G).h n).obj (ofSpace X),
      ∀ (X Y : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
        [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (f : EquivariantMap G X Y) x,
        e Y (functoriality_II_6_lie (.id G _) (map (plusHom f)) n x) =
          (stableHomology_II_7_lie G).map n (ofMap f) (e X x) :=
  ⟨fun X _ _ _ ↦ stablePairTheoryOverSpaceEquiv le_rfl _ n X, fun _ _ _ _ _ _ _ _ f x ↦
    (stableHomologyOver (continuous G) ⊤ (pointedZeroSphere G)).pairSpaceEquiv_naturality n f x⟩

/-- **The groups of a cofibration**, p. 146: if `A ⊆ X` is a closed `G`-cofibration, then
`ω_nᴳ(X, A) ≅ ω_nᴳ(X/A)`, naturally in the pair `(X, A)`. -/
theorem stableHomology_II_7_quotient_lie (n : ℤ) :
    ∃ e : ∀ P : GTopPair G, IsGCofibration G (P.sub : Set P.carrier) →
      (((stableHomology_II_7_lie G).h n).obj P ≃+
        gradedGroup_II_6_lie (pointedZeroSphere G).smul_pt P.quotSpace.smul_pt n),
      ∀ (P Q : GTopPair G) (hP hQ) (f : P ⟶ Q) z,
        e Q hQ ((stableHomology_II_7_lie G).map n f z) =
          functoriality_II_6_lie (.id G _) (map (quotSpaceMap f)) n (e P hP z) :=
  ⟨stablePairTheoryOverQuotEquiv le_rfl _ n, fun _ _ hP hQ f z ↦
    UnstableHomologyTheory.pairQuotEquiv_naturality
      (T := stableHomologyOver (continuous G) ⊤ (pointedZeroSphere G)) n f hP hQ z⟩

/-- **Proposition II.(7.1) for the stable groups**, p. 150, for a compact Lie group `G`: let `k` be
an additive homology theory on the pairs of `G`-spaces and `t : ω_*ᴳ → k` a natural transformation.
If `t[𝔉₁, 𝔉₂]` is a natural isomorphism for each pair of open adjacent families, then `t` is a
natural isomorphism. -/
theorem proposition_II_7_1_stable_lie [T2Space G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {k : GHomologyTheory.{u} G}
    (hk : k.IsAdditive) (t : GHomologyTheory.Hom (stableHomology_II_7_lie G) k)
    (ht : ∀ (F₁ F₂ : Set (Subgroup G)) (H : Subgroup G), IsIsotropyFamily F₁ →
      IsIsotropyFamily F₂ → IsOpenFamily F₁ → IsOpenFamily F₂ → IsAdjacentPair F₁ F₂ H →
        ∀ P, (t.familyTheory F₁ F₂).IsIsoOn P) (P : GTopPair G) : t.IsIsoOn P :=
  proposition_II_7_1 hG (isAdditive_stableHomology_II_7_lie G) hk t ht P

end Pairs

/-! ### Stable maps out of an induced space, p. 146 -/

section Induced

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} {X Y X' Y' : Type*}
  [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X]
  {x₀ : X} {hx₀ : ∀ h : H, h • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace X'] [MulAction H X'] [ContinuousConstSMul H X']
  {x₀' : X'} {hx₀' : ∀ h : H, h • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- **Restricted representations are cofinal**, p. 146, for a closed subgroup `H` of a compact Lie
group `G`: each continuous complex representation of `H` is a direct summand of the restriction to
`H` of a continuous representation of `G`. -/
theorem restricted_II_6_lie [T2Space G] (hH : IsClosed (H : Set G)) {U : ComplexRep H}
    (hU : U ∈ continuous H) : ∃ W ∈ continuous G, ∃ U' : ComplexRep H,
      Nonempty ((U'.prod U).Iso (W.res H.subtype)) :=
  isCofinalAlong_continuous hH U hU

/-- **The bijection before II(6.9)**, p. 146, for a compact group `G`, in particular for a compact
Lie group, and a continuous representation `V` of `G`: restriction to `H` followed by the map
induced by `i : S^V ∧ X → S^V ∧ (G₊ ∧_H X)`, `(v, x) ↦ (v, [e, x])`, is a bijection
`[S^V ∧ (G₊ ∧_H X), S^V ∧ Y]⁰_G → [S^V ∧ X, S^V ∧ Y]⁰_H`. -/
theorem display_II_6_9_unstable_lie [ContinuousSMul G Y] (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [ContinuousSMul G V] :
    Function.Bijective
      (InducedSpace.inducedRep (H := H) (x₀ := x₀) (hx₀ := hx₀) (hy₀ := hy₀) V) :=
  InducedSpace.bijective_inducedRep V

/-- **Display II(6.9)**, p. 146: the isomorphism `ω₀ᴳ(G₊ ∧_H X; Y) ≅ ω₀ᴴ(X; Y)` for a closed
subgroup `H` of a compact Lie group `G`, a pointed `H`-space `X` and a pointed `G`-space `Y`. -/
def display_II_6_9_lie [T2Space G] [ContinuousSMul G Y] (hH : IsClosed (H : Set G)) :
    stableGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ ≃+
      stableGroup_II_6_lie hx₀ (resFix H hy₀) :=
  StableClassesOver.inducedEquivOfIsClosed hH

/-- The isomorphism (6.9) is restriction to `H` followed by the map of `i(x) = [e, x]`. -/
theorem description_II_6_9_lie [T2Space G] [ContinuousSMul G Y] (hH : IsClosed (H : Set G))
    (z : stableGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (display_II_6_9_lie hH z : stableGroup_II_6_lie hx₀ (resFix H hy₀)) =
      StableClassesOver.mapHom (InducedSpace.unit x₀) (.id H y₀)
        (restriction_II_6_lie H.subtype continuous_subtype_val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (resFix H PointedInduced.smul_base) (resFix H hy₀) z) := rfl

/-- The isomorphism (6.9) is induced by the bijections of `display_II_6_9_unstable_lie`. -/
theorem description_II_6_9_unstable_lie [T2Space G] [ContinuousSMul G Y]
    (hH : IsClosed (H : Set G)) {V : ComplexRep G} (hV : V ∈ continuous G)
    (c : RepClasses (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ V) :
    (display_II_6_9_lie hH (stableClassOver hV c) : stableGroup_II_6_lie hx₀ (resFix H hy₀)) =
      stableClassOver (V := V.res H.subtype)
        (mem_comap.1 (continuous_le_comap H.subtype continuous_subtype_val hV))
          (InducedSpace.inducedRep V c) :=
  StableClassesOver.inducedHom_stableClassOver
    (continuous_le_comap H.subtype continuous_subtype_val) hV c

/-- **The isomorphism (6.9) is natural in both variables**: for a pointed `H`-map `α : X' → X` and a
pointed `G`-map `β : Y → Y'` it commutes with the homomorphisms which are induced by
`G₊ ∧_H α`, `[g, x] ↦ [g, α(x)]`, and `β`, and by `α` and `β`. -/
theorem naturality_II_6_9_lie [T2Space G] [ContinuousSMul G Y] [ContinuousSMul G Y']
    (hH : IsClosed (H : Set G)) (α : PointedEquivariantMap H X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    ∃ α' : PointedEquivariantMap G (PointedInduced (H := H) x₀') (PointedInduced (H := H) x₀)
        PointedInduced.base PointedInduced.base,
      (∀ (g : G) (x : X'), α'.1 (PointedInduced.mk g x) = PointedInduced.mk g (α.1 x)) ∧
      ∀ z : stableGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀,
        (display_II_6_9_lie hH (StableClassesOver.mapHom α' β z :
          stableGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀')) hy₀') :
            stableGroup_II_6_lie hx₀' (resFix H hy₀')) =
          StableClassesOver.mapHom α (β.res H)
            (display_II_6_9_lie hH z : stableGroup_II_6_lie hx₀ (resFix H hy₀)) :=
  ⟨InducedSpace.inducedMap α, InducedSpace.inducedMap_mk α,
    StableClassesOver.inducedHom_mapHom _ α β⟩

/-- **The graded form of II(6.9)**, p. 146: the isomorphisms `ω_nᴳ(G₊ ∧_H X; Y) ≅ ω_nᴴ(X; Y)`,
`n ∈ ℤ`, for a closed subgroup `H` of a compact Lie group `G`. -/
def display_II_6_9_graded_lie [T2Space G] [ContinuousSMul G Y] (hH : IsClosed (H : Set G)) (n : ℤ) :
    gradedGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n ≃+
      gradedGroup_II_6_lie hx₀ (resFix H hy₀) n :=
  GradedStableClassesOver.inducedEquivOfIsClosed hH n

/-- In the degree `0` the isomorphism is `display_II_6_9_lie`. -/
theorem display_II_6_9_graded_zero_lie [T2Space G] [ContinuousSMul G Y] (hH : IsClosed (H : Set G))
    (z : stableGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (display_II_6_9_graded_lie hH 0 z : gradedGroup_II_6_lie hx₀ (resFix H hy₀) 0) =
      (display_II_6_9_lie hH z : stableGroup_II_6_lie hx₀ (resFix H hy₀)) :=
  GradedStableClassesOver.inducedHom_zero _ z

/-- **The graded isomorphisms are natural in both variables.** -/
theorem naturality_II_6_9_graded_lie [T2Space G] [ContinuousSMul G Y] [ContinuousSMul G Y']
    (hH : IsClosed (H : Set G)) (α : PointedEquivariantMap H X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ)
    (z : gradedGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n) :
    (display_II_6_9_graded_lie hH n (functoriality_II_6_lie (InducedSpace.inducedMap α) β n z :
      gradedGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀')) hy₀' n) :
        gradedGroup_II_6_lie hx₀' (resFix H hy₀') n) =
      functoriality_II_6_lie α (β.res H) n
        (display_II_6_9_graded_lie hH n z : gradedGroup_II_6_lie hx₀ (resFix H hy₀) n) :=
  GradedStableClassesOver.inducedHom_mapHom _ α β n z

/-- **The comparison for finite groups**: for a finite discrete group `G` the isomorphism (6.9) is
the isomorphism `TomDieck.display_II_6_9`. -/
theorem comparison_II_6_9_lie [Finite G] [DiscreteTopology G] [ContinuousSMul G Y]
    (z : stableGroup_II_6_lie (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    comparison_II_6_lie (display_II_6_9_lie (isClosed_discrete _) z :
      stableGroup_II_6_lie hx₀ (resFix H hy₀)) = display_II_6_9 (comparison_II_6_lie z) :=
  StableClassesOver.discreteEquiv_inducedEquivOfIsClosed z

end Induced

/-! ### Exercise 9 of (8.13), p. 160 -/

section Modules

/-- **Exercise II(8.13), 9**, p. 160, first sentence, for a topological group `G`, in particular for
a compact Lie group: the group `ω₀ᴳ(X; Y)` is a module over the ring `ω₀ᴳ`. The product of the class
of `f : S^V → S^V` and the class of `F : S^V ∧ X → S^V ∧ Y` is represented by `(f ∧ id) ∘ F`, and
the maps induced by pointed `G`-maps are linear. -/
theorem exercise_II_8_13_9_lie {G : Type v} [Group G] [TopologicalSpace G] :
    ∃ M : ∀ X Y : PointedGSpace.{u} G, Module (StableStemOver (continuous G))
        (stableGroup_II_6_lie X.smul_pt Y.smul_pt),
      (∀ (X Y : PointedGSpace.{u} G) (V : ComplexRep G) (hV : V ∈ continuous G)
        (f : SphereSelfMap G V) (c : RepClasses X.smul_pt Y.smul_pt V),
          (M X Y).smul (stemClassOver hV f) (stableClassOver hV c) =
            stableClassOver hV (sphereActLeft f c)) ∧
      ∀ {X Y X' Y' : PointedGSpace.{u} G} (α : X' ⟶ X) (β : Y ⟶ Y') s
        (z : stableGroup_II_6_lie X.smul_pt Y.smul_pt),
          StableClassesOver.mapHom (map α) (map β) ((M X Y).smul s z) =
            (M X' Y').smul s (StableClassesOver.mapHom (map α) (map β) z) :=
  ⟨fun X Y ↦ StableClassesOver.stemModuleOver (continuous G) X.smul_pt Y.smul_pt,
    fun _ _ _ hV f c ↦ StableClassesOver.stemHom_comp_stableClassOver hV f c,
    fun α β s z ↦ StableClassesOver.mapHom_stemHom_comp (map α) (map β) s z⟩

section Stem

variable {G : Type v} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsActionStable (continuous G) C) {A : Type t} [AddCommGroup A]

/-- **Exercise II(8.13), 9**, p. 160, second sentence, for homology and a topological group `G`, in
particular for a compact Lie group: the groups `h_a(X)` of a stable equivariant homology theory are
modules over the ring `ω₀ᴳ`. The class of `f : S^V → S^V` acts by
`x ↦ (σ^V)⁻¹ (f ∧ id)_* σ^V(x)`. The induced maps and the suspension maps `σ^V` are linear. -/
theorem exercise_II_8_13_9_homology_lie (T : definition_II_6_8_lie.{u, v, w} C A) :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory),
        Module (StableStemOver (continuous G)) ((T.h a).obj X),
      (∀ a X (V : ComplexRep G) (hV : V ∈ continuous G) (f : SphereSelfMap G V) x,
        T.σRep V hV a X (hC.suspension.obj hV X).property ((M a X).smul (stemClassOver hV f) x) =
          (T.h _).map (smashSpaceHom f X (hC.suspension.obj hV X).property)
            (T.σRep V hV a X (hC.suspension.obj hV X).property x)) ∧
      (∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) s x,
        (T.h a).map f ((M a X).smul s x) = (M a Y).smul s ((T.h a).map f x)) ∧
      ∀ a X (V : ComplexRep G) (hV : V ∈ continuous G) s x,
        T.σRep V hV a X (hC.suspension.obj hV X).property ((M a X).smul s x) =
          (M _ _).smul s (T.σRep V hV a X (hC.suspension.obj hV X).property x) :=
  ⟨T.stemModule hC, fun a X _ hV f x ↦ T.stem_smul_stemClassOver hC a X hV f x,
    fun a _ _ f s x ↦ T.map_stem_smul hC a f s x, fun a X _ hV s x ↦ T.σRep_stem_smul hC a hV X s x⟩

/-- **Exercise II(8.13), 9**, p. 160, second sentence, for cohomology and a topological group `G`,
in particular for a compact Lie group: the groups `h^a(X)` of a stable equivariant cohomology theory
are modules over the ring `ω₀ᴳ`. The class of `f : S^V → S^V` acts by
`x ↦ (σ^V)⁻¹ (f ∧ id)^* σ^V(x)`. The induced maps and the suspension maps `σ^V` are linear. -/
theorem exercise_II_8_13_9_cohomology_lie (T : definition_II_6_8_cohomology_lie.{u, v, w} C A) :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory),
        Module (StableStemOver (continuous G)) ((T.h a).obj (.op X)),
      (∀ a X (V : ComplexRep G) (hV : V ∈ continuous G) (f : SphereSelfMap G V) x,
        T.σRep V hV a X (hC.suspension.obj hV X).property ((M a X).smul (stemClassOver hV f) x) =
          (T.h _).map (smashSpaceHom f X (hC.suspension.obj hV X).property).op
            (T.σRep V hV a X (hC.suspension.obj hV X).property x)) ∧
      (∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) s y,
        (T.h a).map f.op ((M a Y).smul s y) = (M a X).smul s ((T.h a).map f.op y)) ∧
      ∀ a X (V : ComplexRep G) (hV : V ∈ continuous G) s x,
        T.σRep V hV a X (hC.suspension.obj hV X).property ((M a X).smul s x) =
          (M _ _).smul s (T.σRep V hV a X (hC.suspension.obj hV X).property x) :=
  ⟨T.stemModule hC, fun a X _ hV f x ↦ T.stem_smul_stemClassOver hC a X hV f x,
    fun a _ _ f s y ↦ T.map_stem_smul hC a f s y, fun a X _ hV s x ↦ T.σRep_stem_smul hC a hV X s x⟩

/-- **Exercise II(8.13), 9**, p. 160, the suspension maps `σ_a : h_a(X) → h_{a+1}(S¹ ∧ X)` and
`σ^a : h^a(X) → h^{a+1}(S¹ ∧ X)`: they are linear for the module structures over `ω₀ᴳ` of
`exercise_II_8_13_9_homology_lie` and `exercise_II_8_13_9_cohomology_lie`, if the class `C` is
closed under the suspension with `S¹`. -/
theorem suspension_II_8_13_9_lie
    (hC' : ∀ X, C X → C ((suspension (TrivialRep G 1)).obj X)) (a : A) (X : C.FullSubcategory)
    (s : StableStemOver (continuous G)) :
    (∀ (T : definition_II_6_8_lie.{u, v, w} C A) x,
      T.σ a X (hC' _ X.property) ((T.stemModule hC a X).smul s x) =
        (T.stemModule hC _ _).smul s (T.σ a X (hC' _ X.property) x)) ∧
    ∀ (T : definition_II_6_8_cohomology_lie.{u, v, w} C A) x,
      T.σ a X (hC' _ X.property) ((T.stemModule hC a X).smul s x) =
        (T.stemModule hC _ _).smul s (T.σ a X (hC' _ X.property) x) :=
  ⟨fun T x ↦ T.σ_stem_smul hC hC' a X s x, fun T x ↦ T.σ_stem_smul hC hC' a X s x⟩

end Stem

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsActionStable (continuous G) C)
  {A : Type t} [AddCommGroup A]

/-- **Exercise II(8.13), 9**, p. 160, second sentence, for homology and a compact Lie group `G`: the
groups `h_a(X)` of a stable equivariant homology theory are modules over the Burnside ring `A(G)`.
The class `[Z]` of a compact `G`-ENR `Z` acts as the class of its index map `f : S^V → S^V`, by
`x ↦ (σ^V)⁻¹ (f ∧ id)_* σ^V(x)`. The induced maps and the maps `σ^V` are linear. -/
theorem exercise_II_8_13_9_burnside_homology_lie (T : definition_II_6_8_lie.{u, 0, w} C A) :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory), Module (LieBurnsideRing G) ((T.h a).obj X),
      (∀ a X (Z : CompactGENR G) (V : ComplexRep G) (hV : V ∈ continuous G)
        (f : SphereSelfMap G V), stemClassOver hV f = stemIndexLie Z.isGENR → ∀ x,
          T.σRep V hV a X (hC.suspension.obj hV X).property
              ((M a X).smul (LieBurnsideRing.ofGENR Z) x) =
            (T.h _).map (smashSpaceHom f X (hC.suspension.obj hV X).property)
              (T.σRep V hV a X (hC.suspension.obj hV X).property x)) ∧
      (∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) b x,
        (T.h a).map f ((M a X).smul b x) = (M a Y).smul b ((T.h a).map f x)) ∧
      ∀ a X (V : ComplexRep G) (hV : V ∈ continuous G) b x,
        T.σRep V hV a X (hC.suspension.obj hV X).property ((M a X).smul b x) =
          (M _ _).smul b (T.σRep V hV a X (hC.suspension.obj hV X).property x) :=
  ⟨T.burnsideModule hC, fun a X Z V hV f h x ↦ by
      refine (congrArg _ (T.ofGENR_smul hC a X Z x)).trans ?_
      rw [← h]
      exact T.stem_smul_stemClassOver hC a X hV f x,
    fun a _ _ f b x ↦ T.map_burnside_smul hC a f b x,
    fun a X _ hV b x ↦ T.σRep_burnside_smul hC a hV X b x⟩

/-- **Exercise II(8.13), 9**, p. 160, second sentence, for cohomology and a compact Lie group `G`:
the groups `h^a(X)` of a stable equivariant cohomology theory are modules over the Burnside ring
`A(G)`. The class `[Z]` of a compact `G`-ENR `Z` acts as the class of its index map `f : S^V → S^V`,
by `x ↦ (σ^V)⁻¹ (f ∧ id)^* σ^V(x)`. The induced maps and the maps `σ^V` are linear. -/
theorem exercise_II_8_13_9_burnside_cohomology_lie
    (T : definition_II_6_8_cohomology_lie.{u, 0, w} C A) :
    ∃ M : ∀ (a : A) (X : C.FullSubcategory), Module (LieBurnsideRing G) ((T.h a).obj (.op X)),
      (∀ a X (Z : CompactGENR G) (V : ComplexRep G) (hV : V ∈ continuous G)
        (f : SphereSelfMap G V), stemClassOver hV f = stemIndexLie Z.isGENR → ∀ x,
          T.σRep V hV a X (hC.suspension.obj hV X).property
              ((M a X).smul (LieBurnsideRing.ofGENR Z) x) =
            (T.h _).map (smashSpaceHom f X (hC.suspension.obj hV X).property).op
              (T.σRep V hV a X (hC.suspension.obj hV X).property x)) ∧
      (∀ a {X Y : C.FullSubcategory} (f : X ⟶ Y) b y,
        (T.h a).map f.op ((M a Y).smul b y) = (M a X).smul b ((T.h a).map f.op y)) ∧
      ∀ a X (V : ComplexRep G) (hV : V ∈ continuous G) b x,
        T.σRep V hV a X (hC.suspension.obj hV X).property ((M a X).smul b x) =
          (M _ _).smul b (T.σRep V hV a X (hC.suspension.obj hV X).property x) :=
  ⟨T.burnsideModule hC, fun a X Z V hV f h x ↦ by
      refine (congrArg _ (T.ofGENR_smul hC a X Z x)).trans ?_
      rw [← h]
      exact T.stem_smul_stemClassOver hC a X hV f x,
    fun a _ _ f b y ↦ T.map_burnside_smul hC a f b y,
    fun a X _ hV b x ↦ T.σRep_burnside_smul hC a hV X b x⟩

end Burnside

end Modules

end TomDieck
