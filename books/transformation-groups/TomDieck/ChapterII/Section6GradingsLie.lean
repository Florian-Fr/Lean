module

public import TomDieck.ChapterII.Section6Gradings
public import TomDieck.ChapterII.Section6TheoriesLie
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.CohomotopyGradings
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.FiniteComparison
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.PushGradings

/-!
# tom Dieck, Chapter II, Section 6: the gradings over `RO(G)` and `ℤ` for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 145.

Let `G` be a compact Lie group and let `h` be a theory of (6.8) which is graded over `R(G) × ℤ`. As
in `TomDieck.ChapterII.Section6TheoriesLie` the stable groups are formed over the continuous complex
representations, and `R(G)` is written `(continuous G).RepGroup`. The group `RO(G)` is the
Grothendieck group `contRepRing ℝ G` of the continuous real representations. The names are the names
of the statements for finite groups in `TomDieck.ChapterII.Section6Gradings`,
`TomDieck.ChapterII.Section6IntegerGrading` and `TomDieck.ChapterII.Section9StableCohomology`, with
the ending `_lie`.

* `display_II_6_cohomotopy_graded_commutative_lie`: the graded ring of the stable maps of spheres is
  commutative up to the sign `(-1)^{mn}` for elements of the degrees `(a, m)` and `(b, n)`.
* `display_II_6_gradings_units_lie`: for `k` in the kernel of the homomorphism `R(G) × ℤ → RO(G)`
  there are central units `u(k)` of this ring which have the degree `k` and depend multiplicatively
  on `k`. They come from the isomorphisms of real representations.
* `theory_II_6_8_gradingRO_lie`, `theory_II_6_8_gradingInt_lie` and the forms for cohomology: the
  theories graded over `RO(G)` and `ℤ` whose group in the degree `b` is the sum of the groups in the
  degrees over `b`.
* `theory_II_6_8_singleGradingRO_lie`, `theory_II_6_8_cohomology_singleGradingRO_lie`: the theory
  graded over `RO(G)` whose groups are single groups of `h`.
* `theory_II_6_8_gradings_condition_lie`: a necessary condition for a change of the grading.
* `theory_II_6_8_integerGrading_lie`, `theory_II_6_8_singleGradingInt_lie` and the forms for
  cohomology: a theory graded over `ℤ` whose groups are single groups of `h` exists if and only if
  `h` has a system of Thom isomorphisms (`definition_II_6_ThomSystem_lie`).
* `example_II_6_8_integerGrading_cohomotopy_lie`: stable equivariant cohomotopy has such a system
  only for `G = 1`.

The statements about units and single groups over `RO(G)` use only that `G` is a compact topological
group, and the statements about families, Thom systems and the necessary condition hold for each
topological group. The Lie group structure is used in the example, where `G` has a continuous
representation `V ≠ 0` without fixed vectors `v ≠ 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace TopComb.AdmissibleReps

universe u v w t

namespace TomDieck

/-! ### The graded ring of the stable maps of spheres -/

section Units

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The graded commutativity of the stable cohomotopy of a point**, p. 145, for a topological
group `G`, in particular for a compact Lie group: `x y = (-1)^{mn} y x` for a stable class `x` of
maps `S^{U ⊕ m} → S^{V ⊕ m'}` and a stable class `y` of maps `S^{U' ⊕ n} → S^{V' ⊕ n'}`, with the
exponent `(m + m')(n + n')`. -/
theorem display_II_6_cohomotopy_graded_commutative_lie (P Q : DegreePairOver (continuous G))
    (x : CohomotopyRingOver.Maps P) (y : CohomotopyRingOver.Maps Q) :
    CohomotopyRingOver.ofPair P x * CohomotopyRingOver.ofPair Q y =
      ((-1 : ℤ) ^ ((P.1.n + P.2.n) * (Q.1.n + Q.2.n))) •
        (CohomotopyRingOver.ofPair Q y * CohomotopyRingOver.ofPair P x) :=
  CohomotopyRingOver.ofPair_mul_comm P Q x y

variable (G) in
/-- **The units over the kernel of `R(G) × ℤ → RO(G)`**, p. 145, for a compact group: there is a
homomorphism `u` from the kernel to the units of the graded ring of the stable maps of spheres such
that `u(k)` has the degree `k` and is central. -/
theorem display_II_6_gradings_units_lie [IsTopologicalGroup G] [CompactSpace G] :
    ∃ u : Multiplicative (contGradingToReal G).ker →* (CohomotopyRingOver (continuous G))ˣ, ∀ k,
      (∃ z, (u k : CohomotopyRingOver (continuous G)) =
        CohomotopyRingOver.ofDegree (k.toAdd : (continuous G).RepGroup × ℤ) z) ∧
      ∀ r, Commute (u k : CohomotopyRingOver (continuous G)) r :=
  let Υ := CohomotopyRingOver.contRealUnitHom G
  ⟨Υ.toHom, fun k ↦ ⟨(Υ.isEvenUnit k).exists_eq,
    CohomotopyRingOver.commute_of_sign_eq (Υ.isEvenUnit k).sign_eq⟩⟩

end Units

/-! ### The gradings over `RO(G)` and over `ℤ` -/

section Gradings

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- **The homomorphisms from `R(G) × ℤ` to `RO(G)` and to `ℤ`**, p. 145. The first one maps a
continuous complex representation to the underlying real representation and `1 ∈ ℤ` to the trivial
representation `ℝ`; the second one is given by `V ↦ dim_ℝ V` and the identity of `ℤ`, and it is the
composition of the first one with the dimension `RO(G) → ℤ`. -/
theorem display_II_6_gradings_lie (G : Type u) [Group G] [TopologicalSpace G] :
    (∀ (V : ComplexRep G) (hV : V ∈ continuous G) [ContinuousSMul G V],
        contGradingToReal G (classOf hV, 0) = contRealClass G V) ∧
      (∀ n : ℤ, contGradingToReal G (0, n) = n • contRealClass G (TrivialRep G 1)) ∧
      (∀ (V : ComplexRep G) (hV : V ∈ continuous G),
        intGrading (continuous G) (classOf hV, 0) = Module.finrank ℝ V) ∧
      (∀ n : ℤ, intGrading (continuous G) (0, n) = n) ∧
      ∀ a, contRealDimension G (contGradingToReal G a) = intGrading (continuous G) a :=
  ⟨fun V hV _ ↦ (contGradingToReal_fst _).trans (contRealification_classOf hV),
    contGradingToReal_snd, fun V hV ↦ by
    rw [intGrading_classOf, finrank_real_of_complex, Nat.cast_mul, Nat.cast_ofNat],
    intGrading_int, contRealDimension_contGradingToReal⟩

/-- **The group `RO(G)` of a compact group**: two continuous real representations have the same
class in `RO(G)` if and only if they are isomorphic. -/
theorem display_II_6_RO_lie [IsTopologicalGroup G] [CompactSpace G]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] [ContinuousSMul G W] :
    contRealClass G V = contRealClass G W ↔
      ∃ e : V ≃ₗ[ℝ] W, ∀ (g : G) v, e (g • v) = g • e v :=
  ⟨exists_iso_of_contRealClass_eq, fun ⟨e, he⟩ ↦ contRealClass_congr e he⟩

/-- **The comparison for finite groups**: for a finite group `G` the homomorphisms to `RO(G)` and
`ℤ` are the homomorphisms of `TomDieck.display_II_6_gradings`, restricted along the injective maps
from the groups of the continuous representations to the representation rings. For the discrete
topology these maps are bijective. -/
theorem display_II_6_gradings_finite_lie (G : Type u) [Group G] [TopologicalSpace G] [Finite G] :
    (∀ (x : (continuous G).RepGroup) (n : ℤ),
        gradingToReal G ((continuous G).toRepRing x, n) =
          contRepRingToRepRing ℝ G (contGradingToReal G (x, n)) ∧
        gradingToInt G ((continuous G).toRepRing x, n) = intGrading (continuous G) (x, n)) ∧
      Function.Injective (continuous G).toRepRing ∧
      (DiscreteTopology G → Function.Bijective (contRepRingToRepRing ℝ G)) :=
  ⟨fun x n ↦ ⟨gradingToReal_toRepRing x n, gradingToInt_toRepRing x n⟩, injective_toRepRing,
    fun _ ↦ contRepRingToRepRing_bijective ℝ G⟩

variable {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **The homology theory with the grading over `RO(G)`** which belongs to a theory with the grading
over `R(G) × ℤ`, p. 145. The group in the degree `b` is the direct sum of the groups in the degrees
over `b`. -/
def theory_II_6_8_gradingRO_lie
    (T : definition_II_6_8_lie.{u, v, max w 1 v} C ((continuous G).RepGroup × ℤ)) :
    definition_II_6_8_lie.{u, v, max w 1 v} C (contRepRing ℝ G) :=
  T.pushGrading (contGradingToReal G)

/-- **The homology theory with the grading over `ℤ`** and the augmentation `V ↦ dim_ℝ V`, p. 145.
The group in the degree `n` is the direct sum of the groups in the degrees over `n`. -/
def theory_II_6_8_gradingInt_lie
    (T : definition_II_6_8_lie.{u, v, max w 1 v} C ((continuous G).RepGroup × ℤ)) :
    definition_II_6_8_lie.{u, v, max w 1 v} C ℤ :=
  T.pushGrading (intGrading (continuous G))

/-- **The cohomology theory with the grading over `RO(G)`**, p. 145. -/
def theory_II_6_8_cohomology_gradingRO_lie
    (T : definition_II_6_8_cohomology_lie.{u, v, max w 1 v} C ((continuous G).RepGroup × ℤ)) :
    definition_II_6_8_cohomology_lie.{u, v, max w 1 v} C (contRepRing ℝ G) :=
  T.pushGrading (contGradingToReal G)

/-- **The cohomology theory with the grading over `ℤ`** and the augmentation `V ↦ dim_ℝ V`,
p. 145. -/
def theory_II_6_8_cohomology_gradingInt_lie
    (T : definition_II_6_8_cohomology_lie.{u, v, max w 1 v} C ((continuous G).RepGroup × ℤ)) :
    definition_II_6_8_cohomology_lie.{u, v, max w 1 v} C ℤ :=
  T.pushGrading (intGrading (continuous G))

end Gradings

variable {G : Type u} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}

/-! ### A necessary condition -/

section Condition

variable {A : Type t} [AddCommGroup A] {V W : ComplexRep G}

/-- **A necessary condition for a grading**, p. 145, homology: if the continuous representations `V`
and `W` have the same image in the group of degrees, then there are isomorphisms
`h_a(S^V ∧ X) ≅ h_a(S^W ∧ X)`, natural in `X`. For the grading over `ℤ` with the augmentation this
concerns all `V` and `W` of the same dimension. -/
theorem theory_II_6_8_gradings_condition_lie (T : definition_II_6_8_lie.{u, u, w} C A)
    (hC : IsSuspensionStableOver (continuous G) C) (hV : V ∈ continuous G) (hW : W ∈ continuous G)
    (h : T.ρ (classOf hV) = T.ρ (classOf hW)) (a : A) :
    ∃ θ : ∀ X : C.FullSubcategory, (T.h a).obj (hC.repObj hV X) ≃+ (T.h a).obj (hC.repObj hW X),
      ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) z,
        θ Y ((T.h a).map (hC.map hV f) z) =
          (T.h a).map (hC.map hW f) (θ X z) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + T.ρ (classOf hV) :=
    ⟨a - T.ρ (classOf hV), (sub_add_cancel _ _).symm⟩
  exact ⟨fun X ↦ (T.compareSpheres hV hW h b X _ _).addCommGroupIsoToAddEquiv, fun f z ↦
    ConcreteCategory.congr_hom (T.compareSpheres_naturality hV hW h b f
      (hC.repObj hV _).property (hC.repObj hW _).property (hC.repObj hV _).property
        (hC.repObj hW _).property) z⟩

/-- **A necessary condition for a grading**, p. 145, cohomology; see
`theory_II_6_8_gradings_condition_lie`. -/
theorem theory_II_6_8_cohomology_gradings_condition_lie
    (T : definition_II_6_8_cohomology_lie.{u, u, w} C A)
    (hC : IsSuspensionStableOver (continuous G) C) (hV : V ∈ continuous G) (hW : W ∈ continuous G)
    (h : T.ρ (classOf hV) = T.ρ (classOf hW)) (a : A) :
    ∃ θ : ∀ X : C.FullSubcategory,
        (T.h a).obj (.op (hC.repObj hV X)) ≃+ (T.h a).obj (.op (hC.repObj hW X)),
      ∀ {X Y : C.FullSubcategory} (f : X ⟶ Y) z,
        θ X ((T.h a).map (hC.map hV f).op z) =
          (T.h a).map (hC.map hW f).op (θ Y z) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + T.ρ (classOf hV) :=
    ⟨a - T.ρ (classOf hV), (sub_add_cancel _ _).symm⟩
  exact ⟨fun X ↦ (T.compareSpheres hV hW h b X _ _).addCommGroupIsoToAddEquiv, fun f z ↦
    ConcreteCategory.congr_hom (T.compareSpheres_naturality hV hW h b f
      (hC.repObj hV _).property (hC.repObj hW _).property (hC.repObj hV _).property
        (hC.repObj hW _).property) z⟩

end Condition

/-! ### Theories graded over `RO(G)` with single groups -/

section SingleGroups

variable [IsTopologicalGroup G] [CompactSpace G] [C.IsClosedUnderIsomorphisms]

/-- **Theories graded over `RO(G)` with single groups**, p. 145, homology, for a compact group, in
particular for a compact Lie group: a homology theory `h` which is graded over `R(G) × ℤ` determines
a theory `h'` which is graded over `RO(G)`. The homomorphisms of `h'` are the map `R(G) → RO(G)`
which forgets the complex structure and the map `ℤ → RO(G)` which sends `1` to the trivial
one-dimensional representation. Each group `h'_c(X)` is a group `h_{s(c)}(X)` of the given theory,
and for the map `π : R(G) × ℤ → RO(G)` there are natural isomorphisms `h_a(X) ≅ h'_{π(a)}(X)` which
are compatible with all suspension isomorphisms. -/
theorem theory_II_6_8_singleGradingRO_lie (hC : IsGradedActionStable (continuous G) C)
    (T : definition_II_6_8_lie.{u, u, w} C ((continuous G).RepGroup × ℤ))
    (hρ : T.ρ = .inl _ _) (hι : T.ι = .inr _ _) :
    ∃ (T' : definition_II_6_8_lie.{u, u, w} C (contRepRing ℝ G))
      (s : contRepRing ℝ G → (continuous G).RepGroup × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (contGradingToReal G a)),
      T'.ρ = contRealification G ∧ (∀ n, T'.ι n = n • contRealClass G (TrivialRep G 1)) ∧
      (∀ c, T'.h c = T.h (s c)) ∧
      (∀ a X hX (h : contGradingToReal G (a + T.ι 1) = contGradingToReal G a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (contGradingToReal G a) X hX) ∧
      ∀ (V : ComplexRep G) (hV : V ∈ continuous G) a X hX
        (h : contGradingToReal G (a + T.ρ (classOf hV)) =
          contGradingToReal G a + T'.ρ (classOf hV)),
        T.σRep V hV a X hX ≫ (θ (a + T.ρ (classOf hV))).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V hV (contGradingToReal G a) X hX := by
  have hT : T.degreeHom = .id _ := by
    rw [TopComb.StableHomologyTheoryOver.degreeHom, hρ, hι]
    exact AddMonoidHom.coprod_inl_inr
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap (contGradingToReal G)
  let Θ := T.contRealTransitions hC hT
  let Φ := Θ.comparison s hs hs'
  refine ⟨Θ.pushforward s hs, s, Φ.θ, ?_, fun n ↦ ?_, fun _ ↦ rfl, Φ.σ_comm, Φ.σRep_comm⟩
  · refine Φ.ρ_eq.trans (AddMonoidHom.ext fun x ↦ ?_)
    rw [hρ]
    exact contGradingToReal_fst x
  · refine (DFunLike.congr_fun Φ.ι_eq n).trans ?_
    rw [hι]
    exact contGradingToReal_snd n

/-- **Theories graded over `RO(G)` with single groups**, p. 145, cohomology, for a compact group, in
particular for a compact Lie group: a cohomology theory `h` which is graded over `R(G) × ℤ`
determines a theory `h'` which is graded over `RO(G)`. The homomorphisms of `h'` are the map
`R(G) → RO(G)` which forgets the complex structure and the map `ℤ → RO(G)` which sends `1` to the
trivial one-dimensional representation. Each group `h'^c(X)` is a group `h^{s(c)}(X)` of the given
theory, and for the map `π : R(G) × ℤ → RO(G)` there are natural isomorphisms
`h^a(X) ≅ h'^{π(a)}(X)` which are compatible with all suspension isomorphisms. -/
theorem theory_II_6_8_cohomology_singleGradingRO_lie (hC : IsGradedActionStable (continuous G) C)
    (T : definition_II_6_8_cohomology_lie.{u, u, w} C ((continuous G).RepGroup × ℤ))
    (hρ : T.ρ = .inl _ _) (hι : T.ι = .inr _ _) :
    ∃ (T' : definition_II_6_8_cohomology_lie.{u, u, w} C (contRepRing ℝ G))
      (s : contRepRing ℝ G → (continuous G).RepGroup × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (contGradingToReal G a)),
      T'.ρ = contRealification G ∧ (∀ n, T'.ι n = n • contRealClass G (TrivialRep G 1)) ∧
      (∀ c, T'.h c = T.h (s c)) ∧
      (∀ a X hX (h : contGradingToReal G (a + T.ι 1) = contGradingToReal G a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (contGradingToReal G a) X hX) ∧
      ∀ (V : ComplexRep G) (hV : V ∈ continuous G) a X hX
        (h : contGradingToReal G (a + T.ρ (classOf hV)) =
          contGradingToReal G a + T'.ρ (classOf hV)),
        T.σRep V hV a X hX ≫ (θ (a + T.ρ (classOf hV))).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V hV (contGradingToReal G a) X hX := by
  have hT : T.degreeHom = .id _ := by
    rw [TopComb.StableCohomologyTheoryOver.degreeHom, hρ, hι]
    exact AddMonoidHom.coprod_inl_inr
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap (contGradingToReal G)
  let Θ := T.contRealTransitions hC hT
  let Φ := Θ.comparison s hs hs'
  refine ⟨Θ.pushforward s hs, s, Φ.θ, ?_, fun n ↦ ?_, fun _ ↦ rfl, Φ.σ_comm, Φ.σRep_comm⟩
  · refine Φ.ρ_eq.trans (AddMonoidHom.ext fun x ↦ ?_)
    rw [hρ]
    exact contGradingToReal_fst x
  · refine (DFunLike.congr_fun Φ.ι_eq n).trans ?_
    rw [hι]
    exact contGradingToReal_snd n

/-- **Stable cohomotopy graded over `RO(G)`**, p. 145, for a compact group: the theory
`ω_G^*(-; Y)` satisfies the hypotheses of `theory_II_6_8_cohomology_singleGradingRO_lie`. In
particular the groups `ω_Gᵃ(X; Y)` and `ω_Gᵇ(X; Y)` are naturally isomorphic if `a` and `b` have the
same image in `RO(G)`. -/
theorem display_II_6_cohomotopy_singleGradingRO_lie (hC : IsGradedActionStable (continuous G) C)
    (Y : PointedGSpace.{u} G) {a b : (continuous G).RepGroup × ℤ}
    (h : contGradingToReal G a = contGradingToReal G b) :
    Nonempty ((cohomotopy_II_6_8_lie C Y).h a ≅ (cohomotopy_II_6_8_lie C Y).h b) := by
  obtain ⟨T', -, θ, -⟩ :=
    theory_II_6_8_cohomology_singleGradingRO_lie hC (cohomotopy_II_6_8_lie C Y) rfl rfl
  exact ⟨θ a ≪≫ eqToIso (congrArg T'.h h) ≪≫ (θ b).symm⟩

end SingleGroups

/-! ### Theories graded over `ℤ` with single groups -/

/-- **The augmentation** `(V, n) ↦ dim_ℝ V + n` from `R(G) × ℤ` to `ℤ`, p. 145. -/
theorem display_II_6_augmentation_lie {V : ComplexRep G} (hV : V ∈ continuous G) (n : ℤ) :
    intGrading (continuous G) (classOf hV, 0) = 2 * Module.finrank ℂ V ∧
      intGrading (continuous G) (0, n) = n :=
  ⟨intGrading_classOf hV, intGrading_int n⟩

/-- **Systems of Thom isomorphisms**, homology: natural isomorphisms `h_a → h_{a + V - 2|V|}`,
`|V| = dim_ℂ V`, for the continuous complex representations `V`, multiplicative with respect to
direct sums and compatible with the suspension isomorphisms. -/
abbrev definition_II_6_ThomSystem_homology_lie
    (T : definition_II_6_8_lie.{u, u, w} C ((continuous G).RepGroup × ℤ)) := T.ThomSystem

/-- **Systems of Thom isomorphisms**, cohomology: natural isomorphisms `h^a → h^{a + V - 2|V|}`,
`|V| = dim_ℂ V`, for the continuous complex representations `V`, multiplicative with respect to
direct sums and compatible with the suspension isomorphisms. -/
abbrev definition_II_6_ThomSystem_lie
    (T : definition_II_6_8_cohomology_lie.{u, u, w} C ((continuous G).RepGroup × ℤ)) :=
  T.ThomSystem

/-- **The existence of a theory graded over `ℤ`**, p. 145, homology: there is a theory `h'` graded
over `ℤ` with natural isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)` which are compatible with the
suspension isomorphisms if and only if `h` has a system of Thom isomorphisms. -/
theorem theory_II_6_8_integerGrading_lie
    (T : definition_II_6_8_lie.{u, u, w} C ((continuous G).RepGroup × ℤ)) :
    (∃ T' : definition_II_6_8_lie.{u, u, w} C ℤ,
        Nonempty (T.Comparison T' (intGrading (continuous G)))) ↔
      Nonempty (definition_II_6_ThomSystem_homology_lie T) :=
  StableHomologyTheoryOver.exists_integerGrading_iff

/-- **The existence of a theory graded over `ℤ`**, p. 145, cohomology: there is a theory `h'` graded
over `ℤ` with natural isomorphisms `h^a(X) ≅ h'^{dim(a)}(X)` which are compatible with the
suspension isomorphisms if and only if `h` has a system of Thom isomorphisms. -/
theorem theory_II_6_8_cohomology_integerGrading_lie
    (T : definition_II_6_8_cohomology_lie.{u, u, w} C ((continuous G).RepGroup × ℤ)) :
    (∃ T' : definition_II_6_8_cohomology_lie.{u, u, w} C ℤ,
        Nonempty (T.Comparison T' (intGrading (continuous G)))) ↔
      Nonempty (definition_II_6_ThomSystem_lie T) :=
  StableCohomologyTheoryOver.exists_integerGrading_iff

/-- **Theories graded over `ℤ` with single groups**, p. 145, homology: a homology theory `h` which
is graded over `R(G) × ℤ` and has a system of Thom isomorphisms determines a theory `h'` which is
graded over `ℤ`. The homomorphisms of `h'` are the augmentation `V ↦ dim_ℝ V` and the identity of
`ℤ`. Each group `h'_n(X)` is a group `h_{s(n)}(X)` of the given theory, and there are natural
isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)`, `dim(V, n) = dim_ℝ V + n`, which are compatible with all
suspension isomorphisms. -/
theorem theory_II_6_8_singleGradingInt_lie
    (T : definition_II_6_8_lie.{u, u, w} C ((continuous G).RepGroup × ℤ))
    (hρ : T.ρ = .inl _ _) (hι : T.ι = .inr _ _) (Θ : definition_II_6_ThomSystem_homology_lie T) :
    ∃ (T' : definition_II_6_8_lie.{u, u, w} C ℤ) (s : ℤ → (continuous G).RepGroup × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (intGrading (continuous G) a)),
      (∀ (V : ComplexRep G) (hV : V ∈ continuous G),
        T'.ρ (classOf hV) = 2 * Module.finrank ℂ V) ∧ T'.ι = .id ℤ ∧
      (∀ n, T'.h n = T.h (s n)) ∧
      (∀ a X hX (h : intGrading (continuous G) (a + T.ι 1) = intGrading (continuous G) a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (intGrading (continuous G) a) X hX) ∧
      ∀ (V : ComplexRep G) (hV : V ∈ continuous G) a X hX
        (h : intGrading (continuous G) (a + T.ρ (classOf hV)) =
          intGrading (continuous G) a + T'.ρ (classOf hV)),
        T.σRep V hV a X hX ≫ (θ (a + T.ρ (classOf hV))).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V hV (intGrading (continuous G) a) X hX := by
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap (intGrading (continuous G))
  let Φ := Θ.transitions.comparison s hs hs'
  refine ⟨Θ.transitions.pushforward s hs, s, Φ.θ, fun V hV ↦ ?_, ?_, fun _ ↦ rfl, Φ.σ_comm,
    Φ.σRep_comm⟩
  · refine (DFunLike.congr_fun Φ.ρ_eq (classOf hV)).trans ?_
    rw [hρ]
    exact intGrading_classOf hV
  · refine Φ.ι_eq.trans (AddMonoidHom.ext fun n ↦ ?_)
    rw [hι]
    exact intGrading_int n

/-- **Theories graded over `ℤ` with single groups**, p. 145, cohomology: a cohomology theory `h`
which is graded over `R(G) × ℤ` and has a system of Thom isomorphisms determines a theory `h'` which
is graded over `ℤ`. The homomorphisms of `h'` are the augmentation `V ↦ dim_ℝ V` and the identity of
`ℤ`. Each group `h'^n(X)` is a group `h^{s(n)}(X)` of the given theory, and there are natural
isomorphisms `h^a(X) ≅ h'^{dim(a)}(X)`, `dim(V, n) = dim_ℝ V + n`, which are compatible with all
suspension isomorphisms. -/
theorem theory_II_6_8_cohomology_singleGradingInt_lie
    (T : definition_II_6_8_cohomology_lie.{u, u, w} C ((continuous G).RepGroup × ℤ))
    (hρ : T.ρ = .inl _ _) (hι : T.ι = .inr _ _) (Θ : definition_II_6_ThomSystem_lie T) :
    ∃ (T' : definition_II_6_8_cohomology_lie.{u, u, w} C ℤ) (s : ℤ → (continuous G).RepGroup × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (intGrading (continuous G) a)),
      (∀ (V : ComplexRep G) (hV : V ∈ continuous G),
        T'.ρ (classOf hV) = 2 * Module.finrank ℂ V) ∧ T'.ι = .id ℤ ∧
      (∀ n, T'.h n = T.h (s n)) ∧
      (∀ a X hX (h : intGrading (continuous G) (a + T.ι 1) = intGrading (continuous G) a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (intGrading (continuous G) a) X hX) ∧
      ∀ (V : ComplexRep G) (hV : V ∈ continuous G) a X hX
        (h : intGrading (continuous G) (a + T.ρ (classOf hV)) =
          intGrading (continuous G) a + T'.ρ (classOf hV)),
        T.σRep V hV a X hX ≫ (θ (a + T.ρ (classOf hV))).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V hV (intGrading (continuous G) a) X hX := by
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap (intGrading (continuous G))
  let Φ := Θ.transitions.comparison s hs hs'
  refine ⟨Θ.transitions.pushforward s hs, s, Φ.θ, fun V hV ↦ ?_, ?_, fun _ ↦ rfl, Φ.σ_comm,
    Φ.σRep_comm⟩
  · refine (DFunLike.congr_fun Φ.ρ_eq (classOf hV)).trans ?_
    rw [hρ]
    exact intGrading_classOf hV
  · refine Φ.ι_eq.trans (AddMonoidHom.ext fun n ↦ ?_)
    rw [hι]
    exact intGrading_int n

/-! ### The example of stable cohomotopy -/

section Example

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Degrees of the same dimension in stable cohomotopy**, for a compact Lie group: for a
continuous complex representation `V ≠ 0` without fixed vectors `v ≠ 0` the degrees `(V, 0)` and
`(0, 2|V|)` have the same image in `ℤ`, the group `ω_G^{(V, 0)}(S⁰)` is not zero, and the group
`ω_G^{(0, 2|V|)}(S⁰)` is zero. -/
theorem example_II_6_8_integerGrading_degrees_lie
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hS : C (pointedZeroSphere G))
    {V : ComplexRep G} (hVc : V ∈ continuous G) (hV0 : 0 < Module.finrank ℂ V)
    (hV : ∀ v : V, (∀ g : G, g • v = v) → v = 0) :
    intGrading (continuous G) (classOf hVc, 0) =
        intGrading (continuous G) (0, ((2 * Module.finrank ℂ V : ℕ) : ℤ)) ∧
      Nontrivial (((cohomotopy_II_6_8_lie C (pointedZeroSphere G)).h (classOf hVc, 0)).obj
        (.op ⟨_, hS⟩)) ∧
      ∀ z : ((cohomotopy_II_6_8_lie C (pointedZeroSphere G)).h
        (0, ((2 * Module.finrank ℂ V : ℕ) : ℤ))).obj (.op ⟨_, hS⟩), z = 0 :=
  ⟨by rw [intGrading_classOf, intGrading_int, Nat.cast_mul, Nat.cast_ofNat],
    nontrivial_stableCohomotopyOver hS hVc hV, stableCohomotopyOver_eq_zero hG hS _ (by omega)⟩

/-- **Representations without fixed vectors**: a compact Lie group `G ≠ 1` has a continuous complex
representation which satisfies the hypotheses of `example_II_6_8_integerGrading_degrees_lie`. -/
theorem example_II_6_8_integerGrading_representation_lie [Nontrivial G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ V : ComplexRep G, V ∈ continuous G ∧ 0 < Module.finrank ℂ V ∧
      ∀ v : V, (∀ g : G, g • v = v) → v = 0 :=
  exists_continuousRep_without_fixed hG

/-- **Stable equivariant cohomotopy and the grading over `ℤ`**, for a compact Lie group: there is a
theory graded over `ℤ` with natural isomorphisms `ω_Gᵃ(X) ≅ h'^{dim(a)}(X)` which are compatible
with the suspension isomorphisms if and only if `G` is the trivial group. -/
theorem example_II_6_8_integerGrading_cohomotopy_lie [C.IsClosedUnderIsomorphisms]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hC : IsGradedActionStable (continuous G) C) (hS : C (pointedZeroSphere G)) :
    (∃ T' : definition_II_6_8_cohomology_lie.{u, u, u} C ℤ,
      Nonempty ((cohomotopy_II_6_8_lie C (pointedZeroSphere G)).Comparison T'
        (intGrading (continuous G)))) ↔ Subsingleton G :=
  exists_integerGrading_stableCohomotopyOver_iff hG hC hS

end Example

end TomDieck
