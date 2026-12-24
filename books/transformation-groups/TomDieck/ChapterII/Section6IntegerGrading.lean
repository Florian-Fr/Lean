module

public import TomDieck.ChapterII.Section6Gradings
public import TopComb.KTheory.EquivariantMapDegrees.CohomotopyIntegerGrading
public import TopComb.KTheory.EquivariantMapDegrees.IntegerGradedK

/-!
# tom Dieck, Chapter II, Section 6: theories graded over `ℤ`

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 145: "Another
candidate is `A = ℤ` and `R(G) → ℤ` is the augmentation `V ↦ dim_ℝ V`." The group `G` is finite.

Let `h` be a theory which is graded over `R(G) × ℤ`. The following statements describe when its
groups are the groups of a theory graded over `ℤ`, with natural isomorphisms
`h_a(X) ≅ h'_{dim(a)}(X)` which are compatible with all suspension isomorphisms.

* `definition_II_6_ThomSystem`, `definition_II_6_ThomSystem_homology`: the additional structure on
  `h`, natural isomorphisms `h_a → h_{a + V - 2|V|}`, `|V| = dim_ℂ V`, which depend only on the
  isomorphism class of `V`, are multiplicative in `V` and commute with the suspension isomorphisms;
* `theory_II_6_8_integerGrading`, `theory_II_6_8_cohomology_integerGrading`: this structure is
  necessary and sufficient;
* `theory_II_6_8_singleGradingInt`, `theory_II_6_8_cohomology_singleGradingInt`: the properties of
  the theory graded over `ℤ`; each of its groups is a single group of `h`;
* `example_II_6_8_integerGrading_K`: equivariant K-theory has the structure;
* `example_II_6_8_integerGrading_cohomotopy`: stable equivariant cohomotopy has it only for `G = 1`.
  For `G ≠ 1` and a representation `V ≠ 0` without fixed vectors `v ≠ 0` the group
  `ω_G^V(S⁰)` contains the Euler class of `V`, which is not zero, and `ω_G^{2|V|}(S⁰) = 0`
  (`example_II_6_8_integerGrading_degrees`).

In contrast to the grading over `RO(G)` the additional structure is thus not automatic. The theories
which are graded over `ℤ` and have several groups of `h` as summands of one group are treated in
`theory_II_6_8_gradingInt` and `theory_II_6_8_cohomology_gradingInt`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb TopComb.PointedGSpace

universe u w

namespace TomDieck

variable {G : Type u} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}

/-- **The augmentation** `(V, n) ↦ dim_ℝ V + n` from `R(G) × ℤ` to `ℤ`, p. 145. -/
theorem display_II_6_augmentation (V : ComplexRep G) (n : ℤ) :
    gradingToInt G (V.repClass, 0) = 2 * Module.finrank ℂ V ∧ gradingToInt G (0, n) = n :=
  ⟨gradingToInt_repClass V, gradingToInt_int n⟩

/-- **Systems of Thom isomorphisms**, homology: natural isomorphisms `h_a → h_{a + V - 2|V|}` for
the complex representations `V`, multiplicative with respect to direct sums and compatible with the
suspension isomorphisms. -/
abbrev definition_II_6_ThomSystem_homology
    (T : definition_II_6_8.{u, u, w} C (repRing ℂ G × ℤ)) := T.ThomSystem

/-- **Systems of Thom isomorphisms**, cohomology: natural isomorphisms `h^a → h^{a + V - 2|V|}` for
the complex representations `V`, multiplicative with respect to direct sums and compatible with the
suspension isomorphisms. -/
abbrev definition_II_6_ThomSystem
    (T : StableCohomologyTheory.{u, u, w} C (repRing ℂ G × ℤ)) := T.ThomSystem

/-- **The existence of a theory graded over `ℤ`**, p. 145, homology: there is a theory `h'` graded
over `ℤ` with natural isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)` which are compatible with the
suspension isomorphisms if and only if `h` has a system of Thom isomorphisms. -/
theorem theory_II_6_8_integerGrading (T : definition_II_6_8.{u, u, w} C (repRing ℂ G × ℤ)) :
    (∃ T' : definition_II_6_8.{u, u, w} C ℤ, Nonempty (T.Comparison T' (gradingToInt G))) ↔
      Nonempty (definition_II_6_ThomSystem_homology T) :=
  StableHomologyTheory.exists_integerGrading_iff

/-- **The existence of a theory graded over `ℤ`**, p. 145, cohomology: there is a theory `h'` graded
over `ℤ` with natural isomorphisms `h^a(X) ≅ h'^{dim(a)}(X)` which are compatible with the
suspension isomorphisms if and only if `h` has a system of Thom isomorphisms. -/
theorem theory_II_6_8_cohomology_integerGrading
    (T : StableCohomologyTheory.{u, u, w} C (repRing ℂ G × ℤ)) :
    (∃ T' : StableCohomologyTheory.{u, u, w} C ℤ, Nonempty (T.Comparison T' (gradingToInt G))) ↔
      Nonempty (definition_II_6_ThomSystem T) :=
  StableCohomologyTheory.exists_integerGrading_iff

/-- **Theories graded over `ℤ` with single groups**, p. 145, homology: a homology theory `h` which
is graded over `R(G) × ℤ` and has a system of Thom isomorphisms determines a theory `h'` which is
graded over `ℤ`. The homomorphisms of `h'` are the augmentation `V ↦ dim_ℝ V` and the identity of
`ℤ`. Each group `h'_n(X)` is a group `h_{s(n)}(X)` of the given theory, and there are natural
isomorphisms `h_a(X) ≅ h'_{dim(a)}(X)`, `dim(V, n) = dim_ℝ V + n`, which are compatible with all
suspension isomorphisms. -/
theorem theory_II_6_8_singleGradingInt
    (T : definition_II_6_8.{u, u, w} C (repRing ℂ G × ℤ)) (hρ : T.ρ = .inl _ _)
    (hι : T.ι = .inr _ _)
    (Θ : definition_II_6_ThomSystem_homology T) :
    ∃ (T' : definition_II_6_8.{u, u, w} C ℤ) (s : ℤ → repRing ℂ G × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (gradingToInt G a)),
      (∀ V : ComplexRep G, T'.ρ V.repClass = 2 * Module.finrank ℂ V) ∧ T'.ι = .id ℤ ∧
      (∀ n, T'.h n = T.h (s n)) ∧
      (∀ a X hX (h : gradingToInt G (a + T.ι 1) = gradingToInt G a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (gradingToInt G a) X hX) ∧
      ∀ (V : ComplexRep G) a X hX
        (h : gradingToInt G (a + T.ρ V.repClass) = gradingToInt G a + T'.ρ V.repClass),
        T.σRep V a X hX ≫ (θ (a + T.ρ V.repClass)).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V (gradingToInt G a) X hX := by
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap (gradingToInt G)
  let Φ := Θ.transitions.comparison s hs hs'
  refine ⟨Θ.transitions.pushforward s hs, s, Φ.θ, fun V ↦ ?_, ?_, fun _ ↦ rfl, Φ.σ_comm,
    Φ.σRep_comm⟩
  · change gradingToInt G (T.ρ V.repClass) = _
    rw [hρ]
    exact gradingToInt_repClass V
  · refine AddMonoidHom.ext fun n ↦ ?_
    change gradingToInt G (T.ι n) = n
    rw [hι]
    exact gradingToInt_int n

/-- **Theories graded over `ℤ` with single groups**, p. 145, cohomology: a cohomology theory `h`
which is graded over `R(G) × ℤ` and has a system of Thom isomorphisms determines a theory `h'` which
is graded over `ℤ`. The homomorphisms of `h'` are the augmentation `V ↦ dim_ℝ V` and the identity of
`ℤ`. Each group `h'^n(X)` is a group `h^{s(n)}(X)` of the given theory, and there are natural
isomorphisms `h^a(X) ≅ h'^{dim(a)}(X)`, `dim(V, n) = dim_ℝ V + n`, which are compatible with all
suspension isomorphisms. -/
theorem theory_II_6_8_cohomology_singleGradingInt
    (T : StableCohomologyTheory.{u, u, w} C (repRing ℂ G × ℤ)) (hρ : T.ρ = .inl _ _)
    (hι : T.ι = .inr _ _)
    (Θ : definition_II_6_ThomSystem T) :
    ∃ (T' : StableCohomologyTheory.{u, u, w} C ℤ) (s : ℤ → repRing ℂ G × ℤ)
      (θ : ∀ a, T.h a ≅ T'.h (gradingToInt G a)),
      (∀ V : ComplexRep G, T'.ρ V.repClass = 2 * Module.finrank ℂ V) ∧ T'.ι = .id ℤ ∧
      (∀ n, T'.h n = T.h (s n)) ∧
      (∀ a X hX (h : gradingToInt G (a + T.ι 1) = gradingToInt G a + T'.ι 1),
        T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σ (gradingToInt G a) X hX) ∧
      ∀ (V : ComplexRep G) a X hX
        (h : gradingToInt G (a + T.ρ V.repClass) = gradingToInt G a + T'.ρ V.repClass),
        T.σRep V a X hX ≫ (θ (a + T.ρ V.repClass)).hom.app _ ≫
            (eqToHom (congrArg T'.h h)).app _ =
          (θ a).hom.app _ ≫ T'.σRep V (gradingToInt G a) X hX := by
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap (gradingToInt G)
  let Φ := Θ.transitions.comparison s hs hs'
  refine ⟨Θ.transitions.pushforward s hs, s, Φ.θ, fun V ↦ ?_, ?_, fun _ ↦ rfl, Φ.σ_comm,
    Φ.σRep_comm⟩
  · change gradingToInt G (T.ρ V.repClass) = _
    rw [hρ]
    exact gradingToInt_repClass V
  · refine AddMonoidHom.ext fun n ↦ ?_
    change gradingToInt G (T.ι n) = n
    rw [hι]
    exact gradingToInt_int n

/-! ### Examples -/

variable [TopologicalSpace G] [DiscreteTopology G] [C.IsClosedUnderIsomorphisms]

/-- **Equivariant K-theory** of a class of pointed compact Hausdorff `G`-spaces, with the degrees in
`R(G) × ℤ`, has a system of Thom isomorphisms, and hence there is a theory graded over `ℤ` with the
same groups. -/
theorem example_II_6_8_integerGrading_K (hC : ∀ X, C X → IsCompactT2 X)
    (hC' : IsTransferStable C) :
    Nonempty (definition_II_6_ThomSystem (EquivariantStable.stableK C hC)) ∧
      ∃ T' : StableCohomologyTheory.{u, u, max 1 u} C ℤ,
        Nonempty ((EquivariantStable.stableK C hC).Comparison T' (gradingToInt G)) :=
  ⟨⟨EquivariantStable.stableKThomSystem C hC hC'⟩,
    EquivariantStable.exists_integerGrading_stableK C hC hC'⟩

omit [C.IsClosedUnderIsomorphisms] in
/-- **Degrees of the same dimension in stable cohomotopy**: for a complex representation `V ≠ 0`
without fixed vectors `v ≠ 0` the degrees `(V, 0)` and `(0, 2|V|)` have the same image in `ℤ`, the
group `ω_G^{(V, 0)}(S⁰)` is not zero, and the group `ω_G^{(0, 2|V|)}(S⁰)` is zero. -/
theorem example_II_6_8_integerGrading_degrees (hS : C (pointedZeroSphere G)) (V : ComplexRep G)
    (hV0 : 0 < Module.finrank ℂ V) (hV : ∀ v : V, (∀ g : G, g • v = v) → v = 0) :
    gradingToInt G (V.repClass, 0) = gradingToInt G (0, ((2 * Module.finrank ℂ V : ℕ) : ℤ)) ∧
      Nontrivial (((stableCohomotopy C).h (V.repClass, 0)).obj (.op ⟨_, hS⟩)) ∧
      ∀ z : ((stableCohomotopy C).h (0, ((2 * Module.finrank ℂ V : ℕ) : ℤ))).obj (.op ⟨_, hS⟩),
        z = 0 :=
  ⟨by rw [gradingToInt_repClass, gradingToInt_int, Nat.cast_mul, Nat.cast_ofNat],
    nontrivial_stableCohomotopy hS V hV, stableCohomotopy_eq_zero hS _ (by omega)⟩

/-- **Stable equivariant cohomotopy and the grading over `ℤ`**: there is a theory graded over `ℤ`
with natural isomorphisms `ω_Gᵃ(X) ≅ h'^{dim(a)}(X)` which are compatible with the suspension
isomorphisms if and only if `G` is the trivial group. -/
theorem example_II_6_8_integerGrading_cohomotopy (hC : IsTransferStable C)
    (hS : C (pointedZeroSphere G)) :
    (∃ T' : StableCohomologyTheory.{u, u, u} C ℤ,
      Nonempty ((stableCohomotopy C).Comparison T' (gradingToInt G))) ↔ Subsingleton G :=
  exists_integerGrading_stableCohomotopy_iff hC hS

end TomDieck
