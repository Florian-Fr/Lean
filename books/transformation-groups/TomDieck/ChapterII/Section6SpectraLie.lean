module

public import TomDieck.ChapterII.Section6LieStable
public import TomDieck.ChapterII.Section6Spectra
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.AdditivityOver
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.CofinalSpectra
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.SphereSpectrumOver

/-!
# tom Dieck, Chapter II, Section 6: spectra for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 141–146.

For a compact Lie group `G` a spectrum (6.2) consists of pointed `G`-spaces `E(V)`, one for each
continuous complex `G`-module `V`, with structure maps. This module contains the definition (6.2),
the groups `χ_nᴳ(X; Y)` of a spectrum `χ`, the exact sequences (6.3), the suspension isomorphisms
(6.4)–(6.6), Remark (i) of p. 143 on spectra for a class of representations, the homology and
cohomology theories of a spectrum, its relative groups and additivity, p. 146, and the
identification of the groups of the spectrum of spheres with the stable homotopy groups
`ω_nᴳ(X; Y)`.

The statements hold for each topological group `G`, except (6.4) and Remark (i), for which `G` is
compact, and the description of the direct limit by a sequence, for which `G` is a compact
topological group with an atlas of charts, as a compact Lie group is. The statements for an abstract
group, without a condition of continuity, are in `TomDieck.ChapterII.Section6Spectra`; for finite
groups the two versions agree, see `comparison_II_6_spectrum_lie`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb TopComb.AdmissibleReps TopComb.HomotopySpectrum

namespace TomDieck

universe v u u₁ u₂

variable {G : Type v} [Group G] [TopologicalSpace G]

/-! ### Spectra, p. 141 -/

/-- **Definition II(6.2)**, p. 141, for a topological group `G`, in particular for a compact Lie
group: a spectrum consists of pointed `G`-spaces `E(V)`, one for each continuous complex `G`-module
`V`, of pointed `G`-maps `φ_{W,V} : S^U ∧ E(V) → E(W)` for `U ⊕ V ≅ W` and of pointed `G`-homotopy
equivalences `h(W, V) : E(V) → E(W)` for `V ≅ W`, with the axioms (i)–(iii). -/
abbrev definition_II_6_2_lie (G : Type v) [Group G] [TopologicalSpace G] :=
  IndexedSpectrumOver.{v, u} (continuous G)

/-- A spectrum with spaces `F(V)` for all complex representations `V` of the abstract group `G`
gives a spectrum for the continuous representations. -/
abbrev restriction_II_6_2_lie (F : definition_II_6_2.{v, u} G) : definition_II_6_2_lie.{v, u} G :=
  F.over (continuous G)

/-- **The groups** `χ_nᴳ(X; Y)`, `n ∈ ℤ`, p. 142, of a spectrum `χ = E` for a topological group `G`.
For `n = 0` the group is the direct limit of the sets `[S^V ∧ X, E(V) ∧ Y]⁰_G` over the continuous
complex representations `V`; it is the group of `S^n ∧ X` and `Y` for `n > 0` and the group of `X`
and `S^{-n} ∧ Y` for `n < 0`. -/
abbrev spectrumGroup_II_6_lie (E : definition_II_6_2_lie.{v, u} G) (X : PointedGSpace.{u₁} G)
    (Y : PointedGSpace.{u₂} G) (n : ℤ) : Type (max v u₁ u u₂) :=
  E.bifunctor.Graded X Y n

variable {E : definition_II_6_2_lie.{v, u} G} {X X' X'' : PointedGSpace.{u₁} G}
  {Y Y' Y'' : PointedGSpace.{u₂} G}

/-- **The direct limit** `χ₀ᴳ(X; Y)`, p. 142: each element is represented by a class in
`[S^V ∧ X, E(V) ∧ Y]⁰_G`, `V` a continuous representation; the maps `b_{W,V}` do not change the
represented element; and two classes represent the same element if and only if they become equal
under maps `b_{W,V}` and `b_{W,V'}`, `W` a continuous representation. -/
theorem spectrumGroup_II_6_limit_lie :
    (∀ z : spectrumGroup_II_6_lie E X Y 0, ∃ (V : ComplexRep G) (hV : V ∈ continuous G)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V hV).smash Y)),
        E.rep hV c = z) ∧
    (∀ {U V W : ComplexRep G} (hV : V ∈ continuous G) (hW : W ∈ continuous G)
      (e : (U.prod V).Iso W)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V hV).smash Y)),
        E.rep hW (E.bond hV hW e c) = E.rep hV c) ∧
    ∀ {V V' : ComplexRep G} (hV : V ∈ continuous G) (hV' : V' ∈ continuous G)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V hV).smash Y))
      (d : PointedGSpace.HoMap (PointedGSpace.susp V' X) ((E.space V' hV').smash Y)),
        E.rep hV c = E.rep hV' d ↔
          ∃ (U U' W : ComplexRep G) (hW : W ∈ continuous G) (e : (U.prod V).Iso W)
            (e' : (U'.prod V').Iso W), E.bond hV hW e c = E.bond hV' hW e' d :=
  ⟨fun z ↦ IndexedSpectrumOver.rep_induction (p := fun z ↦ ∃ (V : ComplexRep G)
      (hV : V ∈ continuous G) (c : PointedGSpace.HoMap (PointedGSpace.susp V X)
        ((E.space V hV).smash Y)), E.rep hV c = z) (fun V hV c ↦ ⟨V, hV, c, rfl⟩) z,
    fun hV hW e c ↦ IndexedSpectrumOver.rep_bond hV hW e c,
    fun _ _ _ _ ↦ IndexedSpectrumOver.rep_eq_rep_iff⟩

/-- **The abelian group** `χ₀ᴳ(X; Y)`, p. 142: the map from the abelian group
`[S^{ℂ ⊕ V} ∧ X, E(ℂ ⊕ V) ∧ Y]⁰_G` to `χ₀ᴳ(X; Y)` is a homomorphism for each continuous
representation `V`, and each two elements of `χ₀ᴳ(X; Y)` are in the image of such a map. -/
theorem spectrumGroup_II_6_add_lie :
    (∀ {V : ComplexRep G} (hV : (ComplexRep.line G).prod V ∈ continuous G)
      (c d : PointedGSpace.HoMap (PointedGSpace.susp ((ComplexRep.line G).prod V) X)
        ((E.space _ hV).smash Y)),
        (E.rep hV (c + d) : E.Classes X Y) = E.rep hV c + E.rep hV d) ∧
    ∀ z w : E.Classes X Y, ∃ (V : ComplexRep G)
      (hV : (ComplexRep.line G).prod V ∈ continuous G)
      (c d : PointedGSpace.HoMap (PointedGSpace.susp ((ComplexRep.line G).prod V) X)
        ((E.space _ hV).smash Y)), E.rep hV c = z ∧ E.rep hV d = w :=
  ⟨fun hV c d ↦ IndexedSpectrumOver.rep_add hV c d, IndexedSpectrumOver.exists_rep_eq₂⟩

/-- **The direct limit over a directed set**, p. 140 and 142, for a compact Lie group `G`: there are
continuous representations `V_0, V_1, …` with `V_{i+1} ≅ V_i ⊕ W_i`, such that for each spectrum `E`
the elements of `χ₀ᴳ(X; Y)` are represented over the `V_i`, and two elements of
`[S^{V_i} ∧ X, E(V_i) ∧ Y]⁰_G` which represent the same element become equal in some
`[S^{V_j} ∧ X, E(V_j) ∧ Y]⁰_G`. Of the Lie group only the charts are used. -/
theorem spectrumGroup_II_6_sequence_lie [IsTopologicalGroup G] [CompactSpace G] (M : Type*)
    [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace M G] :
    ∃ (V W : ℕ → ComplexRep G) (hV : ∀ i, V i ∈ continuous G),
      (∀ i, Nonempty (((V i).prod (W i)).Iso (V (i + 1)))) ∧
      ∀ (E : definition_II_6_2_lie.{v, u} G) (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G),
        (∀ z : E.Classes X Y, ∃ (i : ℕ) (c : PointedGSpace.HoMap (PointedGSpace.susp (V i) X)
          ((E.space (V i) (hV i)).smash Y)), E.rep (hV i) c = z) ∧
        ∀ (i : ℕ) (c d : PointedGSpace.HoMap (PointedGSpace.susp (V i) X)
          ((E.space (V i) (hV i)).smash Y)), E.rep (hV i) c = E.rep (hV i) d →
            ∃ (j : ℕ) (U : ComplexRep G) (e : (U.prod (V i)).Iso (V j)),
              E.bond (hV i) (hV j) e c = E.bond (hV i) (hV j) e d := by
  obtain ⟨s⟩ := nonempty_cofinalSequence_of_chartedSpace G M
  exact ⟨s.V, s.W, s.mem_class, fun i ↦ ⟨⟨s.iso i, s.iso_smul i⟩⟩, fun E X Y ↦
    ⟨IndexedSpectrumOver.exists_cofinal_rep_eq s,
      fun _ _ _ ↦ IndexedSpectrumOver.exists_cofinal_bond_eq s⟩⟩

/-- **Functoriality**, p. 142: pointed `G`-maps `α : X' → X` and `β : Y → Y'` induce a homomorphism
`χ_nᴳ(X; Y) → χ_nᴳ(X'; Y')`, which depends only on their homotopy classes. -/
def spectrumGroup_II_6_map_lie (α : PointedGSpace.HoMap X' X) (β : PointedGSpace.HoMap Y Y')
    (n : ℤ) : spectrumGroup_II_6_lie E X Y n →+ spectrumGroup_II_6_lie E X' Y' n :=
  E.bifunctor.gradedMap α β n

/-- The homomorphisms of `spectrumGroup_II_6_map_lie` form a functor; for `n = 0` they are given on
representatives by composition with `S^V ∧ α` and `E(V) ∧ β`. -/
theorem spectrumGroup_II_6_map_comp_lie :
    (∀ (n : ℤ) (z : spectrumGroup_II_6_lie E X Y n),
      spectrumGroup_II_6_map_lie (.id X) (.id Y) n z = z) ∧
    (∀ (α : PointedGSpace.HoMap X' X) (α' : PointedGSpace.HoMap X'' X')
      (β : PointedGSpace.HoMap Y Y') (β' : PointedGSpace.HoMap Y' Y'') (n : ℤ)
      (z : spectrumGroup_II_6_lie E X Y n),
        spectrumGroup_II_6_map_lie α' β' n (spectrumGroup_II_6_map_lie α β n z) =
          spectrumGroup_II_6_map_lie (α.comp α') (β'.comp β) n z) ∧
    ∀ (α : PointedGSpace.HoMap X' X) (β : PointedGSpace.HoMap Y Y') {V : ComplexRep G}
      (hV : V ∈ continuous G)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V hV).smash Y)),
        spectrumGroup_II_6_map_lie (E := E) α β 0 (E.rep hV c) =
          E.rep hV ((PointedGSpace.hoRight (E.space V hV) β).comp
            (c.comp (PointedGSpace.hoRight (PointedGSpace.repSphere G V) α))) :=
  ⟨E.bifunctor.gradedMap_id, E.bifunctor.gradedMap_gradedMap,
    fun α β _ hV c ↦ IndexedSpectrumOver.mapHomOver_rep α β hV c⟩

/-! ### Exactness and suspension, p. 142–143 -/

/-- **Proposition II(6.3)**, p. 142, for each spectrum `χ = E` over the continuous representations
of `G`: for each pointed `G`-map `f : X → Y`, each pointed `G`-space `A` and each integer `n` the
sequences `χ_nᴳ(A; X) → χ_nᴳ(A; Y) → χ_nᴳ(A; C(f))` and
`χ_nᴳ(C(f); A) → χ_nᴳ(Y; A) → χ_nᴳ(X; A)` are exact. -/
theorem proposition_II_6_3_spectrum_lie (E : definition_II_6_2_lie.{v, u} G) (n : ℤ) :
    (∀ (A : PointedGSpace.{u₁} G) {X Y : PointedGSpace.{u₂} G} (f : X ⟶ Y), Function.Exact
      (spectrumGroup_II_6_map_lie (.id A) (.of (PointedGSpace.map f)) n :
        spectrumGroup_II_6_lie E A X n →+ _)
      (spectrumGroup_II_6_map_lie (.id A) (.of (PointedGSpace.map (PointedGSpace.coneIncl f))) n :
        spectrumGroup_II_6_lie E A Y n →+ spectrumGroup_II_6_lie E A (PointedGSpace.cone f) n)) ∧
    ∀ (A : PointedGSpace.{u₂} G) {X Y : PointedGSpace.{u₁} G} (f : X ⟶ Y), Function.Exact
      (spectrumGroup_II_6_map_lie (.of (PointedGSpace.map (PointedGSpace.coneIncl f))) (.id A) n :
        spectrumGroup_II_6_lie E (PointedGSpace.cone f) A n →+ _)
      (spectrumGroup_II_6_map_lie (.of (PointedGSpace.map f)) (.id A) n :
        spectrumGroup_II_6_lie E Y A n →+ spectrumGroup_II_6_lie E X A n) :=
  ⟨fun A _ _ f ↦ E.bifunctor.graded_exact_right A f n,
    fun A _ _ f ↦ E.bifunctor.graded_exact_left A f n⟩

/-- **Proposition II(6.4)**, p. 143, for compact groups, in particular for compact Lie groups: for
each spectrum and each continuous real representation `A` the suspension map
`σ_A : χ₀ᴳ(X; Y) → χ₀ᴳ(S^A ∧ X; S^A ∧ Y)` is an isomorphism. -/
theorem proposition_II_6_4_spectrum_lie [CompactSpace G] (A : Type) [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A]
    [ContinuousSMul G A] :
    Function.Bijective (suspendOver A : E.Classes X Y →+
      E.Classes (PointedGSpace.susp A X) (PointedGSpace.susp A Y)) :=
  bijective_suspendOver_continuous A

/-- The homomorphism `σ_A` of (6.4), p. 143: it is natural, and the class of
`c : S^V ∧ X → E(V) ∧ Y` is sent to the class of the composite of `S^A ∧ c` with the maps which
interchange factors. -/
theorem description_II_6_4_spectrum_lie (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] :
    (∀ {V : ComplexRep G} (hV : V ∈ continuous G)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V hV).smash Y)),
      suspendOver A (E.rep hV c) = E.rep hV
        ((PointedGSpace.exchHo (PointedGSpace.repSphere G A) (E.space V hV) Y).comp
          ((PointedGSpace.hoRight (PointedGSpace.repSphere G A) c).comp
            (PointedGSpace.exchHo (PointedGSpace.repSphere G V) (PointedGSpace.repSphere G A)
              X)))) ∧
    ∀ (α : PointedGSpace.HoMap X' X) (β : PointedGSpace.HoMap Y Y') (z : E.Classes X Y),
      suspendOver A (mapHomOver α β z) =
        mapHomOver (PointedGSpace.hoRight (PointedGSpace.repSphere G A) α)
          (PointedGSpace.hoRight (PointedGSpace.repSphere G A) β) (suspendOver A z) :=
  ⟨fun hV c ↦ IndexedSpectrumOver.suspendOver_rep A hV c, suspendOver_mapHomOver A⟩

/-- **Remark (i)**, p. 143: let `𝒜` be a class of continuous representations of the compact Lie
group `G` which is closed under direct sums, subrepresentations and isomorphisms and contains the
trivial representation `ℂ`. For a spectrum with spaces `E(V)` only for the representations `V` of
the class, Proposition (6.4) holds for the complex representations `A` of the class. -/
theorem remark_II_6_i_spectrum_lie [CompactSpace G] {𝒜 : AdmissibleReps G} (h𝒜 : 𝒜 ≤ continuous G)
    (E : IndexedSpectrumOver.{v, u} 𝒜) (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G)
    {A : ComplexRep G} (hA : A ∈ 𝒜) : Function.Bijective (suspendOver A : E.Classes X Y →+
      E.Classes (PointedGSpace.susp A X) (PointedGSpace.susp A Y)) := by
  have : ContinuousSMul G A := mem_continuous_iff.1 (h𝒜 hA)
  exact bijective_suspendOver_of_complex hA (hasBoundedOrbits_of_compactSpace G A)

variable (E X Y)

/-- **Display II(6.5)**, p. 143, for a spectrum over the continuous representations of `G`:
`χ_nᴳ(X; Y) ≅ χ_{n+1}ᴳ(X; S¹ ∧ Y)`. -/
def display_II_6_5_spectrum_lie (n : ℤ) : spectrumGroup_II_6_lie E X Y n ≃+
    spectrumGroup_II_6_lie E X (PointedGSpace.susp (TrivialRep G 1) Y) (n + 1) :=
  E.bifunctor.suspendRight X Y n

/-- **Display II(6.6)**, p. 143, for a spectrum over the continuous representations of `G`:
`χ_Gᵐ(X; Y) ≅ χ_G^{m+1}(S¹ ∧ X; Y)`, where `χ_Gᵐ = χ_{-m}ᴳ`; it is written for `n = -(m + 1)`. -/
def display_II_6_6_spectrum_lie (n : ℤ) : spectrumGroup_II_6_lie E X Y (n + 1) ≃+
    spectrumGroup_II_6_lie E (PointedGSpace.susp (TrivialRep G 1) X) Y n :=
  E.bifunctor.suspendLeft X Y n

variable {E X Y}

/-- **Naturality** of the isomorphisms (6.5) and (6.6). -/
theorem display_II_6_5_spectrum_natural_lie (α : PointedGSpace.HoMap X' X)
    (β : PointedGSpace.HoMap Y Y') (n : ℤ) :
    (∀ z : spectrumGroup_II_6_lie E X Y n,
      display_II_6_5_spectrum_lie E X' Y' n (spectrumGroup_II_6_map_lie α β n z) =
        spectrumGroup_II_6_map_lie α (PointedGSpace.hoRight _ β) (n + 1)
          (display_II_6_5_spectrum_lie E X Y n z)) ∧
    ∀ z : spectrumGroup_II_6_lie E X Y (n + 1),
      display_II_6_6_spectrum_lie E X' Y' n (spectrumGroup_II_6_map_lie α β (n + 1) z) =
        spectrumGroup_II_6_map_lie (PointedGSpace.hoRight _ α) β n
          (display_II_6_6_spectrum_lie E X Y n z) :=
  ⟨E.bifunctor.suspendRight_gradedMap α β n, E.bifunctor.suspendLeft_gradedMap α β n⟩

/-! ### The theories of a spectrum, p. 141–145 -/

/-- **The homology theory of a spectrum**, p. 141–145, over the continuous representations of `G`:
the functors `Y ↦ χ_nᴳ(A; Y)` with the isomorphisms (6.5) form an unstable homology theory (6.7). -/
def homology_II_6_spectrum_lie (E : definition_II_6_2_lie.{v, u} G)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) :
    UnstableHomologyTheory.{u₂, v, max v u₁ u u₂} C :=
  E.bifunctor.homology C A

/-- **The cohomology theory of a spectrum**, p. 141–145, over the continuous representations of `G`:
the functors `X ↦ χ_Gⁿ(X; A)` with the isomorphisms (6.6) form an unstable cohomology theory. -/
def cohomology_II_6_spectrum_lie (E : definition_II_6_2_lie.{v, u} G)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) :
    UnstableCohomologyTheory.{u₂, v, max v u₂ u u₁} C :=
  E.bifunctor.cohomology C A

/-- **Additivity**, p. 146: for each spectrum over the continuous representations of `G` and each
compact pointed `G`-space `A` the homology theory `Y ↦ χ_nᴳ(A; Y)` takes arbitrary wedges to direct
sums. -/
theorem additive_II_6_spectrum_lie (E : definition_II_6_2_lie.{v, u} G)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) [CompactSpace A] :
    (homology_II_6_spectrum_lie E C A).IsAdditive :=
  isAdditive_homology_over _ _ C A

/-! ### The spectrum of spheres -/

/-- **The spectrum of spheres**, p. 141, for the continuous representations of `G`:
`E(V) = S^V`. -/
def spheres_II_6_lie (G : Type v) [Group G] [TopologicalSpace G] : definition_II_6_2_lie.{v, 0} G :=
  sphereSpectrumOver (continuous G)

/-- **The groups of the spectrum of spheres** are the stable homotopy groups over the continuous
representations of `G`: `χ_nᴳ(X; Y) ≅ ω_nᴳ(X; Y)`. For `n = 0` the element represented by
`f : S^V ∧ X → S^V ∧ Y` corresponds to the stable class of `f`; see
`spheres_II_6_equiv_rep_lie`. -/
def spheres_II_6_equiv_lie (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) (n : ℤ) :
    spectrumGroup_II_6_lie (spheres_II_6_lie G) X Y n ≃+
      gradedGroup_II_6_lie X.smul_pt Y.smul_pt n :=
  sphereGradedOverEquiv (continuous G) X Y n

theorem spheres_II_6_equiv_rep_lie {V : ComplexRep G} (hV : V ∈ continuous G)
    (c : RepClasses X.smul_pt Y.smul_pt V) :
    spheres_II_6_equiv_lie X Y 0 ((spheres_II_6_lie G).rep hV c) =
      (stableClassOver hV c : stableGroup_II_6_lie X.smul_pt Y.smul_pt) :=
  sphereOverEquiv_rep hV c

/-- The isomorphisms `spheres_II_6_equiv_lie` are natural and commute with the suspension
isomorphisms (6.5) and (6.6). -/
theorem spheres_II_6_equiv_natural_lie (n : ℤ) :
    (∀ (α : PointedEquivariantMap G X' X X'.pt X.pt) (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt)
      (z : spectrumGroup_II_6_lie (spheres_II_6_lie G) X Y n),
      spheres_II_6_equiv_lie X' Y' n (spectrumGroup_II_6_map_lie (.of α) (.of β) n z) =
        functoriality_II_6_lie α β n (spheres_II_6_equiv_lie X Y n z)) ∧
    (∀ z : spectrumGroup_II_6_lie (spheres_II_6_lie G) X Y n,
      spheres_II_6_equiv_lie X (PointedGSpace.susp (TrivialRep G 1) Y) (n + 1)
        (display_II_6_5_spectrum_lie _ X Y n z) =
          display_II_6_5_lie X.smul_pt Y.smul_pt n (spheres_II_6_equiv_lie X Y n z)) ∧
    ∀ z : spectrumGroup_II_6_lie (spheres_II_6_lie G) X Y (n + 1),
      spheres_II_6_equiv_lie (PointedGSpace.susp (TrivialRep G 1) X) Y n
        (display_II_6_6_spectrum_lie _ X Y n z) =
          display_II_6_6_lie X.smul_pt Y.smul_pt n (spheres_II_6_equiv_lie X Y (n + 1) z) :=
  ⟨fun α β z ↦ sphereGradedOverEquiv_gradedMap α β n z, sphereGradedOverEquiv_suspendRight n,
    sphereGradedOverEquiv_suspendLeft n⟩

/-! ### Relative groups, p. 146 -/

section Relative

variable {G : Type u₁} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u₁} G)}
  (E : definition_II_6_2_lie.{u₁, u} G) (K : PointedGSpace.{u₁} G)
  (hC : PointedGSpace.IsConeStable C) {P Q : GTopPair G} (hP : IsPairOf C P) (hQ : IsPairOf C Q)

/-- **The relative groups of a spectrum**, p. 146: `χ_nᴳ(K; (X, A)) = χ_nᴳ(K; X/A)`. The pairs
`(X, A)`, among them the pairs of a `G`-complex and a subcomplex, are described in
`isPairOf_II_6`. -/
abbrev relativeGroup_II_6_spectrum_lie (n : ℤ) (P : GTopPair G) (hP : IsPairOf C P) :
    Type (max u₁ u) :=
  relativeGroup_II_6 (homology_II_6_spectrum_lie E C K) n P hP

/-- **The exact sequence of a pair and excision**, p. 146, for the homology theory
`h_n = χ_nᴳ(K; -)` of a spectrum over the continuous representations of `G`. The sequence
`h_{n+1}(X) → h_{n+1}(X, A) → h_n(A) → h_n(X) → h_n(X, A)` is exact, its boundary map is natural,
and `h_n(S, S ∩ A) ≅ h_n(X, A)` if `X` is the union of the closed `G`-subspaces `S` and `A`. -/
theorem exactSequence_II_6_spectrum_lie (n : ℤ) :
    let T := homology_II_6_spectrum_lie E C K
    Function.Exact (T.relProjection hP (n + 1)) (T.relBoundary hP hC n) ∧
    Function.Exact (T.relBoundary hP hC n) (T.relInclusion hP n) ∧
    Function.Exact (T.relInclusion hP n) (T.relProjection hP n) ∧
    (∀ (f : P ⟶ Q) (z : relativeGroup_II_6_spectrum_lie E K (n + 1) P hP),
      T.relBoundary hQ hC n (T.relMap hP hQ (n + 1) f z) =
        T.absMap n hP.sub hQ.sub (GTopPair.subMap f) (T.relBoundary hP hC n z)) ∧
    ∀ (S : SubMulAction G P.carrier), IsClosed (S : Set P.carrier) →
      (∀ x, x ∈ S ∨ x ∈ P.sub) → ∀ hW : IsPairOf C (GTopPair.within S P.sub),
        Function.Bijective (T.relMap hW hP n (GTopPair.withinToPair S P.sub)) :=
  have h := exactSequence_II_6 (homology_II_6_spectrum_lie E C K) hC hP hQ n
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun S hS hSA hW ↦
    excision_II_6 (homology_II_6_spectrum_lie E C K) hP S hS hSA hW n⟩

end Relative

/-! ### Comparison for finite groups -/

/-- **The comparison for finite groups**: let `G` be a discrete group, in particular a finite group,
and `F` a spectrum in the sense of `definition_II_6_2`. Then all representations are continuous, and
the groups `χ_nᴳ(X; Y)` of this file and of `TomDieck.ChapterII.Section6Spectra` agree. -/
def comparison_II_6_spectrum_lie [DiscreteTopology G] (F : definition_II_6_2.{v, u} G)
    (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) (n : ℤ) :
    spectrumGroup_II_6_lie (restriction_II_6_2_lie F) X Y n ≃+ spectrumGroup_II_6 F X Y n :=
  (AddEquiv.ofBijective ((F.overComparison (continuous G)).graded X Y n)
    ((F.overComparison (continuous G)).bijective_graded F.bijective_overComparison n)).trans
      (gradedBifunctorEquiv X Y n)

/-- The isomorphisms `comparison_II_6_spectrum_lie` are given by the identity on representatives,
are natural, and commute with the suspension isomorphisms (6.5) and (6.6). -/
theorem comparison_II_6_spectrum_natural_lie [DiscreteTopology G] (F : definition_II_6_2.{v, u} G) :
    (∀ {V : ComplexRep G} (hV : V ∈ continuous G)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X)
        ((F.toHomotopySpectrum.space V).smash Y)),
      comparison_II_6_spectrum_lie F X Y 0 ((restriction_II_6_2_lie F).rep hV c) = rep c) ∧
    ∀ n : ℤ,
      (∀ (α : PointedGSpace.HoMap X' X) (β : PointedGSpace.HoMap Y Y')
        (z : spectrumGroup_II_6_lie (restriction_II_6_2_lie F) X Y n),
        comparison_II_6_spectrum_lie F X' Y' n (spectrumGroup_II_6_map_lie α β n z) =
          spectrumGroup_II_6_map α β n (comparison_II_6_spectrum_lie F X Y n z)) ∧
      (∀ z : spectrumGroup_II_6_lie (restriction_II_6_2_lie F) X Y n,
        comparison_II_6_spectrum_lie F X (PointedGSpace.susp (TrivialRep G 1) Y) (n + 1)
          (display_II_6_5_spectrum_lie _ X Y n z) =
            display_II_6_5_spectrum F X Y n (comparison_II_6_spectrum_lie F X Y n z)) ∧
      ∀ z : spectrumGroup_II_6_lie (restriction_II_6_2_lie F) X Y (n + 1),
        comparison_II_6_spectrum_lie F (PointedGSpace.susp (TrivialRep G 1) X) Y n
          (display_II_6_6_spectrum_lie _ X Y n z) =
            display_II_6_6_spectrum F X Y n (comparison_II_6_spectrum_lie F X Y (n + 1) z) :=
  ⟨fun hV c ↦ F.overComparison_rep hV c, fun n ↦
    ⟨fun α β z ↦ (congrArg (gradedBifunctorEquiv X' Y' n)
        ((F.overComparison (continuous G)).graded_gradedMap α β n z)).trans
          (gradedBifunctorEquiv_gradedMap α β n _),
      fun z ↦ (congrArg (gradedBifunctorEquiv _ _ (n + 1))
        ((F.overComparison (continuous G)).graded_suspendRight n z)).trans
          (gradedBifunctorEquiv_suspendRight n _),
      fun z ↦ (congrArg (gradedBifunctorEquiv _ _ n)
        ((F.overComparison (continuous G)).graded_suspendLeft n z)).trans
          (gradedBifunctorEquiv_suspendLeft n _)⟩⟩

end TomDieck
