module

public import TopComb.EquivariantHomotopy.IndexedSpectra.SphereSpectrum
public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumTheories
public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumAdditivity
public import TopComb.EquivariantHomotopy.IndexedSpectra.InducedFixedPoints
public import TopComb.EquivariantHomotopy.PairTheories.RelativeGroups
public import TopComb.GCW.BorelCofibration

/-!
# tom Dieck, Chapter II, Section 6: spectra indexed by representations

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 141–143.

The notion of spectrum (6.2), the groups `χ_nᴳ(X; Y)` of a spectrum `χ`, the exact sequences (6.3),
the suspension isomorphisms (6.4)–(6.6), the homology and cohomology theories which they form, and
the comparison of the groups of the spectrum of spheres with the stable homotopy groups
`ω_nᴳ(X; Y)`; the relative groups `h_n(X, A) = h̃_n(X/A)` with their exact sequence and excision,
and the additivity, p. 146; the connectivity of the inclusion of a finite wedge into the product and
of the map `j` on fixed point sets, p. 147.

The group `G` is discrete, and arbitrary up to (6.4). In (6.4) the orbits of the real
representation `A` are assumed to be bounded; this holds for finite groups, for compact groups which
act continuously, and for the trivial representations of (6.5) and (6.6).
-/

@[expose] public section

noncomputable section

open Topology OnePoint CategoryTheory TopComb Module TauCeti

namespace TomDieck

universe v u u₁ u₂

variable {G : Type v} [Group G]

/-! ### Spectra, p. 141 -/

/-- **Definition II(6.2)**, p. 141: a spectrum consists of pointed `G`-spaces `E(V)`, one for each
complex `G`-module `V`, of pointed `G`-maps `φ_{W,V} : S^U ∧ E(V) → E(W)` for `U ⊕ V ≅ W` and of
pointed `G`-homotopy equivalences `h(W, V) : E(V) → E(W)` for `V ≅ W`, with the axioms (i)–(iii). -/
abbrev definition_II_6_2 (G : Type v) [Group G] := IndexedSpectrum.{v, u} G

/-- **The groups** `χ_nᴳ(X; Y)`, `n ∈ ℤ`, p. 142, of a spectrum `χ = E`. For `n = 0` the group is
the direct limit of the sets `[S^V ∧ X, E(V) ∧ Y]⁰_G`; it is the group of `S^n ∧ X` and `Y` for `n >
0` and the group of `X` and `S^{-n} ∧ Y` for `n < 0`. -/
abbrev spectrumGroup_II_6 (E : definition_II_6_2.{v, u} G) (X : PointedGSpace.{u₁} G)
    (Y : PointedGSpace.{u₂} G) (n : ℤ) : Type (max v u₁ u u₂) :=
  E.toHomotopySpectrum.Graded X Y n

variable {E : definition_II_6_2.{v, u} G} {X X' X'' : PointedGSpace.{u₁} G}
  {Y Y' Y'' : PointedGSpace.{u₂} G}

open HomotopySpectrum in
/-- **The direct limit** `χ₀ᴳ(X; Y)`, p. 142: each element is represented by a class in
`[S^V ∧ X, E(V) ∧ Y]⁰_G`; the maps `b_{W,V}` do not change the represented element; and a class
represents zero only if some map `b_{W,V}` takes it to the class of the constant map. -/
theorem spectrumGroup_II_6_limit :
    (∀ z : spectrumGroup_II_6 E X Y 0, ∃ (V : ComplexRep G)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V).smash Y)),
        rep (E := E.toHomotopySpectrum) c = z) ∧
    (∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W)
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V).smash Y)),
        rep (bond (E := E.toHomotopySpectrum) e c) = rep (E := E.toHomotopySpectrum) c) ∧
    ∀ {V : ComplexRep G}
      (c : PointedGSpace.HoMap (PointedGSpace.susp V X) ((E.space V).smash Y)),
        rep (E := E.toHomotopySpectrum) c = (0 : E.toHomotopySpectrum.Classes X Y) ↔
          ∃ (U W : ComplexRep G) (e : (U.prod V).Iso W),
            bond (E := E.toHomotopySpectrum) e c = PointedGSpace.HoMap.zero _ _ :=
  ⟨exists_rep_eq, fun e c ↦ rep_bond (E := E.toHomotopySpectrum) e c,
    fun c ↦ ⟨exists_bond_eq_zero, fun ⟨_, W, e, h⟩ ↦
      ((rep_bond (E := E.toHomotopySpectrum) e c).symm.trans (congrArg rep h)).trans
        (rep_zero W)⟩⟩

/-- **Functoriality**, p. 142: pointed `G`-maps `α : X' → X` and `β : Y → Y'` induce a homomorphism
`χ_nᴳ(X; Y) → χ_nᴳ(X'; Y')`, which depends only on their homotopy classes. -/
def spectrumGroup_II_6_map (α : PointedGSpace.HoMap X' X) (β : PointedGSpace.HoMap Y Y') (n : ℤ) :
    spectrumGroup_II_6 E X Y n →+ spectrumGroup_II_6 E X' Y' n :=
  HomotopySpectrum.gradedMap α β n

/-! ### Exactness and suspension, p. 142–143 -/

/-- **Proposition II(6.3)**, p. 142: for each spectrum `χ = E`, each pointed `G`-map `f : X → Y`,
each pointed `G`-space `A` and each integer `n` the sequences
`χ_nᴳ(A; X) → χ_nᴳ(A; Y) → χ_nᴳ(A; C(f))` and `χ_nᴳ(C(f); A) → χ_nᴳ(Y; A) → χ_nᴳ(X; A)` are
exact. -/
theorem proposition_II_6_3_spectrum (E : definition_II_6_2.{v, u} G) (A : PointedGSpace.{u₁} G)
    {X Y : PointedGSpace.{u₂} G} (f : X ⟶ Y) (n : ℤ) :
    Function.Exact
      (spectrumGroup_II_6_map (.id A) (.of (PointedGSpace.map f)) n :
        spectrumGroup_II_6 E A X n →+ _)
      (spectrumGroup_II_6_map (.id A) (.of (PointedGSpace.map (PointedGSpace.coneIncl f))) n :
        spectrumGroup_II_6 E A Y n →+ spectrumGroup_II_6 E A (PointedGSpace.cone f) n) ∧
    Function.Exact
      (spectrumGroup_II_6_map (.of (PointedGSpace.map (PointedGSpace.coneIncl f))) (.id A) n :
        spectrumGroup_II_6 E (PointedGSpace.cone f) A n →+ _)
      (spectrumGroup_II_6_map (.of (PointedGSpace.map f)) (.id A) n :
        spectrumGroup_II_6 E Y A n →+ spectrumGroup_II_6 E X A n) :=
  ⟨HomotopySpectrum.graded_exact_right _ f n, HomotopySpectrum.graded_exact_left _ f n⟩

/-- **Proposition II(6.4)**, p. 143: for each spectrum and each real representation `A` with bounded
orbits the suspension map `σ_A : χ₀ᴳ(X; Y) → χ₀ᴳ(S^A ∧ X; S^A ∧ Y)` is an isomorphism. -/
theorem proposition_II_6_4_spectrum (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A]
    (hA : ∀ x : A, BddAbove (Set.range fun g : G ↦ ‖g • x‖)) :
    Function.Bijective (HomotopySpectrum.suspend A : E.toHomotopySpectrum.Classes X Y →+
      E.toHomotopySpectrum.Classes (PointedGSpace.susp A X) (PointedGSpace.susp A Y)) :=
  HomotopySpectrum.bijective_suspend A hA

/-- **Proposition II(6.4)** for finite groups `G`: the orbits are finite, and the statement holds
for all real representations. -/
theorem proposition_II_6_4_spectrum_finite [Finite G] (A : Type) [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A] :
    Function.Bijective (HomotopySpectrum.suspend A : E.toHomotopySpectrum.Classes X Y →+
      E.toHomotopySpectrum.Classes (PointedGSpace.susp A X) (PointedGSpace.susp A Y)) :=
  HomotopySpectrum.bijective_suspend A (hasBoundedOrbits_of_finite G A)

variable (E X Y)

/-- **Display II(6.5)**, p. 143, for a spectrum: `χ_nᴳ(X; Y) ≅ χ_{n+1}ᴳ(X; S¹ ∧ Y)`. -/
def display_II_6_5_spectrum (n : ℤ) : spectrumGroup_II_6 E X Y n ≃+
    spectrumGroup_II_6 E X (PointedGSpace.susp (TrivialRep G 1) Y) (n + 1) :=
  HomotopySpectrum.gradedSuspendRight X Y n

/-- **Display II(6.6)**, p. 143, for a spectrum: `χ_Gᵐ(X; Y) ≅ χ_G^{m+1}(S¹ ∧ X; Y)`, where
`χ_Gᵐ = χ_{-m}ᴳ`; it is written for `n = -(m + 1)`. -/
def display_II_6_6_spectrum (n : ℤ) : spectrumGroup_II_6 E X Y (n + 1) ≃+
    spectrumGroup_II_6 E (PointedGSpace.susp (TrivialRep G 1) X) Y n :=
  HomotopySpectrum.gradedSuspendLeft X Y n

variable {E X Y}

/-- **Naturality** of the isomorphisms (6.5) and (6.6). -/
theorem display_II_6_5_spectrum_natural (α : PointedGSpace.HoMap X' X)
    (β : PointedGSpace.HoMap Y Y') (n : ℤ) :
    (∀ z : spectrumGroup_II_6 E X Y n,
      display_II_6_5_spectrum E X' Y' n (spectrumGroup_II_6_map α β n z) =
        spectrumGroup_II_6_map α (PointedGSpace.hoRight _ β) (n + 1)
          (display_II_6_5_spectrum E X Y n z)) ∧
    ∀ z : spectrumGroup_II_6 E X Y (n + 1),
      display_II_6_6_spectrum E X' Y' n (spectrumGroup_II_6_map α β (n + 1) z) =
        spectrumGroup_II_6_map (PointedGSpace.hoRight _ α) β n
          (display_II_6_6_spectrum E X Y n z) :=
  ⟨HomotopySpectrum.gradedSuspendRight_naturality α β n,
    HomotopySpectrum.gradedSuspendLeft_naturality α β n⟩

/-! ### The theories of a spectrum, p. 141–145 -/

/-- **The homology theory of a spectrum**, p. 141–145: the functors `Y ↦ χ_nᴳ(A; Y)` with the
isomorphisms (6.5) form an unstable homology theory (6.7). -/
def homology_II_6_spectrum (E : definition_II_6_2.{v, u} G)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) :
    UnstableHomologyTheory.{u₂, v, max v u₁ u u₂} C :=
  E.toHomotopySpectrum.homology C A

/-- **The cohomology theory of a spectrum**, p. 141–145: the functors `X ↦ χ_Gⁿ(X; A)` with the
isomorphisms (6.6) form an unstable cohomology theory. -/
def cohomology_II_6_spectrum (E : definition_II_6_2.{v, u} G)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) :
    UnstableCohomologyTheory.{u₂, v, max v u₂ u u₁} C :=
  E.toHomotopySpectrum.cohomology C A

/-! ### The spectrum of spheres -/

/-- **The spectrum of spheres**, p. 141: `E(V) = S^V`. -/
def spheres_II_6 (G : Type v) [Group G] : definition_II_6_2.{v, 0} G := sphereSpectrum G

/-- **The groups of the spectrum of spheres** are the stable homotopy groups: `χ_nᴳ(X; Y) ≅
ω_nᴳ(X; Y)`. For `n = 0` the element represented by `f : S^V ∧ X → S^V ∧ Y` corresponds to the
stable class of `f`; see `spheres_II_6_equiv_rep`. -/
def spheres_II_6_equiv (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) (n : ℤ) :
    spectrumGroup_II_6 (spheres_II_6 G) X Y n ≃+ GradedStableClasses X.smul_pt Y.smul_pt n :=
  sphereGradedEquiv X Y n

theorem spheres_II_6_equiv_rep {V : ComplexRep G}
    (c : RepClasses X.smul_pt Y.smul_pt V) :
    spheres_II_6_equiv X Y 0 (HomotopySpectrum.rep (E := (spheres_II_6 G).toHomotopySpectrum)
      (V := V) c) = (stableClass c : StableClasses X.smul_pt Y.smul_pt) :=
  sphereClassesEquiv_rep c

/-- The isomorphisms `spheres_II_6_equiv` are natural and commute with the suspension isomorphisms
(6.5) and (6.6). -/
theorem spheres_II_6_equiv_natural (n : ℤ) :
    (∀ (α : PointedEquivariantMap G X' X X'.pt X.pt) (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt)
      (z : spectrumGroup_II_6 (spheres_II_6 G) X Y n),
      spheres_II_6_equiv X' Y' n (spectrumGroup_II_6_map (.of α) (.of β) n z) =
        gradedMapHom α β n (spheres_II_6_equiv X Y n z)) ∧
    (∀ z : spectrumGroup_II_6 (spheres_II_6 G) X Y n,
      spheres_II_6_equiv X (PointedGSpace.susp (TrivialRep G 1) Y) (n + 1)
        (display_II_6_5_spectrum _ X Y n z) =
          gradedSuspendRight X.smul_pt Y.smul_pt n (spheres_II_6_equiv X Y n z)) ∧
    ∀ z : spectrumGroup_II_6 (spheres_II_6 G) X Y (n + 1),
      spheres_II_6_equiv (PointedGSpace.susp (TrivialRep G 1) X) Y n
        (display_II_6_6_spectrum _ X Y n z) =
          gradedSuspendLeft X.smul_pt Y.smul_pt n (spheres_II_6_equiv X Y (n + 1) z) :=
  ⟨fun α β z ↦ sphereGradedEquiv_gradedMap α β n z, sphereGradedEquiv_gradedSuspendRight n,
    sphereGradedEquiv_gradedSuspendLeft n⟩

/-! ### Relative groups, p. 146 -/

section Relative

universe w w'

variable {G : Type u} [Group G] [TopologicalSpace G] {C : ObjectProperty (PointedGSpace.{u} G)}

/-- The pairs `(X, A)` of p. 146: `A` is a subcomplex of the `G`-complex `X`, that is, `X` is a
`G`-complex relative to `A`, and the pointed spaces `A⁺`, `X⁺` and `X/A` belong to the class `C` on
which the reduced theory is defined. Then the inclusion of `A` is a closed `G`-cofibration. -/
theorem isPairOf_II_6 {P : GTopPair G}
    (K : RelGCWComplex G (Set.univ : Set P.carrier) (P.sub : Set P.carrier))
    (h₁ : C (PointedGSpace.addBasepoint P.sub)) (h₂ : C (PointedGSpace.addBasepoint P.carrier))
    (h₃ : C P.quotSpace) : IsPairOf C P := ⟨K.isGCofibration, h₁, h₂, h₃⟩

/-- **The relative groups** `h_n(X, A) = h̃_n(X/A)`, p. 146, of an unstable homology theory `h̃`. -/
abbrev relativeGroup_II_6 (T : UnstableHomologyTheory.{u, u, w} C) (n : ℤ) (P : GTopPair G)
    (hP : IsPairOf C P) : Type w := T.RelGroup n P hP

variable (T : UnstableHomologyTheory.{u, u, w} C) (hC : PointedGSpace.IsConeStable C)
  {P Q : GTopPair G} (hP : IsPairOf C P) (hQ : IsPairOf C Q)

/-- **The exact sequence of a pair**, p. 146: the sequence
`h_{n+1}(X) → h_{n+1}(X, A) → h_n(A) → h_n(X) → h_n(X, A)` is exact, where `h_n(X) = h̃_n(X⁺)`, and
its boundary map is natural. The class `C` is closed under suspensions and mapping cones. -/
theorem exactSequence_II_6 (n : ℤ) :
    Function.Exact (T.relProjection hP (n + 1)) (T.relBoundary hP hC n) ∧
    Function.Exact (T.relBoundary hP hC n) (T.relInclusion hP n) ∧
    Function.Exact (T.relInclusion hP n) (T.relProjection hP n) ∧
    ∀ (f : P ⟶ Q) (z : relativeGroup_II_6 T (n + 1) P hP),
      T.relBoundary hQ hC n (T.relMap hP hQ (n + 1) f z) =
        T.absMap n hP.sub hQ.sub (GTopPair.subMap f) (T.relBoundary hP hC n z) :=
  ⟨T.exact_relProjection_relBoundary hP hC n, T.exact_relBoundary_relInclusion hP hC n,
    T.exact_relInclusion_relProjection hP hC n, fun f ↦ T.relBoundary_naturality hP hQ hC f n⟩

/-- **Excision**, p. 146: if `X` is the union of the closed `G`-subspaces `S` and `A`, then
`h_n(S, S ∩ A) ≅ h_n(X, A)`. -/
theorem excision_II_6 (S : SubMulAction G P.carrier) (hS : IsClosed (S : Set P.carrier))
    (hSA : ∀ x, x ∈ S ∨ x ∈ P.sub) (hW : IsPairOf C (GTopPair.within S P.sub)) (n : ℤ) :
    Function.Bijective (T.relMap hW hP n (GTopPair.withinToPair S P.sub)) :=
  T.bijective_relMap_excision hP S hS hSA hW n

/-- **Natural transformations**, p. 146, which commute with the suspension isomorphisms commute with
the boundary maps of the pairs. -/
theorem transformation_II_6 {T : UnstableHomologyTheory.{u, u, w} C}
    {T' : UnstableHomologyTheory.{u, u, w'} C} (t : UnstableHomologyTheory.Transformation T T')
    (n : ℤ) (z : relativeGroup_II_6 T (n + 1) P hP) :
    t.t n _ (T.relBoundary hP hC n z) = T'.relBoundary hP hC n (t.t (n + 1) _ z) :=
  t.relBoundary_comm hP hC n z

end Relative

/-- **Additivity**, p. 146: for each spectrum and each compact pointed `G`-space `A` the homology
theory `Y ↦ χ_nᴳ(A; Y)` takes arbitrary wedges to direct sums. -/
theorem additive_II_6_spectrum (E : definition_II_6_2.{v, u} G)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) [CompactSpace A] :
    (homology_II_6_spectrum E C A).IsAdditive :=
  E.toHomotopySpectrum.isAdditive_homology C A

/-! ### Connectivity, p. 147 -/

section Connectivity

/-- **The inclusion of a finite wedge into the product**, p. 147: let `Y_j`, `j ∈ J`, be finitely
many pointed Hausdorff spaces whose base points are cofibrations, for example pointed complexes. The
inclusion `⋁ (S^{V_j} ∧ Y_j) → ∏ (S^{V_j} ∧ Y_j)` is `n`-connected if `n < dim V_i + dim V_j` for
`i ≠ j`. If all dimensions are at least `d`, it is `(2d - 1)`-connected. -/
theorem connectivity_II_6_wedge {G : Type v} [Group G] [TopologicalSpace G] {J : Type u} [Finite J]
    (V : J → Type) [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, FiniteDimensional ℝ (V j)] [∀ j, DistribMulAction G (V j)] [∀ j, SMulCommClass G ℝ (V j)]
    (Y : J → PointedGSpace.{u} G) [∀ j, T2Space (Y j)] [∀ j, ContinuousSMul G (Y j)]
    (hY : ∀ j, IsGCofibration G ({(Y j).pt} : Set (Y j))) {n : ℕ}
    (hn : ∀ i j, i ≠ j → n < finrank ℝ (V i) + finrank ℝ (V j)) :
    (PointedGSpace.wedgeToProduct
      fun j ↦ (PointedGSpace.suspension (V j)).obj (Y j)).IsNConnected n :=
  PointedGSpace.isNConnected_wedgeToProduct
    (fun j ↦ (hasDiskPushing_repSuspension (V := V j) (Y j).smul_pt (hY j)).1)
    (fun j ↦ (hasDiskPushing_repSuspension (V := V j) (Y j).smul_pt (hY j)).2) hn

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] {H K : Subgroup G}

/-- **The fixed point sets**, p. 147: `Top_H(G, B)^K ≅ ∏ Fix(g⁻¹Kg ∩ H, B)`, where the product is
over the double cosets `KgH`, and under this homeomorphism `j^K` is an embedding onto the subspace
of the points with at most one coordinate different from the base point, where this coordinate
belongs to a double coset in `D(1)`, that is, with `g⁻¹Kg ⊆ H`. The double cosets are written as `H
x K`, `x = g⁻¹`; the base point of `B` is closed. -/
theorem fixedPoints_II_6 [Finite G] {B : Type u} [TopologicalSpace B] [MulAction H B]
    [ContinuousConstSMul H B] {b₀ : B} (hb₀ : ∀ h : H, h • b₀ = b₀)
    (hB : IsClosed ({b₀} : Set B)) :
    IsEmbedding (coinducedFixedHomeomorph H K B ∘ inducedToCoinducedFixed K hb₀) ∧
      ∀ z : FixedProduct H K B,
        z ∈ Set.range (coinducedFixedHomeomorph H K B ∘ inducedToCoinducedFixed K hb₀) ↔
          (∀ c ∉ containedCosets H K, (z c).1 = b₀) ∧
            ∀ c c', c ≠ c' → (z c).1 = b₀ ∨ (z c').1 = b₀ :=
  ⟨isEmbedding_fixedToProduct hb₀ hB, fun z ↦ (mem_range_fixedToProduct hb₀ z).trans
    (by simp only [Subtype.ext_iff, fixedProductBase])⟩

/-- **The connectivity of** `j^K`, p. 147, for `B = S^V ∧ Y`, where `V` is a complex representation
of the finite group `G` and `Y` a pointed `H`-complex: the connectivity is at least the minimum of
the numbers `2 dim Fix(g⁻¹Kg, V) - 1`, `KgH ∈ D(1)`, and `dim Fix(g⁻¹Kg ∩ H, V) - 1`, `KgH ∈ D(2)`.
-/
theorem connectivity_II_6_j [Finite G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [SMulCommClass G ℝ V]
    {Y : Type u} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
    (hy₀ : ∀ h : H, h • y₀ = y₀) (KY : RelGCWComplex H (Set.univ : Set Y) {y₀}) {n : ℕ}
    (h₁ : ∀ c ∈ containedCosets H K, n < 2 * finrank ℝ (repFixed (G := H) V (cosetInter H K c.out)))
    (h₂ : ∀ c ∉ containedCosets H K, n < finrank ℝ (repFixed (G := H) V (cosetInter H K c.out))) :
    have := continuousConstSMul_of_complex (G := G) V
    have := continuousConstSMul_repSuspension (G := G) hy₀ V
    (inducedToCoinducedFixed K (B := RepSuspension H V hy₀) (b₀ := Smash.base)
      Smash.smul_base).IsNConnected n := by
  intro _ _
  have : T2Space (Set.univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  exact isNConnected_inducedToCoinduced hy₀ KY.isGCofibration h₁ h₂

end Connectivity

end TomDieck
