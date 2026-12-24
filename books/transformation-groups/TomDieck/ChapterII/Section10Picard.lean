module

public import TomDieck.ChapterII.Section10Groups
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.Injectivity

/-!
# Chapter II, Section 10. The group `Pic(G)` and the degree homomorphism

The unit sphere of a representation is a finite homotopy representation, (10.2) and (10.8). The
rings `C̄(G) ⊇ Ā(G)` and the group `Pic(G)` of (10.24), the lemma (10.25), the homomorphism
`D : v^∞(G) → Pic(G)` of (10.26) and its injectivity (pp. 175–176), and Exercise 6 of (10.28). The
group `G` is finite.

Degree functions are compared with functions `c ∈ C(G)` by the relation `HasDegrees d f c`: for all
orientations and all `H`, the numbers `c(H)` and `d(f^H)` agree up to sign. For coherent
orientations the degree function itself is such a function (`display_II_10_26_coherent`). As everywhere in
the section, `d(H)` denotes `n(H) + 1`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.HomotopyRep

section Linear

universe u

/-- **Example II(10.2)** (p. 168). The unit sphere `S(V)` of an orthogonal representation of a
finite group is a homotopy representation, and it is `G`-homeomorphic to a finite `G`-complex. -/
theorem example_II_10_2_finite {G : Type u} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    Ordinary (RepSphere ρ) (RepSphere.dim ρ) ∧ FiniteComplex G (RepSphere ρ) :=
  ⟨ordinary_repSphere ρ, finiteComplex_repSphere ρ⟩

/-- **Display II(10.8)** (p. 170). The homomorphism from the linear category to the category of
finite homotopy representations, for finite groups. -/
def display_II_10_8_linear (G : Type u) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] : RepGroup (linearTypes G) →+ RepGroup (finiteHomotopyTypes G) :=
  RepGroup.map (linearTypes_le_finiteHomotopyTypes G)

end Linear

section Picard

variable (G : Type) [Group G] [Finite G]

/-- **Display II(10.24)** (p. 175). The ring `C̄(G) = C(G)/o(G)C(G)`. -/
abbrev display_II_10_24_ring : Type := DegreeRing G

/-- **Display II(10.24)**. The subring `Ā(G) = A(G)/o(G)C(G)` of `C̄(G)`. -/
abbrev display_II_10_24_burnside : Subring (DegreeRing G) := burnsideSubring G

/-- **Display II(10.24)**. The inclusion `o(G)C(G) ⊆ A(G)`, and `Ā(G)` as a quotient of the Burnside
ring. -/
theorem display_II_10_24_quotient :
    (∀ f : OrbitType G → ℤ, (weylLcm G : OrbitType G → ℤ) * f ∈
      (BurnsideRing.ghostHom (G := G)).range) ∧
    Nonempty (BurnsideRing G ⧸ (weylIdeal G).comap (BurnsideRing.ghostHom (G := G)) ≃+*
      burnsideSubring G) :=
  ⟨weylLcm_mul_mem_range, nonempty_burnsideQuotientEquiv⟩

/-- **Display II(10.24)**. The multiplicative group `Pic(G) = C̄* / C* Ā*`. -/
abbrev display_II_10_24 : Type := PicardGroup G

variable {G}

/-- **Display II(10.24)**. Functions `f, g ∈ C(G)` with values prime to `o(G)` represent the same
element of `Pic(G)` if and only if `g ≡ ε a f` modulo `o(G)` with a unit `ε` of `C(G)` and an
element `a` of the Burnside ring. -/
theorem display_II_10_24_iff {f g : OrbitType G → ℤ}
    (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) (hg : ∀ o, IsCoprime (g o) (weylLcm G : ℤ)) :
    picardClass f hf = picardClass g hg ↔
      ∃ (ε : (OrbitType G → ℤ)ˣ) (a : BurnsideRing G),
        ∀ o, g o ≡ ε.1 o * BurnsideRing.ghostHom a o * f o [ZMOD weylLcm G] :=
  picardClass_eq_iff hf hg

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **Exercise II(10.28), 6** (p. 176). The degree function of any `G`-map `f : Z → Z` of a homotopy
representation lies in the Burnside ring `A(G)`. -/
theorem exercise_II_10_28_6 {Z : Type} [TopologicalSpace Z] [MulAction G Z] {d : Subgroup G → ℕ}
    (hZ : Ordinary Z d) (o : RepOrientation Z d) (f : GMap G Z Z) :
    ∃ a : BurnsideRing G, ∀ H, BurnsideRing.mark H a = degreeFunction o o f H := by
  obtain ⟨a, ha⟩ := exists_mark_eq_selfDegree hZ.toGeometric f
  exact ⟨a, fun H => (ha H).trans (degreeFunction_self
    (fun K => hZ.spheres K (isClosed_discrete _)) o f H).symm⟩

/-- **Lemma II(10.25)** (p. 175) and **Exercise II(10.28), 7**. Suppose `[X] - [Y] = [X'] - [Y']`.
Let `f : X → Y` and `f' : X' → Y'` be maps with degrees prime to `o(G)`. Then
`[d(f)] = [d(f')]` in `Pic(G)`. -/
theorem lemma_II_10_25 {X Y X' Y' : GSpaceCat G} {d d' : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d) (hX' : Ordinary X' d') (hY' : Ordinary Y' d')
    (h : repClass X hX - repClass Y hY = repClass X' hX' - repClass Y' hY') {f : GMap G X Y}
    {f' : GMap G X' Y'} {c c' : OrbitType G → ℤ} (hf : HasDegrees d f c)
    (hf' : HasDegrees d' f' c') (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ))
    (hc' : ∀ o, IsCoprime (c' o) (weylLcm G : ℤ)) : picardClass c hc = picardClass c' hc' :=
  IsDegreeClass.unique ⟨X, Y, d, hX, hY, f, c, hc, rfl, hf, rfl⟩
    ⟨X', Y', d', hX', hY', f', c', hc', h, hf', rfl⟩

/-- The kernel (10.10) of the dimension homomorphism with values in continuous functions is the
kernel of the dimension homomorphism with values in all functions. -/
theorem display_II_10_10_eq :
    display_II_10_10 G = (Dim ((homotopyTypes_le G).trans (generalizedTypes_le G))).ker :=
  ker_continuousDim _

variable (G) in
/-- **Display II(10.26)** (p. 175). The homomorphism `D : v^∞(G) → Pic(G)`, `x ↦ [d(f)]` for
`x = [X] - [Y]` and a `G`-map `f : X → Y` with degrees prime to `o(G)`. The group `Pic(G)` is
written additively. -/
def display_II_10_26 : display_II_10_10 G →+ Additive (PicardGroup G) :=
  (degreeInvariant G).comp (AddSubgroup.inclusion display_II_10_10_eq.le)

/-- **Display II(10.26)**. Homotopy representations with the same dimension function define an
element `[X] - [Y]` of `v^∞(G)`, there is a map `f : X → Y` with degrees prime to `o(G)`, and each
such map gives the value of `D`. -/
theorem display_II_10_26_eq {X Y : GSpaceCat G} {d : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d) : ∃ h : repClass X hX - repClass Y hY ∈ display_II_10_10 G,
      (∃ (f : GMap G X Y) (c : OrbitType G → ℤ), HasDegrees d f c ∧
        ∀ o, IsCoprime (c o) (weylLcm G : ℤ)) ∧
      ∀ (f : GMap G X Y) (c : OrbitType G → ℤ) (_ : HasDegrees d f c)
        (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ)),
        (display_II_10_26 G ⟨_, h⟩).toMul = picardClass c hc :=
  ⟨display_II_10_10_eq.ge (repClass_sub_mem_ker hX hY),
    exists_hasDegrees_isCoprime hX.toGeometric hY.toGeometric,
    fun _ _ hf hc => degreeInvariant_eq hX hY (repClass_sub_mem_ker hX hY) hf hc⟩

/-- **Display II(10.26)**. Every element of `v^∞(G)` is a difference `[X] - [Y]` of homotopy
representations with the same dimension function. -/
theorem display_II_10_26_exists {x : RepGroup (homotopyTypes G)} (h : x ∈ display_II_10_10 G) :
    ∃ (X Y : GSpaceCat G) (d : Subgroup G → ℕ) (hX : Ordinary X d) (hY : Ordinary Y d),
      x = repClass X hX - repClass Y hY := by
  obtain ⟨X, Y, d, d', hX, hY, rfl⟩ := exists_eq_repClass_sub x
  obtain rfl := dim_eq_of_mem_ker hX hY (display_II_10_10_eq.le h)
  exact ⟨X, Y, d, hX, hY, rfl⟩

omit [Finite G] in
/-- **Display II(10.26)**. For coherent orientations, the degree function `H ↦ d(f^H)` is an element
of `C(G)` which represents the degrees of `f`. -/
theorem display_II_10_26_coherent {X Y : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    {d : Subgroup G → ℕ} (hX : Ordinary X d) (hY : Ordinary Y d) {oX : RepOrientation X d}
    {oY : RepOrientation Y d} (ho : Coherent oX oY) (f : GMap G X Y) :
    ∃ c : OrbitType G → ℤ, HasDegrees d f c ∧
      ∀ H, c (OrbitType.mk H) = degreeFunction oX oY f H :=
  HasDegrees.of_coherent hX.toGeometric hY.toGeometric ho f

variable (G) in
/-- **Theorem II(10.27)**, the injectivity, proved on pp. 175–176: the homomorphism
`D : v^∞(G) → Pic(G)` is injective. -/
theorem theorem_II_10_27_injective : Function.Injective (display_II_10_26 G) :=
  (degreeInvariant_injective G).comp (AddSubgroup.inclusion_injective _)

/-- **Theorem II(10.27)**, the injectivity for a pair: if `Dim X = Dim Y` and a `G`-map `f : X → Y`
has degrees `d(f) ≡ ε a` modulo `o(G)` with signs `ε` and an element `a` of the Burnside ring, prime
to `o(G)`, then `X` and `Y` become `G`-homotopy equivalent after a join with a homotopy
representation. -/
theorem theorem_II_10_27_stable {X Y : GSpaceCat G} {d : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d) {f : GMap G X Y} {c : OrbitType G → ℤ} (hf : HasDegrees d f c)
    (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ)) (h : picardClass c hc = 1) :
    ∃ (Z : GSpaceCat G) (e : Subgroup G → ℕ), Ordinary Z e ∧
      GHomotopyEquivalent G (PairJoin X Z) (PairJoin Y Z) := by
  have h1 : repClass X hX - repClass Y hY = 0 := by
    refine congrArg Subtype.val (degreeInvariant_injective G
      (a₁ := ⟨_, repClass_sub_mem_ker hX hY⟩) (a₂ := 0) ?_)
    rw [map_zero]
    exact (degreeInvariant_eq hX hY (repClass_sub_mem_ker hX hY) hf hc).trans h
  rw [sub_eq_zero] at h1
  obtain ⟨⟨⟨_, Z, e, rfl, hZ⟩, _⟩, h2⟩ :=
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (homotopyTypes G))).eq_iff_exists.mp h1
  have h3 := congrArg Subtype.val h2
  exact ⟨Z, e, hZ, GHType.mk_eq_mk.mp ((add_comm _ _).trans (h3.trans (add_comm _ _)))⟩

end Picard

end TomDieck
