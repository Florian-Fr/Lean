module

public import TomDieck.ChapterII.Section10Lie
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.FiniteGroups
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.HomotopyTypes

/-!
# Chapter II, Section 10. Degrees and the group `Pic(G)` for compact Lie groups

(10.18)–(10.26), the injectivity in (10.27), and Exercises 5, 6 and 7 of (10.28), pp. 173–176, for a
compact Lie group `G`.

* The statements hold for the spaces `X` with `TopComb.HomotopyRep.HasCellModel G X d`. These
  spaces include the homotopy representations with the properties (10.1)(i)–(iv)
  (`cellModel_II_10_complex_lie`), the unit spheres of orthogonal representations
  (`cellModel_II_10_linear_lie`), the joins of such spaces and the spaces of the same
  `G`-homotopy types. As everywhere in the section, `d H` denotes `n(H) + 1`.
* `φ(G)` is the compact space `TopComb.finiteWeylClasses G` of the conjugacy classes of the closed
  subgroups `H` with finite `WH`, and `C(G)` is the ring of the continuous functions `φ(G) → ℤ`. The
  Burnside ring `A(G)` is a subring of `C(G)` by `TopComb.LieBurnsideRing.ghost G`. The number
  `o(G)` is `TopComb.LieBurnsideRing.weylExponent G`.
* The relation `TopComb.HomotopyRep.HasLieDegrees d f c` means that `c ∈ C(G)` and the degree
  function of `f` agree up to signs. For coherent orientations the degree function itself is such a
  function (`display_II_10_26_coherent_lie`).
-/

@[expose] public section

noncomputable section

namespace TomDieck

open Set MulAction TopComb HomotopySphere
open HomotopyRep (Geometric SphericalSpace RepOrientation Coherent degreeFunction HasCellModel
  HasLieDegrees GHType RepGroup ClassFunctionRing LiePicardGroup liePicardClass)

/-! ### The spaces -/

section Spaces

variable {G X Y : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d d' : Subgroup G → ℕ}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- **Section II.10** (p. 168). The homotopy representations with the properties (10.1)(i)–(iv)
belong to the class of spaces of this file. The value of the dimension function at `H` is taken at
the closure of `H`. -/
theorem cellModel_II_10_complex_lie [IsTopologicalGroup G] (h : Geometric X d) :
    HasCellModel G X (HomotopyRep.closureDim d) := h.hasCellModel hG

/-- **Example II(10.2)** (p. 168) for a compact Lie group. The unit sphere `S(V)` of an orthogonal
representation belongs to the class of spaces of this file, with the dimension function
`H ↦ dim V^H`. -/
theorem cellModel_II_10_linear_lie {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : Continuous fun p : G × V => ρ p.1 p.2) :
    HasCellModel G (RepSphere ρ) (RepSphere.dim ρ) := HomotopyRep.hasCellModel_repSphere hG ρ hρ

/-- **Exercise II(10.28), 5** (p. 176) for a compact Lie group. The class of spaces of this file is
closed under joins, and `Dim(X * Y) = Dim X + Dim Y` (10.5). -/
theorem exercise_II_10_28_5_lie (hX : HasCellModel G X d) (hY : HasCellModel G Y d') :
    HasCellModel G (PairJoin X Y) (d + d') := hX.join hG hY

end Spaces

/-! ### Degrees prime to `c` -/

section Degree

variable {G X Y : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : HasCellModel G X d)
  (hY : HasCellModel G Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d)

include hG hX

section TwoSpaces

include hY

/-- **Proposition II(10.18)** (p. 173), in the form which is used in (10.19): if `K ⊴ L` is an
extension by a torus and `WL` is finite, then `d(f^K) = ±d(f^L)`. -/
theorem proposition_II_10_18_lie (f : GMap G X Y) {K L : Subgroup G} (hK : IsClosed (K : Set G))
    (hL : IsClosed (L : Set G)) (h : IsTorusExtension K L) (hW : Finite (NormalizerQuotient L)) :
    degreeFunction oX oY f K = degreeFunction oX oY f L ∨
      degreeFunction oX oY f K = -degreeFunction oX oY f L :=
  Int.associated_iff.mp (hX.associated_degreeFunction_of_isTorusExtension hG hY oX oY f hK hL h hW)

/-- **Lemma II(10.19)** (p. 173) for a compact Lie group. A `G`-map `f : X → Y` has a degree
function with values prime to `c` if and only if `(d(f^H), c) = 1` for all `H ∈ Iso(X)` with finite
`WH`. -/
theorem lemma_II_10_19_lie (hXs : SphericalSpace X d) (f : GMap G X Y) (c : ℤ) :
    (∀ H : Subgroup G, IsClosed (H : Set G) → IsCoprime (degreeFunction oX oY f H) c) ↔
      ∀ H ∈ isotropyTypes G X, Finite (NormalizerQuotient H) →
        IsCoprime (degreeFunction oX oY f H) c := by
  refine (hX.isCoprime_degreeFunction_iff_stabilizer hG hXs hY oX oY f c).trans ?_
  exact ⟨by rintro h _ ⟨x, rfl⟩; exact h x, fun h x => h _ ⟨x, rfl⟩⟩

/-- **Theorem II(10.20)** (p. 173) for a compact Lie group. Let `X` and `Y` have the same dimension
function. There is a `G`-map `f : X → Y` with degrees prime to `c`, for all `c ≠ 0`; the book takes
a multiple `c = k o(G)`, `k > 0`. -/
theorem theorem_II_10_20_lie {c : ℕ} (hc : c ≠ 0) :
    ∃ f : GMap G X Y, ∀ H : Subgroup G, IsClosed (H : Set G) →
      IsCoprime (degreeFunction oX oY f H) (c : ℤ) :=
  hX.exists_isCoprime_degreeFunction hG hY oX oY hc

/-- **Theorem II(10.20)** (p. 173) for a compact Lie group and `c = k o(G)`, `k > 0`. -/
theorem theorem_II_10_20_weylExponent_lie [IsTopologicalGroup G]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {k : ℕ} (hk : 0 < k) :
    ∃ f : GMap G X Y, ∀ H : Subgroup G, IsClosed (H : Set G) →
      IsCoprime (degreeFunction oX oY f H) ((k * LieBurnsideRing.weylExponent G : ℕ) : ℤ) :=
  theorem_II_10_20_lie hG hX hY oX oY
    (mul_ne_zero hk.ne' (LieBurnsideRing.weylExponent_ne_zero G))

omit [CompactSpace G] hG hX hY in
/-- **Display II(10.22)** (p. 174) for a compact Lie group: `d(f^H) d(h^H) ≡ 1 mod c` for all closed
subgroups `H` of `G`. -/
def display_II_10_22_lie (c : ℕ) (f : GMap G X Y) (h : GMap G Y X) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) →
    degreeFunction oX oY f H * degreeFunction oY oX h H ≡ 1 [ZMOD c]

/-- **Proposition II(10.21)** (p. 174) for a compact Lie group. Let `f : X → Y` be a `G`-map with
degrees prime to `c`, where `X` and `Y` have the same dimension function. There is a `G`-map
`h : Y → X` such that (10.22) holds for all closed subgroups `H` of `G`. The orientations need not
be coherent. -/
theorem proposition_II_10_21_lie {c : ℕ} (hc : c ≠ 0) (f : GMap G X Y)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → IsCoprime (degreeFunction oX oY f H) (c : ℤ)) :
    ∃ h : GMap G Y X, display_II_10_22_lie oX oY c f h :=
  hX.exists_inverse_modEq hG hY oX oY hc f fun H hH _ => hf H hH

end TwoSpaces

/-- **Proof of (10.21)** (p. 174): in (10.18) one has `d(u^K) = d(u^L)` if `X = Y`, for every
extension `K ⊴ L` by a torus. -/
theorem proposition_II_10_18_self_lie (u : GMap G X X) {K L : Subgroup G}
    (hL : IsClosed (L : Set G)) (h : IsTorusExtension K L) :
    degreeFunction oX oX u K = degreeFunction oX oX u L :=
  hX.degreeFunction_eq_of_isTorusExtension hG oX u hL h

/-- **Display II(10.23)** (p. 175) for a compact Lie group: for every `G`-map `u : X → X` and every
closed subgroup `K` with finite `WK`, `d(u^K) ≡ ∑ a(H, K) d(u^H) mod |WK|`. The integers `a(H, K)`
do not depend on `X` and `u`. The sum is finite, and it ranges over the classes `(H) ∈ φ(G)` with
`(H) > (K)`. The function `z` on `φ(G)` has the values `z(H) = d(u^H)`; for coherent orientations
it exists by (10.17). -/
theorem display_II_10_23_lie [IsTopologicalGroup G] (K : SubgroupSpace G)
    (hK : Finite (NormalizerQuotient K.toSubgroup)) :
    (Function.support (largerClassCoeff K)).Finite ∧
    (∀ c, largerClassCoeff K c ≠ 0 →
      (SubgroupClassSpace.mk K).toOrbitType < c.1.toOrbitType) ∧
    ∀ (u : GMap G X X) (z : finiteWeylClasses G → ℤ),
      (∀ (H : SubgroupSpace G) (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G),
        z ⟨.mk H, hH⟩ = degreeFunction oX oX u H.toSubgroup) →
      degreeFunction oX oX u K.toSubgroup ≡ ∑ᶠ c, largerClassCoeff K c * z c
        [ZMOD Nat.card (NormalizerQuotient K.toSubgroup)] :=
  ⟨finite_support_largerClassCoeff hG hK,
    fun _ => lt_of_largerClassCoeff_ne_zero,
    fun u _ hz => hX.degreeFunction_modEq_finsum hG oX u K hK hz⟩

/-- **Consequence of (10.23)** (p. 175) for a compact Lie group. If `d(u^H) ≡ 1 mod |WK|` for all
closed subgroups `H` which properly contain `K`, then `d(u^K) ≡ 1 mod |WK|`. -/
theorem display_II_10_23_one_lie (u : GMap G X X) {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hW : Finite (NormalizerQuotient K))
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → K < H →
      degreeFunction oX oX u H ≡ 1 [ZMOD Nat.card (NormalizerQuotient K)]) :
    degreeFunction oX oX u K ≡ 1 [ZMOD Nat.card (NormalizerQuotient K)] := by
  obtain ⟨T, _, _, M, oT, F, hF⟩ := hX.exists_selfMap hG oX u
  rw [hF]
  exact M.degreeFunction_modEq_one hG oT F hK hW dvd_rfl fun L hL hle => hF L ▸ h L hL hle

end Degree

/-! ### The group `Pic(G)` -/

section Picard

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **Display II(10.24)** (p. 175) for a compact Lie group. The ring `C̄(G) = C(G)/o(G)C(G)`. -/
abbrev display_II_10_24_ring_lie : Type := ClassFunctionRing G ⧸ HomotopyRep.lieWeylIdeal G

/-- **Display II(10.24)** for a compact Lie group. The subring `Ā(G) = A(G)/o(G)C(G)` of
`C̄(G)`. -/
abbrev display_II_10_24_burnside_lie : Subring (display_II_10_24_ring_lie G) :=
  ((Ideal.Quotient.mk (HomotopyRep.lieWeylIdeal G)).comp (LieBurnsideRing.ghost G)).range

/-- **Display II(10.24)** for a compact Lie group. The inclusion `o(G)C(G) ⊆ A(G)`, IV(6.15), and
`Ā(G)` as a quotient of the Burnside ring. -/
theorem display_II_10_24_quotient_lie :
    (∀ f : ClassFunctionRing G, (LieBurnsideRing.weylExponent G : ClassFunctionRing G) * f ∈
      (LieBurnsideRing.ghost G).range) ∧
    Nonempty (LieBurnsideRing G ⧸ (HomotopyRep.lieWeylIdeal G).comap (LieBurnsideRing.ghost G) ≃+*
      display_II_10_24_burnside_lie G) := by
  refine ⟨fun f => HomotopyRep.exists_ghost_eq_of_mem_lieWeylIdeal
    (Ideal.mem_span_singleton.mpr ⟨f, rfl⟩), ⟨(Ideal.quotEquivOfEq ?_).trans
      (RingHom.quotientKerEquivRange _)⟩⟩
  rw [← RingHom.comap_ker, Ideal.mk_ker]

/-- **Display II(10.24)** for a compact Lie group. The multiplicative group
`Pic(G) = C̄* / C* Ā*`. -/
abbrev display_II_10_24_lie : Type := LiePicardGroup G

variable {G}

/-- **Display II(10.24)** for a compact Lie group. Functions `f, g ∈ C(G)` with values prime to
`o(G)` represent the same element of `Pic(G)` if and only if `g ≡ ε a f` modulo `o(G)` with a unit
`ε` of `C(G)` and an element `a` of the Burnside ring. -/
theorem display_II_10_24_iff_lie {f g : ClassFunctionRing G}
    (hf : ∀ x, IsCoprime (f x) (LieBurnsideRing.weylExponent G : ℤ))
    (hg : ∀ x, IsCoprime (g x) (LieBurnsideRing.weylExponent G : ℤ)) :
    liePicardClass f hf = liePicardClass g hg ↔
      ∃ (ε : (ClassFunctionRing G)ˣ) (a : LieBurnsideRing G),
        ∀ x, g x ≡ ε.1 x * LieBurnsideRing.ghost G a x * f x
          [ZMOD LieBurnsideRing.weylExponent G] :=
  HomotopyRep.liePicardClass_eq_iff hf hg

variable (G) in
/-- **Section II.10** (p. 175) for a compact Lie group. `Pic(G)` is isomorphic to a subgroup of the
Picard group of the Burnside ring: the group of the classes of invertible `A(G)`-modules which
become free over `C(G)` and over `A(G)/o(G)C(G)`. -/
def display_II_10_24_picard_lie : LiePicardGroup G ≃*
    ((CommRing.Pic.mapAlgebra (LieBurnsideRing G) (ClassFunctionRing G)).ker ⊓
      (CommRing.Pic.mapAlgebra (LieBurnsideRing G)
        (conductorBase (LieBurnsideRing G) (HomotopyRep.lieWeylIdeal G))).ker :
          Subgroup (CommRing.Pic (LieBurnsideRing G))) :=
  HomotopyRep.liePicardKernelEquiv G

/-- **Display II(10.24)** for a finite group. The two definitions of `Pic(G)` agree. -/
def display_II_10_24_finite_lie [Finite G] [DiscreteTopology G] :
    HomotopyRep.PicardGroup G ≃* display_II_10_24_lie G := HomotopyRep.finitePicardEquiv G

/-! ### The homomorphism `D` -/

section Exercises

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  {d : Subgroup G → ℕ}

/-- **Exercise II(10.28), 6** (p. 176) for a compact Lie group. The degree function of any `G`-map
`f : X → X` lies in the Burnside ring `A(G)`. -/
theorem exercise_II_10_28_6_lie (hX : HasCellModel G X d) (oX : RepOrientation X d)
    (f : GMap G X X) : ∃ a : LieBurnsideRing G,
      ∀ (H : SubgroupSpace G) (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G),
        LieBurnsideRing.ghost G a ⟨.mk H, hH⟩ = degreeFunction oX oX f H.toSubgroup :=
  hX.exists_ghost_eq_degreeFunction oX f

/-- **Exercise II(10.28), 7** (p. 176) for a compact Lie group, the main step. Two `G`-maps
`f, f' : X → Y` with degrees prime to `o(G)` satisfy `[d(f)] = [d(f')]` in `Pic(G)`. -/
theorem exercise_II_10_28_7_lie (hX : HasCellModel G X d) (hY : HasCellModel G Y d)
    {f f' : GMap G X Y} {c c' : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (hf' : HasLieDegrees d f' c')
    (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ))
    (hc' : ∀ x, IsCoprime (c' x) (LieBurnsideRing.weylExponent G : ℤ)) :
    liePicardClass c hc = liePicardClass c' hc' := hX.liePicardClass_eq hY hf hf' hc hc'

omit [T2Space G] in
/-- **Display II(10.26)** for a compact Lie group. For coherent orientations, the degree function
`(H) ↦ d(f^H)` is an element of `C(G)` which represents the degrees of `f`. -/
theorem display_II_10_26_coherent_lie [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) (hY : SphericalSpace Y d) {oX : RepOrientation X d}
    {oY : RepOrientation Y d} (ho : Coherent oX oY) (f : GMap G X Y) :
    ∃ c : ClassFunctionRing G, HasLieDegrees d f c ∧
      ∀ (H : SubgroupSpace G) (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G),
        c ⟨.mk H, hH⟩ = degreeFunction oX oY f H.toSubgroup :=
  ⟨hX.degreeLocallyConstant hG.out hY ho f, .of_orientation oX oY fun _ _ => .rfl, fun _ _ => rfl⟩

end Exercises

variable (G) in
/-- **Definition II(10.7)** (p. 170) for a compact Lie group. The monoid generated by the types of
the homotopy representations and of the unit spheres of orthogonal representations of `G` under the
join. -/
abbrev definition_II_10_7_all_lie : AddSubmonoid (GHType G) :=
  HomotopyRep.geometricRepTypes G ⊔ HomotopyRep.linearTypes G

omit [T2Space G] in
/-- **Definition II(10.7)**. The elements of this monoid are types of spaces of the class of this
file. -/
theorem definition_II_10_7_all_le_lie :
    definition_II_10_7_all_lie G ≤ HomotopyRep.cellModelTypes hG.out :=
  HomotopyRep.geometricRepTypes_sup_linearTypes_le

section Invariant

variable {A : AddSubmonoid (GHType.{0} G)} (hA : A ≤ HomotopyRep.cellModelTypes hG.out)

include hA in
/-- **Lemma II(10.25)** (p. 175) for a compact Lie group. Suppose `[X] - [Y] = [X'] - [Y']`. Let
`f : X → Y` and `f' : X' → Y'` be maps with degrees prime to `o(G)`. Then `[d(f)] = [d(f')]` in
`Pic(G)`. The equation holds in the group of any monoid `A` of types of spaces with cell models. -/
theorem lemma_II_10_25_lie {X Y X' Y' : GSpaceCat.{0} G} {d d' : Subgroup G → ℕ}
    (hX : HasCellModel G X d) (hY : HasCellModel G Y d) (hX' : HasCellModel G X' d')
    (hY' : HasCellModel G Y' d') (aX : GHType.mk (G := G) X ∈ A) (aY : GHType.mk (G := G) Y ∈ A)
    (aX' : GHType.mk (G := G) X' ∈ A) (aY' : GHType.mk (G := G) Y' ∈ A)
    (h : RepGroup.of ⟨_, aX⟩ - RepGroup.of ⟨_, aY⟩ = RepGroup.of ⟨_, aX'⟩ - RepGroup.of ⟨_, aY'⟩)
    {f : GMap G X Y} {f' : GMap G X' Y'} {c c' : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (hf' : HasLieDegrees d' f' c')
    (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ))
    (hc' : ∀ x, IsCoprime (c' x) (LieBurnsideRing.weylExponent G : ℤ)) :
    liePicardClass c hc = liePicardClass c' hc' :=
  (hf.isLieDegreeClass hX hY aX aY hc).unique hA (h ▸ hf'.isLieDegreeClass hX' hY' aX' aY' hc')

/-- **Display II(10.10)** (p. 170) for a compact Lie group. The group `v^∞(G)`: the kernel of the
dimension homomorphism for a monoid `A` of types of spaces with cell models. -/
abbrev display_II_10_10_kernel_lie : AddSubgroup (RepGroup A) :=
  (HomotopyRep.classDim (hA.trans (HomotopyRep.cellModelTypes_le_continuousTypes hG.out))).ker

/-- **Display II(10.26)** (p. 175) for a compact Lie group. The homomorphism
`D : v^∞(G) → Pic(G)`, `x ↦ [d(f)]` for `x = [X] - [Y]` and a `G`-map `f : X → Y` with degrees prime
to `o(G)`. The group `Pic(G)` is written additively. -/
def display_II_10_26_lie : display_II_10_10_kernel_lie hA →+ Additive (LiePicardGroup G) :=
  HomotopyRep.lieDegreeInvariant hA

/-- **Display II(10.26)** for a compact Lie group. Spaces with the same dimension function define an
element `[X] - [Y]` of `v^∞(G)`, there is a map `f : X → Y` with degrees prime to `o(G)`, and each
such map gives the value of `D`. -/
theorem display_II_10_26_eq_lie {X Y : GSpaceCat.{0} G} {d : Subgroup G → ℕ}
    (hX : HasCellModel G X d) (hY : HasCellModel G Y d) (aX : GHType.mk (G := G) X ∈ A)
    (aY : GHType.mk (G := G) Y ∈ A) :
    ∃ h : RepGroup.of ⟨_, aX⟩ - RepGroup.of ⟨_, aY⟩ ∈ display_II_10_10_kernel_lie hA,
      (∃ (f : GMap G X Y) (c : ClassFunctionRing G), HasLieDegrees d f c ∧
        ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ)) ∧
      ∀ (f : GMap G X Y) (c : ClassFunctionRing G) (_ : HasLieDegrees d f c)
        (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ)),
        (display_II_10_26_lie hA ⟨_, h⟩).toMul = liePicardClass c hc :=
  ⟨hX.sub_mem_ker_classDim _ hY aX aY, hX.exists_hasLieDegrees_isCoprime hY,
    fun _ _ hf hc => HomotopyRep.lieDegreeInvariant_eq_of_hasCellModel hA hX hY aX aY hf hc⟩

/-- **Display II(10.26)** for a compact Lie group. Every element of `v^∞(G)` is a difference
`[X] - [Y]` of spaces with the same dimension function. -/
theorem display_II_10_26_exists_lie {x : RepGroup A} (h : x ∈ display_II_10_10_kernel_lie hA) :
    ∃ (X Y : GSpaceCat.{0} G) (d : Subgroup G → ℕ) (_ : HasCellModel G X d) (_ : HasCellModel G Y d)
      (aX : GHType.mk (G := G) X ∈ A) (aY : GHType.mk (G := G) Y ∈ A),
      x = RepGroup.of ⟨_, aX⟩ - RepGroup.of ⟨_, aY⟩ := by
  obtain ⟨p, X, Y, d, ⟨M⟩, ⟨N⟩, aX, aY, -, -, -, hx, -⟩ :=
    HomotopyRep.exists_isLieDegreeClass hA _ h
  exact ⟨X, Y, d, ⟨X, _, _, .refl _ _, ⟨M⟩⟩, ⟨Y, _, _, .refl _ _, ⟨N⟩⟩, aX, aY, hx⟩

/-- **Theorem II(10.27)**, the injectivity, for a compact Lie group: the homomorphism
`D : v^∞(G) → Pic(G)` is injective for every monoid of types of spaces with cell models which
contains the types of the unit spheres of the orthogonal representations. -/
theorem theorem_II_10_27_injective_of_linear_lie (hL : HomotopyRep.linearTypes G ≤ A) :
    Function.Injective (display_II_10_26_lie hA) := HomotopyRep.lieDegreeInvariant_injective hA hL

variable (G) in
/-- **Theorem II(10.27)**, the injectivity, proved on pp. 175–176, for a compact Lie group: the
homomorphism `D : v^∞(G) → Pic(G)` is injective for the category of the homotopy representations and
the unit spheres of the orthogonal representations. -/
theorem theorem_II_10_27_injective_lie :
    Function.Injective (display_II_10_26_lie (definition_II_10_7_all_le_lie (G := G))) :=
  HomotopyRep.lieDegreeInvariant_geometric_injective G

variable (G) in
/-- **Display II(10.26)** for the category of the homotopy representations with the properties
(10.1)(i)–(iv) alone, with the group `v^∞(G)` of `display_II_10_10_lie`. -/
def display_II_10_26_complex_lie :
    display_II_10_10_lie (G := G) hG.out →+ Additive (LiePicardGroup G) :=
  display_II_10_26_lie (HomotopyRep.geometricRepTypes_le_cellModelTypes hG.out)

/-- **Theorem II(10.27)**, the injectivity, for the category of the homotopy representations with
the properties (10.1)(i)–(iv) alone. The element `x ∈ v^∞(G)` satisfies `D(x) = 0` if and only if it
becomes zero in the group `V^∞(G)` of the homotopy representations and the unit spheres of the
orthogonal representations. -/
theorem theorem_II_10_27_complex_lie (x : display_II_10_10_lie (G := G) hG.out) :
    display_II_10_26_complex_lie G x = 0 ↔ RepGroup.map (le_sup_left :
      definition_II_10_7_infinite_lie G ≤ definition_II_10_7_all_lie G) x.1 = 0 :=
  HomotopyRep.lieDegreeInvariant_eq_zero_iff
    (HomotopyRep.geometricRepTypes_le_cellModelTypes hG.out) x

/-- **Theorem II(10.27)**, the injectivity for a pair, for a compact Lie group. Let `f : X → Y` be a
`G`-map between spaces with the same dimension function, whose degrees are prime to `o(G)` and
represent `1` in `Pic(G)`. Then `X * S(V)` and `Y * S(V)` are `G`-homotopy equivalent for an
orthogonal representation `V` of `G`. -/
theorem theorem_II_10_27_stable_lie {X Y : Type} [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ} (hX : HasCellModel G X d)
    (hY : HasCellModel G Y d) {f : GMap G X Y} {c : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ))
    (h : liePicardClass c hc = 1) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (ρ : G →* (V ≃ₗᵢ[ℝ] V)),
        (Continuous fun p : G × V => ρ p.1 p.2) ∧
          GHomotopyEquivalent G (PairJoin X (RepSphere ρ)) (PairJoin Y (RepSphere ρ)) := by
  obtain ⟨W, ⟨V, h1, h2, h3, ρ, hρ, e⟩, h4⟩ := hX.exists_linear_join hY hf hc h
  have h5 : GHomotopyEquivalent G W (RepSphere ρ) := GHType.mk_eq_mk.mp e.symm
  exact ⟨V, h1, h2, h3, ρ, hρ.out, (PairJoin.gHomotopyEquivalent (.refl _ _) h5.symm).trans
    (h4.trans (PairJoin.gHomotopyEquivalent (.refl _ _) h5))⟩

end Invariant

end Picard

end TomDieck
