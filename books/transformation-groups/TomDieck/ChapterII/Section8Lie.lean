module

public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideIso

/-!
# Chapter II, Section 8: the Burnside ring and stable self-maps of `S⁰` for compact Lie groups

T. tom Dieck, *Transformation Groups*, pp. 155–157, (8.4) and Exercises 1 and 5 of (8.13), p. 160,
for a compact Lie group `G`. The case of finite groups is in `TomDieck.ChapterII.Section8Stable`,
`TomDieck.ChapterII.Section8Index` and `TomDieck.ChapterIV.Section2Stems`.

* `ω₀ᴳ` is the ring `TopComb.StableStemOver (AdmissibleReps.continuous G)`, the direct limit of the
  homotopy sets `[S^V, S^V]⁰_G` over the continuous finite-dimensional complex representations `V`
  of `G`. The class of a pointed `G`-map `f : S^V → S^V` is `stemClassOver hV f`, where `hV` states
  that `V` is continuous.
* `d_H : ω₀ᴳ → ℤ` is `TopComb.stemDegreeOver (AdmissibleReps.continuous G) H`, and `deg f^H` is
  `TopComb.sphereFixedDegree f H`.
* `φ(G)` is `TopComb.finiteWeylClasses G`, the space of the conjugacy classes `(H)` of closed
  subgroups with finite `NH/H`; `C(G)` is the ring of the locally constant functions `φ(G) → ℤ`,
  and `δ : ω₀ᴳ → C(G)` is `TopComb.stemWeylDegrees G`.
* `TopComb.RetractionData G X V` consists of an open `G`-subset `U` of a representation `V`,
  `G`-maps `i : X → U`, `r : U → X` with `r i = id`, and a proper `G`-map `ϱ : U → [1, ∞[` which is
  equal to `1` near `i X`; `RetractionData.indexMap` is the map `f : S^V → S^V` of pp. 156–157,
  described in `TomDieck.index_II_8` for each group `G`.
* The index `I(X) ∈ ω₀ᴳ` of a compact `G`-ENR `X` is `TopComb.stemIndexLie`.
* `A(G)` is on the one hand the set of the classes of compact `G`-ENRs under the relation
  `TomDieck.eulerRelationLie G`, and on the other hand the ring `TopComb.LieBurnsideRing G`, in
  which `[X]` is `LieBurnsideRing.ofGENR X` and `φ_H` is `LieBurnsideRing.mark H`.

Euler characteristics are those of integral Čech cohomology.
-/

@[expose] public section

noncomputable section

open Module OnePoint TopComb TopComb.AdmissibleReps TopComb.LieBurnsideRing TauCeti

namespace TomDieck

attribute [local instance] realSMulCommClass_of_complex

/-! ### The ring `ω₀ᴳ` and the degree function -/

section Ring

variable {G : Type} [Group G] [TopologicalSpace G] {U V W : ComplexRep G}

/-- **The ring structure of `ω₀ᴳ`** (pp. 155–156) for a topological group `G`: the composition
`f ∘ f'` of self-maps of `S^V` and the smash product `f ∧ g` of self-maps of `S^U` and `S^V`
represent the products in the commutative ring `ω₀ᴳ`; the identity represents `1`. The smash product
is a self-map of `S^W` for an isomorphism `U ⊕ V ≅ W`. -/
theorem stableStem_multiplication_lie (hV : V ∈ continuous G) :
    (∀ f f' : SphereSelfMap G V,
      stemClassOver hV (f.comp f') = stemClassOver hV f * stemClassOver hV f') ∧
    (∀ (hW : W ∈ continuous G) (e : (U.prod V).Iso W) (f : SphereSelfMap G U)
      (g : SphereSelfMap G V),
      stemClassOver hW (sphereSmash (U := U) (V := V) e.real e.map_smul f g) =
        stemClassOver (left_mem e hW) f * stemClassOver hV g) ∧
    stemClassOver hV (.id G ∞) = 1 :=
  ⟨stemClassOver_comp hV, fun hW e f g ↦ stemClassOver_smash hW e f g, stemClassOver_id hV⟩

/-- **Degrees do not change under suspension** (p. 156): if `f : S^U → S^U` and `g : S^V → S^V`
represent the same element of `ω₀ᴳ`, then `deg f^H = deg g^H` for each `H` with `U^H ≠ 0` and
`V^H ≠ 0`, and this number is the value of the homomorphism of rings `d_H : ω₀ᴳ → ℤ`. -/
theorem degree_II_8_lie (hU : U ∈ continuous G) (hV : V ∈ continuous G) {f : SphereSelfMap G U}
    {g : SphereSelfMap G V} (h : stemClassOver hU f = stemClassOver hV g) {H : Subgroup G}
    (hUH : 0 < finrank ℝ (repFixed U H)) (hVH : 0 < finrank ℝ (repFixed V H)) :
    sphereFixedDegree f H = sphereFixedDegree g H ∧
      stemDegreeOver (continuous G) H (stemClassOver hU f) = sphereFixedDegree f H := by
  have h1 := stemDegreeOver_stemClassOver hU hUH f
  exact ⟨by rw [← h1, h, stemDegreeOver_stemClassOver hV hVH], h1⟩

end Ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The homomorphism `δ : ω₀ᴳ → C(G)`** (p. 156) for a compact Lie group `G`: there is exactly one
map which associates to the class of `f : S^V → S^V` a locally constant function on `φ(G)` with the
value `deg f^H` at `(H)` whenever `V^H ≠ 0`. It is a homomorphism of rings. -/
theorem degreeFunction_II_8_lie :
    ∃ δ : StableStemOver (continuous G) →+* LocallyConstant (finiteWeylClasses G) ℤ,
      (∀ (V : ComplexRep G) (hV : V ∈ continuous G) (f : SphereSelfMap G V) (H : SubgroupSpace G)
        (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G),
        0 < finrank ℝ (repFixed V H.toSubgroup) →
          δ (stemClassOver hV f) ⟨.mk H, hH⟩ = sphereFixedDegree f H.toSubgroup) ∧
      ∀ δ' : StableStemOver (continuous G) → LocallyConstant (finiteWeylClasses G) ℤ,
        (∀ (V : ComplexRep G) (hV : V ∈ continuous G) (f : SphereSelfMap G V) (H : SubgroupSpace G)
          (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G),
          0 < finrank ℝ (repFixed V H.toSubgroup) →
            δ' (stemClassOver hV f) ⟨.mk H, hH⟩ = sphereFixedDegree f H.toSubgroup) →
        δ' = δ := by
  have h (V : ComplexRep G) (hV : V ∈ continuous G) (f : SphereSelfMap G V) (H : SubgroupSpace G)
      (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G)
      (h0 : 0 < finrank ℝ (repFixed V H.toSubgroup)) :
      stemWeylDegrees G (stemClassOver hV f) ⟨.mk H, hH⟩ = sphereFixedDegree f H.toSubgroup :=
    (stemWeylDegrees_mk _ H hH).trans (stemDegreeOver_stemClassOver hV h0 f)
  refine ⟨stemWeylDegrees G, h, fun δ' h' ↦ funext fun z ↦ LocallyConstant.ext fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨V, hV, f, -, rfl, -⟩ := exists_common_stemClassOver z z
  induction c using SubgroupClassSpace.ind with
  | h H =>
    have h0 : 0 < finrank ℝ (repFixed ((ComplexRep.line G).prod V) H.toSubgroup) :=
      zero_lt_two.trans_le (two_le_finrank_line (V := V) H.toSubgroup)
    have hV' : (ComplexRep.line G).prod V ∈ continuous G := line_prod_mem hV
    exact (h' ((ComplexRep.line G).prod V) hV' f H hc h0).trans
      (h ((ComplexRep.line G).prod V) hV' f H hc h0).symm

/-! ### Exercise 5 -/

omit [IsTopologicalGroup G] [T2Space G] hG in
/-- **The Hopf theorem for `[S^V, S^V]⁰_G`** (Exercise 5 of (8.13), p. 160, the hint) for a compact
Lie group `G` and a continuous complex representation `V` with `V^G ≠ 0`: two pointed `G`-maps
`S^V → S^V` are pointed `G`-homotopic if and only if `deg f^H = deg f'^H` for all closed subgroups
`H` with finite `NH/H`. -/
theorem exercise_II_8_13_5_unstable_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {V : ComplexRep G} (hV : V ∈ continuous G)
    (h : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G))) (f f' : SphereSelfMap G V) :
    PointedEquivariantHomotopic f f' ↔ ∀ H : Subgroup G, IsClosed (H : Set G) →
      Finite (NormalizerQuotient H) → sphereFixedDegree f H = sphereFixedDegree f' H :=
  have := mem_continuous_iff.1 hV
  sphereSelfMap_homotopic_iff_of_complex hG h f f'

/-- **Exercise 5 of (8.13)** (p. 160; used on p. 156) for a compact Lie group `G`: the ring
homomorphism `δ : ω₀ᴳ → C(G)`, which associates to an element its degree function, is injective. -/
theorem exercise_II_8_13_5_lie :
    Function.Injective
      (stemWeylDegrees G : StableStemOver (continuous G) →+*
        LocallyConstant (finiteWeylClasses G) ℤ) :=
  stemWeylDegrees_injective

/-- **`A(G)` and `ω₀ᴳ` are described by the same congruences** (p. 157, the computational proof of
the bijectivity of `I`), for a compact Lie group `G`: the images of `δ : ω₀ᴳ → C(G)` and of
`A(G) → C(G)` agree, and `z ∈ C(G)` belongs to them if and only if
`∑_(K) n(H, K) z(K) ≡ 0 mod |NH/H|` for all `(H) ∈ φ(G)`, with the numbers `n(H, K)` of IV.(5.6). -/
theorem degreeFunction_congruences_lie :
    (stemWeylDegrees G).range = (ghost G).range ∧
    ∀ z : LocallyConstant (finiteWeylClasses G) ℤ,
      z ∈ (stemWeylDegrees G).range ↔ LieCongruences z := by
  have h : (stemWeylDegrees G).range = (ghost G).range := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨stemToBurnside G w, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨w, rfl⟩ := stemToBurnside_surjective x
      exact ⟨w, rfl⟩
  exact ⟨h, fun z ↦ by rw [h, mem_range_ghost_iff]⟩

/-! ### The Lefschetz–Dold index -/

section Index

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
  [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y] {V W : ComplexRep G}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- **Existence of the data** (p. 156) for a topological group `G`: for each compact `G`-ENR `X`
there are a continuous complex representation `V`, an open `G`-subset `U` of `V`, and maps `i`, `r`
and `ϱ` with the required properties. -/
theorem index_II_8_exists_lie (h : IsGENR G X) :
    ∃ V ∈ continuous G, Nonempty (RetractionData G X V) :=
  exists_continuous_retractionData h

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- **The degrees of the index map** (p. 157): `f^H` has degree `χ(X^H)`, for each `H` with
`V^H ≠ 0`; and `d_H[f] = χ(X^H)` for each subgroup `H`, without a condition on `V`. -/
theorem degree_II_8_index_lie (hV : V ∈ continuous G) (d : RetractionData G X V)
    (H : Subgroup G) :
    (0 < finrank ℝ (repFixed V H) → sphereFixedDegree d.indexMap H = fixedEulerChar H X) ∧
      stemDegreeOver (continuous G) H (stemClassOver hV d.indexMap) = fixedEulerChar H X :=
  ⟨fun hH ↦ (stemDegreeOver_stemClassOver hV hH _).symm.trans
    (stemDegreeOver_indexClassOver hV d H),
    stemDegreeOver_indexClassOver hV d H⟩

/-- **The class of `f` in `ω₀ᴳ` only depends on the family of Euler characteristics** `χ(X^H)` for
the closed subgroups `H` (p. 157), and it determines this family. -/
theorem index_II_8_euler_lie (hV : V ∈ continuous G) (hW : W ∈ continuous G)
    (d : RetractionData G X V) (d' : RetractionData G Y W) :
    stemClassOver hV d.indexMap = stemClassOver hW d'.indexMap ↔
      ∀ H : SubgroupSpace G, fixedEulerChar H.toSubgroup X = fixedEulerChar H.toSubgroup Y :=
  indexClassOver_eq_iff hV hW d d'

/-- **Independence of `V`, `U`, `i`, `r` and `ϱ`** (p. 157). -/
theorem index_II_8_independent_lie (hV : V ∈ continuous G) (hW : W ∈ continuous G)
    (d : RetractionData G X V) (d' : RetractionData G X W) :
    stemClassOver hV d.indexMap = stemClassOver hW d'.indexMap :=
  (index_II_8_euler_lie hV hW d d').2 fun _ ↦ rfl

/-- **The Lefschetz–Dold index `I(X)` of a compact `G`-ENR** (p. 157) for a compact Lie group `G`:
it is the class of the index map for every choice of the data, and `d_H(I(X)) = χ(X^H)`. -/
theorem index_II_8_class_lie (h : IsGENR G X) :
    (∀ (V : ComplexRep G) (hV : V ∈ continuous G) (d : RetractionData G X V),
      stemIndexLie h = stemClassOver hV d.indexMap) ∧
    ∀ H : Subgroup G, stemDegreeOver (continuous G) H (stemIndexLie h) = fixedEulerChar H X :=
  ⟨fun _ hV d ↦ stemIndexLie_eq h hV d, stemDegreeOver_stemIndexLie h⟩

/-- **Homotopy invariance of the index**: `G`-homotopy equivalent compact `G`-ENRs have the same
index. -/
theorem index_II_8_homotopy_lie (h : IsGENR G X) (h' : IsGENR G Y)
    (e : GHomotopyEquivalent G X Y) : stemIndexLie h = stemIndexLie h' :=
  stemIndexLie_eq_of_gHomotopyEquivalent h h' e

end Index

/-! ### (8.4) -/

variable (G) in
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- **The equivalence relation** of p. 157 on compact `G`-ENRs for a topological group `G`: `X ∼ Y`
if and only if `χ(X^H) = χ(Y^H)` for all closed subgroups `H` of `G`. -/
@[implicit_reducible]
def eulerRelationLie : Setoid (CompactGENR G) where
  r X Y := ∀ H : Subgroup G, IsClosed (H : Set G) → fixedEulerChar H X = fixedEulerChar H Y
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h H hH ↦ (h H hH).symm, fun h h' H hH ↦
    (h H hH).trans (h' H hH)⟩

/-- **(8.4)** (p. 157) for a compact Lie group `G`: the assignment `X ↦ I(X)` of the Lefschetz–Dold
index induces a well defined bijection `I : A(G) → ω₀ᴳ`, where `A(G)` is the set of classes of
compact `G`-ENRs under `χ(X^H) = χ(Y^H)`. It carries disjoint unions to sums, cartesian products to
products (Exercise 1 of (8.13)) and the point to `1`. It is the only map such that `I[X]` has the
degrees `d_H = χ(X^H)` for the closed subgroups `H`. -/
theorem display_II_8_4_lie :
    ∃ I : Quotient (eulerRelationLie G) ≃ StableStemOver (continuous G),
      (∀ X : CompactGENR G, I (Quotient.mk _ X) = stemIndexLie X.isGENR) ∧
      (∀ X Y : CompactGENR G, I (Quotient.mk _ (X.sum hG.out Y)) =
        I (Quotient.mk _ X) + I (Quotient.mk _ Y)) ∧
      (∀ X Y : CompactGENR G, I (Quotient.mk _ (X.prod hG.out Y)) =
        I (Quotient.mk _ X) * I (Quotient.mk _ Y)) ∧
      I (Quotient.mk _ EulerClassGroup.point) = 1 ∧
      ∀ J : Quotient (eulerRelationLie G) → StableStemOver (continuous G),
        (∀ (X : CompactGENR G) (H : SubgroupSpace G), stemDegreeOver (continuous G) H.toSubgroup
          (J (Quotient.mk _ X)) = fixedEulerChar H.toSubgroup X) → J = I := by
  let q : Quotient (eulerRelationLie G) → LieBurnsideRing G :=
    Quotient.lift ofGENR fun _ _ h ↦ ofGENR_eq_iff.2 h
  have hq : Function.Bijective q := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · induction x, y using Quotient.inductionOn₂ with
      | h X Y => exact fun h ↦ Quotient.sound (ofGENR_eq_iff.1 h)
    · obtain ⟨X, rfl⟩ := ofGENR_surjective x
      exact ⟨Quotient.mk _ X, rfl⟩
  let I : Quotient (eulerRelationLie G) ≃ StableStemOver (continuous G) :=
    (Equiv.ofBijective q hq).trans (burnsideStemEquivLie G).toEquiv
  have hI (X : CompactGENR G) : I (Quotient.mk _ X) = stemIndexLie X.isGENR :=
    burnsideStemEquivLie_ofGENR X
  refine ⟨I, hI, fun X Y ↦ ?_, fun X Y ↦ ?_, ?_, fun J hJ ↦ funext fun x ↦ ?_⟩
  · rw [hI, hI, hI, stemIndexLie_sum]
  · rw [hI, hI, hI, stemIndexLie_prod]
  · have : Unique (EulerClassGroup.point (G := G)) := inferInstanceAs (Unique PUnit)
    rw [hI, stemIndexLie_of_unique]
  · induction x using Quotient.inductionOn with
    | h X =>
      exact stableStemLie_ext fun H ↦ by rw [hJ, hI, stemDegreeOver_stemIndexLie]

/-- **(8.4)** (p. 157) for a compact Lie group `G`, with the Burnside ring `A(G)` of Chapter IV:
there is exactly one isomorphism of rings `I_G : A(G) ≅ ω₀ᴳ` with **`d_H I_G = φ_H`** for all closed
subgroups `H` of `G` (p. 244), and `I_G[X] = I(X)` for each compact `G`-ENR `X`. -/
theorem display_II_8_4_ring_lie :
    ∃ I : LieBurnsideRing G ≃+* StableStemOver (continuous G),
      (∀ (H : SubgroupSpace G) (x : LieBurnsideRing G),
        stemDegreeOver (continuous G) H.toSubgroup (I x) = mark H x) ∧
      (∀ X : CompactGENR G, I (ofGENR X) = stemIndexLie X.isGENR) ∧
      ∀ J : LieBurnsideRing G → StableStemOver (continuous G),
        (∀ (H : SubgroupSpace G) (x : LieBurnsideRing G),
          stemDegreeOver (continuous G) H.toSubgroup (J x) = mark H x) → J = I :=
  ⟨burnsideStemEquivLie G, stemDegreeOver_burnsideStemEquivLie, burnsideStemEquivLie_ofGENR,
    fun J hJ ↦ funext fun x ↦ stableStemLie_ext fun H ↦ by
      rw [hJ, stemDegreeOver_burnsideStemEquivLie]⟩

/-- **The basis of `ω₀ᴳ`** (pp. 156–157) for a compact Lie group `G`: the elements `I(G/H)` form a
basis of the abelian group `ω₀ᴳ`, with one closed subgroup `H` for each class `(H) ∈ φ(G)`. -/
theorem basis_II_8_lie :
    ∃ b : Basis (finiteWeylClasses G) ℤ (StableStemOver (continuous G)),
      ∀ c : finiteWeylClasses G, b c = stemIndexLie
        (CompactGENR.orbit hG.out c.1.rep.toSubgroup c.1.rep.isClosed_toSubgroup).isGENR :=
  ⟨stemBasisLie G, stemBasisLie_apply⟩

/-- **The comparison with the case of a finite group**: for a finite group `G` with the discrete
topology `ω₀ᴳ` is the ring `TopComb.StableStem G` formed with all complex representations, `A(G)` is
the Burnside ring of finite `G`-sets, and the isomorphism `I_G` of `display_II_8_4_ring_lie` is the
isomorphism `[S] ↦ I(S)` of `TomDieck.display_II_8_4`. The index `I(X)` of a compact `G`-ENR is the
element of `TomDieck.index_II_8_class`. -/
theorem display_II_8_4_finite_lie [Finite G] [DiscreteTopology G] :
    (∀ x : BurnsideRing G, StableStemOver.discreteRingEquiv
      (burnsideStemEquivLie G (finiteEquiv G x)) = burnsideStemEquiv G x) ∧
    ∀ X : CompactGENR G,
      StableStemOver.discreteRingEquiv (stemIndexLie X.isGENR) = lefschetzDoldIndex X.isGENR :=
  ⟨discreteRingEquiv_burnsideStemEquivLie, fun X ↦ discreteRingEquiv_stemIndexLie X.isGENR⟩

end TomDieck
