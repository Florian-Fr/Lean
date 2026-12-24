module

public import TomDieck.ChapterIII.Section5Homotopy
public import TopComb.EquivariantHomotopy.TorusRepInfinite.GeneralizedSpheres

/-!
# Section III.5: homotopy representations of a torus, with infinitely many cells

T. tom Dieck, *Transformation Groups*, p. 217, Theorem (5.16) in full: for a torus `T` the
homomorphisms `RO(T) → V(T) → V^∞(T) → Ṽ^∞(T)` of (5.15) are isomorphisms. The definitions and the
first homomorphism are in `TomDieck.ChapterIII.Section5Homotopy`.

* Part (i) of the proof: a homotopy representation and a generalized homotopy representation of `T`
  are `T`-homotopy equivalent if and only if they have the same dimension function.
* Part (ii): the dimension functions of `Ṽ^∞(T)` are those of `RO(T)`, and generalized homotopy
  representations are stably linear.
* Part (iii): `Dim : Ṽ^∞(T) → C'(T)` is injective.
* Theorem (5.16).

The number of cells is arbitrary; as in II(10.1), the dimensions of the cells are bounded and the
number of orbit types is finite. The torus lies in the lowest universe in the statements about
generalized homotopy representations.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open MulAction TopComb TopComb.HomotopyRep TauCeti

/-- **III(5.16)(i)** (p. 217). Let `X` be a homotopy representation and `Y` a generalized homotopy
representation of a torus `T`. Then `X` and `Y` are `T`-homotopy equivalent if and only if they have
the same dimension function. -/
theorem theorem_III_5_16_i_generalized {T X Y : Type} [CommGroup T] [TopologicalSpace T]
    [IsTopologicalGroup T] [CompactSpace T] [TopologicalSpace X] [MulAction T X]
    [TopologicalSpace Y] [MulAction T Y] {d d' : Subgroup T → ℕ} {k : ℕ}
    (e : T ≃ₜ* (Fin k → Circle)) (hX : Geometric X d) (hY : Generalized Y d') :
    GHomotopyEquivalent T X Y ↔ ∀ H : Subgroup T, IsClosed (H : Set T) → d H = d' H :=
  ⟨fun h H hH => hX.spheres.unique (h.hasDimensions hY.spheres) H hH,
    TorusRep.gHomotopyEquivalent_of_generalized e hX hY⟩

universe u

/-- **III(5.16)(ii)** (p. 217), the dimension functions. For a generalized homotopy representation
`X` of a torus there are finitely many characters `χ i` and `χ' i` of `T` onto the circle group with
`d(H) + 2 #{i | H ≤ ker χ' i} = d(T) + 2 #{i | H ≤ ker χ i}` for all closed subgroups `H`. -/
theorem theorem_III_5_16_ii_generalized {T X : Type u} [CommGroup T] [TopologicalSpace T]
    [CompactSpace T] [ConnectedSpace T] (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    [TopologicalSpace X] [MulAction T X] {d : Subgroup T → ℕ} (hX : Generalized X d) :
    ∃ (m m' : ℕ) (χ : Fin m → T →ₜ* Circle) (χ' : Fin m' → T →ₜ* Circle),
      (∀ i, Function.Surjective (χ i)) ∧ (∀ i, Function.Surjective (χ' i)) ∧
        ∀ H : Subgroup T, IsClosed (H : Set T) →
          d H + 2 * TorusRep.count χ' H = d ⊤ + 2 * TorusRep.count χ H :=
  TorusRep.exists_characters_of_generalized hT hX

section Groups

variable {T : Type} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- **III(5.16)(ii)** (p. 217), the types. After the join with the unit sphere of a representation,
a generalized homotopy representation of `T` is `T`-homotopy equivalent to the unit sphere of a
representation. The classes are taken in the monoid of `T`-homotopy types, in which the sum is the
join. -/
theorem theorem_III_5_16_ii_stable_generalized {X : GSpaceCat T} {d : Subgroup T → ℕ}
    (hX : Generalized X d) :
    ∃ a ∈ linearTypes T, ∃ b ∈ linearTypes T, GHType.mk (G := T) X + a = b :=
  TorusRep.exists_stable_linear_of_generalized hT hX

/-- **III(5.16)(iii)** (p. 217). `Dim : Ṽ^∞(T) → C'(T)` is injective. The values are taken in the
functions on the closed subgroups. -/
theorem theorem_III_5_16_iii [IsTopologicalGroup T] :
    Function.Injective (Dim (TorusRep.generalizedRepTypes_le T)) :=
  TorusRep.Dim_generalized_injective hT

/-- **III(5.16)(iii)** (p. 217), for the spaces: generalized homotopy representations of a torus
with the same dimension function are `T`-homotopy equivalent after the join with the unit sphere of
a representation. -/
theorem theorem_III_5_16_iii_stable {X Y : GSpaceCat T} {d d' : Subgroup T → ℕ}
    (hX : Generalized X d) (hY : Generalized Y d')
    (h : ∀ H : Subgroup T, IsClosed (H : Set T) → d H = d' H) :
    ∃ a ∈ linearTypes T, GHType.mk (G := T) X + a = GHType.mk Y + a :=
  TorusRep.exists_mk_add_eq_of_dimensions hT hX hY h

/-- **Theorem III(5.16)** (p. 217), for the second homomorphism in (5.15): `V(T) → V^∞(T)` is an
isomorphism. -/
theorem theorem_III_5_16_finite : Function.Bijective (display_III_5_15_finite T) :=
  TorusRep.map_finiteRepTypes_bijective hT

/-- **Theorem III(5.16)** (p. 217), for the third homomorphism in (5.15): `V^∞(T) → Ṽ^∞(T)` is an
isomorphism. -/
theorem theorem_III_5_16_generalized : Function.Bijective (display_III_5_15_generalized T) :=
  TorusRep.map_repTypes_bijective hT

omit hT in
/-- **Theorem III(5.16)** (p. 217). For a torus `T` the homomorphisms
`RO(T) → V(T) → V^∞(T) → Ṽ^∞(T)` of (5.15) are isomorphisms. -/
theorem theorem_III_5_16_full [IsTopologicalGroup T]
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) :
    Function.Bijective (display_III_5_15_linear hT) ∧
      Function.Bijective (display_III_5_15_finite T) ∧
        Function.Bijective (display_III_5_15_generalized T) :=
  ⟨theorem_III_5_16 hT, theorem_III_5_16_finite hT, theorem_III_5_16_generalized hT⟩

omit hT in
/-- **III(5.16)(ii)** (p. 217), the images. `Dim : RO(T) → C'(T)` and `Dim : Ṽ^∞(T) → C'(T)` have
the same image. The first homomorphism is the composite of (5.15) with the second one. -/
theorem theorem_III_5_16_ii_image [IsTopologicalGroup T]
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) :
    ((Dim (TorusRep.generalizedRepTypes_le T)).comp ((display_III_5_15_generalized T).comp
      ((display_III_5_15_finite T).comp (display_III_5_15_linear hT)))).range =
        (Dim (TorusRep.generalizedRepTypes_le T)).range := by
  obtain ⟨h1, h2, h3⟩ := theorem_III_5_16_full hT
  have h : Function.Surjective ((display_III_5_15_generalized T).comp
      ((display_III_5_15_finite T).comp (display_III_5_15_linear hT))) :=
    h3.surjective.comp (h2.surjective.comp h1.surjective)
  rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr h, ← AddMonoidHom.range_eq_map]

end Groups

end TomDieck
