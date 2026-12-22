module

public import TopComb.AdditiveInvariant.GSpaces

/-!
# Chapter IV, Section 1: functorial additive invariants (Lück)

T. tom Dieck, *Transformation Groups*, IV (1.28)–(1.33), pp. 237–239. These results are formal.

* (1.28): an admissible category of `G`-spaces is `TopComb.GSpaceCat.Admissible X` for a family
  `X : ι → GSpaceCat G` of `G`-spaces indexed by a small type: the full subcategory
  `InducedCategory (GSpaceCat G) X` (the book's `C` is equivalent to a small category). Here `G`
  is any topological group.
* (1.29): a functorial additive invariant is `TopComb.FunctorialAdditiveInvariant S` for the
  additive structure `S = hX.additiveStructure` (`G`-homotopy, `G`-homotopy equivalences, pushout
  squares along `G`-cofibrations, `∅`); universality is
  `TopComb.FunctorialAdditiveInvariant.IsUniversal`, and an additive invariant (constant
  functor) is `TopComb.AdditiveInvariant`.
* (1.32), (1.33) and the restriction formula of p. 239 are stated for small categories with an
  additive structure (`TopComb.AdditiveStructure`), of which the admissible categories of
  `G`-spaces are instances; the product and restriction functors are assumed to preserve the
  structure (in each variable). A natural pairing `U₁(Y₁) ⊗ U₂(Y₂) → U(Y₁ × Y₂)` is a natural
  transformation `F : U₂ → T`, `T(Y₂) = Hom(U₁, U(? × Y₂))`, as on p. 238;
  `TopComb.FunctorialAdditiveInvariant.pairing F Y₁ Y₂` is the biadditive map.
-/

@[expose] public section

open CategoryTheory Limits TopComb

namespace TomDieck

universe u

section GSpaces

variable {G : Type u} [Group G] [TopologicalSpace G] {ι : Type u} {X : ι → GSpaceCat G}

/-- **IV(1.29)** (p. 237), the axioms of a functorial additive invariant `(B, b)` on an admissible
category `C` of `G`-spaces: (i) `B(f) b(X) = b(Y)` for a `G`-homotopy equivalence `f : X → Y`, and
`B(f) = B(g)` for `f ≃_G g`; (ii) for a pushout square of `G`-spaces with a `G`-cofibration
`k : X₀ → X₁`, `b(X) = B(j₁) b(X₁) + B(j₂) b(X₂) - B(j₀) b(X₀)`, `j₀ = j₁ k`; (iii) `b(∅) = 0`. -/
theorem definition_IV_1_29 (hX : GSpaceCat.Admissible X)
    (V : FunctorialAdditiveInvariant hX.additiveStructure) :
    (∀ {i j : ι} (f : X i ⟶ X j), GSpaceCat.IsGHomotopyEquiv f →
      (V.B.map (C := InducedCategory (GSpaceCat G) X) (InducedCategory.homMk f)).hom (V.b i) =
        V.b j) ∧
    (∀ {i j : ι} (f g : X i ⟶ X j), GSpaceCat.GHomotopic f g →
      V.B.map (C := InducedCategory (GSpaceCat G) X) (InducedCategory.homMk f) =
        V.B.map (InducedCategory.homMk g)) ∧
    (∀ {i₀ i₁ i₂ i : ι} (k : X i₀ ⟶ X i₁) (l : X i₀ ⟶ X i₂) (j₁ : X i₁ ⟶ X i)
      (j₂ : X i₂ ⟶ X i), GSpaceCat.IsGCofibration k → IsPushout k l j₁ j₂ →
        V.b i = (V.B.map (C := InducedCategory (GSpaceCat G) X)
            (InducedCategory.homMk j₁)).hom (V.b i₁) +
          (V.B.map (C := InducedCategory (GSpaceCat G) X)
            (InducedCategory.homMk j₂)).hom (V.b i₂) -
          (V.B.map (C := InducedCategory (GSpaceCat G) X)
            (InducedCategory.homMk (k ≫ j₁))).hom (V.b i₀)) ∧
    V.b hX.empty = 0 ∧ IsEmpty (X hX.empty) :=
  ⟨fun f hf => V.map_b (InducedCategory.homMk f) hf,
    fun _ _ h => V.map_eq (S := hX.additiveStructure) (f := InducedCategory.homMk _)
      (g := InducedCategory.homMk _) h,
    fun k l j₁ j₂ hk hp => V.b_square (S := hX.additiveStructure)
      (k := InducedCategory.homMk k) (l := InducedCategory.homMk l)
      (j₁ := InducedCategory.homMk j₁) (j₂ := InducedCategory.homMk j₂) ⟨hk, hp⟩,
    V.b_empty, hX.isEmpty_empty⟩

/-- **IV(1.30) Proposition** (p. 238): let `(B, b)` be a universal functorial additive invariant
on an admissible category of `G`-spaces containing the point space `P`. Then the additive
invariant `A = B(P)`, `a(X) = B(p_X) b(X)` is universal. -/
theorem proposition_IV_1_30 (hX : GSpaceCat.Admissible X)
    {V : FunctorialAdditiveInvariant hX.additiveStructure} (hV : V.IsUniversal) (P : ι)
    [Unique (X P)] : (V.toAdditiveInvariant (GSpaceCat.isTerminalOfUnique X P)).IsUniversal :=
  FunctorialAdditiveInvariant.isUniversal_toAdditiveInvariant hV _

/-- **IV(1.31) Proposition** (p. 238): an admissible category of `G`-spaces has a universal
functorial additive invariant (the Grothendieck construction
`TopComb.AdditiveStructure.universal`: `U(Y)` is the free abelian group on the maps `X → Y` in
`C` modulo the relations of the proof, `u(Y)` the class of the identity). -/
theorem proposition_IV_1_31 (hX : GSpaceCat.Admissible X) :
    ∃ U : FunctorialAdditiveInvariant hX.additiveStructure, U.IsUniversal :=
  exists_isUniversal _

end GSpaces

section Formulas

variable {C C₁ C₂ D : Type u} [SmallCategory C] [SmallCategory C₁] [SmallCategory C₂]
  [SmallCategory D] {S : AdditiveStructure C} {S₁ : AdditiveStructure C₁}
  {S₂ : AdditiveStructure C₂} {T : AdditiveStructure D}

/-- **IV(1.32)** (p. 238), the external product formula: let `(Y₁, Y₂) ↦ Y₁ × Y₂` be a bifunctor
`μ : C₁ × C₂ → C` preserving the additive structure in each variable, `(U₁, u₁)`, `(U₂, u₂)`
universal and `(U, u)` a functorial additive invariant for `C`. Then there is exactly one natural
pairing `P(Y₁, Y₂) : U₁(Y₁) ⊗ U₂(Y₂) → U(Y₁ × Y₂)` sending `u₁(Y₁) ⊗ u₂(Y₂)` to `u(Y₁ × Y₂)`. -/
theorem display_IV_1_32 (μ : C₁ ⥤ C₂ ⥤ C) (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂))
    (h₂ : ∀ Y₁, S₂.Preserves S (μ.obj Y₁)) {U₁ : FunctorialAdditiveInvariant S₁}
    (hU₁ : U₁.IsUniversal) {U₂ : FunctorialAdditiveInvariant S₂} (hU₂ : U₂.IsUniversal)
    (U : FunctorialAdditiveInvariant S) :
    ∃! F : U₂.B ⟶ FunctorialAdditiveInvariant.pairingTarget μ U₁ U, ∀ (Y₁ : C₁) (Y₂ : C₂),
      FunctorialAdditiveInvariant.pairing F Y₁ Y₂ (U₁.b Y₁) (U₂.b Y₂) =
        U.b ((μ.obj Y₁).obj Y₂) :=
  FunctorialAdditiveInvariant.exists_unique_pairing hU₁ U h₁ h₂ hU₂

/-- **IV, p. 239**, the restriction formula: for a functor `res : C → D` preserving the additive
structure (restriction to a subgroup `H`), `(U, u)` universal for `C` and `(V, v)` universal for
`D`, there is a unique natural transformation `R : U → V ∘ res` with `R(u(Y)) = v(res Y)`. -/
theorem display_IV_1_33_restriction (res : C ⥤ D) (hres : S.Preserves T res)
    {U : FunctorialAdditiveInvariant S} (hU : U.IsUniversal)
    (V : FunctorialAdditiveInvariant T) :
    ∃! R : U.B ⟶ res ⋙ V.B, ∀ Y, (R.app Y).hom (U.b Y) = V.b (res.obj Y) :=
  FunctorialAdditiveInvariant.exists_unique_restriction hU V hres

/-- **IV(1.33)** (p. 239), the internal product formula: if `C` is closed under products
`Y₁ × Y₂` (diagonal action) and the product preserves the additive structure in each variable,
there is a unique natural pairing `P(Y₁, Y₂) : U(Y₁) ⊗ U(Y₂) → U(Y₁ × Y₂)` sending
`u(Y₁) ⊗ u(Y₂)` to `u(Y₁ × Y₂)`. -/
theorem display_IV_1_33 (μ : C ⥤ C ⥤ C) (h₁ : ∀ Y₂, S.Preserves S (μ.flip.obj Y₂))
    (h₂ : ∀ Y₁, S.Preserves S (μ.obj Y₁)) {U : FunctorialAdditiveInvariant S}
    (hU : U.IsUniversal) :
    ∃! F : U.B ⟶ FunctorialAdditiveInvariant.pairingTarget μ U U, ∀ Y₁ Y₂ : C,
      FunctorialAdditiveInvariant.pairing F Y₁ Y₂ (U.b Y₁) (U.b Y₂) = U.b ((μ.obj Y₁).obj Y₂) :=
  FunctorialAdditiveInvariant.exists_unique_pairing hU U h₁ h₂ hU

end Formulas

end TomDieck
