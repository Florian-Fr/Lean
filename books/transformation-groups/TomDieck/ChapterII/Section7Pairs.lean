module

public import TomDieck.ChapterII.Section7
public import TomDieck.ChapterII.Section7Boundary
public import TopComb.EquivariantHomotopy.StablePairs.PairTheory
public import TopComb.BurnsideRingLie.FiniteGroups

/-!
# tom Dieck, Chapter II, Section 7: the stable groups of pairs of `G`-spaces

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 150, for a
finite group `G`.

The stable homotopy groups `ω_nᴳ` form a homology theory on all pairs of `G`-spaces, with
`ω_nᴳ(X, A) = ω_nᴳ(C(A⁺ → X⁺))` (`stableHomology_II_7`). The exact sequences, homotopy invariance
and excision hold for each pair `(X, A)` and for each `G`-subspace `S ⊆ X` such that the closure of
`X ∖ S` is contained in the interior of `A`; there are no conditions on `X` and on `A ⊆ X`. The
theory is additive, `ω_nᴳ(X, ∅) = ω_nᴳ(X⁺)`, and `ω_nᴳ(X, A) = ω_nᴳ(X/A)` if `A ⊆ X` is a closed
`G`-cofibration, which is the definition of the group of a pair on p. 146. So Proposition (7.1)
applies to the natural transformations between `ω_*ᴳ` and additive homology theories.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb PointedGSpace GTopPair UnstableHomologyTheory

namespace TomDieck

universe v u

variable (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The stable homotopy groups as a homology theory on pairs**, p. 150: the theory
`ω_nᴳ(X, A) = ω_nᴳ(C(A⁺ → X⁺))`, `n ∈ ℤ`, on the pairs of `G`-spaces, for a finite group `G`. -/
def stableHomology_II_7 : GHomologyTheory.{u} G :=
  have : CompactSpace ZeroSphere.{u} := inferInstanceAs (CompactSpace (PUnit ⊕ PUnit))
  have : T2Space ZeroSphere.{u} := inferInstanceAs (T2Space (PUnit ⊕ PUnit))
  stablePairTheory ⟨ZeroSphere.{u}, Sum.inr (), ZeroSphere.fix.{u} G⟩

/-- The groups of the theory on pairs are the stable groups of the mapping cones. -/
theorem stableHomology_II_7_obj (n : ℤ) (P : GTopPair G) :
    ((stableHomology_II_7 G).h n).obj P =
      ((stableTheory_II_7 ⊤).h n).obj (topObj P.coneSpace) := rfl

/-- The homology theory `ω_*ᴳ` on pairs is additive, p. 150. -/
theorem isAdditive_stableHomology_II_7 : (stableHomology_II_7 G).IsAdditive :=
  have : CompactSpace ZeroSphere.{u} := inferInstanceAs (CompactSpace (PUnit ⊕ PUnit))
  have : T2Space ZeroSphere.{u} := inferInstanceAs (T2Space (PUnit ⊕ PUnit))
  isAdditive_stablePairTheory ⟨ZeroSphere.{u}, Sum.inr (), ZeroSphere.fix.{u} G⟩

variable {G}

/-- **The groups of a space**, p. 146 and p. 150: `ω_nᴳ(X⁺) ≅ ω_nᴳ(X, ∅)`, naturally in the
`G`-space `X`. -/
theorem stableHomology_II_7_space (n : ℤ) :
    ∃ e : ∀ (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
      ((stableTheory_II_7 ⊤).h n).obj (topObj (addBasepoint X)) ≃+
        ((stableHomology_II_7 G).h n).obj (ofSpace X),
      ∀ (X Y : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
        [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (f : EquivariantMap G X Y) x,
        e Y ((stableTheory_II_7 ⊤).ind n (topHom (plusHom f)) x) =
          (stableHomology_II_7 G).map n (ofMap f) (e X x) :=
  ⟨fun X _ _ _ ↦ (stableTheory_II_7 ⊤).pairSpaceEquiv n X,
    fun _ _ _ _ _ _ _ _ f x ↦ (stableTheory_II_7 ⊤).pairSpaceEquiv_naturality n f x⟩

/-- **The groups of a cofibration**, p. 146: if `A ⊆ X` is a closed `G`-cofibration, then
`ω_nᴳ(X, A) ≅ ω_nᴳ(X/A)`, naturally in the pair `(X, A)`. -/
theorem stableHomology_II_7_quotient (n : ℤ) :
    ∃ e : ∀ P : GTopPair G, IsGCofibration G (P.sub : Set P.carrier) →
      (((stableHomology_II_7 G).h n).obj P ≃+
        ((stableTheory_II_7 ⊤).h n).obj (topObj P.quotSpace)),
      ∀ (P Q : GTopPair G) (hP hQ) (f : P ⟶ Q) z,
        e Q hQ ((stableHomology_II_7 G).map n f z) =
          (stableTheory_II_7 ⊤).ind n (topHom (quotSpaceMap f)) (e P hP z) :=
  ⟨(stableTheory_II_7 ⊤).pairQuotEquiv n,
    fun _ _ hP hQ f z ↦ pairQuotEquiv_naturality (T := stableTheory_II_7 ⊤) n f hP hQ z⟩

/-- **Proposition II.(7.1) for the stable groups**, p. 150: let `k` be an additive homology theory
on the pairs of `G`-spaces, for the finite group `G`, and `t : ω_*ᴳ → k` a natural transformation.
If `t[𝔉₁, 𝔉₂]` is a natural isomorphism for each pair of open adjacent families, then `t` is a
natural isomorphism. -/
theorem proposition_II_7_1_stable {k : GHomologyTheory.{u} G} (hk : k.IsAdditive)
    (t : GHomologyTheory.Hom (stableHomology_II_7 G) k)
    (ht : ∀ (F₁ F₂ : Set (Subgroup G)) (H : Subgroup G), IsIsotropyFamily F₁ →
      IsIsotropyFamily F₂ → IsOpenFamily F₁ → IsOpenFamily F₂ → IsAdjacentPair F₁ F₂ H →
        ∀ P, (t.familyTheory F₁ F₂).IsIsoOn P) (P : GTopPair G) : t.IsIsoOn P :=
  proposition_II_7_1 isFiniteDimRealLieGroup_of_finite (isAdditive_stableHomology_II_7 G) hk t ht P

/-- **Proposition II.(7.1) for the stable groups**, p. 150, for a natural transformation
`t : h → ω_*ᴳ` defined on an additive homology theory `h`. -/
theorem proposition_II_7_1_stable' {h : GHomologyTheory.{u} G} (hh : h.IsAdditive)
    (t : GHomologyTheory.Hom h (stableHomology_II_7 G))
    (ht : ∀ (F₁ F₂ : Set (Subgroup G)) (H : Subgroup G), IsIsotropyFamily F₁ →
      IsIsotropyFamily F₂ → IsOpenFamily F₁ → IsOpenFamily F₂ → IsAdjacentPair F₁ F₂ H →
        ∀ P, (t.familyTheory F₁ F₂).IsIsoOn P) (P : GTopPair G) : t.IsIsoOn P :=
  proposition_II_7_1 isFiniteDimRealLieGroup_of_finite hh (isAdditive_stableHomology_II_7 G) t ht P

end TomDieck
