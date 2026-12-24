module

public import TomDieck.ChapterII.Section10Picard
public import TopComb.EquivariantHomotopy.PicardRealization.Surjectivity

/-!
# Chapter II, Section 10. The degree homomorphism is an isomorphism

Theorem (10.27) (p. 175) for a finite group `G`: the homomorphism `D : v^∞(G) → Pic(G)` is an
isomorphism. The injectivity is `TomDieck.theorem_II_10_27_injective`. Here each function on the
conjugacy classes of subgroups with values prime to `o(G)` is realized as the degree function of a
`G`-map between two homotopy representations with the same dimension function. For the surjectivity
the book refers to the literature. The proof here uses a mapping cone of a self-map of a countable
wedge of representation spheres. The complexes have finite dimension and in general infinitely many
cells, as the definition of `v^∞(G)` permits.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.HomotopyRep

variable (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

variable {G} in
/-- **Theorem II(10.27)**, the realization of degree functions: each function `u` on the conjugacy
classes of subgroups with values prime to `o(G)` is, up to signs, the degree function of a `G`-map
`f : X → Y` between homotopy representations with the same dimension function. The element
`[X] - [Y]` of `v^∞(G)` has the image `[u]` in `Pic(G)`. -/
theorem theorem_II_10_27_realization {u : OrbitType G → ℤ}
    (hu : ∀ o, IsCoprime (u o) (weylLcm G : ℤ)) :
    ∃ (X Y : GSpaceCat G) (d : Subgroup G → ℕ) (hX : Ordinary X d) (hY : Ordinary Y d)
      (f : GMap G X Y), HasDegrees d f u ∧
        ∃ h : repClass X hX - repClass Y hY ∈ display_II_10_10 G,
          (display_II_10_26 G ⟨_, h⟩).toMul = picardClass u hu := by
  obtain ⟨X, Y, d, f, hX, hY, hf⟩ := exists_hasDegrees_of_isCoprime hu
  obtain ⟨h, -, h1⟩ := display_II_10_26_eq hX hY
  exact ⟨X, Y, d, hX, hY, f, hf, h, h1 f u hf hu⟩

/-- **Theorem II(10.27)**, the surjectivity of `D : v^∞(G) → Pic(G)`. -/
theorem theorem_II_10_27_surjective : Function.Surjective (display_II_10_26 G) := by
  intro p
  obtain ⟨u, hu, hp⟩ := picardClass_surjective p.toMul
  obtain ⟨X, Y, d, hX, hY, f, -, h, h1⟩ := theorem_II_10_27_realization hu
  exact ⟨⟨_, h⟩, h1.trans hp⟩

/-- **Theorem II(10.27)** (p. 175). The homomorphism `D : v^∞(G) → Pic(G)` is an isomorphism. -/
theorem theorem_II_10_27 : Function.Bijective (display_II_10_26 G) :=
  ⟨theorem_II_10_27_injective G, theorem_II_10_27_surjective G⟩

/-- **Theorem II(10.27)**. The isomorphism `v^∞(G) ≅ Pic(G)` which is given by `D`. -/
def theorem_II_10_27_equiv : display_II_10_10 G ≃+ Additive (PicardGroup G) :=
  AddEquiv.ofBijective (display_II_10_26 G) (theorem_II_10_27 G)

end TomDieck
