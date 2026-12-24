module

public import TomDieck.ChapterII.Section10Realization
public import TopComb.BurnsideRing.PicardGroup.InvertibleModules

/-!
# Chapter II, Section 10. `Pic(G)` and the Picard group of the Burnside ring

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 175: the group
`Pic(G) = C̄* / C* Ā*` of (10.24) is isomorphic to the Picard group of the Burnside ring `A(G)`, the
group of the isomorphism classes of invertible `A(G)`-modules with the tensor product as
multiplication. The group `G` is finite.

The isomorphism sends the class of a function `f ∈ C(G)` with values prime to `o(G)` to the class of
the module `M(f) = {x ∈ C(G) | x ≡ f a mod o(G) for some a ∈ A(G)}`. With Theorem (10.27) the group
`v^∞(G)` of the differences `[X] - [Y]` of homotopy representations with the same dimension function
is isomorphic to the Picard group of `A(G)`; a `G`-map `f : X → Y` with degrees prime to `o(G)`
gives the module `M(d(f))`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.HomotopyRep TopComb.BurnsidePicard CommRing

variable {G : Type} [Group G] [Finite G]

/-- **The module `M(f)`** which belongs to a function `f ∈ C(G)`, p. 175: the functions `x ∈ C(G)`
with `x ≡ f a` modulo `o(G)` for some element `a` of the Burnside ring. The Burnside ring acts
through the inclusion `A(G) ⊆ C(G)`. -/
abbrev module_II_10_24 (f : OrbitType G → ℤ) : Submodule (BurnsideRing G) (OrbitType G → ℤ) :=
  degreeModule f

/-- The elements of the module of a function `f`. -/
theorem module_II_10_24_mem {f x : OrbitType G → ℤ} : x ∈ module_II_10_24 f ↔
    ∃ a : BurnsideRing G, ∀ o, x o ≡ f o * BurnsideRing.ghostHom a o [ZMOD weylLcm G] :=
  mem_degreeModule

/-- The modules `M(f)` are invertible, and `M(f) M(g) = M(f g)`. -/
theorem module_II_10_24_invertible {f g : OrbitType G → ℤ}
    (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) (hg : ∀ o, IsCoprime (g o) (weylLcm G : ℤ)) :
    Module.Invertible (BurnsideRing G) (module_II_10_24 f) ∧
      module_II_10_24 f * module_II_10_24 g = module_II_10_24 (f * g) :=
  ⟨invertible_degreeModule hf, degreeModule_mul hf hg⟩

variable (G) in
/-- **`Pic(G)` is isomorphic to the Picard group of the Burnside ring `A(G)`** (p. 175). -/
def picard_II_10_24 : display_II_10_24 G ≃* Pic (BurnsideRing G) := burnsidePicEquiv G

/-- The isomorphism of `Pic(G)` with the Picard group of `A(G)` sends the class of a function `f` to
the class of the module `M(f)`. -/
theorem picard_II_10_24_class {f : OrbitType G → ℤ}
    (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) :
    letI := invertible_degreeModule hf
    picard_II_10_24 G (picardClass f hf) = Pic.mk (BurnsideRing G) (module_II_10_24 f) :=
  burnsidePicEquiv_picardClass hf

/-- **The invertible modules over the Burnside ring**: each one is isomorphic to a module `M(f)`,
and `M(f) ≅ M(g)` if and only if `g ≡ ε a f` modulo `o(G)` with a unit `ε` of `C(G)` and an element
`a` of `A(G)`. -/
theorem picard_II_10_24_modules :
    (∀ (M : Type) [AddCommGroup M] [Module (BurnsideRing G) M]
        [Module.Invertible (BurnsideRing G) M],
      ∃ f : OrbitType G → ℤ, (∀ o, IsCoprime (f o) (weylLcm G : ℤ)) ∧
        Nonempty (M ≃ₗ[BurnsideRing G] module_II_10_24 f)) ∧
    ∀ f g : OrbitType G → ℤ, (∀ o, IsCoprime (f o) (weylLcm G : ℤ)) →
      (∀ o, IsCoprime (g o) (weylLcm G : ℤ)) →
        (Nonempty (module_II_10_24 f ≃ₗ[BurnsideRing G] module_II_10_24 g) ↔
          ∃ (ε : (OrbitType G → ℤ)ˣ) (a : BurnsideRing G),
            ∀ o, g o ≡ ε.1 o * BurnsideRing.ghostHom a o * f o [ZMOD weylLcm G]) :=
  ⟨fun M _ _ _ ↦ exists_linearEquiv_degreeModule M,
    fun _ _ hf hg ↦ nonempty_linearEquiv_degreeModule_iff hf hg⟩

variable [TopologicalSpace G] [DiscreteTopology G]

variable (G) in
/-- **Theorem II(10.27) with the Picard group of the Burnside ring** (p. 175): `v^∞(G)` is
isomorphic to the Picard group of `A(G)`, written additively. -/
def theorem_II_10_27_picard : display_II_10_10 G ≃+ Additive (Pic (BurnsideRing G)) :=
  (theorem_II_10_27_equiv G).trans (picard_II_10_24 G).toAdditive

/-- The isomorphism sends `[X] - [Y]` to the class of the module `M(d(f))`, for each `G`-map
`f : X → Y` with degrees prime to `o(G)`. -/
theorem theorem_II_10_27_picard_eq {X Y : GSpaceCat G} {d : Subgroup G → ℕ} (hX : Ordinary X d)
    (hY : Ordinary Y d) : ∃ h : repClass X hX - repClass Y hY ∈ display_II_10_10 G,
      ∀ (f : GMap G X Y) (c : OrbitType G → ℤ) (_ : HasDegrees d f c)
        (hc : ∀ o, IsCoprime (c o) (weylLcm G : ℤ)),
        letI := invertible_degreeModule hc
        (theorem_II_10_27_picard G ⟨_, h⟩).toMul = Pic.mk (BurnsideRing G) (module_II_10_24 c) := by
  obtain ⟨h, -, h1⟩ := display_II_10_26_eq hX hY
  exact ⟨h, fun f c hf hc ↦ (congrArg (picard_II_10_24 G) (h1 f c hf hc)).trans
    (picard_II_10_24_class hc)⟩

end TomDieck
