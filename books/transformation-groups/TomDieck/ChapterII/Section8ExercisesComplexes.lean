module

public import TopComb.EquivariantHomotopy.StableComplexes.FreeSpaces

/-!
# tom Dieck, Chapter II, Section 8: Exercises 6 and 7 for `G`-complexes

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, II.(8.13),
Exercises 6 and 7, p. 160, for finite groups and complexes of any dimension with any number of
cells.

**Exercise 7.** `TomDieck.exercise_II_8_13_7_complexes`: for a finite group `G` and a `G`-complex
`X`, the group `ω₀ᴳ(X⁺)` is free abelian on the elements `x(f) = f_* tr_H(1)`, where `f : G/H → X`
runs through the isomorphism classes of objects of the component category `π₀(G, X)` of I.(10.3)
(`TopComb.ComponentClass G X`). For finite `G`-sets see `TomDieck.exercise_II_8_13_7` in the file on
the splitting of `ω₀ᴳ`.

**Exercise 6.** `TomDieck.exercise_II_8_13_6`: for a finite group `W` and a `W`-complex `X`, the
group `ω₀ᵂ((EW × X)⁺)` is free abelian with generators corresponding to the components of `X/W`.

`G`-complexes are the spaces `X` with a term of `TopComb.GCWComplex G univ`, II.(1.1). The groups
`ω₀ᴳ(Y⁺)` are written as groups `ω₀ᴳ(S⁰; Y⁺)`, with `S⁰ = pt⁺` (`TopComb.ZeroSphere`) and `Y⁺`
(`TopComb.AddBasepoint Y`).
-/

@[expose] public section

noncomputable section

open Set Topology Module MulAction TopComb

namespace TomDieck

universe u

section Exercise7

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The element** `x(f) = f_* tr_H(1) ∈ ω₀ᴳ(X⁺)` of II(8.13), Exercise 7, for a `G`-map
`f : G/H → X`, where `tr_H : ω₀ᴴ → ω₀ᴳ((G/H)⁺)` is the extension homomorphism (6.13). -/
def transferElement_II_8_13_7 {H : Subgroup G} (f : EquivariantMap G (G ⧸ H) X) :
    StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := X)) :=
  StableClasses.map (.id G _) (AddBasepoint.map f)
    (StableClasses.orbitExtension (ZeroSphere.fix.{0} G) (isOrbitPoint_quotient H)
      (StableClasses.classOfMap _ _ (.id H _)))

/-- **Exercise II(8.13), 7**, p. 160: for a finite group `G` and a `G`-complex `X` the group
`ω₀ᴳ(X⁺)` is free abelian on the elements `x(f) = f_* tr_H(1)`, where `f : G/H → X` runs through the
isomorphism classes of objects of `π₀(G, X)`. In particular `x(f)` depends only on the isomorphism
class of `f`. -/
theorem exercise_II_8_13_7_complexes (K : GCWComplex G (univ : Set X)) :
    ∃ b : Basis (ComponentClass G X) ℤ
      (StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := X))),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (f : EquivariantMap G (G ⧸ H) X),
        b (.mk ⟨H, hH, .mk f⟩) = transferElement_II_8_13_7 f :=
  have := K.t2Space_of_univ
  ⟨componentBasis K.hasOpenFixedComponents, fun _ hH f ↦
    (componentBasis_apply _ _).trans (ComponentClass.transferElement_mk hH f)⟩

/-- Exercise II(8.13), 7, p. 160, in a more general form: `X` is a Hausdorff `G`-space such that the
path components of the fixed point sets `X^H` are open in `X^H`. -/
theorem exercise_II_8_13_7_spaces [T2Space X]
    (hX : ∀ (H : Subgroup G) (y : fixedPoints H X), IsOpen (pathComponent y)) :
    ∃ b : Basis (ComponentClass G X) ℤ
      (StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := X))),
      ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (f : EquivariantMap G (G ⧸ H) X),
        b (.mk ⟨H, hH, .mk f⟩) = transferElement_II_8_13_7 f :=
  ⟨componentBasis hX, fun _ hH f ↦
    (componentBasis_apply _ _).trans (ComponentClass.transferElement_mk hH f)⟩

end Exercise7

section Exercise6

variable {W : Type} [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
  {X : Type u} [TopologicalSpace X] [MulAction W X] [ContinuousSMul W X]

/-- The bijection between the path components and the components of the orbit space `X/W` of a
`W`-complex `X`. -/
def orbitComponents_II_8_13_6 (K : GCWComplex W (univ : Set X)) :
    ZerothHomotopy (orbitRel.Quotient W X) ≃ ConnectedComponents (orbitRel.Quotient W X) :=
  zerothHomotopyEquivConnectedComponents (isOpen_pathComponent_orbits K.isOpen_pathComponent)

/-- **Exercise II(8.13), 6**, p. 160, for a finite group `W`: for each `W`-complex `X` the group
`ω₀ᵂ((EW × X)⁺)` is free abelian with generators corresponding to the components of `X/W`. The
generator of the component of `Wx` is the element `x(f)` of the `W`-map `f : W → EW × X`,
`f(w) = (we, wx)`, for each `e ∈ EW`. Here `EW` is a classifying space for the family `{1}` of
subgroups of `W`. -/
theorem exercise_II_8_13_6 (K : GCWComplex W (univ : Set X)) {EW : Type} [TopologicalSpace EW]
    [MulAction W EW] (hE : IsFamilyClassifying {(⊥ : Subgroup W)} EW) :
    ∃ b : Basis (ConnectedComponents (orbitRel.Quotient W X)) ℤ
      (StableClasses (ZeroSphere.fix.{0} W) (AddBasepoint.smul_base (G := W) (Z := EW × X))),
      ∀ (e : EW) (x : X), b (Quotient.mk (orbitRel W X) x : orbitRel.Quotient W X) =
        pointClass.{0} (⊥ : Subgroup W) (e, x) (bot_smul_eq (e, x)) := by
  have := K.t2Space_of_univ
  obtain ⟨b, hb⟩ := exists_basis_classifying_prod hE K.isOpen_pathComponent
  refine ⟨b.reindex (orbitComponents_II_8_13_6 K), fun e x ↦ ?_⟩
  rw [Basis.reindex_apply, ← hb e x]
  exact congrArg b ((orbitComponents_II_8_13_6 K).symm_apply_apply (orbitPathComponent W x))

/-- The group `ω₀ᵂ(X⁺)` of a free `W`-complex `X`, for a finite group `W`: it is free abelian with
generators corresponding to the components of `X/W`; compare Exercises II(8.13), 6 and 7, p. 160.
The generator of the component of `Wx` is the element `x(f)` of the `W`-map `f : W → X`,
`f(w) = wx`. -/
theorem exercise_II_8_13_6_free (K : GCWComplex W (univ : Set X))
    (hf : ∀ (w : W) (x : X), w • x = x → w = 1) :
    ∃ b : Basis (ConnectedComponents (orbitRel.Quotient W X)) ℤ
      (StableClasses (ZeroSphere.fix.{0} W) (AddBasepoint.smul_base (G := W) (Z := X))),
      ∀ x : X, b (Quotient.mk (orbitRel W X) x : orbitRel.Quotient W X) =
        pointClass.{0} (⊥ : Subgroup W) x (bot_smul_eq x) := by
  have := K.t2Space_of_univ
  obtain ⟨b, hb⟩ := exists_basis_of_free hf K.isOpen_pathComponent
  refine ⟨b.reindex (orbitComponents_II_8_13_6 K), fun x ↦ ?_⟩
  rw [Basis.reindex_apply, ← hb x]
  exact congrArg b ((orbitComponents_II_8_13_6 K).symm_apply_apply (orbitPathComponent W x))

end Exercise6

end TomDieck
