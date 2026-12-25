module

public import TopComb.EquivariantHopf.ExtensionClasses.Classification

/-!
# Chapter 5, §5.3.2. Classes of extensions of equivariant maps

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, pp. 102–105.
Let `(X, L)` be a relative CW complex with `dim (X ∖ L) ≤ n`, let `Y` be `(n - 1)`-connected with
`πₙ(Y) ≅ ℤ`, and let `O` be a generator of `Hⁿ(Y; ℤ)`. We write `n = m + 1 ≥ 1`. Two maps
`f, g : X → Y` which agree on `L` have a class `ωⁿ(f, g) = differenceClass h O` in `Hⁿ(X, L; ℤ)`.

* `proposition_5_2`: the homotopy classes, relative to `L`, of the extensions of a map `L → Y`
  correspond to the elements of `Hⁿ(X, L; ℤ)`.
* `proposition_5_3`: `f^* O - g^* O = j^* ωⁿ(f, g)`.
* `basicLemma_i`, `basicLemma_ii`, `basicLemma_iii`: a finite group `G` acts on `X` and `Y`, freely
  on the cells of `(X, L)`. The classes of pairs of equivariant extensions form `ω · Hⁿ(X, L; ℤ)`
  for `ω = Σ_g e(g⁻¹) g`, where `G` acts on `Hⁿ(Y; ℤ)` by `e : G → {1, -1}`.
* `corollary_5_2`: the equivariant extensions of a map `L → Y`.

## The form of Corollary 5.2

Printed Corollary 5.2 reads that `f̃ ↦ ωⁿ(f̃, f̂)` is a one-to-one correspondence between the
equivariant homotopy classes, relative to `L`, of the equivariant extensions and the elements of
`ω · Hⁿ(X, L; ℤ)`. The formalization uses the equivariant cohomology group `𝔥ⁿ_G(X, L; πₙ Y)`: the
classes correspond to its elements (`corollary_5_2`), and the assignment `f̃ ↦ ωⁿ(f̃, f̂)` is a
one-to-one correspondence with `ω · Hⁿ(X, L; ℤ)` if and only if the homomorphism
`𝔥ⁿ_G(X, L; πₙ Y) → Hⁿ(X, L; ℤ)` that forgets the action is injective (`corollary_5_2_ordinary`,
`corollary_5_2_bijective`). The coefficients are `Hₙ(Y; ℤ)`, which is `πₙ(Y)` by the Hurewicz
theorem. The file `Chapter5/Examples.lean` contains an example in which this homomorphism is not
injective.

A relative CW complex is encoded as a relative `G`-complex for a discrete group `G`. For the group
with one element these are the ordinary relative CW complexes, and Propositions 5.2 and 5.3 do not
use the action.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.RelGCWComplex unitInterval

namespace KushkuleyBalanov

variable {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y] {L : Set X} {m : ℕ}

/-- **Proposition 5.3** (p. 102). If `f` and `g` agree on `L`, then `f^* O - g^* O` is the image of
the class `ωⁿ(f, g)` under `j^* : Hⁿ(X, L; ℤ) → Hⁿ(X; ℤ)`. This holds for all spaces and classes. -/
theorem proposition_5_3 {n : ℕ} {f g : C(X, Y)} (h : EqOn f g L) (O : integralCohomology Y n) :
    integralPullback f n O - integralPullback g n O = pairToSpace L n (differenceClass h O) :=
  (pairToSpace_differenceClass h O).symm

variable [TopologicalSpace G] [DiscreteTopology G] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [Nonempty Y] (K : RelGCWComplex.{0, 0} G (univ : Set X) L)
  (hdim : (univ : Set X) ⊆ K.skeletonLT (m + 2))
  (hY : ∀ k < m + 1, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
  (hπ : ∀ y : Y, Nonempty (HomotopyGroup (Fin (m + 1)) Y y ≃* Multiplicative ℤ))
  (O : CohomologyOrientation Y (m + 1))

include K hdim hY hπ

/-- **Proposition 5.2** (p. 102). Let `dim (X ∖ L) ≤ n`, let `Y` be `(n - 1)`-connected with
`πₙ(Y) ≅ ℤ`, and let `f₁` be an extension of `f : L → Y` to `X`. The assignment `g ↦ ωⁿ(g, f₁)` is a
one-to-one correspondence between the homotopy classes, relative to `L`, of the extensions of `f`
and the elements of `Hⁿ(X, L; ℤ)`. For two extensions `ωⁿ(g, g') = 0` if and only if `g` and `g'`
are homotopic relative to `L`. -/
theorem proposition_5_2 {f : C(L, Y)} {f₁ : C(X, Y)} (h₁ : ∀ b : L, f₁ b = f b) :
    (∃ Φ : ExtensionClasses (U := X) f ≃ integralPairCohomology L (m + 1),
      ∀ g : {g : C(X, Y) // ∀ b : L, g b = f b},
        Φ (Quotient.mk (extensionSetoid f) g) =
          differenceClass (eqOn_of_extends g.2 h₁) O.generator) ∧
    ∀ g g' : {g : C(X, Y) // ∀ b : L, g b = f b},
      differenceClass (eqOn_of_extends g.2 g'.2) O.generator = 0 ↔ g.1.HomotopicRel g'.1 L :=
  have T := CyclicTarget.of_homotopy hY hπ
  ⟨exists_extensionClasses_equiv K hdim T O h₁, fun g g' ↦
    (homotopicRel_iff_differenceClass_eq_zero K hdim T O (eqOn_of_extends g.2 g'.2)).symm⟩

omit [T2Space X] in
/-- Under the conditions of Proposition 5.2 every map `L → Y` has an extension to `X`. -/
theorem proposition_5_2_extension (f : C(L, Y)) : ∃ f₁ : C(X, Y), ∀ b : L, f₁ b = f b :=
  exists_extension K hdim (.of_homotopy hY hπ) f

variable [MulAction G Y] [ContinuousSMul G Y] (hfree : ∀ x ∉ L, MulAction.stabilizer G x = ⊥)

include hfree

section Finite

variable [Fintype G]

/-- **Basic Lemma (i)** (p. 103). For two equivariant extensions `f, g` of a map on `L` the class
`ωⁿ(f, g)` belongs to `ω · Hⁿ(X, L; ℤ)`. -/
theorem basicLemma_i {f g : C(X, Y)} (hf : ∀ (a : G) x, f (a • x) = a • f x)
    (hg : ∀ (a : G) x, g (a • x) = a • g x) (h : EqOn f g L) :
    ∃ u : integralPairCohomology L (m + 1), differenceClass h O.generator =
      weightedNorm K.mapsTo_translation (orientationSign (G := G) O) (m + 1) u := by
  obtain ⟨u, hu⟩ :=
    K.exists_weightedNorm_eq_differenceClass hdim (.of_homotopy hY hπ) O hfree hf hg h
  exact ⟨u, hu.symm⟩

/-- **Basic Lemma (ii)** (p. 103). For an equivariant map `f : X → Y` and `u ∈ Hⁿ(X, L; ℤ)` there is
an equivariant map `g` which agrees with `f` on `L` and satisfies `ωⁿ(f, g) = ω · u`. -/
theorem basicLemma_ii {f : C(X, Y)} (hf : ∀ (a : G) x, f (a • x) = a • f x)
    (u : integralPairCohomology L (m + 1)) :
    ∃ (g : C(X, Y)) (_ : ∀ (a : G) x, g (a • x) = a • g x) (h : EqOn f g L),
      differenceClass h O.generator =
        weightedNorm K.mapsTo_translation (orientationSign (G := G) O) (m + 1) u :=
  K.exists_differenceClass_eq_weightedNorm hdim (.of_homotopy hY hπ) O hfree hf u

end Finite

/-- **Basic Lemma (iii)** (p. 103). Let `f, g : X → Y` be equivariant. An equivariant homotopy `h`
between their restrictions to `L ∪ Xₙ₋₁` extends to an equivariant homotopy between `f` and `g` if
and only if it extends to a homotopy between `f` and `g`. The set `L ∪ Xₙ₋₁` is
`K.skeletonLT (m + 1)`. -/
theorem basicLemma_iii {f g : C(X, Y)} (hf : ∀ (a : G) x, f (a • x) = a • f x)
    (hg : ∀ (a : G) x, g (a • x) = a • g x) (h : I × X → Y)
    (hG : ∀ (a : G) t, ∀ x ∈ K.skeletonLT (m + 1), h (t, a • x) = a • h (t, x)) :
    (∃ F : f.Homotopy g, (∀ (a : G) t x, F (t, a • x) = a • F (t, x)) ∧
      ∀ t, ∀ x ∈ K.skeletonLT (m + 1), F (t, x) = h (t, x)) ↔
    ∃ F : f.Homotopy g, ∀ t, ∀ x ∈ K.skeletonLT (m + 1), F (t, x) = h (t, x) :=
  K.exists_equivariant_homotopy_iff hdim (.of_homotopy hY hπ) hfree hf hg h hG

/-- **Corollary 5.2** (p. 105). Let `f₁` be an equivariant extension of `f : L → Y`. The equivariant
homotopy classes, relative to `L`, of the equivariant extensions of `f` correspond to the elements
of the equivariant cohomology group `𝔥ⁿ_G(X, L; πₙ Y)`. The correspondence assigns to `g` an element
whose image in `Hⁿ(X, L; ℤ)` is `ωⁿ(g, f₁)`. -/
theorem corollary_5_2 {f : C(L, Y)} {f₁ : C(X, Y)} (hf₁ : ∀ (a : G) x, f₁ (a • x) = a • f₁ x)
    (h₁ : ∀ b : L, f₁ b = f b) :
    ∃ Φ : EquivariantExtensionClasses (U := X) G f ≃
        K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 1)) (m + 1),
      ∀ g : {g : C(X, Y) // (∀ (a : G) x, g (a • x) = a • g x) ∧ ∀ b : L, g b = f b},
        K.forgetClass hdim (repEvaluation G O)
            (Φ (Quotient.mk (equivariantExtensionSetoid G f) g)) =
          differenceClass (eqOn_of_extends g.2.2 h₁) O.generator := by
  have T := CyclicTarget.of_homotopy hY hπ
  obtain ⟨Φ, hΦ⟩ := K.exists_equivariantExtensionClasses_equiv hdim T hfree hf₁ h₁
  exact ⟨Φ, fun g ↦ by rw [hΦ, K.forgetClass_wholeDifference hdim T O]⟩

variable [Fintype G]

/-- **Corollary 5.2** (p. 105), ordinary cohomology. Let `f₁` be an equivariant extension of
`f : L → Y`. The assignment `g ↦ ωⁿ(g, f₁)`, on the equivariant homotopy classes relative to `L` of
the equivariant extensions of `f`, has the image `ω · Hⁿ(X, L; ℤ)`. It is one-to-one if and only if
the homomorphism `𝔥ⁿ_G(X, L; πₙ Y) → Hⁿ(X, L; ℤ)` is injective. -/
theorem corollary_5_2_ordinary {f : C(L, Y)} {f₁ : C(X, Y)}
    (hf₁ : ∀ (a : G) x, f₁ (a • x) = a • f₁ x) (h₁ : ∀ b : L, f₁ b = f b) :
    ∃ Θ : EquivariantExtensionClasses (U := X) G f → integralPairCohomology L (m + 1),
      (∀ g : {g : C(X, Y) // (∀ (a : G) x, g (a • x) = a • g x) ∧ ∀ b : L, g b = f b},
        Θ (Quotient.mk (equivariantExtensionSetoid G f) g) =
          differenceClass (eqOn_of_extends g.2.2 h₁) O.generator) ∧
      range Θ = range (weightedNorm K.mapsTo_translation (orientationSign (G := G) O) (m + 1)) ∧
      (Function.Injective Θ ↔ Function.Injective (K.forgetClass hdim (repEvaluation G O))) :=
  K.exists_equivariantExtensionClasses_map hdim (.of_homotopy hY hπ) O hfree hf₁ h₁

/-- **Corollary 5.2** (p. 105), the correspondence with `ω · Hⁿ(X, L; ℤ)`. If the homomorphism
`𝔥ⁿ_G(X, L; πₙ Y) → Hⁿ(X, L; ℤ)` is injective, the assignment `g ↦ ωⁿ(g, f₁)` is a one-to-one
correspondence between the equivariant homotopy classes, relative to `L`, of the equivariant
extensions of `f` and the elements of `ω · Hⁿ(X, L; ℤ)`. -/
theorem corollary_5_2_bijective {f : C(L, Y)} {f₁ : C(X, Y)}
    (hf₁ : ∀ (a : G) x, f₁ (a • x) = a • f₁ x) (h₁ : ∀ b : L, f₁ b = f b)
    (hinj : Function.Injective (K.forgetClass hdim (repEvaluation G O))) :
    ∃ Φ : EquivariantExtensionClasses (U := X) G f ≃
        range (weightedNorm K.mapsTo_translation (orientationSign (G := G) O) (m + 1)),
      ∀ g : {g : C(X, Y) // (∀ (a : G) x, g (a • x) = a • g x) ∧ ∀ b : L, g b = f b},
        (Φ (Quotient.mk (equivariantExtensionSetoid G f) g) : integralPairCohomology L (m + 1)) =
          differenceClass (eqOn_of_extends g.2.2 h₁) O.generator := by
  obtain ⟨Θ, hΘ, hr, hi⟩ := corollary_5_2_ordinary K hdim hY hπ O hfree hf₁ h₁
  rw [← hr]
  exact ⟨Equiv.ofInjective Θ (hi.2 hinj), hΘ⟩

end KushkuleyBalanov
