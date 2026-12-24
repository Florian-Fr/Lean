module

public import TopComb.BurnsideRingLie.RetractMarks
public import TopComb.EquivariantHomotopy.StableStemLie.BurnsideImage
public import TopComb.EquivariantHomotopy.StableStemLie.RetractionScale

/-!
# The Lefschetz–Dold index of a compact `G`-ENR for a compact Lie group

Let `G` be a compact group and `X` a compact `G`-ENR. T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, pp. 156–157, defines the index `I(X) ∈ ω₀ᴳ` as the class of the index map
`S^V → S^V` of an embedding of `X` in a complex representation `V` as a retract of an open
`G`-subset.

* `TopComb.indexClassOver`: the class in `ω₀ᴳ` of the index map of given data;
* `TopComb.stemIndexLie`: the index `I(X) ∈ ω₀ᴳ` for some choice of the data;
* `TopComb.stemDegreeOver_stemIndexLie`: its degrees are `d_H(I(X)) = χ(X^H)`;
* `TopComb.stemToBurnside_stemIndexLie`: the homomorphism `ω₀ᴳ → A(G)` sends `I(X)` to `[X]`;
* `TopComb.stemToBurnside_surjective`: this homomorphism is surjective;
* `TopComb.range_stemClassFunction`: **the functions `(H) ↦ d_H(z)`, `z ∈ ω₀ᴳ`, are the elements
  of the Burnside ring `A(G)`** (loc. cit., II.(8.4)).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

open AdmissibleReps

attribute [local instance] realSMulCommClass_of_complex

section Index

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [CompactSpace X]
  {𝒜 : AdmissibleReps G} {V : ComplexRep G}

/-- The class in `ω₀ᴳ` of the index map of the data `d` for `X` in a representation `V` of the
class `𝒜`. -/
def indexClassOver (hV : V ∈ 𝒜) (d : RetractionData G X V) : StableStemOver 𝒜 :=
  stemClassOver hV d.indexMap

/-- **The degree function of the class of the index map** is `(H) ↦ χ(X^H)`
(T. tom Dieck, *Transformation Groups*, p. 157), for each choice of the data. -/
theorem stemDegreeOver_indexClassOver (hV : V ∈ 𝒜) (d : RetractionData G X V) (H : Subgroup G) :
    stemDegreeOver 𝒜 H (indexClassOver hV d) = fixedEulerChar H X :=
  (congrArg (stemDegreeAny H) (StableStemOver.toStableStem_stemClassOver hV d.indexMap)).trans
    (d.stemDegreeAny_indexMap H)

variable [TopologicalSpace G]

/-- **The Lefschetz–Dold index** `I(X) ∈ ω₀ᴳ` of a compact `G`-ENR `X`
(T. tom Dieck, *Transformation Groups*, p. 157): the class of the index map for some choice of the
data. -/
def stemIndexLie (h : IsGENR G X) : StableStemOver (continuous G) :=
  indexClassOver (exists_continuous_retractionData h).choose_spec.1
    (exists_continuous_retractionData h).choose_spec.2.some

/-- **The degree function of the index** is `(H) ↦ χ(X^H)` (T. tom Dieck, *Transformation Groups*,
p. 157). -/
theorem stemDegreeOver_stemIndexLie (h : IsGENR G X) (H : Subgroup G) :
    stemDegreeOver (continuous G) H (stemIndexLie h) = fixedEulerChar H X :=
  stemDegreeOver_indexClassOver _ _ H

end Index

section Burnside

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The index and the Burnside ring**: the homomorphism `ω₀ᴳ → A(G)` given by the degrees sends
the class of each index map of a compact `G`-ENR `X` to `[X]`. -/
theorem stemToBurnside_indexClassOver (X : CompactGENR G) {V : ComplexRep G}
    (hV : V ∈ continuous G) (d : RetractionData G X V) :
    stemToBurnside G (indexClassOver hV d) = LieBurnsideRing.ofGENR X :=
  LieBurnsideRing.ext_mark fun H ↦ stemDegreeOver_indexClassOver hV d H.toSubgroup

/-- The homomorphism `ω₀ᴳ → A(G)` given by the degrees sends the index `I(X)` to `[X]`. -/
theorem stemToBurnside_stemIndexLie (X : CompactGENR G) :
    stemToBurnside G (stemIndexLie X.isGENR) = LieBurnsideRing.ofGENR X :=
  stemToBurnside_indexClassOver X _ _

/-- **The homomorphism `ω₀ᴳ → A(G)` is surjective** (T. tom Dieck, *Transformation Groups*,
II.(8.4)): `[X]` is the image of the index of `X`. -/
theorem stemToBurnside_surjective : Function.Surjective (stemToBurnside G) := fun x ↦ by
  obtain ⟨X, rfl⟩ := LieBurnsideRing.ofGENR_surjective x
  exact ⟨_, stemToBurnside_stemIndexLie X⟩

/-- **The degree functions of the stable self-maps of `S⁰` are the elements of the Burnside ring**
(T. tom Dieck, *Transformation Groups*, II.(8.4) and p. 157), for a compact Lie group `G`: the image
of the degree homomorphism `ω₀ᴳ → C(ψ(G); ℤ)` is the subring `A(G)`. -/
theorem range_stemClassFunction : (stemClassFunction G).range = burnsideSubring G := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact stemClassFunction_mem_burnsideSubring w
  · intro hz
    obtain ⟨w, hw⟩ := stemToBurnside_surjective ⟨z, hz⟩
    exact ⟨w, congrArg Subtype.val hw⟩

end Burnside

end TopComb
