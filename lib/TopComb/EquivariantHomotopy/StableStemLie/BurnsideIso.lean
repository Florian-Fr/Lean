module

public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.EquivariantHomotopy.LefschetzIndex.IndexClass
public import TopComb.EquivariantHomotopy.StableStemLie.IndexClass
public import TopComb.EquivariantHomotopy.StableStemLie.Injectivity

/-!
# The Burnside ring of a compact Lie group and stable self-maps of `S⁰`

Let `G` be a compact Lie group. T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II.(8.4), p. 157: the Lefschetz–Dold index induces an isomorphism of rings `I_G : A(G) ≅ ω₀ᴳ`.

* `TopComb.stableStemLie_ext`: an element `z` of `ω₀ᴳ` is determined by the degrees `d_H(z)` for the
  closed subgroups `H`, and by those for the subgroups `H` with finite `NH/H`
  (`TopComb.stemWeylDegrees_injective`).
* `TopComb.burnsideStemEquivLie`: **the isomorphism** `I_G : A(G) ≃+* ω₀ᴳ`, with
  `d_H(I_G(x)) = φ_H(x)` (`TopComb.stemDegreeOver_burnsideStemEquivLie`) and `I_G[X] = I(X)`
  (`TopComb.burnsideStemEquivLie_ofGENR`).
* `TopComb.stemIndexLie_eq`: the index `I(X)` does not depend on the choices, and it depends only on
  the Euler characteristics `χ(X^H)` (`TopComb.indexClassOver_eq_iff`,
  `TopComb.stemIndexLie_eq_iff`).
* `TopComb.stemBasisLie`: the elements `I(G/H)`, `H` a closed subgroup with finite `NH/H`, form a
  basis of the abelian group `ω₀ᴳ`, one subgroup for each conjugacy class.
* `TopComb.discreteRingEquiv_burnsideStemEquivLie`, `TopComb.discreteRingEquiv_stemIndexLie`: the
  comparison with the isomorphism and the index for finite groups.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti MulAction

namespace TopComb

open AdmissibleReps LieBurnsideRing

attribute [local instance] realSMulCommClass_of_complex

/-! ### Euler characteristics and homotopy equivalences -/

section Homotopy

variable {G X Y : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [CompactSpace X] [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y]

/-- `G`-homotopy equivalent compact `G`-ENRs `X` and `Y` have the same Euler characteristics
`χ(X^H) = χ(Y^H)`. -/
theorem fixedEulerChar_eq_of_gHomotopyEquivalent (h : IsGENR G X) (h' : IsGENR G Y)
    (e : GHomotopyEquivalent G X Y) (H : Subgroup G) :
    fixedEulerChar H X = fixedEulerChar H Y := by
  have h0 {Z : Type} [TopologicalSpace Z] [MulAction G Z] [CompactSpace Z] (hZ : IsGENR G Z) :
      T2Space Z ∧ CompactSpace (fixedPoints H Z) := by
    have h1 := hZ.isENR.metrizableSpace
    have h3 := hZ.continuousSMul
    have h2 : T2Space Z := inferInstance
    refine ⟨h2, isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)⟩
    have h4 : fixedPoints H Z = ⋂ k : H, {z | (k : G) • z = z} := by
      ext z
      simp only [mem_fixedPoints, mem_iInter, mem_ofPred_eq]
      rfl
    rw [h4]
    exact isClosed_iInter fun k ↦ isClosed_eq (continuous_const_smul (k : G)) continuous_id
  obtain ⟨_, _⟩ := h0 h
  obtain ⟨_, _⟩ := h0 h'
  have h1 (Z : Type) [TopologicalSpace Z] [MulAction G Z] :
      fixedEulerChar H Z = Cech.eulerChar (fixedPoints H Z) ∅ := by
    have h2 (x : Z) : x ∈ fixedSubMulAction H Z ↔ x ∈ fixedPoints H Z := by
      rw [mem_fixedPoints, mem_fixedSubMulAction]
      exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
    exact Cech.eulerChar_eq_of_homeomorph ((Homeomorph.refl Z).subtype h2) rfl
  rw [h1, h1]
  exact Cech.eulerChar_eq_of_homotopyEquiv (e.fixed H).some

end Homotopy

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-! ### The degrees determine the elements of `ω₀ᴳ` -/

/-- **An element `z ∈ ω₀ᴳ` is determined by the degrees `d_H(z)`** for the closed subgroups `H` of
the compact Lie group `G` (T. tom Dieck, *Transformation Groups*, p. 156). -/
theorem stableStemLie_ext {z w : StableStemOver (continuous G)}
    (h : ∀ H : SubgroupSpace G, stemDegreeOver (continuous G) H.toSubgroup z =
      stemDegreeOver (continuous G) H.toSubgroup w) : z = w :=
  stemToBurnside_injective (ext_mark h)

variable (G) in
/-- **The degree homomorphism** `δ : ω₀ᴳ → C(G)`, `z ↦ ((H) ↦ d_H(z))`, to the ring of locally
constant functions on the space `φ(G)` of the classes of closed subgroups with finite `NH/H`
(T. tom Dieck, *Transformation Groups*, p. 156). -/
def stemWeylDegrees :
    StableStemOver (continuous G) →+* LocallyConstant (finiteWeylClasses G) ℤ :=
  (ghost G).comp (stemToBurnside G)

/-- The value of `δ(z)` at the class of `H` is `d_H(z)`. -/
theorem stemWeylDegrees_mk (z : StableStemOver (continuous G)) (H : SubgroupSpace G)
    (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G) :
    stemWeylDegrees G z ⟨.mk H, hH⟩ = stemDegreeOver (continuous G) H.toSubgroup z := rfl

/-- **The degree homomorphism `δ : ω₀ᴳ → C(G)` is injective** (T. tom Dieck, *Transformation
Groups*, p. 156 and II.(8.13), Exercise 5): the degrees `d_H(z)` for the closed subgroups `H` with
finite `NH/H` determine `z`. -/
theorem stemWeylDegrees_injective : Function.Injective (stemWeylDegrees G) :=
  (ghost_injective G).comp stemToBurnside_injective

/-- Two pointed `G`-maps `f : S^V → S^V` and `g : S^W → S^W` represent the same element of `ω₀ᴳ` if
and only if `d_H[f] = d_H[g]` for all closed subgroups `H`. -/
theorem stemClassOver_eq_iff_degrees {V W : ComplexRep G} (hV : V ∈ continuous G)
    (hW : W ∈ continuous G) (f : SphereSelfMap G V) (g : SphereSelfMap G W) :
    stemClassOver hV f = stemClassOver hW g ↔ ∀ H : SubgroupSpace G,
      stemDegreeOver (continuous G) H.toSubgroup (stemClassOver hV f) =
        stemDegreeOver (continuous G) H.toSubgroup (stemClassOver hW g) :=
  ⟨fun h _ ↦ by rw [h], stableStemLie_ext⟩

/-! ### The isomorphism -/

variable (G) in
/-- **The isomorphism `I_G : A(G) ≅ ω₀ᴳ`** of rings for a compact Lie group `G` (T. tom Dieck,
*Transformation Groups*, II.(8.4), p. 157): `I_G(x)` is the element with the degrees `φ_H(x)`. -/
def burnsideStemEquivLie : LieBurnsideRing G ≃+* StableStemOver (continuous G) :=
  (RingEquiv.ofBijective (stemToBurnside G)
    ⟨stemToBurnside_injective, stemToBurnside_surjective⟩).symm

@[simp]
theorem stemToBurnside_burnsideStemEquivLie (x : LieBurnsideRing G) :
    stemToBurnside G (burnsideStemEquivLie G x) = x :=
  (burnsideStemEquivLie G).symm_apply_apply x

@[simp]
theorem burnsideStemEquivLie_stemToBurnside (z : StableStemOver (continuous G)) :
    burnsideStemEquivLie G (stemToBurnside G z) = z :=
  (burnsideStemEquivLie G).apply_symm_apply z

/-- **`d_H I_G = φ_H`** (T. tom Dieck, *Transformation Groups*, p. 244) for all closed subgroups
`H` of a compact Lie group. -/
theorem stemDegreeOver_burnsideStemEquivLie (H : SubgroupSpace G) (x : LieBurnsideRing G) :
    stemDegreeOver (continuous G) H.toSubgroup (burnsideStemEquivLie G x) = mark H x := by
  rw [← mark_stemToBurnside, stemToBurnside_burnsideStemEquivLie]

/-- `I_G(x) = z` if and only if `x` is the image of `z` in `A(G)`. -/
theorem burnsideStemEquivLie_eq_iff {x : LieBurnsideRing G} {z : StableStemOver (continuous G)} :
    burnsideStemEquivLie G x = z ↔ stemToBurnside G z = x :=
  ⟨fun h ↦ by rw [← h, stemToBurnside_burnsideStemEquivLie],
    fun h ↦ by rw [← h, burnsideStemEquivLie_stemToBurnside]⟩

/-- **`I_G[X] = I(X)`** for each compact `G`-ENR `X` (T. tom Dieck, *Transformation Groups*,
II.(8.4), p. 157). -/
theorem burnsideStemEquivLie_ofGENR (X : CompactGENR G) :
    burnsideStemEquivLie G (ofGENR X) = stemIndexLie X.isGENR :=
  burnsideStemEquivLie_eq_iff.2 (stemToBurnside_stemIndexLie X)

/-! ### The index -/

section Index

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [CompactSpace X]
  [TopologicalSpace Y] [MulAction G Y] [CompactSpace Y] {V W : ComplexRep G}

/-- **The class of the index map in `ω₀ᴳ` depends only on the Euler characteristics** `χ(X^H)` for
the closed subgroups `H` (T. tom Dieck, *Transformation Groups*, p. 157), and determines them. -/
theorem indexClassOver_eq_iff (hV : V ∈ continuous G) (hW : W ∈ continuous G)
    (d : RetractionData G X V) (d' : RetractionData G Y W) :
    indexClassOver hV d = indexClassOver hW d' ↔
      ∀ H : SubgroupSpace G, fixedEulerChar H.toSubgroup X = fixedEulerChar H.toSubgroup Y := by
  refine ⟨fun h H ↦ ?_, fun h ↦ stableStemLie_ext fun H ↦ ?_⟩
  · rw [← stemDegreeOver_indexClassOver hV d, h, stemDegreeOver_indexClassOver]
  · rw [stemDegreeOver_indexClassOver, stemDegreeOver_indexClassOver, h]

/-- **Independence of the choices** (T. tom Dieck, *Transformation Groups*, p. 157): the index is
the class of the index map for every representation, embedding `i`, retraction `r` and function
`ϱ`. -/
theorem stemIndexLie_eq (h : IsGENR G X) (hV : V ∈ continuous G) (d : RetractionData G X V) :
    stemIndexLie h = indexClassOver hV d :=
  (indexClassOver_eq_iff _ _ _ _).2 fun _ ↦ rfl

/-- Two compact `G`-ENRs have the same index if and only if `χ(X^H) = χ(Y^H)` for all closed
subgroups `H`. -/
theorem stemIndexLie_eq_iff (h : IsGENR G X) (h' : IsGENR G Y) :
    stemIndexLie h = stemIndexLie h' ↔
      ∀ H : SubgroupSpace G, fixedEulerChar H.toSubgroup X = fixedEulerChar H.toSubgroup Y :=
  indexClassOver_eq_iff _ _ _ _

/-- **Homotopy invariance**: `G`-homotopy equivalent compact `G`-ENRs have the same index. -/
theorem stemIndexLie_eq_of_gHomotopyEquivalent (h : IsGENR G X) (h' : IsGENR G Y)
    (e : GHomotopyEquivalent G X Y) : stemIndexLie h = stemIndexLie h' :=
  (stemIndexLie_eq_iff h h').2 fun H ↦
    fixedEulerChar_eq_of_gHomotopyEquivalent h h' e H.toSubgroup

/-- **The index of a disjoint union** (T. tom Dieck, *Transformation Groups*, p. 157):
`I(X ⊔ Y) = I(X) + I(Y)`. -/
theorem stemIndexLie_sum (X Y : CompactGENR G) :
    stemIndexLie (X.sum hG.out Y).isGENR = stemIndexLie X.isGENR + stemIndexLie Y.isGENR := by
  rw [← burnsideStemEquivLie_ofGENR, ← burnsideStemEquivLie_ofGENR, ← burnsideStemEquivLie_ofGENR,
    ofGENR_sum, map_add]

/-- **The index of a product** (T. tom Dieck, *Transformation Groups*, p. 157 and II.(8.13),
Exercise 1): `I(X × Y) = I(X) I(Y)`. -/
theorem stemIndexLie_prod (X Y : CompactGENR G) :
    stemIndexLie (X.prod hG.out Y).isGENR = stemIndexLie X.isGENR * stemIndexLie Y.isGENR := by
  rw [← burnsideStemEquivLie_ofGENR, ← burnsideStemEquivLie_ofGENR, ← burnsideStemEquivLie_ofGENR,
    ofGENR_prod, map_mul]

/-- The index of a point is `1`. -/
theorem stemIndexLie_of_unique [Unique X] (h : IsGENR G X) : stemIndexLie h = 1 :=
  stableStemLie_ext fun H ↦ by
    have : Unique (fixedSubMulAction H.toSubgroup X) :=
      ⟨⟨⟨default, fun _ _ ↦ Subsingleton.elim _ _⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    rw [stemDegreeOver_stemIndexLie, map_one]
    exact (Cech.eulerChar_of_finite _).2.trans (by rw [Nat.card_unique]; rfl)

/-- Each element of `ω₀ᴳ` is the index of a finite `G`-complex. -/
theorem exists_stemIndexLie_eq (z : StableStemOver (continuous G)) :
    ∃ Y : FiniteGComplex G, stemIndexLie (CompactGENR.ofFiniteGComplex hG.out Y).isGENR = z := by
  obtain ⟨Y, hY⟩ := of_surjective (stemToBurnside G z)
  refine ⟨Y, ?_⟩
  rw [← burnsideStemEquivLie_ofGENR, burnsideStemEquivLie_eq_iff, ofGENR_ofFiniteGComplex, hY]

end Index

/-! ### A basis -/

variable (G) in
/-- **The basis of `ω₀ᴳ`** which consists of the elements `I(G/H)`, one closed subgroup `H` for each
conjugacy class with finite `NH/H` (T. tom Dieck, *Transformation Groups*, pp. 156–157). -/
def stemBasisLie : Module.Basis (finiteWeylClasses G) ℤ (StableStemOver (continuous G)) :=
  (LieBurnsideRing.basis G).map (burnsideStemEquivLie G).toAddEquiv.toIntLinearEquiv

/-- The elements of the basis are the indices `I(G/H)`. -/
theorem stemBasisLie_apply (c : finiteWeylClasses G) : stemBasisLie G c = stemIndexLie
    (CompactGENR.orbit hG.out c.1.rep.toSubgroup c.1.rep.isClosed_toSubgroup).isGENR := by
  refine (Module.Basis.map_apply _ _ _).trans ?_
  rw [LieBurnsideRing.basis_apply]
  refine Eq.trans ?_ (burnsideStemEquivLie_ofGENR _)
  exact congrArg (burnsideStemEquivLie G) (ext_mark fun K ↦ rfl)

/-! ### Finite groups -/

section Finite

variable [Finite G] [DiscreteTopology G]

/-- **The comparison for finite groups**: for a finite group `G` with the discrete topology the
isomorphism `I_G : A(G) ≅ ω₀ᴳ` corresponds to the isomorphism `[S] ↦ I(S)` for finite `G`-sets. -/
theorem discreteRingEquiv_burnsideStemEquivLie (x : BurnsideRing G) :
    StableStemOver.discreteRingEquiv (burnsideStemEquivLie G (finiteEquiv G x)) =
      burnsideStemEquiv G x :=
  stableStem_ext fun H ↦ by
    rw [stemDegree_discreteRingEquiv, stemDegree_burnsideStemEquiv]
    exact (stemDegreeOver_burnsideStemEquivLie (.mk H (isClosed_discrete _)) _).trans
      (mark_finiteEquiv (.mk H (isClosed_discrete _)) x)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- For a finite group `G` with the discrete topology the index of a compact `G`-ENR is the index
`TopComb.lefschetzDoldIndex`. -/
theorem discreteRingEquiv_stemIndexLie {X : Type} [TopologicalSpace X]
    [MulAction G X] [CompactSpace X] (h : IsGENR G X) :
    StableStemOver.discreteRingEquiv (stemIndexLie h) = lefschetzDoldIndex h :=
  stableStem_ext fun H ↦ by
    rw [stemDegree_discreteRingEquiv, stemDegree_lefschetzDoldIndex, stemDegreeOver_stemIndexLie]
    rfl

end Finite

end TopComb
