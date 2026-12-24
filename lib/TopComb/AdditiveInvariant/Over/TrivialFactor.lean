module

public import TopComb.AdditiveInvariant.Over.CellTypes

/-!
# Products with spaces with trivial action

Let `V` be a finite complex with trivial `G`-action and `f : Z → X` a finite `G`-complex over `X`.

* `TopComb.FiniteAdditiveInvariantOver.apply_prodTrivial`:
  `a[Z × V → Z → X] = χ(V) a[f]` for every additive invariant `a` over `X`.
* `TopComb.UniversalAdditiveGroupOver.mk_prodTrivial_eq_neg`: if `χ(V) = -1`, then
  `Z × V → Z → X` represents `-[f]` in `U(G; X)`
  (T. tom Dieck, *Transformation Groups*, p. 232).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction TauCeti

namespace TopComb

universe u v

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

namespace FiniteGComplex

/-- The Euler characteristic of a finite complex with trivial action is the alternating number of
its cells. -/
theorem finiteCWType_and_eulerChar (V : FiniteGComplex PUnit.{u + 1}) :
    ∃ _ : FiniteCWType V.space, eulerChar V.space = V.cellSum fun _ ↦ (1 : ℤ) := by
  obtain ⟨h1, h2⟩ := V.finiteCWType_orbitSpace_and_eulerChar
  have h : IsHomeomorph (Quotient.mk (orbitRel PUnit.{u + 1} V.space)) := by
    refine ⟨continuous_quotient_mk', isOpenMap_quotient_mk'_mul, fun x y e ↦ ?_,
      Quotient.mk_surjective⟩
    obtain ⟨g, hg⟩ : ∃ g : PUnit.{u + 1}, g • y = x := Quotient.exact e
    rw [← hg, show g = 1 from rfl, one_smul]
  let e := h.homeomorph
  have h3 : FiniteCWType V.space := e.finiteCWType
  exact ⟨h3, (e.toHomotopyEquiv.eulerChar_eq).trans h2⟩

theorem eulerChar_eq_cellSum (V : FiniteGComplex PUnit.{u + 1}) [FiniteCWType V.space] :
    eulerChar V.space = V.cellSum fun _ ↦ (1 : ℤ) := V.finiteCWType_and_eulerChar.choose_spec

end FiniteGComplex

/-- An additive invariant of finite complexes with trivial action is `χ(V) b(pt)`. -/
theorem FiniteAdditiveInvariant.apply_eq_eulerChar_smul {M : Type v} [AddCommGroup M]
    (b : FiniteAdditiveInvariant PUnit.{u + 1} M) (V : FiniteGComplex PUnit.{u + 1})
    [FiniteCWType V.space] :
    b V = eulerChar V.space • b (.orbit (⊤ : Subgroup PUnit.{u + 1}) isClosed_univ) := by
  have : Fintype V.complex.Cells := Fintype.ofFinite _
  have h : ∀ o : OrbitType PUnit.{u + 1}, b.pointed.orbitValue o =
      b (.orbit (⊤ : Subgroup PUnit.{u + 1}) isClosed_univ) := by
    intro o
    obtain ⟨K, rfl⟩ := Quotient.exists_rep o
    obtain rfl : K = ⊤ := Subsingleton.elim _ _
    exact b.pointed_orbitValue_mk isClosed_univ
  rw [b.eq_cellSum, V.eulerChar_eq_cellSum, FiniteGComplex.cellSum, FiniteGComplex.cellSum,
    RelGCWComplex.cellSum, RelGCWComplex.cellSum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.sum_smul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h, smul_eq_mul, mul_one]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : GSpaceCat.{u} G}

/-- **`a[Z × V → Z → X] = χ(V) a[f]`** for a finite complex `V` with trivial action. -/
theorem FiniteAdditiveInvariantOver.apply_prodTrivial {M : Type v} [AddCommGroup M]
    (a : FiniteAdditiveInvariantOver X M) {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    (V : FiniteGComplex PUnit.{u + 1}) [FiniteCWType V.space] :
    a (Z.prodTrivial V) (Z.prodTrivialFst V ≫ f) = eulerChar V.space • a Z f :=
  ((a.alongProd f).apply_eq_eulerChar_smul V).trans (by rw [a.alongProd_point])

namespace UniversalAdditiveGroupOver

variable [T2Space G] [FiniteFixedOrbits G]

/-- `[Z × V → Z → X] = χ(V) [f]` in `U(G; X)`. -/
theorem mk_prodTrivial {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    (V : FiniteGComplex PUnit.{u + 1}) [FiniteCWType V.space] :
    mk (Z := Z.prodTrivial V) (Z.prodTrivialFst V ≫ f) = eulerChar V.space • mk f :=
  (of X).apply_prodTrivial f V

/-- **The additive inverse** (tom Dieck, p. 232): `[Z × V → Z → X] = -[f]` if `χ(V) = -1`. -/
theorem mk_prodTrivial_eq_neg {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    (V : FiniteGComplex PUnit.{u + 1}) [FiniteCWType V.space] (hV : eulerChar V.space = -1) :
    mk (Z := Z.prodTrivial V) (Z.prodTrivialFst V ≫ f) = -mk f := by
  rw [mk_prodTrivial, hV, neg_one_smul]

end UniversalAdditiveGroupOver

/-- `χ(A) = -1` for the wedge `A` of two circles. -/
theorem eulerChar_negComplex [FiniteCWType negComplex.{u}.space] :
    eulerChar negComplex.{u}.space = -1 := by
  let X : GSpaceCat.{u} PUnit.{u + 1} := (FiniteGComplex.orbit ⊤ isClosed_univ).space
  let x : X := ((1 : PUnit.{u + 1}) : PUnit.{u + 1} ⧸ (⊤ : Subgroup PUnit.{u + 1}))
  have hx : x ∈ fixedSet (⊤ : Subgroup PUnit.{u + 1}) X := fun _ _ ↦
    (QuotientGroup.subsingleton_quotient_top (G := PUnit.{u + 1})).elim _ _
  let α : OrbitComponent PUnit.{u + 1} X := .ofPoint ⊤ isClosed_univ hx
  have h1 := fiberEuler_self (OrbitComponent.mem_component_ofPoint isClosed_univ hx)
  have h2 := (fiberEulerInvariant α).apply_neg (orbitHom α.isClosed_sub hx)
  have h3 := (fiberEulerInvariant α).apply_prodTrivial (orbitHom α.isClosed_sub hx) negComplex
  have h4 := h3.symm.trans h2
  rw [show fiberEulerInvariant α _ (orbitHom α.isClosed_sub hx) = 1 from h1] at h4
  simpa using h4

end TopComb
