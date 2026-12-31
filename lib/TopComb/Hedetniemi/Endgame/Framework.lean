module

public import TopComb.Hedetniemi.Cylinder.Witness
public import TopComb.Hedetniemi.Endgame.CompactIndex
public import TopComb.Hedetniemi.Endgame.FinitePair
public import TopComb.Hedetniemi.IndexPair
public import TopComb.Hedetniemi.Parameters
public import TopComb.Hedetniemi.Height.SignHeight
public import TopComb.Index.Products.DiagonalHeight
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# Complexes with prescribed indices and heights for admissible parameters

* `exists_finite_pair`: two nonempty compact spaces with involutions map equivariantly to finite
  free simplicial complexes that have the same upper bounds for the indices of the factors and of
  the product.
* `isHeightIndexPair_of_compact`: compact Hausdorff spaces `X` and `Y` with free involutions, `X` of
  height at least `M` with finite-dimensional mod-two cohomology, `Y` of index at least `M` and
  containing an antipodal `n`-sphere, such that `X × Y` has index at most `n < M`, give finite free
  simplicial complexes of index `M` whose product has index `n`. The heights of the two complexes
  and of the product are `M`, `n` and `n`.
* `isHeightIndexPair_of_heightInput`: for admissible parameters `M, n, k, b, r, a` the conclusion of
  Proposition 5 (`HeightInput k b r`) and the statement of Lemma 11 (`NullFamilyObstruction r a`)
  give such complexes; `isIndexPair_of_heightInput` is the statement on the indices.
* `isHeightIndexPair_of_admissible`, `isIndexPair_of_admissible`: the same with the hypotheses of
  Proposition 5 in place of its conclusion.
-/

@[expose] public section

noncomputable section
open TopComb.Hedetniemi.Height TopComb.Hedetniemi.Endgame
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization
attribute [local instance] TopComb.Hedetniemi.Endgame.nullUnitsAction

namespace TopComb.Hedetniemi

/-- Two nonempty compact spaces with involutions map equivariantly to finite free simplicial
complexes with the same upper bounds for the indices of the factors and of the product. -/
theorem exists_finite_pair {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [Nonempty X] [TopologicalSpace Y] [CompactSpace Y] [MulAction ℤˣ Y]
    [hne : Nonempty Y] {l m n : ℕ} (hX : Z2.IndexLE X l) (hY : Z2.IndexLE Y m)
    (hXY : Z2.IndexLE (X × Y) n) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      Z2.IndexLE L.Realization l ∧ Z2.IndexLE K.Realization m ∧
      Z2.IndexLE (L.Realization × K.Realization) n ∧
      Nonempty (EquivariantMap ℤˣ X L.Realization) ∧
      Nonempty (EquivariantMap ℤˣ Y K.Realization) := by
  obtain ⟨U, hU, aU, K, hK, hKf, hKm, hKn, gY⟩ := finite_replace_right (X := X) hY hXY
  have : Nonempty K.Realization := gY.elim fun g => hne.map g
  obtain ⟨T, hT, aT, L, hL, hLf, hLl, hLn, gX⟩ :=
    finite_replace_right (X := K.Realization) hX (hKn.pullback swapEquivariant)
  exact ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, hLf, hKf, hLl, hKm, hLn.pullback swapEquivariant,
    gX, gY⟩

/-- The mod-two cohomology of a finite simplicial complex is finite dimensional in every degree. -/
theorem finite_cohomology_realization {T : Type} [Finite T] (L : AbstractSimplicialComplex T)
    (i : ℕ) : Module.Finite TopComb.Height.F (TopComb.Height.H L.Realization i) := by
  have : TauCeti.FiniteCWType L.Realization :=
    AbstractSimplicialComplex.finiteCWType_realization_of_finite_faces (Set.toFinite _)
  exact (TopComb.Height.finite_iff_homology i).2
    (TauCeti.finite_singularHomology_of_finiteCWType _ _ i)

/-- Let `X` and `Y` be compact Hausdorff spaces with free involutions. Let `X` have height at least
`M` and finite-dimensional mod-two cohomology, and let `Y` have index at least `M` and contain an
antipodal `n`-sphere. If `X × Y` maps to the antipodal `n`-sphere and `n < M`, then there are finite
free simplicial complexes of index `M` whose product has index `n`; the heights of the complexes and
of the product are `M`, `n` and `n`. -/
theorem isHeightIndexPair_of_compact {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]
    {M n : ℕ} (hn : n < M) (hX : Z2.HeightGE X M)
    (hfin : ∀ i, Module.Finite TopComb.Height.F (TopComb.Height.H X i))
    (hY : ¬Z2.IndexLE Y (M - 1)) (hS : Z2.CoindexGE Y n) (hXY : Z2.IndexLE (X × Y) n) :
    IsHeightIndexPair M n := by
  have hXne := hX.nonempty
  have hYne := hS.nonempty
  obtain ⟨mx, hmx⟩ := exists_ind_eq_of_compact (X := X)
  obtain ⟨my, hmy⟩ := exists_ind_eq_of_compact (X := Y)
  have hXM : (M : WithBot ℕ∞) ≤ Z2.ind X := Z2.natCast_le_ind_iff.2
    ⟨hXne, fun j hj h => absurd (hX.le_of_indexLE h) (by omega)⟩
  have hYM : (M : WithBot ℕ∞) ≤ Z2.ind Y := Z2.natCast_le_ind_iff.2
    ⟨hYne, fun j hj h => hY (h.mono (by omega))⟩
  obtain ⟨h1, h2, h3⟩ := exact_index_products hn.le hmx hmy hXM hYM hS hXY
  obtain ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, hLf, hKf, hLM, hKM, hLK, ⟨gX⟩, ⟨gY⟩⟩ :=
    exists_finite_pair (Z2.ind_le_iff.1 h1.le) (Z2.ind_le_iff.1 h2.le) (Z2.ind_le_iff.1 h3.le)
  have htL : Z2.HeightGE L.Realization M :=
    (hX.prod (Z2.coindexGE_sphere M).heightGE hfin).map gX
  have htK : Z2.HeightGE K.Realization n :=
    (hS.prod ((Z2.coindexGE_sphere M).mono hn.le)).heightGE.map gY
  have hK' : Z2.HeightLE K.Realization n := Z2.heightLE_iff_not_heightGE.2 fun h => by
    have := ((htL.mono hn).prod h (finite_cohomology_realization L)).le_of_indexLE hLK
    omega
  refine ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, hLf, hKf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm (Z2.ind_le_iff.2 hLM) (h1.ge.trans (Z2.ind_le_of_equivariantMap gX))
  · exact le_antisymm (Z2.ind_le_iff.2 hKM) (h2.ge.trans (Z2.ind_le_of_equivariantMap gY))
  · exact le_antisymm (Z2.ind_le_iff.2 hLK)
      (h3.ge.trans (Z2.ind_le_of_equivariantMap (prodMap gX gY)))
  · exact le_antisymm (Z2.ht_le_iff.2 hLM.heightLE) htL.le_ht
  · exact le_antisymm (Z2.ht_le_iff.2 hK') htK.le_ht
  · exact le_antisymm (Z2.ht_le_iff.2 hLK.heightLE)
      ((htL.mono hn.le).prod htK (finite_cohomology_realization L)).le_ht

/-- **The construction of Section 5 of *Counterexamples to the topological Hedetniemi conjecture*,
with heights.** For numbers that satisfy the inequalities (4.1) and (5.1), the complex of
Proposition 5 and the cylinder of Proposition 12 give finite free simplicial complexes `X` and `Y`
with `ind X = ind Y = M` and `ind (X × Y) = n`. The height of `X` is `M`, and the heights of `Y` and
of `X × Y` are `n`. -/
theorem isHeightIndexPair_of_heightInput {M n k b r a : ℕ} (h : AdmissibleParameters M n k b r a)
    (hX : HeightInput k b r) (ho : NullFamilyObstruction r a) : IsHeightIndexPair M n := by
  obtain ⟨Y, _, _, _, _, _, _, hS, hP, hY⟩ :=
    exists_cylinder h.lt h.le_add_one h.exists_even ho
  obtain ⟨T, hT, _, K, _, hK, hKh, f, hf⟩ := hX
  let f' : EquivariantMap ℤˣ K.Realization (Pj circlePt circleSquare k r) := ⟨f, fun g x => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · exact (hf x).trans (nullUnits_neg _ _ _ _).symm⟩
  exact isHeightIndexPair_of_compact h.lt (hKh.mono h.le_height) (finite_cohomology_realization K)
    hY hS (hP.pullback (prodMap f' (EquivariantMap.id ℤˣ Y)))

/-- **The construction of Section 5 of *Counterexamples to the topological Hedetniemi conjecture*.**
For numbers that satisfy the inequalities (4.1) and (5.1), the complex of Proposition 5 and the
cylinder of Proposition 12 give finite free simplicial complexes `X` and `Y` with
`ind X = ind Y = M` and `ind (X × Y) = n`. -/
theorem isIndexPair_of_heightInput {M n k b r a : ℕ} (h : AdmissibleParameters M n k b r a)
    (hX : HeightInput k b r) (ho : NullFamilyObstruction r a) : IsIndexPair M n :=
  (isHeightIndexPair_of_heightInput h hX ho).isIndexPair

/-- The construction of Section 5 of *Counterexamples to the topological Hedetniemi conjecture* with
the hypotheses of Proposition 5: the bundle `kλ` over `ℝP^{b-1}` is trivial, the squaring map of
`Ω² S^{k+1}` is zero in positive mod-two cohomology (Lemma 6), and there are no equivariant maps as
in `NullFamilyObstruction r a` (Lemma 11). The conclusion includes the heights of the two complexes
and of the product. -/
theorem isHeightIndexPair_of_admissible {M n k b r a : ℕ} (h : AdmissibleParameters M n k b r a)
    (hk : 3 ≤ k) (hb : 1 ≤ b) (hF : TrivialSignBundle k b) (hsq : SquaringVanishes k)
    (ho : NullFamilyObstruction r a) : IsHeightIndexPair M n :=
  isHeightIndexPair_of_heightInput h (heightInput_of_squaringVanishes hk hb hF hsq r) ho

/-- The statement of `isHeightIndexPair_of_admissible` on the indices. -/
theorem isIndexPair_of_admissible {M n k b r a : ℕ} (h : AdmissibleParameters M n k b r a)
    (hk : 3 ≤ k) (hb : 1 ≤ b) (hF : TrivialSignBundle k b) (hsq : SquaringVanishes k)
    (ho : NullFamilyObstruction r a) : IsIndexPair M n :=
  (isHeightIndexPair_of_admissible h hk hb hF hsq ho).isIndexPair

end TopComb.Hedetniemi
