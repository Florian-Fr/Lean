module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TopComb.MonomialIdeals.Regularity
public import TopComb.MonomialIdeals.SpecialBettiNumbers

/-!
# The connectivity of graphs and graded Betti numbers

Let `K` be a simplicial complex on a finite vertex set with `n` elements, `F` a field, and `F[K]`
the face ring. The graded Betti numbers `β_{i,j}(F[K])` form a table of natural numbers.

* `TopComb.BannerComplexes.rowLength β j`: the largest `i` with `β_{i,i+j-1} ≠ 0`, or zero.
* `TopComb.BannerComplexes.maxShift β i`: the largest `j` with `β_{i,j} ≠ 0`, or zero.
* `TopComb.BannerComplexes.tableRegularity β`: the largest `r` with `β_{i,i+r} ≠ 0` for some `i`.
* `TopComb.BannerComplexes.HasPropertyA`, `TopComb.BannerComplexes.HasPropertyB`: the properties
  `𝔄` and `𝔅_s` of a table.

The theorems are:

* `TopComb.BannerComplexes.vertexConnectivity_add_rowLength`: **the vertex connectivity of the graph
  of `K` and the length of the second row of the Betti table of `F[K]` have the sum `n - 1`**
  (Proposition 1 of arXiv:1409.6657).
* `TopComb.BannerComplexes.add_rowLength_two_le`: the inequality between the lengths of two rows of
  a table with the properties `𝔄` and `𝔅_s` (Proposition 4 of arXiv:1409.6657).
* `TopComb.BannerComplexes.isVertexConnected_of_hasProperty`: **if `K` has dimension `d - 1` and
  nontrivial homology in this dimension, and the Betti table of `F[K]` has the properties `𝔄` and
  `𝔅_s`, then the graph of `K` is `(d + s - 1)`-connected** (Theorem 6 of arXiv:1409.6657).

## References

* K. A. Adiprasito, A. Goodarzi, M. Varbaro, *Connectivity of pseudomanifold graphs from an
  algebraic point of view*, arXiv:1409.6657.
* A. Goodarzi, *Clique vectors of k-connected chordal graphs*, arXiv:1403.6210, for Proposition 1.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.SetChain TopComb.FaceRing TopComb.MonomialIdeals

namespace TopComb.BannerComplexes

/-! ### Tables of Betti numbers -/

/-- The length of the row `j` of a table: the largest `i` with `β i (i + j - 1) ≠ 0`, and zero if
there is none. -/
def rowLength (β : ℕ → ℕ → ℕ) (j : ℕ) : ℕ := sSup {i | β i (i + j - 1) ≠ 0}

/-- The largest `j` with `β i j ≠ 0`, and zero if there is none. -/
def maxShift (β : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := sSup {j | β i j ≠ 0}

/-- The regularity of a table with `β i j = 0` for `j < i`: the largest `r` such that
`β i (i + r) ≠ 0` for some `i`, and zero if there is none. -/
def tableRegularity (β : ℕ → ℕ → ℕ) : ℕ := sSup {r | ∃ i, β i (i + r) ≠ 0}

/-- **Property `𝔄`** of a table of regularity `r`. Let `m` be the largest index with
`β m (m + r) ≠ 0`. The second row has length at most `m`, and
`β (m - i) (m - i + 1) ≤ β i (i + r - 1)` for all `i ≤ m`. -/
def HasPropertyA (β : ℕ → ℕ → ℕ) : Prop :=
  rowLength β 2 ≤ rowLength β (tableRegularity β + 1) ∧
    ∀ i ≤ rowLength β (tableRegularity β + 1),
      β (rowLength β (tableRegularity β + 1) - i) (rowLength β (tableRegularity β + 1) - i + 1) ≤
        β i (i + tableRegularity β - 1)

/-- **Property `𝔅_s`** of a table of regularity `r`: the largest `j` with `β i j ≠ 0` is less than
`r + i - 1`, for all `i < s`. -/
def HasPropertyB (β : ℕ → ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ i < s, maxShift β i + 1 < tableRegularity β + i

/-- **The difference of the lengths of two rows** (Proposition 4 of arXiv:1409.6657). Let `β` be a
nonzero table with finitely many nonzero entries, such that `β i j = 0` for `j < i`. If `β` has the
regularity `r` and the properties `𝔄` and `𝔅_s`, then `s` is at most the difference of the length of
the last row, the largest `m` with `β m (m + r) ≠ 0`, and the length of the second row. -/
theorem add_rowLength_two_le {β : ℕ → ℕ → ℕ} {N s : ℕ} (hN : ∀ i j, β i j ≠ 0 → i ≤ j ∧ j ≤ N)
    (h0 : ∃ i j, β i j ≠ 0) (hA : HasPropertyA β) (hB : HasPropertyB β s) :
    s + rowLength β 2 ≤ rowLength β (tableRegularity β + 1) := by
  set r := tableRegularity β with hr
  set m := rowLength β (r + 1) with hm
  have hshift : ∀ i j, β i j ≠ 0 → j ≤ maxShift β i := fun i j h =>
    le_csSup ⟨N, fun j hj => (hN i j hj).2⟩ h
  have hrow : ∀ j, BddAbove {i | β i (i + j - 1) ≠ 0} := fun j =>
    ⟨N, fun i hi => (hN i _ hi).1.trans (hN i _ hi).2⟩
  -- the last row is not empty
  have hrne : ∃ i, β i (i + r) ≠ 0 := by
    obtain ⟨i, j, hij⟩ := h0
    refine Nat.sSup_mem (s := {r | ∃ i, β i (i + r) ≠ 0}) ⟨j - i, i, ?_⟩
      ⟨N, fun r ⟨i, hi⟩ => ?_⟩
    · rwa [Nat.add_sub_cancel' (hN i j hij).1]
    · have := (hN i _ hi).2
      omega
  have hmne : β m (m + r) ≠ 0 := by
    obtain ⟨i, hi⟩ := hrne
    exact Nat.sSup_mem (s := {i | β i (i + (r + 1) - 1) ≠ 0}) ⟨i, hi⟩ (hrow (r + 1))
  by_cases hl : ∃ i, β i (i + 1) ≠ 0
  · obtain ⟨i, hi⟩ := hl
    have h2 : β (rowLength β 2) (rowLength β 2 + 1) ≠ 0 :=
      Nat.sSup_mem (s := {i | β i (i + 2 - 1) ≠ 0}) ⟨i, hi⟩ (hrow 2)
    have h3 := hA.1
    rw [← hr, ← hm] at h3
    have h4 := hA.2 (m - rowLength β 2) (Nat.sub_le _ _)
    rw [← hr, ← hm, Nat.sub_sub_self h3] at h4
    have h5 := hshift _ _ (by omega : β (m - rowLength β 2) (m - rowLength β 2 + r - 1) ≠ 0)
    by_contra hs
    have := hB (m - rowLength β 2) (by omega)
    omega
  · push Not at hl
    have h2 : rowLength β 2 = 0 := by
      have : {i | β i (i + 2 - 1) ≠ 0} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (hl i)
      rw [rowLength, this, csSup_empty, bot_eq_zero]
    have h3 := hshift _ _ hmne
    by_contra hs
    have := hB m (by omega)
    omega

/-! ### The Betti table of a face ring -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The graded Betti numbers `β_{i,j}(F[K])` of the face ring of `K` over the field `F`. -/
def faceRingBetti (F : Type*) [Field F] (K : AbstractSimplicialComplex ι) (i j : ℕ) : ℕ :=
  gradedBettiNumber (ringQuotPiece
    (stanleyReisnerIdeal F K.toPreAbstractSimplicialComplex.faceIdeal)) i j

variable {F : Type*} [Field F] {K : AbstractSimplicialComplex ι}

theorem faceRingBetti_of_lt {i j : ℕ} (h : j < i) : faceRingBetti F K i j = 0 := by
  classical
  rw [faceRingBetti, gradedBettiNumber]
  refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
  rw [finsum_eq_if, ite_eq_right_iff]
  intro ha
  by_contra hne
  have := le_degree_of_bettiNumber_ne_zero hne
  omega

/-- A graded Betti number of the face ring is not zero if and only if some induced subcomplex has a
reduced homology class in the corresponding degree. -/
theorem faceRingBetti_ne_zero_iff {i j : ℕ} (hij : i ≤ j) :
    faceRingBetti F K i j ≠ 0 ↔ ∃ W : Finset ι, W.card = j ∧
      ¬ Acyc F (restrictFaces K.toPreAbstractSimplicialComplex W) (j - i) := by
  rw [faceRingBetti, gradedBettiNumber_faceRing F _ hij, Ne, Finset.sum_eq_zero_iff]
  push Not
  refine exists_congr fun W => ?_
  rw [mem_powersetCard, Ne, finrank_homologyOfCard_eq_zero_iff]
  exact and_congr_left fun _ => and_iff_right (subset_univ W)

theorem faceRingBetti_ne_zero_imp {i j : ℕ} (h : faceRingBetti F K i j ≠ 0) :
    i ≤ j ∧ j ≤ Fintype.card ι := by
  have hij : i ≤ j := by
    by_contra hlt
    exact h (faceRingBetti_of_lt (by omega))
  obtain ⟨W, hW, -⟩ := (faceRingBetti_ne_zero_iff hij).mp h
  exact ⟨hij, hW ▸ card_le_univ W⟩

/-- The Betti number `β_{i,i+1}` is not zero if and only if the graph of `K` has a disconnected
induced subgraph on `i + 1` vertices. -/
theorem faceRingBetti_succ_ne_zero_iff {i : ℕ} : faceRingBetti F K i (i + 1) ≠ 0 ↔
    ∃ W : Finset ι, W.card = i + 1 ∧ ¬ (K.oneSkeleton.induce (W : Set ι)).Preconnected := by
  rw [faceRingBetti_ne_zero_iff (Nat.le_succ i)]
  refine exists_congr fun W => and_congr_right fun hW => not_congr ?_
  have hne : W.Nonempty := card_pos.mp (by omega)
  have : Nonempty (W : Set ι) := hne.to_subtype
  have h1 := finrank_homologyOfCard_one_add_one F K hne
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, ← finrank_homologyOfCard_eq_zero_iff]
  have hG : ComplexSums.oneSkeleton K = K.oneSkeleton := by
    ext u v
    rw [ComplexSums.oneSkeleton_adj, AbstractSimplicialComplex.oneSkeleton_adj]
  rw [ComplexSums.numComponents_eq_oneSkeleton, hG] at h1
  constructor
  · intro h
    rw [h, zero_add, InducedComponents.numComponents] at h1
    have := (Nat.card_eq_one_iff_unique.mp h1.symm).1
    exact fun v w => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  · intro h
    rw [InducedComponents.numComponents_of_connected ⟨h⟩] at h1
    omega

/-- **Connectivity and the second row of the Betti table** (Proposition 1 of arXiv:1409.6657). The
graph of a complex `K` with `n` vertices is `k`-connected if and only if `k` is at most
`n - 1 - m`, where `m` is the length of the second row of the Betti table of `F[K]`. -/
theorem isVertexConnected_iff_rowLength (F : Type*) [Field F] (K : AbstractSimplicialComplex ι)
    [Nonempty ι] {k : ℕ} : K.oneSkeleton.IsVertexConnected k ↔
      k + rowLength (faceRingBetti F K) 2 + 1 ≤ Fintype.card ι := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hbdd : BddAbove {i | faceRingBetti F K i (i + 2 - 1) ≠ 0} :=
    ⟨Fintype.card ι, fun i hi => (faceRingBetti_ne_zero_imp hi).1.trans
      (faceRingBetti_ne_zero_imp hi).2⟩
  rw [SimpleGraph.isVertexConnected_iff, ENat.card_eq_coe_fintype_card]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : k + 1 ≤ Fintype.card ι := by exact_mod_cast h1
    rcases Set.eq_empty_or_nonempty {i | faceRingBetti F K i (i + 2 - 1) ≠ 0} with h0 | h0
    · rw [rowLength, h0, csSup_empty, bot_eq_zero]
      omega
    · obtain ⟨W, hW, hdis⟩ := faceRingBetti_succ_ne_zero_iff.mp (Nat.sSup_mem h0 hbdd)
      have hW' : W.card = rowLength (faceRingBetti F K) 2 + 1 := hW
      have h3 := card_compl_add_card W
      by_contra hlt
      apply hdis
      have h4 := h2 (s := ((Wᶜ : Finset ι) : Set ι)) (by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (by omega : Wᶜ.card < k))
      rwa [coe_compl, compl_compl] at h4
  · intro h
    refine ⟨by exact_mod_cast (by omega : k + 1 ≤ Fintype.card ι), fun S hS => ?_⟩
    classical
    by_contra hdis
    have hS' : S = (S.toFinset : Set ι) := by simp
    have h3 := card_compl_add_card S.toFinset
    rw [hS', Set.encard_coe_eq_coe_finsetCard] at hS
    have h4 : S.toFinset.card < k := by exact_mod_cast hS
    have h5 : S.toFinsetᶜ.card - 1 ∈ {i | faceRingBetti F K i (i + 2 - 1) ≠ 0} := by
      refine faceRingBetti_succ_ne_zero_iff.mpr ⟨S.toFinsetᶜ, by omega, ?_⟩
      rwa [coe_compl, ← hS']
    have h6 : S.toFinsetᶜ.card - 1 ≤ rowLength (faceRingBetti F K) 2 := le_csSup hbdd h5
    omega

/-- **Connectivity and the second row of the Betti table** (Proposition 1 of arXiv:1409.6657). If
`κ` is the vertex connectivity of the graph of a complex `K` with `n ≥ 1` vertices and `m` is the
length of the second row of the Betti table of `F[K]`, then `κ + m = n - 1`. -/
theorem vertexConnectivity_add_rowLength (F : Type*) [Field F] (K : AbstractSimplicialComplex ι)
    [Nonempty ι] : K.oneSkeleton.vertexConnectivity + (rowLength (faceRingBetti F K) 2 : ℕ∞) =
      ((Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.mp K.oneSkeleton.vertexConnectivity_ne_top
  have h : ∀ k : ℕ, k ≤ κ ↔ k + rowLength (faceRingBetti F K) 2 + 1 ≤ Fintype.card ι := fun k => by
    rw [← isVertexConnected_iff_rowLength F K,
      SimpleGraph.isVertexConnected_iff_le_vertexConnectivity, ← hκ, Nat.cast_le]
  have h1 := (h κ).mp le_rfl
  have h2 := h (κ + 1)
  rw [← hκ]
  exact_mod_cast (by omega : κ + rowLength (faceRingBetti F K) 2 = Fintype.card ι - 1)

/-- **Connectivity from properties of the Betti table** (Theorem 6 of arXiv:1409.6657). Let `K` be a
complex whose faces have at most `d` vertices, with a nonzero reduced homology class on the faces
with `d` vertices, that is, in degree `d - 1`. If the Betti table of the face ring `F[K]` has the
properties `𝔄` and `𝔅_s`, then the graph of `K` is `(d + s - 1)`-connected. -/
theorem isVertexConnected_of_hasProperty [Nonempty ι] {d s : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d)
    (htop : ¬ Acyc F (augFaces K.toPreAbstractSimplicialComplex) d)
    (hA : HasPropertyA (faceRingBetti F K)) (hB : HasPropertyB (faceRingBetti F K) s) :
    K.oneSkeleton.IsVertexConnected ((d + s - 1 : ℕ) : ℕ∞) := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  have hd1 : 1 ≤ d := by simpa using hd {v} (K.singleton_mem v)
  -- a set with a homology class on `j` vertices contains a face with `j` vertices
  have hface : ∀ (W : Finset ι) (j : ℕ), ¬ Acyc F (restrictFaces K.toPreAbstractSimplicialComplex W)
      j → j ≤ d := by
    intro W j h
    by_contra hlt
    refine h fun z hz _ => ⟨0, supp_zero F _ _, ?_⟩
    ext σ
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm]
    by_contra hσ
    obtain ⟨⟨h1, -⟩, h2⟩ := (supp_iff F).mp hz σ hσ
    rcases h1 with rfl | h1
    · rw [card_empty] at h2
      omega
    · have := hd σ h1
      omega
  have huniv : restrictFaces K.toPreAbstractSimplicialComplex (univ : Finset ι) =
      augFaces K.toPreAbstractSimplicialComplex := by
    ext σ
    simp [restrictFaces]
  have hdn : d ≤ Fintype.card ι := by
    by_contra hlt
    refine htop fun z hz _ => ⟨0, supp_zero F _ _, ?_⟩
    ext σ
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm]
    by_contra hσ
    have := card_le_univ σ
    have := ((supp_iff F).mp hz σ hσ).2
    omega
  have hlast : faceRingBetti F K (Fintype.card ι - d) (Fintype.card ι - d + d) ≠ 0 := by
    refine (faceRingBetti_ne_zero_iff (Nat.le_add_right _ _)).mpr ⟨univ, ?_, ?_⟩
    · rw [card_univ]
      omega
    · rwa [Nat.add_sub_cancel_left, huniv]
  have hreg : tableRegularity (faceRingBetti F K) = d := by
    refine IsGreatest.csSup_eq ⟨⟨_, hlast⟩, fun r ⟨i, hi⟩ => ?_⟩
    obtain ⟨W, -, hW⟩ := (faceRingBetti_ne_zero_iff (Nat.le_add_right _ _)).mp hi
    rw [Nat.add_sub_cancel_left] at hW
    exact hface W r hW
  have hlen : rowLength (faceRingBetti F K) (d + 1) = Fintype.card ι - d := by
    refine IsGreatest.csSup_eq ⟨hlast, fun i hi => ?_⟩
    have h1 : i + (d + 1) - 1 ≤ Fintype.card ι := (faceRingBetti_ne_zero_imp hi).2
    omega
  have h := add_rowLength_two_le (β := faceRingBetti F K) (N := Fintype.card ι)
    (fun i j h => faceRingBetti_ne_zero_imp h)
    ⟨_, _, hlast⟩ hA hB
  rw [hreg, hlen] at h
  have : Nonempty ι := ⟨v⟩
  rw [isVertexConnected_iff_rowLength F K]
  omega

end TopComb.BannerComplexes
