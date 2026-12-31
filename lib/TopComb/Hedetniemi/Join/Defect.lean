module

public import TopComb.Hedetniemi.IndexPair
public import TopComb.Index.FreeComplexIndex
public import TopComb.Index.JoinProductIndex

/-!
# The index of a join can be much smaller than the sum of the indices plus one

For finite free simplicial `ℤ/2`-complexes `K` and `L` the join `K ∗ L` is a finite free simplicial
complex on the disjoint union of the vertex sets, and `ind (K ∗ L) ≤ ind K + ind L + 1`. The defect
is the integer `δ(K, L) = ind K + ind L + 1 - ind (K ∗ L)`.

* `Z2.intInd`: the index of a space as an integer, `-1` for the empty space;
* `joinDefect`: the defect `δ(K, L)`;
* `isCancelSMul_join`, `joinDefect_nonneg`: the join is free, and `0 ≤ δ(K, L)`;
* `min_sub_le_joinDefect`: `min (ind K) (ind L) - ind (K × L) ≤ δ(K, L)`;
* `sub_le_joinDefect`: `M - n ≤ δ(K, L)` if `ind K = ind L = M` and `ind (K × L) = n`;
* `existsJoinDefectGE_of_isIndexPair`, `existsJoinDefectGE_of_forall_isIndexPair`: large differences
  `M - n` for finite free complexes give large defects.

The last three items are Corollary 3 of *Counterexamples to the topological Hedetniemi conjecture*.
The question whether the defect can be arbitrarily large is due to P. Csorba.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

namespace TopComb

/-! ### The index as an integer -/

namespace Z2

variable (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X]

/-- The index of a `ℤ/2`-space as an integer, with `ind ∅ = -1`. A space of infinite index gets the
value `-1`; finite free complexes have finite index (`ind_ne_top_of_finite`). -/
def intInd : ℤ := ((WithBot.succ (ind X)).toNat : ℤ) - 1

variable {X}

theorem intInd_eq_of_ind_eq {d : ℕ} (h : ind X = d) : intInd X = d := by
  have h1 : WithBot.succ (ind X) = ((d + 1 : ℕ) : ℕ∞) :=
    le_antisymm (withBotSucc_le_natCast_succ_iff.mpr h.le)
      (natCast_succ_le_withBotSucc_iff.mpr h.ge)
  rw [intInd, h1, ENat.toNat_natCast]
  omega

theorem intInd_of_isEmpty [h : IsEmpty X] : intInd X = -1 := by
  rw [intInd, ind_eq_bot_iff.mpr h]
  simp

/-- The integer value of the index satisfies the same upper bounds as the index. -/
theorem intInd_le_of_indexLE {d : ℕ} (h : IndexLE X d) : intInd X ≤ d := by
  have h1 := ENat.toNat_le_toNat (withBotSucc_le_natCast_succ_iff.mpr (ind_le_iff.mpr h))
    (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at h1
  rw [intInd]
  omega

/-- A nonempty space with an equivariant map to a sphere has a natural number as index. -/
theorem IndexLE.exists_ind_eq [Nonempty X] {d : ℕ} (h : IndexLE X d) :
    ∃ m : ℕ, ind X = m ∧ m ≤ d := by
  classical
  have he : ∃ m, IndexLE X m := ⟨d, h⟩
  exact ⟨Nat.find he, le_antisymm (ind_le_iff.mpr (Nat.find_spec he))
    (natCast_le_ind_iff.mpr ⟨‹_›, fun k hk => Nat.find_min he hk⟩), Nat.find_min' he h⟩

end Z2

namespace Hedetniemi

open SimplicialJoin

/-! ### The defect of a join -/

section Defect

variable {α β : Type*} [Finite α] [Finite β] [MulAction ℤˣ α] [MulAction ℤˣ β]
variable (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
  [K.IsSimplicialAction ℤˣ] [L.IsSimplicialAction ℤˣ]

omit [MulAction ℤˣ β] [Finite β] in
/-- A finite free simplicial `ℤ/2`-complex has an equivariant map to an antipodal sphere. -/
theorem exists_indexLE_of_finite [IsCancelSMul ℤˣ K.Realization] :
    ∃ d : ℕ, Z2.IndexLE K.Realization d := by
  classical
  have := Fintype.ofFinite α
  refine ⟨Fintype.card α, Z2.indexLE_realization_of_isFreeAction K
    ((isFreeAction_iff_isCancelSMul _ _).mpr inferInstance) ?_⟩
  refine dimension_le_iff.mpr fun σ _ => ?_
  exact_mod_cast (Nat.sub_le _ _).trans (Finset.card_le_univ σ)

omit [MulAction ℤˣ β] [Finite β] in
/-- A finite free simplicial `ℤ/2`-complex has finite index. -/
theorem ind_ne_top_of_finite [IsCancelSMul ℤˣ K.Realization] : Z2.ind K.Realization ≠ ⊤ := by
  obtain ⟨d, hd⟩ := exists_indexLE_of_finite K
  exact fun h => (Z2.ind_eq_top_iff.mp h).2 d hd

/-- The join of two finite free simplicial `ℤ/2`-complexes is free. -/
theorem isCancelSMul_join [IsCancelSMul ℤˣ K.Realization] [IsCancelSMul ℤˣ L.Realization] :
    IsCancelSMul ℤˣ (K.join L).Realization := by
  obtain ⟨a, ha⟩ := exists_indexLE_of_finite K
  obtain ⟨b, hb⟩ := exists_indexLE_of_finite L
  exact (Z2.indexLE_join K L ha hb).isCancelSMul

/-- The defect `δ(K, L) = ind K + ind L + 1 - ind (K ∗ L)` of the index of a join, as an integer.
The empty complex has index `-1`. -/
def joinDefect : ℤ :=
  Z2.intInd K.Realization + Z2.intInd L.Realization + 1 - Z2.intInd (K.join L).Realization

/-- The defect of finite free complexes is nonnegative: `ind (K ∗ L) ≤ ind K + ind L + 1`. -/
theorem joinDefect_nonneg [IsCancelSMul ℤˣ K.Realization] [IsCancelSMul ℤˣ L.Realization] :
    0 ≤ joinDefect K L := by
  obtain ⟨a, ha⟩ := exists_indexLE_of_finite K
  obtain ⟨b, hb⟩ := exists_indexLE_of_finite L
  have ha' : WithBot.succ (Z2.ind K.Realization) ≠ ⊤ := ne_top_of_le_ne_top
    (ENat.natCast_ne_top _) (Z2.withBotSucc_le_natCast_succ_iff.mpr (Z2.ind_le_iff.mpr ha))
  have hb' : WithBot.succ (Z2.ind L.Realization) ≠ ⊤ := ne_top_of_le_ne_top
    (ENat.natCast_ne_top _) (Z2.withBotSucc_le_natCast_succ_iff.mpr (Z2.ind_le_iff.mpr hb))
  have h := ENat.toNat_le_toNat (Z2.ind_join_succ_le K L) (WithTop.add_ne_top.mpr ⟨ha', hb'⟩)
  rw [ENat.toNat_add ha' hb'] at h
  rw [joinDefect, Z2.intInd, Z2.intInd, Z2.intInd]
  omega

omit [Finite β] in
/-- **The defect is at least the smaller index minus the index of the product**, for complexes of
indices `a` and `b` and with a product of index `n`. -/
theorem min_sub_le_joinDefect {a b n : ℕ} (hK : Z2.ind K.Realization = a)
    (hL : Z2.ind L.Realization = b) (hKL : Z2.ind (K.Realization × L.Realization) = n) :
    (min a b : ℤ) - n ≤ joinDefect K L := by
  have h := Z2.intInd_le_of_indexLE (Z2.indexLE_join_of_prod K L (M := max a b) (n := n)
    ((Z2.ind_le_iff.mp hK.le).mono (le_max_left _ _))
    ((Z2.ind_le_iff.mp hL.le).mono (le_max_right _ _)) (Z2.ind_le_iff.mp hKL.le))
  rw [joinDefect, Z2.intInd_eq_of_ind_eq hK, Z2.intInd_eq_of_ind_eq hL]
  push_cast at h
  have := min_add_max (a : ℤ) b
  linarith

omit [Finite β] in
/-- **Corollary 3 of *Counterexamples to the topological Hedetniemi conjecture*.** If
`ind K = ind L = M` and `ind (K × L) = n` for finite simplicial `ℤ/2`-complexes `K` and `L`, then
`δ(K, L) = ind K + ind L + 1 - ind (K ∗ L) ≥ M - n`. The join is covered by the open sets of points
`(1 - t)x + ty` with `t ≠ 1/2` and with `0 < t < 1`. In place of deformation retractions of these
sets to `K ⊔ L` and `K × L` only equivariant maps are used, which is all that the index needs. -/
theorem sub_le_joinDefect {M n : ℕ} (hK : Z2.ind K.Realization = M)
    (hL : Z2.ind L.Realization = M) (hKL : Z2.ind (K.Realization × L.Realization) = n) :
    (M : ℤ) - n ≤ joinDefect K L := by
  simpa using min_sub_le_joinDefect K L hK hL hKL

end Defect

/-! ### Large defects -/

/-- There are finite simplicial complexes `L` and `K` with free simplicial involutions and with
defect `δ(L, K) = ind L + ind K + 1 - ind (L ∗ K) ≥ D`. -/
def ExistsJoinDefectGE (D : ℤ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
    (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
    (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
    (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
    IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧ D ≤ joinDefect L K

theorem ExistsJoinDefectGE.mono {D E : ℤ} (h : ExistsJoinDefectGE D) (hE : E ≤ D) :
    ExistsJoinDefectGE E := by
  obtain ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, h3⟩ := h
  exact ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, hE.trans h3⟩

/-- **Corollary 3 of *Counterexamples to the topological Hedetniemi conjecture***, for the existence
of complexes: finite free complexes of index `M` with a product of index `n` have defect at least
`M - n`. -/
theorem existsJoinDefectGE_of_isIndexPair {M n : ℕ} (h : IsIndexPair M n) :
    ExistsJoinDefectGE ((M : ℤ) - n) := by
  obtain ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, h3, h4, h5⟩ := h
  exact ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, sub_le_joinDefect L K h3 h4 h5⟩

/-- **The defect is unbounded if `M - n` is unbounded**: the second statement of Corollary 3 of
*Counterexamples to the topological Hedetniemi conjecture*, from the existence of finite free
complexes with `ind K = ind L = M`, `ind (K × L) = n` and with arbitrarily large `M - n`. -/
theorem existsJoinDefectGE_of_forall_isIndexPair
    (h : ∀ D : ℕ, ∃ M n : ℕ, n + D ≤ M ∧ IsIndexPair M n) (D : ℤ) : ExistsJoinDefectGE D := by
  obtain ⟨M, n, hD, hM⟩ := h D.toNat
  refine (existsJoinDefectGE_of_isIndexPair hM).mono ?_
  have := Int.self_le_toNat D
  omega

end Hedetniemi

end TopComb
