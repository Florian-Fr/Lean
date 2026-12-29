module

public import TopComb.AntichainCutsets.ConnectedIntervals
public import TopComb.MatroidGeometry.FlatLattice
public import Mathlib.Data.Finset.Grade
public import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Antichain cutsets of Boolean lattices, subspace lattices and lattices of flats

* `isAntichainCutset_finset_iff`: Boolean lattices (I. Rival and N. Zaguia).
* `isAntichainCutset_submodule_iff`: subspaces of a finite-dimensional vector space.
* `isAntichainCutset_flats_iff`: flats of a matroid of finite rank.

The results are remarks in arXiv:1109.5705, by S. Foldes and R. Woodroofe.
-/

@[expose] public section

open Set Module

namespace TopComb.AntichainCutsets

/-- In a semimodular lattice with a strictly monotone rank function that increases by one in
covering relations, the antichain cutsets are exactly the nonempty sets of all elements of a given
rank. -/
theorem isAntichainCutset_iff_of_rank {L : Type*} [Lattice L] [IsUpperModularLattice L]
    {r : L → ℕ} (hr : StrictMono r) (h : ∀ x y, x ⋖ y → r y = r x + 1) {A : Set L} :
    IsAntichainCutset A ↔ ∃ x, A = {y | r y = r x} :=
  (isPairwiseLocallyStronglyConnected_of_isUpperModularLattice fun a b _ =>
    hasFiniteHeight_Icc_of_strictMono hr a b).isAntichainCutset_iff_of_covBy hr h

/-- **Boolean lattices.** The antichain cutsets of the lattice of finite subsets of a set are the
nonempty sets of all subsets with a given number of elements. For finite sets this is a theorem
of I. Rival and N. Zaguia (1985). -/
theorem isAntichainCutset_finset_iff {α : Type*} [DecidableEq α] {A : Set (Finset α)} :
    IsAntichainCutset A ↔ ∃ s : Finset α, A = {t | t.card = s.card} :=
  isAntichainCutset_iff_of_rank Finset.card_strictMono fun _ _ h =>
    (Order.covBy_iff_add_one_eq.1 (CovBy.card_finset h)).symm

/-- **Subspace lattices.** The antichain cutsets of the lattice of subspaces of a finite-dimensional
vector space are exactly the nonempty sets of all subspaces of a given dimension. -/
theorem isAntichainCutset_submodule_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A : Set (Submodule K V)} :
    IsAntichainCutset A ↔
      ∃ U : Submodule K V, A = {W : Submodule K V | finrank K W = finrank K U} := by
  refine isAntichainCutset_iff_of_rank (fun _ _ => Submodule.finrank_lt_finrank_of_lt)
    fun U W h => ?_
  have h₁ := isSimpleModule_iff_finrank_eq_one.1 ((covBy_iff_quot_is_simple h.le).1 h)
  have h₂ := (U.comap W.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe h.le).finrank_eq] at h₂
  omega

/-- **Lattices of flats.** The antichain cutsets of the lattice of flats of a matroid of finite rank
are exactly the nonempty sets of all flats of a given rank. -/
theorem isAntichainCutset_flats_iff {α : Type*} {M : Matroid α} [M.RankFinite]
    {A : Set (MatroidGeometry.Flats M)} :
    IsAntichainCutset A ↔
      ∃ F : MatroidGeometry.Flats M, A = {G : MatroidGeometry.Flats M | M.eRk G = M.eRk F} := by
  have htop (F : MatroidGeometry.Flats M) : ((M.eRk F).toNat : ℕ∞) = M.eRk F :=
    ENat.natCast_toNat (M.eRk_ne_top_iff.2 (M.isRkFinite_set F))
  have key := isAntichainCutset_iff_of_rank (A := A)
    (r := fun F : MatroidGeometry.Flats M => (M.eRk F).toNat)
    (fun F G h => by exact_mod_cast htop F ▸ htop G ▸ MatroidGeometry.eRk_lt_eRk_of_lt h)
    fun F G h => ?_
  · simpa only [← Nat.cast_inj (R := ℕ∞), htop] using key
  · obtain ⟨e, he, heF⟩ := exists_of_ssubset (show (F : Set α) ⊂ G from h.lt)
    have heE := G.2.subset_ground he
    have h₁ := MatroidGeometry.covBy_closure_insert F heE heF
    have h₂ := (h.eq_or_eq h₁.le (MatroidGeometry.closure_subset_of_subset_flat G.2
      (insert_subset he h.le))).resolve_left h₁.ne'
    rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, htop, htop, ← h₂]
    exact (M.eRk_closure_eq _).trans (M.eRk_insert_eq_add_one ⟨heE, F.2.closure.symm ▸ heF⟩)

end TopComb.AntichainCutsets
