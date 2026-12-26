module

public import TopComb.Arrangement.OrlikSolomonAlgebra.BrokenCircuits
public import TopComb.CohenMacaulay.Matroid
public import TopComb.Evasive.Nonevasive

/-!
# The broken circuit complex

Let `M` be a matroid on a linearly ordered set. The nonempty finite nbc sets of `M` are the faces of
the broken circuit complex `brokenCircuitComplex M`, a subcomplex of the complex of the independent
sets.

* `TopComb.link_brokenCircuitComplex`, `TopComb.deletion_brokenCircuitComplex`: the link and the
  deletion of the greatest element `e` are the complexes of `M ／ {e}` and `M ＼ {e}`.
* `TopComb.isPure_brokenCircuitComplex`: for a finite matroid of rank `d + 1` the complex is pure of
  dimension `d`.
* `TopComb.isCone_brokenCircuitComplex`: if `M` has no loops, the complex is a cone; the apex is the
  least element. So it is contractible
  (`TopComb.contractibleSpace_brokenCircuitComplex`).
* `TopComb.isVertexDecomposable_brokenCircuitComplex`, `TopComb.isShellable_brokenCircuitComplex`:
  **the broken circuit complex of a finite matroid is vertex-decomposable and shellable.**

## References

* T. Brylawski, *The broken-circuit complex*, Trans. Amer. Math. Soc. 234 (1977), 417–433.
* J. S. Provan, L. J. Billera, *Decompositions of simplicial complexes related to diameters of
  convex polyhedra*, Math. Oper. Res. 5 (1980), 576–594.
* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, Section 7.4.
-/

@[expose] public section

open Matroid PreAbstractSimplicialComplex

namespace TopComb

variable {α : Type*} [LinearOrder α] (M : Matroid α)

/-- **The broken circuit complex** of a matroid on a linearly ordered set: the faces are the
nonempty finite sets that contain no broken circuit. -/
def brokenCircuitComplex : PreAbstractSimplicialComplex α where
  faces := {σ | σ.Nonempty ∧ IsNBC M σ}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.subset (Finset.coe_subset.2 hτσ)⟩⟩

variable {M}

theorem mem_brokenCircuitComplex {σ : Finset α} :
    σ ∈ brokenCircuitComplex M ↔ σ.Nonempty ∧ IsNBC M (σ : Set α) := Iff.rfl

/-- The broken circuit complex is a subcomplex of the complex of the independent sets. -/
theorem brokenCircuitComplex_le [M.Finitary] : brokenCircuitComplex M ≤ matroidComplex M :=
  fun _ h => ⟨h.1, h.2.indep⟩

/-- The complex of a matroid with a finite ground set is finite. -/
theorem finite_brokenCircuitComplex [M.Finite] : (brokenCircuitComplex M).faces.Finite :=
  (finite_matroidComplex (M := M)).subset brokenCircuitComplex_le

/-- The broken circuit complex of a matroid with loops is empty. -/
theorem brokenCircuitComplex_eq_bot (h : ¬ M.Loopless) :
    brokenCircuitComplex M = ⊥ :=
  eq_bot_iff.2 fun _ hσ => (h hσ.2.loopless).elim

/-- **The broken circuit complex of a finite matroid of rank `d + 1` is pure of dimension `d`.** -/
theorem isPure_brokenCircuitComplex [M.Finite] {d : ℕ} (hd : M.eRank = d + 1) :
    (brokenCircuitComplex M).IsPure d := by
  refine isPure_iff.2 fun σ hσ => ?_
  obtain ⟨B, hB, hB', hσB⟩ := hσ.2.exists_isBase_superset
  have hcard : B.encard = ((d + 1 : ℕ) : ℕ∞) := by
    rw [hB.encard_eq_eRank, hd, Nat.cast_add, Nat.cast_one]
  have hfin : B.Finite := Set.finite_of_encard_eq_coe hcard
  have hc : hfin.toFinset.card = d + 1 := by
    rw [hfin.encard_eq_coe_toFinset_card] at hcard
    exact_mod_cast hcard
  refine ⟨hfin.toFinset, ⟨Finset.card_pos.1 (by rw [hc]; exact Nat.succ_pos d), ?_⟩, ?_, hc⟩
  · rwa [hfin.coe_toFinset]
  · rwa [← Finset.coe_subset, hfin.coe_toFinset]

theorem exists_isPure_brokenCircuitComplex [M.Finite] :
    ∃ d, (brokenCircuitComplex M).IsPure d := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (M.eRank_ne_top_iff.2 inferInstance)
  cases n with
  | zero =>
    have h : brokenCircuitComplex M = ⊥ := eq_bot_iff.2
      ((brokenCircuitComplex_le (M := M)).trans (matroidComplex_eq_bot_iff.2 hn.symm).le)
    exact ⟨0, h ▸ isPure_bot 0⟩
  | succ d => exact ⟨d, isPure_brokenCircuitComplex (by simpa using hn.symm)⟩

/-- **The broken circuit complex of a matroid without loops is a cone.** The apex is the least
element. -/
theorem isCone_brokenCircuitComplex [M.Loopless] {x : α} (hx : IsLeast M.E x) :
    IsCone (brokenCircuitComplex M) x := by
  refine ⟨⟨Finset.singleton_nonempty x, ?_⟩, fun σ hσ => ⟨Finset.insert_nonempty x σ, ?_⟩⟩
  · have := (isNBC_empty_iff.2 ‹M.Loopless›).insert_isLeast hx
    rwa [Finset.coe_singleton, ← insert_empty_eq]
  · rw [Finset.coe_insert]
    exact hσ.2.insert_isLeast hx

/-- **The broken circuit complex of a nonempty finite matroid without loops is contractible.** -/
theorem contractibleSpace_brokenCircuitComplex [M.Finite] [M.Loopless] (hE : M.E.Nonempty) :
    ContractibleSpace (Nerve.Poly (brokenCircuitComplex M)) := by
  obtain ⟨x, hx⟩ := M.ground_finite.exists_minimal hE
  have hx' : IsLeast M.E x := ⟨hx.1, fun y hy => (le_total x y).elim id fun h' => hx.2 hy h'⟩
  exact Nerve.contractibleSpace_poly_top_of_isCone (isCone_brokenCircuitComplex hx')

/-! ### Deletion, link and shellability -/

/-- The deletion of the greatest element is the broken circuit complex of `M ＼ {e}`. -/
theorem deletion_brokenCircuitComplex {e : α} (he : e ∈ upperBounds M.E)
    (hl : M.IsNonloop e) :
    deletion (brokenCircuitComplex M) {e} = brokenCircuitComplex (M ＼ {e}) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_brokenCircuitComplex, mem_brokenCircuitComplex, isNBC_delete_iff he hl,
    and_assoc, Finset.singleton_subset_iff, Finset.mem_coe]

/-- The link of the greatest element is the broken circuit complex of `M ／ {e}`. -/
theorem link_brokenCircuitComplex {e : α} (he : e ∈ upperBounds M.E)
    (hl : M.IsNonloop e) :
    link (brokenCircuitComplex M) {e} = brokenCircuitComplex (M ／ {e}) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, mem_brokenCircuitComplex, mem_brokenCircuitComplex,
    isNBC_contract_iff he hl, Finset.disjoint_singleton_right, Finset.mem_coe, Finset.coe_union,
    Finset.coe_singleton, Set.union_singleton, and_comm (a := IsNBC M _)]
  exact and_congr_right fun h => and_congr_right fun _ => and_iff_right (h.mono
    Finset.subset_union_left)

/-- **The broken circuit complex of a finite matroid is vertex-decomposable** (J. S. Provan and
L. J. Billera). -/
theorem isVertexDecomposable_brokenCircuitComplex (M : Matroid α) [hM : M.Finite] :
    IsVertexDecomposable (brokenCircuitComplex M) := by
  generalize hn : M.E.ncard = n
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hl : M.Loopless
    swap
    · exact brokenCircuitComplex_eq_bot hl ▸ .bot
    rcases M.E.eq_empty_or_nonempty with hE | hE
    · suffices brokenCircuitComplex M = ⊥ from this ▸ .bot
      refine eq_bot_iff.2 fun σ hσ => ?_
      obtain ⟨e, he⟩ := hσ.1
      have := hσ.2.subset_ground (Finset.mem_coe.2 he)
      rw [hE] at this
      exact this.elim
    · obtain ⟨e, he⟩ := M.ground_finite.exists_maximal hE
      have he' : e ∈ upperBounds M.E := fun y hy => (le_total y e).elim id fun h' => he.2 hy h'
      have hnl : M.IsNonloop e := M.isNonloop_of_loopless he.1
      have hlt : (M.E \ {e}).ncard < n := hn ▸ Set.ncard_sdiff_singleton_lt_of_mem he.1
        M.ground_finite
      have hdel : IsVertexDecomposable (deletion (brokenCircuitComplex M) {e}) := by
        rw [deletion_brokenCircuitComplex he' hnl]
        exact ih _ hlt _ rfl
      by_cases hv : ({e} : Finset α) ∈ brokenCircuitComplex M
      · refine .of_link_deletion (v := e) exists_isPure_brokenCircuitComplex hv ?_ hdel
        rw [link_brokenCircuitComplex he' hnl]
        exact ih _ hlt _ rfl
      · convert hdel using 1
        refine SetLike.ext fun σ => ?_
        rw [mem_deletion, Finset.singleton_subset_iff]
        refine ⟨fun h => ⟨h, fun h' => hv ?_⟩, fun h => h.1⟩
        exact ⟨Finset.singleton_nonempty e, h.2.subset
          (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 h'))⟩

/-- **The broken circuit complex of a finite matroid of rank `d + 1` is shellable**
(J. S. Provan). -/
theorem isShellable_brokenCircuitComplex [M.Finite] {d : ℕ} (hd : M.eRank = d + 1) :
    (brokenCircuitComplex M).IsShellable d :=
  (isVertexDecomposable_brokenCircuitComplex M).isShellable (isPure_brokenCircuitComplex hd)

/-- The reduced Euler characteristic of the broken circuit complex of a nonempty finite matroid is
zero. -/
theorem reducedEulerChar_brokenCircuitComplex [M.Finite] [M.Loopless] (hE : M.E.Nonempty) :
    (brokenCircuitComplex M).reducedEulerChar = 0 := by
  obtain ⟨x, hx⟩ := M.ground_finite.exists_minimal hE
  have hx' : IsLeast M.E x := ⟨hx.1, fun y hy => (le_total x y).elim id fun h' => hx.2 hy h'⟩
  exact (isCone_brokenCircuitComplex hx').reducedEulerChar_eq_zero finite_brokenCircuitComplex

end TopComb
