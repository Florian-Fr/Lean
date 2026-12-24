module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import TopComb.Evasive.Decomposable
public import TopComb.Nerve.Wedge
public import PaperLib.Order.Interval.ShellablePoset

/-!
# The complex of the independent sets of a matroid

Let `M` be a matroid. The nonempty finite independent sets of `M` are the faces of a simplicial
complex `matroidComplex M`, whose vertices are the elements of the ground set that are not loops.

* `TopComb.link_matroidComplex`, `TopComb.deletion_matroidComplex`: the link of a vertex `e` is the
  complex of the contraction `M ／ {e}`, and the deletion of any element `e` that of `M ＼ {e}`.
* `TopComb.isPure_matroidComplex`: if `M` has rank `d + 1`, the complex is pure of dimension `d`.
* `TopComb.isVertexDecomposable_matroidComplex`, `TopComb.isShellable_matroidComplex`: **the complex
  of a finite matroid is vertex-decomposable**, and therefore shellable.
* `TopComb.exists_homotopyEquiv_sphereBouquet_matroidComplex`: **the complex of a finite matroid of
  rank `d + 1` is homotopy equivalent to a wedge of spheres of dimension `d`.**

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 9.11, p. 134.
* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, Section 7.3.
* J. S. Provan, L. J. Billera, *Decompositions of simplicial complexes related to diameters of
  convex polyhedra*, Math. Oper. Res. 5 (1980), 576–594.
-/

@[expose] public section

open PreAbstractSimplicialComplex Matroid
open scoped ContinuousMap

namespace TopComb

variable {α : Type*} (M : Matroid α)

/-- **The complex of a matroid**: its faces are the nonempty finite independent sets. -/
def matroidComplex : PreAbstractSimplicialComplex α where
  faces := {σ | σ.Nonempty ∧ M.Indep σ}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.subset (Finset.coe_subset.2 hτσ)⟩⟩

variable {M}

theorem mem_matroidComplex {σ : Finset α} :
    σ ∈ matroidComplex M ↔ σ.Nonempty ∧ M.Indep (σ : Set α) := Iff.rfl

/-- The vertices of the complex are the elements that are not loops. -/
theorem singleton_mem_matroidComplex {e : α} :
    ({e} : Finset α) ∈ matroidComplex M ↔ M.IsNonloop e := by
  rw [mem_matroidComplex, Finset.coe_singleton, indep_singleton]
  exact and_iff_right (Finset.singleton_nonempty e)

/-- The complex of a matroid with a finite ground set is finite. -/
theorem finite_matroidComplex [M.Finite] : (matroidComplex M).faces.Finite :=
  (M.ground_finite.finite_subsets.preimage Finset.coe_injective.injOn).subset
    fun _ hσ => hσ.2.subset_ground

/-- The complex has no vertices if and only if the matroid has rank `0`. -/
theorem matroidComplex_eq_bot_iff : matroidComplex M = ⊥ ↔ M.eRank = 0 := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := M.exists_isBase
    rw [← hB.encard_eq_eRank, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro e he
    have : ({e} : Finset α) ∈ matroidComplex M :=
      singleton_mem_matroidComplex.2 (hB.indep.isNonloop_of_mem he)
    exact (h ▸ this : ({e} : Finset α) ∈ (⊥ : PreAbstractSimplicialComplex α))
  · refine fun h => eq_bot_iff.2 fun σ hσ => (hσ.1.ne_empty ?_).elim
    have := hσ.2.encard_le_eRank
    rw [h, nonpos_iff_eq_zero, Set.encard_eq_zero, Finset.coe_eq_empty] at this
    exact this

/-- **Purity.** If the rank of the matroid is `d + 1`, every independent set is contained in one
with `d + 1` elements. -/
theorem isPure_matroidComplex {d : ℕ} (hd : M.eRank = d + 1) : (matroidComplex M).IsPure d := by
  refine isPure_iff.2 fun σ hσ => ?_
  obtain ⟨B, hB, hσB⟩ := hσ.2.exists_isBase_superset
  have hcard : B.encard = ((d + 1 : ℕ) : ℕ∞) := by
    rw [hB.encard_eq_eRank, hd, Nat.cast_add, Nat.cast_one]
  have hfin : B.Finite := Set.finite_of_encard_eq_coe hcard
  refine ⟨hfin.toFinset, ⟨hσ.1.mono (Finset.coe_subset.1 (by simpa using hσB)), by
    simpa using hB.indep⟩, by simpa [← Finset.coe_subset] using hσB, ?_⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hcard
  exact_mod_cast hcard

/-- Every matroid of finite rank has a pure complex. -/
theorem exists_isPure_matroidComplex [M.RankFinite] : ∃ d, (matroidComplex M).IsPure d := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (M.eRank_ne_top_iff.2 ‹_›)
  cases n with
  | zero => exact ⟨0, matroidComplex_eq_bot_iff.2 hn.symm ▸ isPure_bot 0⟩
  | succ d => exact ⟨d, isPure_matroidComplex (by simpa using hn.symm)⟩

/-- The deletion of `e` is the complex of the matroid `M ＼ {e}`. -/
theorem deletion_matroidComplex (e : α) :
    deletion (matroidComplex M) {e} = matroidComplex (M ＼ {e}) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_matroidComplex, mem_matroidComplex, deleteElem_indep_iff, and_assoc,
    Finset.singleton_subset_iff, Finset.mem_coe]

/-- The link of a vertex `e` is the complex of the matroid `M ／ {e}`. -/
theorem link_matroidComplex [DecidableEq α] {e : α} (he : M.IsNonloop e) :
    link (matroidComplex M) {e} = matroidComplex (M ／ {e}) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, mem_matroidComplex, mem_matroidComplex, he.contractElem_indep_iff,
    Finset.disjoint_singleton_right, Finset.mem_coe, Finset.coe_union, Finset.coe_singleton,
    Set.union_singleton]
  exact and_congr_right fun h => and_congr_right fun _ => and_iff_right (h.mono
    Finset.subset_union_left)

/-- **The complex of a finite matroid is vertex-decomposable** (J. S. Provan and L. J. Billera). -/
theorem isVertexDecomposable_matroidComplex (M : Matroid α) [hM : M.Finite] :
    IsVertexDecomposable (matroidComplex M) := by
  classical
  generalize hn : M.E.ncard = n
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases h : ∃ e, M.IsNonloop e
    · obtain ⟨e, he⟩ := h
      have hlt : (M.E \ {e}).ncard < n := hn ▸ Set.ncard_sdiff_singleton_lt_of_mem he.mem_ground
        M.ground_finite
      refine .of_link_deletion (v := e) exists_isPure_matroidComplex
        (singleton_mem_matroidComplex.2 he) ?_ ?_
      · rw [link_matroidComplex he]
        exact ih _ hlt _ rfl
      · rw [deletion_matroidComplex]
        exact ih _ hlt _ rfl
    · suffices matroidComplex M = ⊥ from this ▸ .bot
      refine eq_bot_iff.2 fun σ hσ => ?_
      obtain ⟨e, he⟩ := hσ.1
      exact (h ⟨e, hσ.2.isNonloop_of_mem (Finset.mem_coe.2 he)⟩).elim

/-- **The complex of a finite matroid of rank `d + 1` is shellable.** -/
theorem isShellable_matroidComplex [M.Finite] {d : ℕ} (hd : M.eRank = d + 1) :
    (matroidComplex M).IsShellable d :=
  (isVertexDecomposable_matroidComplex M).isShellable (isPure_matroidComplex hd)

/-! ### The homotopy type -/

/-- A shellable complex of dimension `d` with at least one vertex is homotopy equivalent to a wedge
of spheres of dimension `d`. Here the vertices need not be all points of the ambient type. -/
theorem IsShellable.exists_homotopyEquiv_sphereBouquet_poly {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsShellable d) (hne : K ≠ ⊥) :
    ∃ k : ℕ, Nonempty (Nerve.Poly K ≃ₕ TopCat.sphereBouquet k d) := by
  classical
  have hv : Nonempty {a : ι // ({a} : Finset ι) ∈ K} := by
    by_contra h
    refine hne (eq_bot_iff.2 fun σ hσ => ?_)
    obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hσ).1
    exact (h ⟨a, (K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 ha)
      (Finset.singleton_nonempty a)⟩).elim
  have hK' : (PreCx.toCx K).IsShellable d := by
    rw [AbstractSimplicialComplex.isShellable_def]
    refine (isShellable_map_iff (Function.Embedding.subtype
      fun a : ι => ({a} : Finset ι) ∈ K).injective).1 ?_
    rwa [PreCx.toCx_map]
  obtain ⟨k, -, ⟨e⟩⟩ :=
    PaperLib.AbstractSimplicialComplex.IsShellable.exists_realizationHomotopyEquivSphereBouquet hK'
  exact ⟨k, ⟨(PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex ι)
    (PreAbstractSimplicialComplex.le_top K)).symm.toHomotopyEquiv.trans e⟩⟩

/-- **The complex of a finite matroid of rank `d + 1` is homotopy equivalent to a wedge of spheres
of dimension `d`.** The wedge may have no spheres; then it is a point. -/
theorem exists_homotopyEquiv_sphereBouquet_matroidComplex [M.Finite] {d : ℕ}
    (hd : M.eRank = d + 1) :
    ∃ k : ℕ, Nonempty (Nerve.Poly (matroidComplex M) ≃ₕ TopCat.sphereBouquet k d) :=
  IsShellable.exists_homotopyEquiv_sphereBouquet_poly (isShellable_matroidComplex hd) fun h => by
    rw [matroidComplex_eq_bot_iff, hd] at h
    exact absurd h (by simp)

end TopComb
