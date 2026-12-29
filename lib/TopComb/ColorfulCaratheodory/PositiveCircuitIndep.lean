module

public import TopComb.ColorfulCaratheodory.OrientedMatroidTheorems
public import TopComb.Convex.VeryColorfulCaratheodory

/-!
# A positive circuit of an oriented matroid that is independent in a matroid

Let `O` be an oriented matroid and `N` a matroid on the same finite set, with rank function `ρ` and
`rk O < rk N`. The colorful Carathéodory theorem of Holmsen says: if every set `A` with
`ρ(Aᶜ) < rk O` contains a positive circuit of `O`, then some positive circuit of `O` is independent
in `N`.

* `OrientedMatroid.IsPosCircuit`: the positive circuits of an oriented matroid, as sets.
* `OrientedMatroid.exists_isPosCircuit_indep`: the theorem of Holmsen in the form above. The
  library theorem `OrientedMatroid.exists_indep_containsPosCircuit` has an arbitrary bound `d` for
  the rank of `O` and a matroid on a subset.
* `exists_mem_convexHull_range_of_forall_lt`: the strong colorful Carathéodory theorem for `d + 1`
  sets of points in `ℝ^d`, which generalizes the theorem of Bárány.

## References

* A. F. Holmsen, *A combinatorial version of the colorful Carathéodory theorem*, arXiv:1305.3960.
-/

@[expose] public section

namespace TopComb

namespace OrientedMatroid

variable {E : Type*} {O : OrientedMatroid E} {U C : Set E}

/-- A set `C` is a positive circuit of `O` if it is the support of a signed circuit without negative
elements. -/
def IsPosCircuit (O : OrientedMatroid E) (C : Set E) : Prop :=
  ∃ X ∈ O.circuits, (∀ e, 0 ≤ X e) ∧ Function.support X = C

/-- A set contains a positive circuit in the sense of `ContainsPosCircuit` if and only if a positive
circuit is a subset of it. -/
theorem containsPosCircuit_iff_exists_isPosCircuit :
    O.ContainsPosCircuit U ↔ ∃ C ⊆ U, O.IsPosCircuit C :=
  ⟨fun ⟨X, hX, h0, h⟩ => ⟨Function.support X, fun e he => h e he, X, hX, h0, rfl⟩,
    fun ⟨_, hC, X, hX, h0, h⟩ => ⟨X, hX, h0, fun _ he => hC (h ▸ he)⟩⟩

/-- A positive circuit is a circuit of the underlying matroid. -/
theorem IsPosCircuit.isCircuit [Finite E] (h : O.IsPosCircuit C) : O.toMatroid.IsCircuit C := by
  obtain ⟨X, hX, -, rfl⟩ := h
  exact isCircuit_toMatroid_iff.2 ⟨X, hX, rfl⟩

/-- **The colorful Carathéodory theorem of Holmsen** (Theorem 1.3 of A. F. Holmsen, *A combinatorial
version of the colorful Carathéodory theorem*, arXiv:1305.3960). Let `O` be an oriented matroid and
`N` a matroid on the same ground set such that the rank of `O` is less than the rank of `N`. If
every set `A` whose complement has rank less than the rank of `O` in `N` contains a positive circuit
of `O`, then some positive circuit of `O` is independent in `N`. -/
theorem exists_isPosCircuit_indep [Finite E] (O : OrientedMatroid E) (N : Matroid E)
    (hN : N.E = Set.univ) (hr : O.toMatroid.eRank < N.eRank)
    (h : ∀ A : Set E, N.eRk Aᶜ < O.toMatroid.eRank → ∃ C ⊆ A, O.IsPosCircuit C) :
    ∃ C, O.IsPosCircuit C ∧ N.Indep C := by
  rw [← coe_rank] at hr h
  obtain ⟨I, hI, hC⟩ := exists_indep_containsPosCircuit (O := O) le_rfl N
    (Order.add_one_le_of_lt hr) fun U _ hU => containsPosCircuit_iff_exists_isPosCircuit.2
      (h U (by rwa [hN, ← Set.compl_eq_univ_sdiff] at hU))
  obtain ⟨C, hCI, hC⟩ := containsPosCircuit_iff_exists_isPosCircuit.1 hC
  exact ⟨C, hC, hI.subset hCI⟩

end OrientedMatroid

/-- **The strong colorful Carathéodory theorem** (Theorem 1.2 of arXiv:1305.3960; J. L. Arocha,
I. Bárány, J. Bracho, R. Fabila and L. Montejano, 2009; A. F. Holmsen, J. Pach and H. Tverberg,
2008). Let `P 0, …, P d` be nonempty sets of points in `ℝ^d`. If `x` is in the convex hull of
`P i ∪ P j` for all `i < j`, then there are points `p i ∈ P i` such that `x` is in the convex hull
of the `p i`. -/
theorem exists_mem_convexHull_range_of_forall_lt {d : ℕ}
    (P : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))) (hne : ∀ i, (P i).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (h : ∀ i j, i < j → x ∈ convexHull ℝ (P i ∪ P j)) :
    ∃ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, p i ∈ P i) ∧ x ∈ convexHull ℝ (Set.range p) :=
  exists_mem_convexHull_range_of_pairwise (by simp) P hne fun i j hij =>
    hij.lt_or_gt.elim (h i j) fun hji => Set.union_comm (P j) (P i) ▸ h j i hji

end TopComb
