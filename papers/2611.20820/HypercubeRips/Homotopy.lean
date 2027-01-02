module

public import HypercubeRips.PuncturedBalls
public import HypercubeRips.UniformBounds
public import TopComb.Leray.CollapsibleHomotopy

@[expose] public section

/-!
# The homotopy dimension

The statements of arXiv:2611.20820 on finite CW complexes that are homotopy equivalent to the
complexes of the paper. They follow from the upper bounds for the theta-number and the theorem of
Wegner that a `d`-collapsible complex, `d ≥ 1`, is homotopy equivalent to a CW complex of dimension
at most `d - 1`; it is proved in `TopComb.Leray.CollapsibleHomotopy` with an acyclic matching whose
critical faces have at most `d` elements.

* `HypercubeRips.HasHomotopyDimLE`: the realization of a complex is homotopy equivalent to a finite
  CW complex of dimension at most `d`.
* `HypercubeRips.lemma_2_7`: the bound `θ(X) - 1` for a complex `X`.
* `HypercubeRips.theorem_1_2_homotopy`: independence complexes of graphs.
* `HypercubeRips.theorem_4_3_homotopy`, `HypercubeRips.theorem_4_6_homotopy`,
  `HypercubeRips.theorem_1_3_i`: Vietoris–Rips complexes for `r ≤ 2` or `n ≤ r + 2`.
* `HypercubeRips.theorem_5_3_homotopy`, `HypercubeRips.theorem_5_7_homotopy`,
  `HypercubeRips.theorem_6_2_a_homotopy`: the bounds `2^(r+1) - 1`, `2^(r+1) - 5` for `r ≥ 2`, and
  `κ(n, r) - 1`.

The theorems with the suffix `_of_hypothesisS` assume Hypothesis `(S_r)`; the theorems without the
suffix do not. The bound by `κ(n, r)` does not depend on the hypothesis.
-/

open Finset TopComb TopComb.Leray Topology HypercubeRips.Point
open scoped ContinuousMap

namespace HypercubeRips

universe u

/-- The realization of the complex `S` is homotopy equivalent to a finite CW complex of dimension at
most `d`, that is, without cells of dimension more than `d`. -/
def HasHomotopyDimLE {α : Type u} (S : Set (Finset α)) (hS : IsLowerSet S) (d : ℕ) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (Set.univ : Set W)),
    RelCWComplex.Finite (Set.univ : Set W) ∧ Nonempty (Nerve.Poly (toComplex S hS) ≃ₕ W) ∧
      ∀ m, d < m → IsEmpty (RelCWComplex.cell (Set.univ : Set W) m)

/-- **Lemma 2.7 of arXiv:2611.20820**, the homotopy type: if `θ(X) ≤ d` and `d ≥ 1`, then the
realization of `X` is homotopy equivalent to a finite CW complex of dimension at most `d - 1`. -/
theorem lemma_2_7 {α : Type u} [DecidableEq α] {S : Set (Finset α)} (hS : IsLowerSet S)
    (h0 : ∅ ∈ S) {d : ℕ} (hd : 1 ≤ d) (h : thetaNumber S ≤ d) : HasHomotopyDimLE S hS (d - 1) := by
  have h1 : IsCollapsible d (SetChain.augFaces (toComplex S hS)) := by
    have h2 : SetChain.augFaces (toComplex S hS) = S := by
      ext σ
      refine ⟨fun h => h.elim (fun h => h ▸ h0) fun h => h.2, fun h => ?_⟩
      exact σ.eq_empty_or_nonempty.imp id fun hne => ⟨hne, h⟩
    rw [h2]
    exact (thetaNumber_le_iff.1 h).isCollapsible hS
  obtain ⟨W, i1, i2, i3, h2, h3, h4⟩ := h1.exists_cwComplex_homotopyEquiv hd
  exact ⟨W, i1, i2, i3, h2, h3, fun m hm => h4 m (by omega)⟩

/-- **Theorem 1.2 of arXiv:2611.20820**, the homotopy type: if `G` has an edge, there is a number
`d ≥ 1` with `d = min {d'(Ind G), cochord(G)}`, and `Ind(G)` is homotopy equivalent to a finite CW
complex of dimension at most `d - 1`. -/
theorem theorem_1_2_homotopy {V : Type u} [Finite V] (G : SimpleGraph V) (hG : G ≠ ⊥) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℕ∞) = min (lewNumber (independentFaces G)) (cochordalCoverNumber G) ∧
      HasHomotopyDimLE (independentFaces G) (isLowerSet_independentFaces G) (d - 1) := by
  classical
  obtain ⟨o⟩ := exists_linearOrder V
  have h1 := theorem_1_2 ℚ G
  obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
    by_contra h
    push Not at h
    exact hG (by ext a b; simp [h a b])
  have h2 : (1 : ℕ∞) ≤ inducedMatchingNumber G :=
    (le_inducedMatchingNumber_iff (m := 1)).2 ⟨fun _ => a, fun _ => b, fun _ => hab,
      fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have h3 : lewNumber (independentFaces G) ≤ (Nat.card V : ℕ) := lewNumber_le_of_card_le
    fun σ _ => by
      have := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card]
      exact card_le_univ σ
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1
    (((min_le_left _ (cochordalCoverNumber G)).trans h3).trans_lt (ENat.natCast_lt_top _)).ne
  have h4 := h1.2.2.2
  rw [← hd] at h4
  have h5 : 1 ≤ d := by
    exact_mod_cast h2.trans (h1.1.trans (h1.2.1.trans (h1.2.2.1.trans h4)))
  exact ⟨d, h5, hd, lemma_2_7 _ (empty_mem_independentFaces G) h5 h4⟩

variable {n r : ℕ}

/-- A bound `θ(VR(I_n; r)) ≤ d` gives a bound for the homotopy dimension of `VR(Y; r)` for all sets
`Y` of points. -/
theorem hasHomotopyDimLE_rips {d : ℕ} (hd : 1 ≤ d) (h : thetaNumber (cubeRips n r) ≤ d)
    (Y : Finset (Point n)) : HasHomotopyDimLE (rips Y r) (isLowerSet_rips Y r) (d - 1) :=
  lemma_2_7 _ (empty_mem_rips Y r) hd ((thetaNumber_rips_mono (subset_univ Y)).trans h)

/-- **Theorem 4.3 of arXiv:2611.20820**, the homotopy type: `VR(Y; 2)` is homotopy equivalent to a
finite CW complex of dimension at most `3`, for every set `Y` of points. -/
theorem theorem_4_3_homotopy (Y : Finset (Point n)) :
    HasHomotopyDimLE (rips Y 2) (isLowerSet_rips Y 2) 3 :=
  hasHomotopyDimLE_rips (by norm_num) (theorem_4_3_le univ) Y

/-- **Theorem 4.6 of arXiv:2611.20820**, the homotopy type: `VR(I_{r+2}; r)` is homotopy equivalent
to a finite CW complex of dimension at most `2^r - 1`. -/
theorem theorem_4_6_homotopy (r : ℕ) :
    HasHomotopyDimLE (cubeRips (r + 2) r) (isLowerSet_rips univ r) (2 ^ r - 1) :=
  hasHomotopyDimLE_rips Nat.one_le_two_pow (by exact_mod_cast (theorem_4_6 ℚ r).2.2.2.2.le) univ

/-- **Theorem 1.3 (i) of arXiv:2611.20820** (Theorem 6.2 (b)): let `n > r ≥ 1` and `r ≤ 2` or
`n ≤ r + 2`. For every set `Y` of points the complex `VR(Y; r)` is homotopy equivalent to a finite
CW complex of dimension at most `2^r - 1`. -/
theorem theorem_1_3_i (hr : 1 ≤ r) (h : r < n) (hc : r ≤ 2 ∨ n ≤ r + 2) (Y : Finset (Point n)) :
    HasHomotopyDimLE (rips Y r) (isLowerSet_rips Y r) (2 ^ r - 1) :=
  hasHomotopyDimLE_rips Nat.one_le_two_pow
    (by exact_mod_cast (theorem_1_1 ℚ h (by omega)).2.2.2.le) Y

/-- **Theorem 5.3 of arXiv:2611.20820**, the homotopy type, under Hypothesis `(S_r)`: for `n > r`
and every set `Y` of points `VR(Y; r)` is homotopy equivalent to a finite CW complex of dimension at
most `2^(r+1) - 1`. -/
theorem theorem_5_3_homotopy_of_hypothesisS (h : r < n) (hS : HypothesisS r)
    (Y : Finset (Point n)) :
    HasHomotopyDimLE (rips Y r) (isLowerSet_rips Y r) (2 ^ (r + 1) - 1) :=
  have h1 := theorem_5_3_of_hypothesisS ℚ h hS
  hasHomotopyDimLE_rips Nat.one_le_two_pow (by exact_mod_cast h1.2.2.2.1.trans h1.2.2.2.2) Y

/-- **Theorem 5.3 of arXiv:2611.20820**, the homotopy type, with `(S_r)` proved. -/
theorem theorem_5_3_homotopy (h : r < n) (Y : Finset (Point n)) :
    HasHomotopyDimLE (rips Y r) (isLowerSet_rips Y r) (2 ^ (r + 1) - 1) :=
  theorem_5_3_homotopy_of_hypothesisS h (hypothesisS r) Y

/-- **Theorem 5.7 and Theorem 1.4 (b) of arXiv:2611.20820**, the homotopy type, under Hypothesis
`(S_r)`: for `n > r ≥ 2` and every set `Y` of points `VR(Y; r)` is homotopy equivalent to a finite
CW complex of dimension at most `2^(r+1) - 5`. -/
theorem theorem_5_7_homotopy_of_hypothesisS (hr : 2 ≤ r) (h : r < n) (hS : HypothesisS r)
    (Y : Finset (Point n)) :
    HasHomotopyDimLE (rips Y r) (isLowerSet_rips Y r) (2 ^ (r + 1) - 5) := by
  have h8 : 8 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r + 1)
  exact hasHomotopyDimLE_rips (d := 2 ^ (r + 1) - 4) (by omega)
    (theorem_5_7_of_hypothesisS ℚ hr h hS Y).2.2.2 Y

/-- **Theorem 5.7 and Theorem 1.4 (b) of arXiv:2611.20820**, the homotopy type, with `(S_r)` proved.
-/
theorem theorem_5_7_homotopy (hr : 2 ≤ r) (h : r < n) (Y : Finset (Point n)) :
    HasHomotopyDimLE (rips Y r) (isLowerSet_rips Y r) (2 ^ (r + 1) - 5) :=
  theorem_5_7_homotopy_of_hypothesisS hr h (hypothesisS r) Y

/-- **Theorem 6.2 (a) of arXiv:2611.20820**, the homotopy type: for every set `Y` of points
`VR(Y; r)` is homotopy equivalent to a finite CW complex of dimension at most `κ(n, r) - 1`.
-/
theorem theorem_6_2_a_homotopy (n r : ℕ) (Y : Finset (Point n)) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℕ∞) = kappa (cubeRips n r) ∧
      HasHomotopyDimLE (rips Y r) (isLowerSet_rips Y r) (d - 1) := by
  have h1 : kappa (cubeRips n r) ≤ (Fintype.card (Point n) : ℕ) :=
    kappa_le_iff.2 fun σ _ => card_le_univ σ
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (h1.trans_lt (ENat.natCast_lt_top _)).ne
  have h2 := kappa_le_iff.1 hd.ge {fun _ => false}
    (singleton_mem_rips.2 (mem_univ (fun _ => false)))
  rw [card_singleton] at h2
  have h3 := corollary_5_8_a n r
  exact ⟨d, h2, hd, hasHomotopyDimLE_rips h2 (hd ▸ h3.2.1.trans h3.2.2) Y⟩

end HypercubeRips
