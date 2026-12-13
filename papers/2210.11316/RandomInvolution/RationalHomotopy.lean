module

public import RandomInvolution.Consequences
public import TopComb.Homotopy.RationalHurewicz

@[expose] public section

/-!
# Theorem 9 (2) and Theorem 1 (3) for a fixed graph

The deterministic part of the proof of Theorem 9 (2) of arXiv:2210.11316 and of Theorem 1 (3),
for a fixed finite graph `G`. In the paper, Theorem 9 (2) follows from Theorem 9 (1), Theorem 17
at every `d' ≤ d − 1` (which gives `H_i(Z̃; ℚ) = 0` for `i ≤ 2d − 2`) and the rational Hurewicz
theorem. The rational Hurewicz theorem in a range is proved in the library
(`TopComb.isAddTorsion_homotopyGroup_of_subsingleton_rat_homology`); "`π_k ⊗ ℚ = 0`" is stated as
`IsAddTorsion` of the homotopy group written additively (equivalent by
`TauCeti.isAddTorsion_iff_subsingleton_rat_tensorProduct`).

* `ztilde_isAddTorsion_homotopyGroup_of_rat_homology`: if `|Z̃(G)|` is simply connected and
  `H_i(|Z̃(G)|; ℚ) = 0` for `1 ≤ i ≤ N`, then `π_k(|Z̃(G)|)` is torsion for `1 ≤ k ≤ N`;
* `theorem_9_2_of_isNConnected`: if `|Z̃(G)|` is `d`-connected, `d ≥ 1`, and
  `H_i(|Z̃(G)|; ℚ) = 0` for `d + 1 ≤ i ≤ 2d − 2`, then `π_k(|Z̃(G)|) ⊗ ℚ = 0` for
  `d + 1 ≤ k ≤ 2d − 2` (Theorem 9 (2));
* `theorem_1_3_of_isNConnected`: under the same hypotheses `π_k(|Z(G)|) ⊗ ℚ = 0` for
  `d + 1 ≤ k ≤ 2d − 2`, at every basepoint (Theorem 1 (3)).

The probabilistic input, Theorem 17 (rational homology vanishing with overwhelming probability),
is not part of this file.
-/

noncomputable section
open TopComb TopologicalSpace TauCeti CategoryTheory
open scoped Topology

namespace RandomInvolution

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- **Rational Hurewicz for `|Z̃(G)|`.** If `|Z̃(G)|` is simply connected and its rational
homology vanishes in degrees `1, …, N`, then its homotopy groups `π_k`, `1 ≤ k ≤ N`, are torsion
groups: `π_k ⊗ ℚ = 0`. -/
theorem ztilde_isAddTorsion_homotopyGroup_of_rat_homology [SimplyConnectedSpace (Ztilde G)]
    {N : ℕ} (hH : ∀ i, 1 ≤ i → i ≤ N →
      Subsingleton (((singularChains ℚ).obj (TopCat.of (Ztilde G))).homology i))
    (k : ℕ) (hk : k + 1 ≤ N) (x : Ztilde G) :
    IsAddTorsion (Additive (π_ (k + 1) (Ztilde G) x)) :=
  isAddTorsion_homotopyGroup_of_subsingleton_rat_homology
    (fun i hi => hH (i + 1) (by omega) hi) x k hk

/-- The rational homology of a `d`-connected space vanishes in degrees `1, …, d`. -/
theorem subsingleton_rat_homology_of_isNConnected {X : Type} [TopologicalSpace X] {d : ℕ}
    (h : IsNConnected d X) (x : X) {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    Subsingleton (((singularChains ℚ).obj (TopCat.of X)).homology i) := by
  have hz := isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := TopCat.of X)
    (n := d + 1) (x := x) (fun k hk => h.subsingleton_homotopyGroup (by omega) x) ℚ
    (m := i) (by omega) (by omega)
  rw [singularHomologyFunctor_obj_obj] at hz
  exact ModuleCat.isZero_iff_subsingleton.1 hz

/-- **Theorem 9 (2)** of arXiv:2210.11316, deterministic step: if `|Z̃(G)|` is `d`-connected,
`d ≥ 1` (Theorem 9 (1)), and `H_i(|Z̃(G)|; ℚ) = 0` for `d + 1 ≤ i ≤ 2d − 2` (Theorem 17 at
`d' ≤ d − 1`), then `π_k(|Z̃(G)|) ⊗ ℚ = 0` for `d + 1 ≤ k ≤ 2d − 2`, at every basepoint. The
degree is written `k + 1`; the statement holds for every `1 ≤ k + 1 ≤ 2d − 2` (for `k + 1 ≤ d` the
group is trivial). -/
theorem theorem_9_2_of_isNConnected {d : ℕ} (hd : 1 ≤ d) (h : IsNConnected d (Ztilde G))
    (hH : ∀ i, d + 1 ≤ i → i ≤ 2 * d - 2 →
      Subsingleton (((singularChains ℚ).obj (TopCat.of (Ztilde G))).homology i))
    {k : ℕ} (hk : k + 1 ≤ 2 * d - 2) (x : Ztilde G) :
    IsAddTorsion (Additive (π_ (k + 1) (Ztilde G) x)) := by
  have : SimplyConnectedSpace (Ztilde G) := isNConnected_one_iff_simplyConnectedSpace.1 (h.mono hd)
  refine ztilde_isAddTorsion_homotopyGroup_of_rat_homology G (N := 2 * d - 2)
    (fun i hi1 hi2 => ?_) k hk x
  rcases le_or_gt i d with hid | hid
  · exact subsingleton_rat_homology_of_isNConnected h x hi1 hid
  · exact hH i hid hi2

/-- **Theorem 1 (3)** of arXiv:2210.11316, deterministic step: if `|Z̃(G)|` is `d`-connected,
`d ≥ 1`, and `H_i(|Z̃(G)|; ℚ) = 0` for `d + 1 ≤ i ≤ 2d − 2`, then `π_k(|Z(G)|) ⊗ ℚ = 0` for
`d + 1 ≤ k ≤ 2d − 2`, at every basepoint, through the double cover `|Z̃(G)| → |Z(G)|`. The degree
is written `k + 1`; the statement holds for every `2 ≤ k + 1 ≤ 2d − 2`. -/
theorem theorem_1_3_of_isNConnected [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (h : IsNConnected d (Ztilde G))
    (hH : ∀ i, d + 1 ≤ i → i ≤ 2 * d - 2 →
      Subsingleton (((singularChains ℚ).obj (TopCat.of (Ztilde G))).homology i))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ 2 * d - 2) (y : Zpoints G) :
    IsAddTorsion (Additive (π_ (k + 1) (Zpoints G) y)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, rfl⟩ := proj_surjective G y
  obtain ⟨e⟩ := homotopyGroup_Z_equiv G j x
  exact IsAddTorsion.of_surjective (f := e.toAdditive.toAddMonoidHom) e.toAdditive.surjective
    (theorem_9_2_of_isNConnected G hd h hH hk2 x)

end RandomInvolution
