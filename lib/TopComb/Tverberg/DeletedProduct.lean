module

public import TopComb.Spaces.JoinLift
public import TopComb.Volovikov.Ozaydin
public import TopComb.Combinatorics.Chessboard.SigmaBridge

@[expose] public section

/-!
# Equivariant obstructions for deleted products

The deleted product of the simplex of dimension `(r - 1) * (d + 1)` admits no equivariant
map to `W_r^{⊕d} ∖ {0}` when `r` is a prime power. The deleted square of the `d`-skeleton
of the `(2d + 2)`-simplex admits no equivariant map to `W_2^{⊕(2d)} ∖ {0}`.

These are the obstructions used in Proposition 4.7 and Theorem 3.11 of arXiv:2511.07636.
The deleted-join lift reduces the first to Özaydin's theorem. For the second, the symmetric
chessboard complex is shellable and hence sufficiently connected for Volovikov's theorem.
-/

noncomputable section

open Finset
open scoped ContinuousMap

namespace TopComb

/-- The prime-power deleted-product obstruction in Proposition 4.7 of arXiv:2511.07636. -/
theorem not_exists_srMap_PiSet_Wne_of_isPrimePow {r : ℕ} (hpp : IsPrimePow r) (d : ℕ) :
    ¬ ∃ g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct
        (PiSet r ((r - 1) * (d + 1)) (fun _ => (r - 1) * (d + 1))) (Wne r d) g := by
  rintro ⟨g, hg⟩
  obtain ⟨L, hL⟩ := exists_srMap_Sigma_of_Pi hpp.one_lt.le hg
  have hJ : J r ((r - 1) * (d + 1)) ⊆
      SigmaSet r ((r - 1) * (d + 1)) (fun _ => (r - 1) * (d + 1)) := by
    intro z hz
    refine ⟨hz, 1, fun i => ?_⟩
    simp only [suppCard_apply]
    exact (card_le_univ _).trans (by simp)
  exact not_exists_srMap_of_isPrimePow r d hpp (exists_srMap_SW_iff.2 ⟨L, hL.mono hJ subset_rfl⟩)

/-- Proposition 4.7 of arXiv:2511.07636 in the constant-skeleton deleted-product notation. -/
theorem not_exists_srMap_X_Wne_of_isPrimePow {r : ℕ} (hpp : IsPrimePow r) (d : ℕ) :
    ¬ ∃ g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct
        (X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1))) (Wne r d) g := by
  simpa only [X_eq_PiSet] using not_exists_srMap_PiSet_Wne_of_isPrimePow hpp d

/-- The van Kampen–Flores deleted-product obstruction used in Theorem 3.11 of
arXiv:2511.07636. -/
theorem not_exists_srMap_PiSet_Wne_vanKampenFlores (d : ℕ) :
    ¬ ∃ g : (Fin 2 → Fin (2 * d + 3) → ℝ) → Fin 2 → Fin (2 * d) → ℝ,
      IsSrMap tupAct tupAct (PiSet 2 (2 * d + 2) (fun _ => d)) (Wne 2 (2 * d)) g := by
  rintro ⟨g, hg⟩
  obtain ⟨L, hL⟩ := exists_srMap_Sigma_of_Pi (by decide) hg
  have hsh : (sigmaCx 2 (2 * d + 2) (fun _ => d)).IsShellable (2 * d + 1) := by
    have h := isShellable_sigmaCx (N := 2 * d + 2) (fun _ : Fin 2 => d)
      (fun _ _ => by omega) (by simp; omega)
    convert h using 1
    simp
    omega
  have hconn : TopologicalSpace.IsNConnected ((2 - 1) * (2 * d + 1) - 1)
      (sigmaCx 2 (2 * d + 2) (fun _ => d)).Realization := by
    simpa using isNConnected_of_isShellable (k := 2 * d)
      (sigmaCx 2 (2 * d + 2) (fun _ => d)) hsh
  apply not_isNConnected_of_map_Wne Nat.prime_two.isPrimePow
    (Volovikov.not_equivariant_of_isNConnected 2 (2 * d + 1))
    (g := fun x : (sigmaCx 2 (2 * d + 2) (fun _ => d)).Realization => L (sigmaToSet x))
    (hL.continuousOn.comp_continuous continuous_sigmaToSet sigmaToSet_mem)
    (fun x => hL.mapsTo (sigmaToSet_mem x)) (fun π x => ?_) hconn
  rw [sigmaToSet_smul]
  exact hL.equivariant π (sigmaToSet_mem x)

/-- The deleted-square form of the van Kampen–Flores obstruction used in Theorem 3.11 of
arXiv:2511.07636. -/
theorem not_exists_srMap_X_Wne_vanKampenFlores (d : ℕ) :
    ¬ ∃ g : (Fin 2 → Fin (2 * d + 3) → ℝ) → Fin 2 → Fin (2 * d) → ℝ,
      IsSrMap tupAct tupAct (X 2 (2 * d + 2) d) (Wne 2 (2 * d)) g := by
  simpa only [X_eq_PiSet] using not_exists_srMap_PiSet_Wne_vanKampenFlores d

private theorem exists_srMap_of_continuousMap_X {r N k d : ℕ}
    (g : C(X r N k, Fin r → Fin d → ℝ)) (hgW : ∀ x, g x ∈ Wne r d)
    (hge : ∀ (π : Equiv.Perm (Fin r)) (x : X r N k),
      g ⟨tupAct π x.1, tupAct_mem_X π x.2⟩ = tupAct π (g x)) :
    ∃ f, IsSrMap tupAct tupAct (X r N k) (Wne r d) f := by
  classical
  let f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ :=
    fun x => if hx : x ∈ X r N k then g ⟨x, hx⟩ else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    simpa [f, Set.domRestrict_def] using g.continuous
  · intro x hx
    simpa [f, hx] using hgW ⟨x, hx⟩
  · intro π x hx
    simpa [f, hx, tupAct_mem_X π hx] using hge π ⟨x, hx⟩

/-- The continuous subtype formulation of Proposition 4.7 of arXiv:2511.07636. -/
theorem not_exists_continuousMap_X_Wne_of_isPrimePow {r : ℕ} (hpp : IsPrimePow r) (d : ℕ) :
    ¬ ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)),
        Fin r → Fin d → ℝ),
      (∀ x, g x ∈ Wne r d) ∧
      ∀ (π : Equiv.Perm (Fin r))
        (x : X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1))),
        g ⟨tupAct π x.1, tupAct_mem_X π x.2⟩ = tupAct π (g x) := by
  rintro ⟨g, hgW, hge⟩
  exact not_exists_srMap_X_Wne_of_isPrimePow hpp d
    (exists_srMap_of_continuousMap_X g hgW hge)

/-- The continuous subtype formulation of the deleted-product obstruction for Theorem 3.11
of arXiv:2511.07636. -/
theorem not_exists_continuousMap_X_Wne_vanKampenFlores (d : ℕ) :
    ¬ ∃ g : C(X 2 (2 * d + 2) d, Fin 2 → Fin (2 * d) → ℝ),
      (∀ x, g x ∈ Wne 2 (2 * d)) ∧
      ∀ (π : Equiv.Perm (Fin 2)) (x : X 2 (2 * d + 2) d),
        g ⟨tupAct π x.1, tupAct_mem_X π x.2⟩ = tupAct π (g x) := by
  rintro ⟨g, hgW, hge⟩
  exact not_exists_srMap_X_Wne_vanKampenFlores d
    (exists_srMap_of_continuousMap_X g hgW hge)

end TopComb

end
