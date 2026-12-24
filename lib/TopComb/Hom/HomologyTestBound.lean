module

public import TopComb.Connectivity.Bridge
public import TopComb.Homology.DisconnectedIntersection
public import TopComb.Index.HomTestGraphs

@[expose] public section

/-!
# The bound of the homology test for graph colourings

Let `T` be a Stiefel–Whitney test graph and `G` a finite graph. If `Hom(T, G)` is nonempty and its
reduced mod-2 homology vanishes in all degrees `i ≤ d`, then `χ(G) ≥ d + 1 + χ(T)`
(`HomComplex.IsStiefelWhitneyTestGraph.add_le_chromaticNumber_of_isZero`). The bound that the test
gives is `d + 1 + χ(T)` for the largest such `d ≥ -1`. The number `n = d + 1` is used here.

* `HomologyVanishesBelow X n`: the space `X` is nonempty and `H̃_i(X; 𝔽₂) = 0` for all `i < n`.
* `HomComplex.homologyTestBound T G`: the supremum in `ℕ∞` of the numbers `n + χ(T)` for which
  `HomologyVanishesBelow (Hom(T, G)) n` holds.
* `HomComplex.homologyTestBound_eq`: if there is a largest such `n`, the bound is `n + χ(T)`.
  Otherwise either `Hom(T, G)` is empty, and the bound is `0`
  (`HomComplex.homologyTestBound_of_isEmpty`), or all groups `H̃_i(Hom(T, G); 𝔽₂)` vanish, and the
  bound is `⊤` (`HomComplex.homologyTestBound_eq_top`). `HomComplex.homologyTestBound_cases` says
  that there is no other case.
* `HomComplex.IsStiefelWhitneyTestGraph.homologyTestBound_le`: for a test graph `T` the bound is at
  most `χ(G)`. In particular it is finite, so that for nonempty `Hom(T, G)` there is a largest `n`
  (`HomComplex.IsStiefelWhitneyTestGraph.exists_homologyTestBound_eq`).
* `HomComplex.homologyTestBound_congr`: the bound depends only on the homotopy type of `Hom(T, G)`.

For `n = 0` the condition is that `X` is nonempty, and for `n = 1` that `X` is path-connected.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 19.18, p. 340, and
  Section 19.3.4, pp. 341–346.
-/

noncomputable section

namespace TopComb

open CategoryTheory CategoryTheory.Limits TauCeti

/-! ### Vanishing of the reduced homology below a degree -/

section Vanishing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The space `X` is nonempty and its reduced homology with coefficients in `𝔽₂` vanishes in all
degrees `i < n`. -/
def HomologyVanishesBelow (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  Nonempty X ∧ ∀ i < n, IsZero ((reducedSingularHomologyFunctor Height.R i).obj (TopCat.of X))

/-- The condition for `n = 0` is that the space is nonempty. -/
theorem homologyVanishesBelow_zero_iff : HomologyVanishesBelow X 0 ↔ Nonempty X :=
  and_iff_left fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- The condition for `n + 1` is the condition for `n` and the vanishing in degree `n`. -/
theorem homologyVanishesBelow_succ_iff : HomologyVanishesBelow X (n + 1) ↔
    HomologyVanishesBelow X n ∧
      IsZero ((reducedSingularHomologyFunctor Height.R n).obj (TopCat.of X)) :=
  ⟨fun h => ⟨⟨h.1, fun i hi => h.2 i (by omega)⟩, h.2 n (Nat.lt_succ_self n)⟩,
    fun h => ⟨h.1.1, fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h.1.2 i)
      fun e => e ▸ h.2⟩⟩

/-- The condition for `n = 1` is that the space is path-connected. -/
theorem homologyVanishesBelow_one_iff : HomologyVanishesBelow X 1 ↔ PathConnectedSpace X := by
  rw [homologyVanishesBelow_succ_iff, homologyVanishesBelow_zero_iff]
  refine ⟨fun ⟨_, h⟩ => (isZero_reducedHomology_zero_iff Height.F).mp h, fun h => ?_⟩
  have : Nonempty X := h.nonempty
  exact ⟨this, (isZero_reducedHomology_zero_iff Height.F).mpr h⟩

/-- The condition for `n` implies the condition for all smaller numbers. -/
theorem HomologyVanishesBelow.mono {m : ℕ} (h : HomologyVanishesBelow X n) (hm : m ≤ n) :
    HomologyVanishesBelow X m := ⟨h.1, fun i hi => h.2 i (hi.trans_le hm)⟩

/-- Homotopy equivalent spaces satisfy the same conditions. -/
theorem HomologyVanishesBelow.of_homotopyEquiv (h : HomologyVanishesBelow X n)
    (e : ContinuousMap.HomotopyEquiv X Y) : HomologyVanishesBelow Y n :=
  ⟨h.1.map e.toFun, fun i hi => (h.2 i hi).of_iso (e.reducedSingularHomologyIso _ i).symm⟩

/-- An `(n - 1)`-connected space satisfies the condition for `n`. -/
theorem homologyVanishesBelow_of_connGE (h : ConnGE X ((n : ℤ) - 1)) :
    HomologyVanishesBelow X n := by
  refine ⟨h.nonempty (by omega), fun i hi => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  cases i with
  | zero =>
    have : PathConnectedSpace X := h.pathConnectedSpace (by omega)
    exact isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of X)
  | succ i =>
    have h' : TopologicalSpace.IsNConnected (i + 1 + m) X :=
      isConnBelow_succ_iff_isNConnected'.mp (connGE_sub_one_iff.mp h)
    exact (h'.isZero_singularHomology Height.F (by omega) (by omega)).of_iso
      ((reducedSingularHomologySuccIso _ i).app _)

/-- The space `X` is empty, or there is a largest `n` with `HomologyVanishesBelow X n`, or this
condition holds for all `n`. -/
theorem homologyVanishesBelow_cases (X : Type) [TopologicalSpace X] :
    IsEmpty X ∨ (∃ n, HomologyVanishesBelow X n ∧
      ¬ IsZero ((reducedSingularHomologyFunctor Height.R n).obj (TopCat.of X))) ∨
      ∀ n, HomologyVanishesBelow X n := by
  rcases isEmpty_or_nonempty X with h | h
  · exact Or.inl h
  refine Or.inr (or_iff_not_imp_left.mpr fun hn n => ?_)
  push Not at hn
  induction n with
  | zero => exact homologyVanishesBelow_zero_iff.mpr h
  | succ n ih => exact homologyVanishesBelow_succ_iff.mpr ⟨ih, hn n ih⟩

end Vanishing

namespace HomComplex

variable {V W W' : Type} [Fintype W] [Fintype W'] {T : SimpleGraph V} {G : SimpleGraph W}
  {G' : SimpleGraph W'} {n : ℕ}

/-! ### The bound -/

/-- **The bound of the homology test** with the test graph `T` for the graph `G`: the supremum of
the numbers `n + χ(T)` such that `Hom(T, G)` is nonempty and `H̃_i(Hom(T, G); 𝔽₂) = 0` for all
`i < n`. With `d = n - 1` these are the numbers `d + 1 + χ(T)` such that the test applies for `d`.
If `Hom(T, G)` is empty, the test does not apply, and the value is `0`. -/
def homologyTestBound (T : SimpleGraph V) (G : SimpleGraph W) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : HomologyVanishesBelow (HomSp T.Adj G.Adj) n), (n + T.chromaticNumber : ℕ∞)

/-- If the test applies for `n`, the bound is at least `n + χ(T)`. -/
theorem le_homologyTestBound (h : HomologyVanishesBelow (HomSp T.Adj G.Adj) n) :
    n + T.chromaticNumber ≤ homologyTestBound T G :=
  le_iSup₂_of_le n h le_rfl

/-- **The value of the bound**: if `H̃_i(Hom(T, G); 𝔽₂)` vanishes for `i < n` and not for `i = n`,
then the bound is `n + χ(T)`. For `d = n - 1` this is `d + 1 + χ(T)` for the largest `d` such that
the reduced homology vanishes in all degrees `i ≤ d`. -/
theorem homologyTestBound_eq (h : HomologyVanishesBelow (HomSp T.Adj G.Adj) n)
    (h' : ¬ IsZero ((reducedSingularHomologyFunctor Height.R n).obj
      (TopCat.of (HomSp T.Adj G.Adj)))) :
    homologyTestBound T G = n + T.chromaticNumber := by
  refine le_antisymm (iSup₂_le fun m hm => ?_) (le_homologyTestBound h)
  gcongr
  by_contra! hlt
  exact h' (hm.2 n hlt)

/-- The homology test gives no information if there is no homomorphism `T → G`. -/
theorem homologyTestBound_of_isEmpty (h : IsEmpty (HomSp T.Adj G.Adj)) :
    homologyTestBound T G = 0 :=
  le_antisymm (iSup₂_le fun _ hm => (h.false hm.1.some).elim) bot_le

/-- If all reduced homology groups of `Hom(T, G)` vanish, the bound is infinite. For test graphs `T`
this does not happen, see `IsStiefelWhitneyTestGraph.exists_homologyTestBound_eq`. -/
theorem homologyTestBound_eq_top (h : ∀ n, HomologyVanishesBelow (HomSp T.Adj G.Adj) n) :
    homologyTestBound T G = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun m => ?_
  exact le_self_add.trans (le_homologyTestBound (h m))

/-- **The three cases for the bound.** Either `Hom(T, G)` is empty and the bound is `0`, or there is
a largest `n` such that the test applies and the bound is `n + χ(T)`, or the test applies for all
`n` and the bound is infinite. -/
theorem homologyTestBound_cases (T : SimpleGraph V) (G : SimpleGraph W) :
    (IsEmpty (HomSp T.Adj G.Adj) ∧ homologyTestBound T G = 0) ∨
      (∃ n, HomologyVanishesBelow (HomSp T.Adj G.Adj) n ∧
        ¬ IsZero ((reducedSingularHomologyFunctor Height.R n).obj
          (TopCat.of (HomSp T.Adj G.Adj))) ∧
        homologyTestBound T G = n + T.chromaticNumber) ∨
      ((∀ n, HomologyVanishesBelow (HomSp T.Adj G.Adj) n) ∧ homologyTestBound T G = ⊤) := by
  rcases homologyVanishesBelow_cases (HomSp T.Adj G.Adj) with h | ⟨n, h, h'⟩ | h
  · exact Or.inl ⟨h, homologyTestBound_of_isEmpty h⟩
  · exact Or.inr (Or.inl ⟨n, h, h', homologyTestBound_eq h h'⟩)
  · exact Or.inr (Or.inr ⟨h, homologyTestBound_eq_top h⟩)

/-- The bound depends only on the homotopy type of the space `Hom(T, G)`. -/
theorem homologyTestBound_congr
    (e : ContinuousMap.HomotopyEquiv (HomSp T.Adj G.Adj) (HomSp T.Adj G'.Adj)) :
    homologyTestBound T G = homologyTestBound T G' :=
  iSup_congr fun _ => iSup_congr_Prop
    ⟨fun h => h.of_homotopyEquiv e, fun h => h.of_homotopyEquiv e.symm⟩ fun _ => rfl

/-! ### Test graphs -/

/-- **The bound of the homology test is a lower bound for the chromatic number.** -/
theorem IsStiefelWhitneyTestGraph.homologyTestBound_le {γ : RelInvolution T.Adj} [γ.FlipsEdge]
    (hT : IsStiefelWhitneyTestGraph γ) (G : SimpleGraph W) :
    homologyTestBound T G ≤ G.chromaticNumber :=
  iSup₂_le fun _ h => hT.add_le_chromaticNumber_of_isZero h.1 h.2

/-- **For a test graph there is a largest degree.** If `T` is a Stiefel–Whitney test graph, `G` is
finite and `Hom(T, G)` is nonempty, then there is a largest `n` such that `H̃_i(Hom(T, G); 𝔽₂) = 0`
for all `i < n`, and the bound is `n + χ(T)`. -/
theorem IsStiefelWhitneyTestGraph.exists_homologyTestBound_eq {γ : RelInvolution T.Adj}
    [γ.FlipsEdge] (hT : IsStiefelWhitneyTestGraph γ) (G : SimpleGraph W)
    (hne : Nonempty (HomSp T.Adj G.Adj)) :
    ∃ n, HomologyVanishesBelow (HomSp T.Adj G.Adj) n ∧
      ¬ IsZero ((reducedSingularHomologyFunctor Height.R n).obj
        (TopCat.of (HomSp T.Adj G.Adj))) ∧
      homologyTestBound T G = n + T.chromaticNumber := by
  rcases homologyTestBound_cases T G with h | h | h
  · exact (h.1.false hne.some).elim
  · exact h
  · have := hT.homologyTestBound_le G
    rw [h.2, top_le_iff] at this
    exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩ this).elim

/-- If the homology test with a test graph applies for `n` and `n + χ(T) = χ(G)`, then the bound is
`χ(G)`, and the homology in degree `n` does not vanish. -/
theorem IsStiefelWhitneyTestGraph.homologyTestBound_eq_chromaticNumber {γ : RelInvolution T.Adj}
    [γ.FlipsEdge] (hT : IsStiefelWhitneyTestGraph γ)
    (h : HomologyVanishesBelow (HomSp T.Adj G.Adj) n)
    (hn : n + T.chromaticNumber = G.chromaticNumber) :
    homologyTestBound T G = G.chromaticNumber ∧
      ¬ IsZero ((reducedSingularHomologyFunctor Height.R n).obj
        (TopCat.of (HomSp T.Adj G.Adj))) := by
  refine ⟨le_antisymm (hT.homologyTestBound_le G) (hn ▸ le_homologyTestBound h), fun hz => ?_⟩
  have h1 := (le_homologyTestBound (homologyVanishesBelow_succ_iff.mpr ⟨h, hz⟩)).trans
    (hT.homologyTestBound_le G)
  rw [← hn] at h1
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hT.1
  rw [← hc] at h1
  norm_cast at h1
  omega

/-- If `Hom(T, G)` is nonempty and not path-connected, then the bound is `χ(T)`. -/
theorem homologyTestBound_of_not_pathConnectedSpace (hne : Nonempty (HomSp T.Adj G.Adj))
    (h : ¬ PathConnectedSpace (HomSp T.Adj G.Adj)) :
    homologyTestBound T G = T.chromaticNumber := by
  have h0 := homologyVanishesBelow_zero_iff.mpr hne
  rw [homologyTestBound_eq h0 fun hz => h
    (homologyVanishesBelow_one_iff.mp (homologyVanishesBelow_succ_iff.mpr ⟨h0, hz⟩)),
    Nat.cast_zero, zero_add]

/-- If `Hom(T, G)` is path-connected and `H̃₁(Hom(T, G); 𝔽₂) ≠ 0`, then the bound is
`1 + χ(T)`. -/
theorem homologyTestBound_of_pathConnectedSpace (h : PathConnectedSpace (HomSp T.Adj G.Adj))
    (h' : ¬ IsZero ((reducedSingularHomologyFunctor Height.R 1).obj
      (TopCat.of (HomSp T.Adj G.Adj)))) :
    homologyTestBound T G = 1 + T.chromaticNumber := by
  rw [homologyTestBound_eq (homologyVanishesBelow_one_iff.mpr h) h', Nat.cast_one]

end HomComplex

end TopComb
