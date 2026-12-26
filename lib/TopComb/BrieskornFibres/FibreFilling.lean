module

public import TopComb.BrieskornFibres.BoundaryCohomology
public import TopComb.BrieskornFibres.FibrePairing
public import TopComb.BrieskornFibres.RelativeClasses
public import TopComb.InvolutionInvariant.IntegralClasses

@[expose] public section

/-!
# The index of a Brieskorn fibre

Let `V` be the compact fibre of `x_u³ + x_v^{6j - 1} + ∑ zⱼ²` in `m + 2` variables, `m` odd, and let
`W_a = ∂V` be the Brieskorn manifold.

`TopComb.BrieskornFibres.exists_fundamentalClass_fibre`: there are a fundamental class `w` of
`(V, ∂V)` and an orientation of `W_a` such that `∂w` is the image of `[W_a]` and the index of the
form `(x, y) ↦ ⟨x ⌣ y, w⟩` on `H^{m+1}(V, ∂V; ℝ)` is `8j`.
-/

noncomputable section

open Set Function Topology ContinuousMap Module TauCeti CategoryTheory
open TopComb.FramedManifolds TopComb.Brieskorn

open scoped Manifold ContDiff

namespace TopComb.BrieskornFibres

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)] {n : ℕ}

/-- **Brieskorn manifolds are not empty** if there are at least two variables. -/
theorem nonempty_brieskorn (hι : 2 ≤ Fintype.card ι) : Nonempty (Brieskorn a) := by
  obtain ⟨k, l, hkl⟩ := Fintype.exists_pair_of_one_lt_card hι
  let x : EuclideanSpace ℂ {j // j ≠ k} := EuclideanSpace.single ⟨l, hkl.symm⟩ 1
  have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℂ {j // j ≠ k}) 1 := by
    simp [x]
  obtain ⟨z⟩ := (orbitHomeomorph (fun i => Nat.pos_of_ne_zero (ha i).ne) k).symm ⟨x, hx⟩
  exact ⟨z⟩

variable [hn : Fact (2 * Fintype.card ι = n + 3)] {u v : ι} {m q : ℕ} [NeZero q]

/-- **The boundary has no real cohomology in the middle degrees.** -/
theorem bijective_toAbs_boundary {k : ι} (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j)) {i : ℕ}
    (hi : 0 < i) (hin : i + 1 < n) :
    Bijective (toAbs (k := ℝ) ((𝓡∂ (n + 1)).boundary (Fibre a)) (i + 1)) := by
  have h (i : ℕ) (hi : 0 < i) (hin : i < n) :
      Subsingleton (AbsH ℝ ((𝓡∂ (n + 1)).boundary (Fibre a)) i) := by
    have := subsingleton_absH_brieskorn hk hi hin
    exact (bijective_absPull_homeomorph (k := ℝ) (X := Brieskorn a)
      (boundaryDiffeomorph (a := a) (n := n)).toHomeomorph i).1.subsingleton
  have h₁ := h i hi (by omega)
  have h₂ := h (i + 1) (by omega) hin
  exact ⟨injective_toAbs _ rfl, fun x =>
    (absPull_val_eq_zero_iff _ _ x).1 (Subsingleton.elim _ _)⟩

/-- **The index of the fibre.** There are a fundamental class `w` of `(V, ∂V)` and an orientation of
the Brieskorn manifold with `∂w = i_*[W_a]` such that the index of `V` is `8j`. -/
theorem exists_fundamentalClass_fibre (hm : Fintype.card ι = m + 2) (hmo : Odd m)
    (huv : u ≠ v) (hu : a u = 3) (hv : a v = q) {j : ℕ} (hq : q + 1 = 6 * j)
    (h₂ : ∀ j, j ≠ u → j ≠ v → a j = 2) (h : (m + 1) + (m + 1) = n + 1) :
    ∃ (w : PairHomology (Fibre a) ((𝓡∂ (n + 1)).boundary (Fibre a)) (n + 1))
      (o : HomologicalOrientation (Brieskorn a) (EuclideanSpace ℝ (Fin n)) n),
      IsRelFundamentalClass w ∧
      (TopPair.ofSubset (X := TopCat.of (Fibre a))
        ((𝓡∂ (n + 1)).boundary (Fibre a))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl w =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (⟨fun x => ⟨boundaryIncl x, boundaryIncl_mem_boundary x⟩,
              (isSmoothEmbedding_boundaryIncl (n := n)).isEmbedding.continuous.subtype_mk _⟩ :
                C(Brieskorn a, (𝓡∂ (n + 1)).boundary (Fibre a))))
          (o.fundamentalClass (by simp)) ∧
      pairIndex _ h (pairEval w) = 8 * j := by
  have hm₀ := hmo.pos
  have : Nonempty (Brieskorn a) := nonempty_brieskorn (by omega)
  have : SimplyConnectedSpace (Fibre a) := isConnBelow_two_iff_simplyConnectedSpace.1
    ((isConnBelow_fibre (n := n) hm huv h₂).mono (by omega))
  have hb := bijective_toAbs_boundary (n := n) (coprime_left hu hv hq h₂) (i := m) hm₀ (by omega)
  obtain ⟨w, o, hw, hδ⟩ := exists_relFundamentalClass (j := (boundaryIncl : Brieskorn a → Fibre a))
    (isSmoothlyEmbedded_boundaryIncl (n := n)) range_boundaryIncl
    (isSmoothEmbedding_boundaryIncl (n := n)).isEmbedding
  have h₃ := pairIndex_fibre (n := n) hm hmo huv hu hv hq h₂ h hb (pairEval w) fun x hx =>
    hb.1 ((eq_zero_of_forall_pairEval (isSmoothlyEmbedded_boundaryIncl (n := n)) range_boundaryIncl
      hw h (toAbs _ (m + 1) x) hx).trans (map_zero _).symm)
  rcases h₃ with h₃ | h₃
  · exact ⟨w, o, hw, hδ, h₃⟩
  · refine ⟨-w, -o, fun x hx => ?_, ?_, ?_⟩
    · have := (hw x hx).neg
      rwa [map_neg]
    · rw [map_neg, hδ, HomologicalOrientation.fundamentalClass_neg]
      exact (map_neg (ModuleCat.Hom.hom (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map _)) _).symm
    · have h₄ : (pairEval (-w) : PairH ℝ (Fibre a) _ (n + 1) →ₗ[ℝ] ℝ) = -pairEval w :=
        LinearMap.ext fun α => InvolutionInvariant.pairEval_neg w α
      rw [h₄, pairIndex_neg, h₃, neg_neg]

end TopComb.BrieskornFibres
