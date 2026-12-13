module

public import TopComb.Nerve.Functorial
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve

/-!
# Čech complexes of good ball covers

Let `M` be a pseudometric space and `r > 0`, and suppose that the open balls of radius `r` form a
good cover of `M`: every nonempty finite intersection of them is contractible. The Čech complex
`Č(M; r)` (PaperLib's `cechComplex (Set.univ : Set M) r hr`) is the nerve of this cover, so
Hatcher's homotopy nerve theorem gives `M ≃ₕ |Č(M; r)|`
(`TopComb.Nerve.nonempty_homotopyEquiv_cechComplex`). If the balls of radius `r'` with
`r ≤ r'` form a good cover too, the inclusion `|Č(M; r)| → |Č(M; r')|` is a homotopy equivalence
by the functorial nerve lemma (`TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex`).
This is Corollary 2.4 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride), once the
balls below the convexity radius are known to form good covers.

## Main results

* `TopComb.Nerve.IsGoodBallCover`: the nonempty finite intersections of open balls of radius `r`
  are contractible.
* `TopComb.Nerve.nonempty_homotopyEquiv_cechComplex`: `M ≃ₕ |Č(M; r)|` for a good ball cover.
* `TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex`: the inclusion
  `|Č(M; r)| → |Č(M; r')|` is a homotopy equivalence for good ball covers and `r ≤ r'`.
-/

@[expose] public section

noncomputable section

open Set Metric AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.Nerve

variable {M : Type u} [PseudoMetricSpace M]

/-- The open balls of radius `r` in `M` form a *good cover*: every nonempty intersection of
finitely many of them is contractible. -/
def IsGoodBallCover (M : Type u) [PseudoMetricSpace M] (r : ℝ) : Prop :=
  ∀ σ : Finset M, σ.Nonempty → (⋂ x ∈ σ, ball x r).Nonempty →
    ContractibleSpace ↥(⋂ x ∈ σ, ball x r)

/-- The goodness hypothesis of the nerve theorems for the ball cover indexed by `Set.univ`. -/
theorem IsGoodBallCover.univ {r : ℝ} (h : IsGoodBallCover M r) :
    ∀ σ : Finset (Set.univ : Set M), σ.Nonempty →
      (⋂ x ∈ σ, ball (x : M) r).Nonempty → ContractibleSpace ↥(⋂ x ∈ σ, ball (x : M) r) := by
  classical
  intro σ hσ hne
  have heq : (⋂ x ∈ σ, ball (x : M) r) = ⋂ y ∈ σ.image Subtype.val, ball y r := by
    ext z
    simp only [mem_iInter, Finset.mem_image]
    constructor
    · rintro h y ⟨x, hx, rfl⟩
      exact h x hx
    · intro h x hx
      exact h x ⟨x, hx, rfl⟩
  rw [heq] at hne ⊢
  exact h _ (hσ.image _) hne

/-- If two complexes equal `K'` and `L'` with `K' ≤ L'`, and the inclusion of realizations
`|K'| → |L'|` is a homotopy equivalence, then so is `|K| → |L|`. -/
theorem exists_homotopyEquiv_realizationMap_of_eq {ι : Type*}
    {K L K' L' : AbstractSimplicialComplex ι} (hK : K = K') (hL : L = L') (h : K ≤ L)
    (h' : K' ≤ L')
    (e : ∃ e : K'.Realization ≃ₕ L'.Realization, ⇑e = realizationMap h') :
    ∃ e : K.Realization ≃ₕ L.Realization, ⇑e = realizationMap h := by
  subst hK hL
  exact e

/-- **The Čech complex of a good ball cover** (arXiv:2309.16648, Corollary 2.4, first part, given
the good cover): if the open balls of radius `r > 0` form a good cover of `M`, then `M` is
homotopy equivalent to the realization of the Čech complex `Č(M; r)`. -/
theorem nonempty_homotopyEquiv_cechComplex {r : ℝ} (hr : 0 < r) (h : IsGoodBallCover M r) :
    Nonempty (M ≃ₕ (cechComplex (Set.univ : Set M) r hr).Realization) := by
  have hcover : ⋃ x : (Set.univ : Set M), ball (x : M) r = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ⟨⟨z, trivial⟩, mem_ball_self hr⟩
  rw [cechComplex_eq_nerve]
  exact nerveHomotopyEquiv_of_pseudoMetric _ (fun _ ↦ isOpen_ball) _ hcover h.univ

/-- **Inclusions of Čech complexes of good ball covers** (arXiv:2309.16648, Corollary 2.4, second
part, given the good covers): if `0 < r ≤ r'` and the open balls of radius `r` and those of
radius `r'` form good covers of `M`, then the inclusion `|Č(M; r)| → |Č(M; r')|` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_realizationMap_cechComplex {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hrr' : r ≤ r') (h : IsGoodBallCover M r) (h' : IsGoodBallCover M r') :
    ∃ e : (cechComplex (Set.univ : Set M) r hr).Realization ≃ₕ
        (cechComplex (Set.univ : Set M) r' hr').Realization,
      ⇑e = realizationMap (cechComplex_mono _ hr hr' hrr') := by
  have hcover : ⋃ x : (Set.univ : Set M), ball (x : M) r = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ⟨⟨z, trivial⟩, mem_ball_self hr⟩
  have hsub : ∀ x : (Set.univ : Set M), ball (x : M) r ⊆ ball (x : M) r' :=
    fun _ ↦ ball_subset_ball hrr'
  exact exists_homotopyEquiv_realizationMap_of_eq (cechComplex_eq_nerve _ r hr)
    (cechComplex_eq_nerve _ r' hr') _ _
    (exists_homotopyEquiv_realizationMap_nerve (fun _ ↦ isOpen_ball) (fun _ ↦ isOpen_ball)
      _ _ hcover h.univ h'.univ hsub)

end TopComb.Nerve
