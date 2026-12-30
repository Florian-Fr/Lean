module

public import TopComb.AlphaPersistence.Vertices

/-!
# Linear bounds for persistent Betti numbers of Alpha complexes

The Alpha assertion in the abstract of arXiv:2409.05241, with the same
packing constant as the Čech bound. In degree zero the number of sites
already bounds the dimension.
-/

@[expose] public section

noncomputable section

open TopComb.SetChain TopComb.PersistentCech TopComb.HomologyInference
open Module Finsupp
open scoped Classical

namespace TopComb.AlphaPersistence

variable {α : Type} [LinearOrder α] (k : Type) [Field k]
  {K L M : PreAbstractSimplicialComplex α}

theorem compose (f : K ≤ L) (g : L ≤ M) (p : ℕ) :
    (inclusion k g p).comp (inclusion k f p) = inclusion k (f.trans g) p := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := homClass_surjective (R := k) (S := augFaces K) p x
  simp only [inclusion, LinearMap.comp_apply, RedHom.simplicialMap_homClass]
  congr 1
  exact Subtype.ext (chainMap_id k _)

/-- A rank comparison for a commuting square with an injective map at the target. -/
theorem compare [Finite α] {N : PreAbstractSimplicialComplex α}
    (f : K ≤ L) (g : M ≤ N) (a : K ≤ M) (b : L ≤ N) (p : ℕ)
    (hb : Function.Injective (inclusion k b p)) :
    persistentBetti k f p ≤ persistentBetti k g p := by
  unfold persistentBetti
  rw [(Submodule.equivMapOfInjective _ hb (LinearMap.range (inclusion k f p))).finrank_eq,
    ← LinearMap.range_comp, compose, ← compose k a g]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- Degree zero needs at most one generator per vertex. -/
theorem zeroth [Finite α] (f : K ≤ L) :
    persistentBetti k f 0 ≤ Nat.card α := by
  have hle : cycles k (augFaces K) 0 ≤
      supported k k (Set.range (fun a : α => ({a} : Finset α))) := by
    intro z hz
    rw [mem_supported]
    intro s hs
    exact Finset.card_eq_one.mp ((supp_iff k).mp hz.1 s (mem_support_iff.mp hs)).2 |>.imp
      fun _ he => he.symm
  refine (LinearMap.finrank_range_le _).trans
    ((Submodule.finrank_map_le (boundaries k (augFaces K) 0).mkQ _).trans
      ((Submodule.finrank_mono hle).trans ?_))
  rw [finrank_eq_nat_card_basis ⟨supportedEquivFinsupp _⟩, Nat.card_coe_set_eq]
  exact (Set.ncard_range_of_injective (f := fun a : α => ({a} : Finset α))
    (fun _ _ h => Finset.singleton_injective h)).le

variable {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) {s t : ℝ}

/-- Rank of the reduced homology map of the closed Alpha filtration. -/
def alphaBetti (s t : ℝ) (h : s ≤ t) (p : ℕ) : ℕ :=
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  persistentBetti k (monotone_alphaFiltration
    (Subtype.val : S → EuclideanSpace ℝ (Fin d)) h) p

theorem alphaBetti_le_cech (ht : 0 ≤ t) (h : s ≤ t) (m : ℕ) :
    alphaBetti k S s t h (m+1) ≤ cechBetti k S s t h (m+1) := by
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  exact compare k _ _ (alpha_le S s) (alpha_le S t) _ (alpha_injective k S ht m)

/-- The Alpha bound with the packing constant for any two distinct nonnegative scales. -/
theorem alphaBetti_le (hs : 0 ≤ s) (h : s < t) (p : ℕ) :
    alphaBetti k S s t h.le p ≤ 2 ^ capacity d (t - s) (2 * t) * S.card := by
  cases p with
  | zero =>
    let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
    refine (zeroth k (monotone_alphaFiltration
      (Subtype.val : S → EuclideanSpace ℝ (Fin d)) h.le)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  | succ m =>
    exact (alphaBetti_le_cech k S (hs.trans h.le) h.le m).trans (cechBetti_le k S hs h _)

/-- The assertion of Theorem 6 for Alpha complexes, uniformly in degree and field. -/
theorem linear_bound_alpha (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (k : Type) [Field k] (S : Finset (EuclideanSpace ℝ (Fin d))) (p : ℕ),
      alphaBetti k S 1 (1 + ε) (le_add_of_nonneg_right hε.le) p ≤ C * S.card :=
  ⟨_, fun k _ S p => alphaBetti_le k S zero_le_one (lt_add_of_pos_right _ hε) p⟩

end TopComb.AlphaPersistence
