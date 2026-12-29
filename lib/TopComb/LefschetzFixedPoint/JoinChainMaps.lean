module

public import TopComb.LefschetzFixedPoint.EquivariantChainMaps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# Equivariant chain maps between joins of copies of a group

Let `G` be a finite group. The join `G ∗ ⋯ ∗ G` of `n` copies of the discrete set `G` is the
simplicial complex `TauCeti.indexedJoin (fun _ : Fin n => G)`: its vertices are the pairs `(j, x)`
with `j < n` and `x ∈ G`, and its faces are the nonempty finite sets of vertices with different
first entries. The group acts by `g • (j, x) = (j, g x)`.

* `TopComb.isFreeSimplicialGComplex_indexedJoin`: this action is free.
* `TopComb.not_exists_equivariant_chainMap_join`: if `G ≠ 1`, there is no equivariant chain map from
  the join of `n + 1` copies of `G` to the join of `n` copies of `G` that maps vertices to vertices.

The proof compares two values of a Lefschetz number: the chain map induces a chain map of the cone
over the join of `n` copies, whose Lefschetz number is `1`, and this number is the Lefschetz number
of an equivariant chain map of a free complex, which is divisible by the order of `G`.

## References

* P. C. Pramanik, *A combinatorial Dold theorem with a combinatorial proof*, arXiv:2612.13068.
* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math. 147
  (2002), 671–691.
-/

public section

open Finset Finsupp PreAbstractSimplicialComplex TauCeti
open scoped Pointwise

namespace TopComb

open SetChain

variable {G : Type*} [Group G]

/-- The group `G` acts freely on the join of copies of the discrete set `G`. -/
theorem isFreeSimplicialGComplex_indexedJoin {n : ℕ} [DecidableEq (Σ _ : Fin n, G)] :
    IsFreeSimplicialGComplex G
      (indexedJoin fun _ : Fin n => G).toPreAbstractSimplicialComplex where
  smul_mem g s hs := by
    have hs := mem_indexedJoin_iff.1 hs
    refine mem_indexedJoin_iff.2 ⟨hs.1.smul_finset, ?_⟩
    intro x hx y hy hxy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_smul_finset.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, hy', rfl⟩ := Finset.mem_smul_finset.1 (Finset.mem_coe.1 hy)
    exact congrArg (g • ·) (hs.2 hx' hy' hxy)
  smul_ne g hg s hs h := by
    have hs := mem_indexedJoin_iff.1 hs
    obtain ⟨x, hx⟩ := hs.1
    have hgx : g • x ∈ s := h ▸ Finset.smul_mem_smul_finset hx
    have h' : g • x = x := hs.2 hgx hx rfl
    obtain ⟨j, y⟩ := x
    exact hg (mul_eq_right.1 (eq_of_heq (Sigma.mk.inj h').2))

/-- **The obstruction for joins.** Let `G ≠ 1` be a finite group. There is no equivariant chain map
from the join of `n + 1` copies of `G` to the join of `n` copies of `G` that maps vertices to
vertices. The orders of the vertices, which define the signs of the boundary maps, are arbitrary.
Proposition 3.2 of arXiv:2612.13068, there for the groups `ℤ/p` with `p` prime. -/
theorem not_exists_equivariant_chainMap_join [Finite G] [Nontrivial G] {n : ℕ}
    [LinearOrder (Σ _ : Fin (n + 1), G)] [LinearOrder (Σ _ : Fin n, G)] :
    ¬ ∃ f : ℕ → (Finset (Σ _ : Fin (n + 1), G) →₀ ℤ) →ₗ[ℤ] (Finset (Σ _ : Fin n, G) →₀ ℤ),
      IsSimplicialChainMap (indexedJoin fun _ : Fin (n + 1) => G).toPreAbstractSimplicialComplex
        (indexedJoin fun _ : Fin n => G).toPreAbstractSimplicialComplex f ∧
      (∀ q (g : G) c, supp ℤ (indexedJoin fun _ : Fin (n + 1) => G).faces (q + 1) c →
        f q (smulChain ℤ g c) = smulChain ℤ g (f q c)) ∧
      ∀ x, ∃ y, f 0 (single {x} 1) = single {y} 1 := by
  rintro ⟨f, hf, hfG, hvert⟩
  have hJ : ∀ {m : ℕ} {s : Finset (Σ _ : Fin m, G)}, s ∈ (indexedJoin fun _ : Fin m => G).faces ↔
      s.Nonempty ∧ Set.InjOn Sigma.fst (s : Set (Σ _ : Fin m, G)) := mem_indexedJoin_iff
  have hfin : (indexedJoin fun _ : Fin n => G).faces.Finite := Set.toFinite _
  -- the inclusion of the smaller join
  let i : (Σ _ : Fin n, G) → Σ _ : Fin (n + 1), G := fun x => ⟨x.1.castSucc, x.2⟩
  have hi : Function.Injective i := by
    rintro ⟨j, x⟩ ⟨k, y⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
    exact Sigma.ext (Fin.castSucc_injective n h₁) h₂
  -- the cone over the smaller join with the apex `(n, 1)`
  let v : Σ _ : Fin (n + 1), G := ⟨Fin.last n, 1⟩
  let C : PreAbstractSimplicialComplex (Σ _ : Fin (n + 1), G) :=
    { faces := {s | s.Nonempty ∧ insert v s ∈ (indexedJoin fun _ : Fin (n + 1) => G).faces}
      isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t ht hne => ⟨hne, hJ.2 ⟨insert_nonempty _ _,
        (hJ.1 hs.2).2.mono (Finset.coe_subset.2 (insert_subset_insert v ht))⟩⟩⟩ }
  have hCJ : ∀ s ∈ C, s ∈ (indexedJoin fun _ : Fin (n + 1) => G).faces := fun s hs =>
    hJ.2 ⟨hs.1, (hJ.1 hs.2).2.mono (Finset.coe_subset.2 (subset_insert v s))⟩
  have hiC : ∀ s ∈ (indexedJoin fun _ : Fin n => G).faces, s.image i ∈ C.faces := by
    intro s hs
    have hs := hJ.1 hs
    refine ⟨hs.1.image i, hJ.2 ⟨insert_nonempty _ _, ?_⟩⟩
    rw [Finset.coe_insert, Set.injOn_insert]
    · refine ⟨?_, ?_⟩
      · rw [Finset.coe_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        exact congrArg i (hs.2 hx hy (Fin.castSucc_injective n hxy))
      · rw [Finset.coe_image]
        rintro ⟨_, ⟨x, -, rfl⟩, h⟩
        exact (Fin.castSucc_lt_last x.1).ne h
    · rw [Finset.mem_coe, mem_image]
      rintro ⟨x, -, h⟩
      exact (Fin.castSucc_lt_last x.1).ne (congrArg Sigma.fst h)
  have hCfin : C.faces.Finite := Set.toFinite _
  have hvC : {v} ∈ C := ⟨singleton_nonempty v, hJ.2 ⟨insert_nonempty _ _, by simp⟩⟩
  have hCins : ∀ s ∈ C, insert v s ∈ C := fun s hs => ⟨insert_nonempty _ _, by
    rw [insert_idem]
    exact hs.2⟩
  have hsuppC : ∀ {q c}, supp ℤ C.faces q c →
      supp ℤ (indexedJoin fun _ : Fin (n + 1) => G).faces q c := fun hc => supp_mono ℤ hCJ hc
  have hsuppi : ∀ {q c}, supp ℤ (indexedJoin fun _ : Fin n => G).faces q c →
      supp ℤ C.faces q (chainMap ℤ i c) := fun hc => supp_chainMap ℤ hi hiC hc
  -- the chain map of the cone
  have hφ : IsSimplicialChainMap C C fun q => chainMap ℤ i ∘ₗ f q := by
    refine ⟨fun q c hc => hsuppi (hf.supp_map q c (hsuppC hc)), fun q c hc => ?_⟩
    change bd ℤ (chainMap ℤ i (f (q + 1) c)) = chainMap ℤ i (f q (bd ℤ c))
    rw [bd_chainMap ℤ hi, hf.bd_map q c (hsuppC hc)]
  have hone := chainLefschetzNumber_eq_one_of_cone hCfin hvC hCins hφ fun x hx => by
    obtain ⟨y, hy⟩ := hvert x
    refine ⟨i y, ?_, ?_⟩
    · have := hiC {y} ((indexedJoin fun _ : Fin n => G).singleton_mem y)
      rwa [image_singleton] at this
    · change chainMap ℤ i (f 0 (single {x} 1)) = _
      rw [hy, chainMap_single, sort_singleton, one_smul, List.map_singleton, oriented_of_pairwise]
      · rfl
      · exact List.pairwise_singleton _ _
  -- its traces are those of an equivariant chain map of the smaller join
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ C, s.card ≤ N := by
    obtain ⟨N, hN⟩ := (hCfin.image card).bddAbove
    exact ⟨N, fun s hs => hN ⟨s, hs, rfl⟩⟩
  rw [chainLefschetzNumber_eq_sum hN] at hone
  have hdvd : (Nat.card G : ℤ) ∣ 1 := by
    rw [← hone]
    refine Finset.dvd_sum fun q _ => Dvd.dvd.mul_left ?_ _
    rw [chainTrace_comp_comm (S' := (indexedJoin fun _ : Fin n => G).faces) (m := q + 1) hCfin hfin
      (fun c hc => hf.supp_map q c (hsuppC hc)) fun c hc => hsuppi hc]
    refine isFreeSimplicialGComplex_indexedJoin.card_dvd_chainTrace hfin fun g c hc => ?_
    change f q (chainMap ℤ i (smulChain ℤ g c)) = smulChain ℤ g (f q (chainMap ℤ i c))
    rw [← hfG q g _ (hsuppC (hsuppi hc)), smulChain, smulChain, chainMap_comp, chainMap_comp]
    rfl
  have hG : Nat.card G = 1 := by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdvd
  exact Finite.one_lt_card.ne' hG

end TopComb
