module

public import TopComb.Tverberg.JoinTestMap
public import TopComb.Volovikov.Assembly
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# The test map on the join of simplices for prime powers

Volovikov's theorem with the test map `simplexJoinTestMap` of `TopComb.Tverberg.JoinTestMap`. Let
`q` be a prime power and let `X` be a `((q-1)(d+1) - 1)`-connected space with a continuous action of
the symmetric group `𝔖_q` and a continuous equivariant map `ι` to the join `(Δ_n)^{*q}`. For every
map `f : Δ_n → ℝ^d` some point `x` of `X` has the property that the supports of the `q` coordinates
of `ι x` are nonempty faces whose images under `f` meet.

* `exists_imagesMeet_of_isPrimePow`: this statement, for an arbitrary space `X`;
* `exists_pairwise_disjoint_imagesMeet_of_isPrimePow`: if `ι` takes its values in the deleted join
  `J q n`, the `q` faces are pairwise disjoint;
* `exists_pairwise_disjoint_imagesMeet_of_isClosed`: the same for a map `f` that is given on a
  closed set `K` containing the faces that occur, for example on a subcomplex of `Δ_n`.

For a prime `q` and the cyclic group the first statement is `exists_imagesMeet_of_cyclic`.
-/

noncomputable section

open Finset TopologicalSpace

namespace TopComb

variable {q n d : ℕ}

/-- **Faces with meeting images from an `𝔖_q`-space** (Volovikov's theorem with the join test map):
let `q` be a prime power and let `X` be a `((q-1)(d+1) - 1)`-connected space with a continuous
action of `𝔖_q` and a continuous equivariant map `ι : X → (Δ_n)^{*q}`. For every map
`f : Δ_n → ℝ^d` there is `x ∈ X` such that the supports of the `q` coordinates of `ι x` are nonempty
faces whose images meet. -/
theorem exists_imagesMeet_of_isPrimePow (hq : IsPrimePow q) {X : Type} [TopologicalSpace X]
    [MulAction (Equiv.Perm (Fin q)) X] [ContinuousConstSMul (Equiv.Perm (Fin q)) X]
    (hX : IsConnBelow ((q - 1) * (d + 1)) X)
    {ι : X → Fin q → Fin (n + 1) → ℝ} (hι : Continuous ι) (hιS : ∀ x, ι x ∈ SimplexJoin q n)
    (hιe : ∀ (π : Equiv.Perm (Fin q)) (x : X), ι (π • x) = tupAct π (ι x))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) :
    ∃ x, (∀ i, (supp (ι x i)).Nonempty) ∧ ImagesMeet f fun i => supp (ι x i) := by
  have hpos : 0 < (q - 1) * (d + 1) := Nat.mul_pos (by have := hq.two_le; omega) (by omega)
  have hconn : IsNConnected ((q - 1) * (d + 1) - 1) X :=
    isConnBelow_succ_iff_isNConnected.1 (by rwa [Nat.sub_add_cancel hpos])
  by_contra hno
  refine not_isNConnected_of_map_Wne hq (Volovikov.not_equivariant_of_isNConnected q (d + 1))
    (g := fun x => pr (simplexJoinTestMap f (ι x)))
    (continuous_pr.comp ((continuousOn_simplexJoinTestMap hf).comp_continuous hι hιS))
    (fun x => ⟨pr_mem_W _, fun h0 => hno ⟨x, ?_⟩⟩)
    (fun π x => by simp only [hιe, simplexJoinTestMap_tupAct, pr_tupAct]) hconn
  exact imagesMeet_of_simplexJoinTestMap_eq (hιS x) (pr_eq_zero_iff.1 h0)

/-- `exists_imagesMeet_of_isPrimePow` for an equivariant map to the deleted join `J q n`: the `q`
nonempty faces with meeting images are pairwise disjoint. -/
theorem exists_pairwise_disjoint_imagesMeet_of_isPrimePow (hq : IsPrimePow q) {X : Type}
    [TopologicalSpace X] [MulAction (Equiv.Perm (Fin q)) X]
    [ContinuousConstSMul (Equiv.Perm (Fin q)) X] (hX : IsConnBelow ((q - 1) * (d + 1)) X)
    {ι : X → Fin q → Fin (n + 1) → ℝ} (hι : Continuous ι) (hιJ : ∀ x, ι x ∈ J q n)
    (hιe : ∀ (π : Equiv.Perm (Fin q)) (x : X), ι (π • x) = tupAct π (ι x))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) :
    ∃ x, (∀ i, (supp (ι x i)).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (supp (ι x i)) (supp (ι x j))) ∧
      ImagesMeet f fun i => supp (ι x i) := by
  obtain ⟨x, h1, h2⟩ := exists_imagesMeet_of_isPrimePow hq hX hι
    (fun x => J_subset_simplexJoin (hιJ x)) hιe hf
  exact ⟨x, h1, fun i j hij => (hιJ x).2.2 i j hij, h2⟩

/-- `exists_pairwise_disjoint_imagesMeet_of_isPrimePow` for a map `f` on a closed set `K`, for
example on a subcomplex of `Δ_n`: the set `K` has to contain the closed faces spanned by the
supports of the coordinates of all points `ι x`. The proof extends `f` by Tietze's theorem. -/
theorem exists_pairwise_disjoint_imagesMeet_of_isClosed (hq : IsPrimePow q) {X : Type}
    [TopologicalSpace X] [MulAction (Equiv.Perm (Fin q)) X]
    [ContinuousConstSMul (Equiv.Perm (Fin q)) X] (hX : IsConnBelow ((q - 1) * (d + 1)) X)
    {ι : X → Fin q → Fin (n + 1) → ℝ} (hι : Continuous ι) (hιJ : ∀ x, ι x ∈ J q n)
    (hιe : ∀ (π : Equiv.Perm (Fin q)) (x : X), ι (π • x) = tupAct π (ι x))
    {K : Set (Fin (n + 1) → ℝ)} (hK : IsClosed K) (hιK : ∀ x i, face (supp (ι x i)) ⊆ K)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K) :
    ∃ x, (∀ i, (supp (ι x i)).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (supp (ι x i)) (supp (ι x j))) ∧
      ImagesMeet f fun i => supp (ι x i) := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK ⟨K.domRestrict f, hf.domRestrict⟩
  obtain ⟨x, h1, h2, y, hy⟩ := exists_pairwise_disjoint_imagesMeet_of_isPrimePow (f := g) hq hX hι
    hιJ hιe g.continuous.continuousOn
  refine ⟨x, h1, h2, y, fun i => ?_⟩
  obtain ⟨u, hu, hgu⟩ := hy i
  exact ⟨u, hu, (DFunLike.congr_fun hg ⟨u, hιK x i hu⟩).symm.trans hgu⟩

end TopComb

end
