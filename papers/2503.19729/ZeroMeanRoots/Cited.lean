module

public import ZeroMeanRoots.Defs
public import Mathlib.Analysis.Convex.Caratheodory
public import TopComb.Volovikov.FreeRepresentation
public import TopComb.Volovikov.Representation
public import TopComb.Connectivity.Join

@[expose] public section

/-!
# Cited results (Theorems 2.4, 2.5, 2.6, Lemma 2.15)

The results of Section 2 that the proofs of Sections 3 and 1 use, as they are available in the
libraries:

* `theorem_2_4` (Dold) and `theorem_2_5` (Volovikov), for linear actions on `ℝ^{n+1}` and
  arbitrary spaces: an `n`-connected space admits no equivariant map to `ℝ^{n+1} ∖ {0}`
  (`TopComb.exists_eq_zero_of_freeRepresentation`, `TopComb.exists_eq_zero_of_representation`);
* `theorem_2_6` (Carathéodory), from Mathlib's `convexHull_eq_union`;
* `lemma_2_15` and `lemma_2_15_isConnBelow`, the connectivity of joins of finite simplicial
  complexes (`TopComb.isNConnected_join`, `TopComb.isConnBelow_join`).
-/

noncomputable section

namespace ZeroMeanRoots

open Set Module

/-- **Theorem 2.4** of arXiv:2503.19729 (Dold), for a linear action. Let a nontrivial finite
group `G` act on a space `T` and linearly on `ℝ^{n+1}`, freely on `ℝ^{n+1} ∖ {0}`. If there is a
`G`-equivariant map `T → ℝ^{n+1} ∖ {0}`, then `T` is not `n`-connected. -/
theorem theorem_2_4 {G : Type} [Group G] [Finite G] [Nontrivial G] {n : ℕ}
    (ρ : Representation ℝ G (V (n + 1)))
    (hfree : ∀ (g : G) (v : V (n + 1)), v ≠ 0 → ρ g v = v → g = 1)
    {T : Type} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T]
    (hf : ∃ f : T → V (n + 1), Continuous f ∧ (∀ (g : G) t, f (g • t) = ρ g (f t)) ∧
      ∀ t, f t ≠ 0) :
    ¬ TopologicalSpace.IsNConnected n T := by
  obtain ⟨f, hfc, hfe, hf0⟩ := hf
  intro hT
  obtain ⟨t, ht⟩ := TopComb.exists_eq_zero_of_freeRepresentation ρ hfree
    (by rw [finrank_euclideanSpace_fin]) hT hfc hfe
  exact hf0 t ht

/-- **Theorem 2.5** of arXiv:2503.19729 (Volovikov), for a linear action. Let `p` be a prime and
`G` an elementary abelian `p`-group (a finite commutative group of exponent `p`) acting on a
space `T` and linearly on `ℝ^{n+1}` without nonzero fixed vectors. If there is a
`G`-equivariant map `T → ℝ^{n+1} ∖ {0}`, then `T` is not `n`-connected. -/
theorem theorem_2_5 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1) {n : ℕ}
    (ρ : Representation ℝ G (V (n + 1))) (hfix : ∀ v : V (n + 1), (∀ g, ρ g v = v) → v = 0)
    {T : Type} [TopologicalSpace T] [MulAction G T] [ContinuousConstSMul G T]
    (hf : ∃ f : T → V (n + 1), Continuous f ∧ (∀ (g : G) t, f (g • t) = ρ g (f t)) ∧
      ∀ t, f t ≠ 0) :
    ¬ TopologicalSpace.IsNConnected n T := by
  obtain ⟨f, hfc, hfe, hf0⟩ := hf
  intro hT
  obtain ⟨t, ht⟩ := TopComb.exists_eq_zero_of_representation hcomm hexp ρ hfix
    (by rwa [finrank_euclideanSpace_fin, Nat.add_sub_cancel]) hfc hfe
  exact hf0 t ht

/-- **Theorem 2.6** of arXiv:2503.19729 (Carathéodory). Every point of the convex hull of a set
`s ⊆ ℝ^d` lies in the convex hull of `d + 1` points of `s`. -/
theorem theorem_2_6 {d : ℕ} {s : Set (V d)} {x : V d} (hx : x ∈ convexHull ℝ s) :
    ∃ y : Fin (d + 1) → V d, (∀ i, y i ∈ s) ∧ x ∈ convexHull ℝ (range y) := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨t, hts, hai, hxt⟩ := hx
  have hcard : t.card ≤ d + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : t → V d)))
    rw [finrank_euclideanSpace_fin] at h2
    simp only [Fintype.card_coe] at h1
    omega
  obtain ⟨x₀, hx₀⟩ : t.Nonempty := by
    rw [← Finset.coe_nonempty]
    exact (convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨x, hxt⟩
  -- list the points of `t`, repeating `x₀` at the end
  let e := t.equivFin
  let y : Fin (d + 1) → V d := fun i =>
    if h : (i : ℕ) < t.card then (e.symm ⟨i, h⟩ : V d) else x₀
  have hyt : ∀ i, y i ∈ t := by
    intro i
    simp only [y]
    split_ifs
    · exact (e.symm _).2
    · exact hx₀
  refine ⟨y, fun i => hts (hyt i), convexHull_mono ?_ hxt⟩
  intro z hz
  set j := e ⟨z, hz⟩
  refine ⟨⟨j, by omega⟩, ?_⟩
  simp [y, j]

/-- **Lemma 2.15** of arXiv:2503.19729 (Matoušek, Prop. 4.4.3), for finite simplicial complexes:
if `|K|` is `k`-connected and `|L|` is `l`-connected, then `|K ∗ L|` is `(k + l + 2)`-connected,
that is, `conn (K ∗ L) ≥ conn K + conn L + 2`. -/
theorem lemma_2_15 {α β : Type} [Finite α] [Finite β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} {k l : ℕ}
    (hK : TopologicalSpace.IsNConnected k K.Realization)
    (hL : TopologicalSpace.IsNConnected l L.Realization) :
    TopologicalSpace.IsNConnected (k + l + 2) (K.join L).Realization :=
  TopComb.isNConnected_join hK hL

/-- **Lemma 2.15** of arXiv:2503.19729, in the form that includes connectivity `−1` (nonempty
spaces): `IsConnBelow a` means `(a − 1)`-connected. If `|K|` is `(a − 1)`-connected and `|L|` is
`(b − 1)`-connected, then `|K ∗ L|` is `(a + b)`-connected. -/
theorem lemma_2_15_isConnBelow {α β : Type} [Finite α] [Finite β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {a b : ℕ}
    (hK : TopologicalSpace.IsConnBelow a K.Realization)
    (hL : TopologicalSpace.IsConnBelow b L.Realization) :
    TopologicalSpace.IsConnBelow (a + b + 1) (K.join L).Realization :=
  TopComb.isConnBelow_join hK hL

end ZeroMeanRoots
