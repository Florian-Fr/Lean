module

public import TransversalEquipartitions.Defs
public import TopComb.Kneser.Family
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Set.Card

/-!
# Piercing by several hyperplanes and the equipartition number `Δ(m, k)`

The notions of Section 1.1, Section 1.2 and Section 3 of arXiv:2210.15423 for `k` hyperplanes:

* `KGColorable r m K`: `χ(KG^r(K)) ≤ m` for an indexed family `K` of sets;
* `Pierces H K`: the union of the hyperplanes `⟪u_t, z⟫ = c_t` meets every member of `K`;
* `orthant H s` and `IsPointEquipartition H X`: each of the `2^k` open orthants contains at most
  `|X| / 2^k` points of `X`;
* `PointEquipartProp m k c` and `pointDelta m k`: the statement `Δ(m, k) ≤ c` and the number
  `Δ(m, k)` for finite point sets;
* `LinearPiercing c k m` and `AffinePiercing c k m`: statement (2) of Lemma 3.1 and
  statement (2) of Theorem 3.3;
* `RadonForm c d k m`: statement (1) of Lemma 3.1 and Theorem 3.3, for linear maps given by
  their vertex images.

The file also proves the implication (2) ⇒ (3) of Theorem 3.3: piercing the family of convex
hulls of the subsets with more than `|X_i| / 2^k` points gives an equipartition.
-/

@[expose] public section

noncomputable section

open Finset Set TopComb
open scoped RealInnerProductSpace

namespace TransversalEquipartitions

/-! ### Kneser hypergraphs of families of sets and piercing -/

/-- `χ(KG^r(K)) ≤ m` for an indexed family of sets: a coloring of the indices with colors below
`m` such that no `r` members with pairwise disjoint sets have one color. A member may occur
several times in a hyperedge only if it is empty, so a colorable family with `r ≥ 2` has nonempty
members, as in Section 1.2 of arXiv:2210.15423. -/
def KGColorable {ι E : Type*} (r m : ℕ) (K : ι → Set E) : Prop :=
  ∃ col : ι → ℕ, (∀ i, col i < m) ∧
    ∀ σ : Fin r → ι, (∀ a b, a ≠ b → Disjoint (K (σ a)) (K (σ b))) →
      ∃ a b, col (σ a) ≠ col (σ b)

/-- The hyperplanes `⟪u_t, z⟫ = c_t`, `H t = (u_t, c_t)`, pierce the family `K`: every member
meets their union (Section 1.2 of arXiv:2210.15423). -/
def Pierces {ι : Type*} {d k : ℕ} (H : Fin k → Pt d × ℝ) (K : ι → Set (Pt d)) : Prop :=
  ∀ i, ∃ t, ∃ z ∈ K i, ⟪(H t).1, z⟫ = (H t).2

/-- The open orthant on side `s t` of every hyperplane `H t`: the positive side
`⟪u_t, z⟫ > c_t` for `s t = true`, the negative side for `s t = false`. -/
def orthant {d k : ℕ} (H : Fin k → Pt d × ℝ) (s : Fin k → Bool) : Set (Pt d) :=
  {z | ∀ t, if s t then (H t).2 < ⟪(H t).1, z⟫ else ⟪(H t).1, z⟫ < (H t).2}

/-- The hyperplanes `H` form an equipartition of the finite set `X`: each of the `2^k` open
orthants contains at most `|X| / 2^k` points of `X` (Section 1.1 of arXiv:2210.15423). -/
def IsPointEquipartition {d k : ℕ} (H : Fin k → Pt d × ℝ) (X : Finset (Pt d)) : Prop :=
  ∀ s : Fin k → Bool, 2 ^ k * ((X : Set (Pt d)) ∩ orthant H s).ncard ≤ X.card

/-- `Δ(m, k) ≤ c` for finite point sets: any `m` finite sets in `ℝ^c` have a common equipartition
by `k` affine hyperplanes (Section 1.1 of arXiv:2210.15423). -/
def PointEquipartProp (m k c : ℕ) : Prop :=
  ∀ X : Fin m → Finset (Pt c), ∃ H : Fin k → Pt c × ℝ,
    (∀ t, (H t).1 ≠ 0) ∧ ∀ l, IsPointEquipartition H (X l)

/-- The number `Δ(m, k)` of Section 1.1 of arXiv:2210.15423: the smallest dimension `c` in which
any `m` finite point sets have a common equipartition by `k` affine hyperplanes. -/
def pointDelta (m k : ℕ) : ℕ :=
  sInf {c | PointEquipartProp m k c}

/-- Statement (2) of Lemma 3.1 of arXiv:2210.15423: every finite family of polytopes in
`ℝ^{c+1}` with `χ(KG^{2^k}) ≤ m` is pierced by `k` linear hyperplanes. Polytopes are given by
their vertex sets. -/
def LinearPiercing (c k m : ℕ) : Prop :=
  ∀ (ι : Type) [Finite ι] (P : ι → Finset (Pt (c + 1))),
    KGColorable (2 ^ k) m (fun i => convexHull ℝ (P i : Set (Pt (c + 1)))) →
      ∃ u : Fin k → Pt (c + 1), (∀ t, u t ≠ 0) ∧
        Pierces (fun t => (u t, 0)) (fun i => convexHull ℝ (P i : Set (Pt (c + 1))))

/-- Statement (2) of Theorem 3.3 of arXiv:2210.15423: every finite family of polytopes in `ℝ^c`
with `χ(KG^{2^k}) ≤ m` is pierced by `k` affine hyperplanes. -/
def AffinePiercing (c k m : ℕ) : Prop :=
  ∀ (ι : Type) [Finite ι] (P : ι → Finset (Pt c)),
    KGColorable (2 ^ k) m (fun i => convexHull ℝ (P i : Set (Pt c))) →
      ∃ H : Fin k → Pt c × ℝ, (∀ t, (H t).1 ≠ 0) ∧
        Pierces H (fun i => convexHull ℝ (P i : Set (Pt c)))

/-! ### Radon pairs avoiding a family -/

/-- No member of `F` lies in an intersection `σ_1^± ∩ ⋯ ∩ σ_k^±`, where `σ_t^+ = σ t` and
`σ_t^- = τ t`; the sign pattern is `s`, with `s t = true` for `+`. -/
def AvoidsFamily {α : Type*} {k : ℕ} (σ τ : Fin k → Finset α) (F : Set (Finset α)) : Prop :=
  ∀ s : Fin k → Bool, ∀ A ∈ F, ¬ ∀ t, A ⊆ if s t then σ t else τ t

/-- Statement (1) of Lemma 3.1 and Theorem 3.3 of arXiv:2210.15423: for `n ≥ d + c + 2`, every
linear map `Δ_{n-1} → ℝ^d`, given by the images `a j` of the vertices, and every family `F` of
subsets of `[n]` with `χ(KG^{2^k}(F)) ≤ m` have `k` minimal Radon pairs avoiding `F`. -/
def RadonForm (c d k m : ℕ) : Prop :=
  ∀ n, d + c + 2 ≤ n → ∀ (a : Fin n → Pt d) (F : Set (Finset (Fin n))),
    FamilyColorable (2 ^ k) m F →
      ∃ σ τ : Fin k → Finset (Fin n), (∀ t, IsMinRadonPair a (σ t) (τ t)) ∧ AvoidsFamily σ τ F

/-! ### Piercing gives equipartitions -/

/-- If `A ⊆ X` has more than `|X| / 2^k` points, so has its convex hull's vertex set; the family
of these hulls over all `X l` has `χ(KG^{2^k}) ≤ m`, colored by `l`. -/
theorem kgColorable_largeSubsets {d k m : ℕ} (X : Fin m → Finset (Pt d)) :
    KGColorable (2 ^ k) m (fun p : (Σ l : Fin m,
        {A : Finset (Pt d) // A ⊆ X l ∧ (X l).card < 2 ^ k * A.card}) =>
      convexHull ℝ (p.2.1 : Set (Pt d))) := by
  classical
  refine ⟨fun p => p.1, fun p => p.1.isLt, ?_⟩
  intro σ hdis
  by_contra hmono
  push Not at hmono
  set l := (σ 0).1
  have hl (a : Fin (2 ^ k)) : (σ a).1 = l := Fin.ext (hmono a 0)
  -- the members are pairwise disjoint subsets of `X l`
  have hsub (a : Fin (2 ^ k)) : (σ a).2.1 ⊆ X l := hl a ▸ (σ a).2.2.1
  have hdisj : (Set.univ : Set (Fin (2 ^ k))).PairwiseDisjoint fun a => (σ a).2.1 := by
    intro a _ b _ hab
    have h := hdis a b hab
    exact Finset.disjoint_coe.mp (h.mono (subset_convexHull ℝ _) (subset_convexHull ℝ _))
  have hcard : ∑ a, ((σ a).2.1).card ≤ (X l).card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => hdisj (Set.mem_univ a) (Set.mem_univ b) hab)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ => hsub a)
  have hbig (a : Fin (2 ^ k)) : (X l).card < 2 ^ k * ((σ a).2.1).card := by
    calc (X l).card = (X (σ a).1).card := by rw [hl a]
      _ < 2 ^ k * ((σ a).2.1).card := (σ a).2.2.2
  have hsum : 2 ^ k * (X l).card < 2 ^ k * ∑ a, ((σ a).2.1).card := by
    rw [Finset.mul_sum]
    calc 2 ^ k * (X l).card = ∑ _a : Fin (2 ^ k), (X l).card := by simp
      _ < ∑ a, 2 ^ k * ((σ a).2.1).card :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun a _ => hbig a
  have := Nat.mul_le_mul_left (2 ^ k) hcard
  omega

/-- An open orthant is convex. -/
theorem convex_orthant {d k : ℕ} (H : Fin k → Pt d × ℝ) (s : Fin k → Bool) :
    Convex ℝ (orthant H s) := by
  have : orthant H s = ⋂ t, {z | if s t then (H t).2 < ⟪(H t).1, z⟫ else ⟪(H t).1, z⟫ < (H t).2} :=
    by ext z; simp [orthant]
  rw [this]
  refine convex_iInter fun t => ?_
  cases s t
  · exact convex_halfSpace_lt (innerₗ (Pt d) (H t).1).isLinear _
  · exact convex_halfSpace_gt (innerₗ (Pt d) (H t).1).isLinear _

/-- An open orthant misses every hyperplane. -/
theorem not_mem_hyperplane_of_mem_orthant {d k : ℕ} {H : Fin k → Pt d × ℝ} {s : Fin k → Bool}
    {z : Pt d} (hz : z ∈ orthant H s) (t : Fin k) : ⟪(H t).1, z⟫ ≠ (H t).2 := by
  have := hz t
  split_ifs at this
  · exact ne_of_gt this
  · exact ne_of_lt this

/-- Theorem 3.3 of arXiv:2210.15423, implication (2) ⇒ (3): if every finite family of polytopes
in `ℝ^c` with `χ(KG^{2^k}) ≤ m` is pierced by `k` affine hyperplanes, then `Δ(m, k) ≤ c`. -/
theorem theorem_3_3_piercing_equipart {c k m : ℕ} (h : AffinePiercing c k m) :
    PointEquipartProp m k c := by
  classical
  intro X
  let ι := Σ l : Fin m, {A : Finset (Pt c) // A ⊆ X l ∧ (X l).card < 2 ^ k * A.card}
  have (l : Fin m) : Finite {A : Finset (Pt c) // A ⊆ X l ∧ (X l).card < 2 ^ k * A.card} :=
    Set.Finite.to_subtype (s := {A : Finset (Pt c) | A ⊆ X l ∧ (X l).card < 2 ^ k * A.card})
      ((X l).powerset.finite_toSet.subset fun A hA => by simpa using hA.1)
  obtain ⟨H, hH, hp⟩ := h ι (fun p => p.2.1) (kgColorable_largeSubsets X)
  refine ⟨H, hH, fun l s => ?_⟩
  by_contra hlt
  push Not at hlt
  set O := (X l).filter (· ∈ orthant H s)
  have hO : ((X l : Set (Pt c)) ∩ orthant H s).ncard = O.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [O]
  rw [hO] at hlt
  obtain ⟨t, z, hz, hzt⟩ := hp ⟨l, O, Finset.filter_subset _ _, hlt⟩
  have hzO : z ∈ orthant H s := by
    refine convexHull_min (fun y hy => ?_) (convex_orthant H s) hz
    exact (Finset.mem_filter.mp hy).2
  exact not_mem_hyperplane_of_mem_orthant hzO t hzt

end TransversalEquipartitions
