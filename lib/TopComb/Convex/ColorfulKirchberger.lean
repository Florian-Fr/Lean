module

public import TopComb.Convex.VeryColorfulCaratheodory
public import TopComb.Convex.Kirchberger
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# The colorful Kirchberger–Tverberg theorem

Let `G_i`, `i ∈ ι`, be sets of points of a real vector space of dimension `d`, whose points are
coloured with `r` colors; `G i j` is the set of points of color `j` of `G_i`. Suppose
`|ι| ≥ (r - 1)(d + 1) + 1`.

* `exists_transversal_iInter_convexHull_of_pairwise`: if for all `i ≠ i'` the `r` convex hulls of
  the color classes `G i j ∪ G i' j` of `G_i ∪ G_{i'}` have a common point, there is a transversal
  `z_i ∈ G_i` such that the `r` convex hulls of its color classes have a common point.
* `exists_transversal_iInter_convexHull`: the colorful Kirchberger–Tverberg theorem of
  J. L. Arocha, I. Bárány, J. Bracho, R. Fabila and L. Montejano, *Very colorful theorems* (2009),
  where the hypothesis is that the `r` convex hulls of the color classes of each `G_i` have a
  common point. If every `G_i` is the same set, this is the multipartite Kirchberger theorem; if
  `G_i` consists of one point in all `r` colors, it is Tverberg's theorem.

The proof is Sarkaria's lift: a point `x` of color `j ∈ {0, …, m}`, `m = r - 1`, is sent to the
vector `sarkariaLift x j` of `(V × ℝ) ^ m` whose component `k` is `(x, 1)` if `j = k + 1`, `-(x, 1)`
if `j = 0`, and `0` otherwise. The `r` hulls of color classes have a common point if and only if
`0` lies in the convex hull of the lifted points, and the very colorful Carathéodory theorem applies
in dimension `(r - 1)(d + 1)`.
-/

noncomputable section

open Module Finset

namespace TopComb

section Lift

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Sarkaria's lift of a point `x` of color `j`. -/
def sarkariaLift (x : V) (j : Fin (m + 1)) : Fin m → V × ℝ := fun k =>
  ((if j = k.succ then 1 else 0) - (if j = 0 then 1 else 0) : ℝ) • (x, (1 : ℝ))

/-- If the convex hulls of the sets `S j` have a common point, `0` lies in the convex hull of the
lifted points. -/
theorem zero_mem_convexHull_sarkariaLift {S : Fin (m + 1) → Set V} {p : V}
    (hp : ∀ j, p ∈ convexHull ℝ (S j)) :
    (0 : Fin m → V × ℝ) ∈ convexHull ℝ {v | ∃ j, ∃ x ∈ S j, sarkariaLift x j = v} := by
  have h1 : ∀ j, sarkariaLift p j ∈
      convexHull ℝ {v : Fin m → V × ℝ | ∃ j, ∃ x ∈ S j, sarkariaLift x j = v} := by
    intro j
    have hc : Convex ℝ {x : V | sarkariaLift x j ∈
        convexHull ℝ {v : Fin m → V × ℝ | ∃ j, ∃ x ∈ S j, sarkariaLift x j = v}} := by
      intro x hx y hy a b ha hb hab
      have h := convex_convexHull ℝ _ hx hy ha hb hab
      have e : sarkariaLift (m := m) (a • x + b • y) j =
          a • sarkariaLift x j + b • sarkariaLift y j := by
        funext k
        simp only [sarkariaLift, Pi.add_apply, Pi.smul_apply]
        rw [smul_comm a, smul_comm b, ← smul_add]
        congr 1
        ext
        · simp
        · simp [hab]
      rw [Set.mem_ofPred_eq, e]
      exact h
    refine convexHull_min (fun x hx => ?_) hc (hp j)
    rw [Set.mem_ofPred_eq]
    exact subset_convexHull ℝ _ ⟨j, x, hx, rfl⟩
  have h2 : ∑ j : Fin (m + 1), ((m + 1 : ℝ)⁻¹) • sarkariaLift (m := m) p j = 0 := by
    rw [← Finset.smul_sum]
    have : ∑ j : Fin (m + 1), sarkariaLift (m := m) p j = 0 := by
      funext k
      rw [Finset.sum_apply]
      simp only [sarkariaLift]
      rw [← Finset.sum_smul, Finset.sum_sub_distrib]
      simp
    rw [this, smul_zero]
  rw [← h2]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ fun j _ => h1 j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- If `0` lies in the convex hull of the lifts of points `z i` of color `c i`, the convex hulls of
the color classes have a common point. -/
theorem nonempty_iInter_convexHull_of_sarkariaLift {ι : Type*} [Fintype ι] {z : ι → V}
    {c : ι → Fin (m + 1)}
    (h : (0 : Fin m → V × ℝ) ∈ convexHull ℝ (Set.range fun i => sarkariaLift (z i) (c i))) :
    (⋂ j, convexHull ℝ (z '' {i | c i = j})).Nonempty := by
  classical
  obtain ⟨w, hw, hw1, hw0⟩ := Kirchberger.exists_weights
    (fun i => sarkariaLift (m := m) (z i) (c i)) Finset.univ (p := 0)
    (by rwa [Finset.coe_univ, Set.image_univ])
  -- the weighted class sums agree
  have key : ∀ j, ∑ i with c i = j, w i • (z i, (1 : ℝ)) =
      ∑ i with c i = 0, w i • (z i, (1 : ℝ)) := by
    intro j
    refine Fin.cases rfl (fun k => ?_) j
    have hk := congrFun hw0 k
    rw [Finset.sum_apply] at hk
    simp only [Pi.smul_apply, sarkariaLift, sub_smul, smul_sub, Finset.sum_sub_distrib,
      ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Pi.zero_apply] at hk
    rw [Finset.sum_filter, Finset.sum_filter]
    exact sub_eq_zero.1 hk
  set s := ∑ i with c i = 0, w i with hs
  set q := ∑ i with c i = 0, w i • z i with hq
  have key1 : ∀ j, ∑ i with c i = j, w i = s := by
    intro j
    have := congrArg Prod.snd (key j)
    simpa [Prod.snd_sum] using this
  have key2 : ∀ j, ∑ i with c i = j, w i • z i = q := by
    intro j
    have := congrArg Prod.fst (key j)
    simpa [Prod.fst_sum] using this
  have hspos : 0 < s := by
    have h1 : ∑ j : Fin (m + 1), ∑ i with c i = j, w i = 1 := by
      rw [Finset.sum_fiberwise]
      exact hw1
    simp only [key1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    by_contra hneg
    have : ((m + 1 : ℕ) : ℝ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (not_lt.1 hneg)
    linarith
  refine ⟨s⁻¹ • q, Set.mem_iInter.2 fun j => ?_⟩
  rw [← key2 j, Finset.smul_sum]
  simp only [smul_smul]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (inv_nonneg.2 hspos.le) (hw i)) ?_
    fun i hi => subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
  rw [← Finset.mul_sum, key1, inv_mul_cancel₀ hspos.ne']

end Lift

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Very colorful Kirchberger–Tverberg theorem.** Let `G i j ⊆ V`, `i ∈ ι`, `j < r`, be the points
of color `j` of a set `G_i`, with `|ι| ≥ (r - 1)(dim V + 1) + 1`. If for all `i ≠ i'` the convex
hulls of the `r` color classes `G i j ∪ G i' j` have a common point, there is a transversal: points
`z i ∈ G i (c i)` whose color classes `{z i | c i = j}`, `j < r`, have convex hulls with a common
point. The very colorful Carathéodory theorem is applied to Sarkaria's lifts, as in J. L. Arocha,
I. Bárány, J. Bracho, R. Fabila and L. Montejano, *Very colorful theorems*, 2009. -/
theorem exists_transversal_iInter_convexHull_of_pairwise {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 0 < r) (hι : (r - 1) * (finrank ℝ V + 1) + 1 ≤ Fintype.card ι) (G : ι → Fin r → Set V)
    (hne : ∀ i, ∃ j, (G i j).Nonempty)
    (hG : ∀ i i', i ≠ i' → (⋂ j, convexHull ℝ (G i j ∪ G i' j)).Nonempty) :
    ∃ (z : ι → V) (c : ι → Fin r), (∀ i, z i ∈ G i (c i)) ∧
      (⋂ j, convexHull ℝ (z '' {i | c i = j})).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hdim : finrank ℝ (Fin m → V × ℝ) = m * (finrank ℝ V + 1) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod]
  obtain ⟨y, hy, h0⟩ := exists_mem_convexHull_range_of_pairwise (V := Fin m → V × ℝ) (x := 0)
    (by rw [hdim]; simpa using hι) (fun i => {v | ∃ j, ∃ x ∈ G i j, sarkariaLift x j = v})
    (fun i => by
      obtain ⟨j, x, hx⟩ := hne i
      exact ⟨_, j, x, hx, rfl⟩)
    (fun i i' hi => by
      obtain ⟨p, hp⟩ := hG i i' hi
      refine convexHull_mono ?_ (zero_mem_convexHull_sarkariaLift fun j => Set.mem_iInter.1 hp j)
      rintro _ ⟨j, x, hx | hx, rfl⟩
      · exact Or.inl ⟨j, x, hx, rfl⟩
      · exact Or.inr ⟨j, x, hx, rfl⟩)
  choose c z hz hzy using hy
  refine ⟨z, c, hz, nonempty_iInter_convexHull_of_sarkariaLift ?_⟩
  rwa [show (fun i => sarkariaLift (z i) (c i)) = y from funext hzy]

/-- **The colorful Kirchberger–Tverberg theorem** (J. L. Arocha, I. Bárány, J. Bracho, R. Fabila and
L. Montejano, *Very colorful theorems*, 2009): let `G i j ⊆ V`, `i ∈ ι`, `j < r`, be the points of
color `j` of a set `G_i`, with `|ι| ≥ (r - 1)(dim V + 1) + 1`. If for every `i` the convex hulls of
the `r` color classes of `G_i` have a common point, there is a transversal `z i ∈ G i (c i)` such
that the convex hulls of its `r` color classes have a common point. -/
theorem exists_transversal_iInter_convexHull {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 0 < r) (hι : (r - 1) * (finrank ℝ V + 1) + 1 ≤ Fintype.card ι) (G : ι → Fin r → Set V)
    (hG : ∀ i, (⋂ j, convexHull ℝ (G i j)).Nonempty) :
    ∃ (z : ι → V) (c : ι → Fin r), (∀ i, z i ∈ G i (c i)) ∧
      (⋂ j, convexHull ℝ (z '' {i | c i = j})).Nonempty := by
  refine exists_transversal_iInter_convexHull_of_pairwise hr hι G (fun i => ⟨⟨0, hr⟩, ?_⟩)
    fun i i' _ => (hG i).mono (Set.iInter_mono fun j => convexHull_mono Set.subset_union_left)
  obtain ⟨p, hp⟩ := hG i
  exact convexHull_nonempty_iff.1 ⟨p, Set.mem_iInter.1 hp _⟩

end TopComb
