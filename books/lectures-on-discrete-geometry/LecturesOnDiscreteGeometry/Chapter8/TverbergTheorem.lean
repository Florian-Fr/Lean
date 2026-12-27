module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Convex.TverbergCenterSharp
public import TopComb.LinAlg.PerlesSigron
public import TopComb.Tverberg.AffineColored

/-!
# Chapter 8: Tverberg's theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.3, pp. 200–202.

`tverbergNumber d r` is the number `T(d, r)` of the book: the smallest `n` such that every set of at
least `n` points in `ℝ^d` contains `r` pairwise disjoint subsets whose convex hulls have a common
point.
-/

@[expose] public section

open Finset

namespace LecturesOnDiscreteGeometry

/-- The set `A` contains `r` pairwise disjoint subsets whose convex hulls have a common point
(p. 200). -/
def HasTverbergPartition {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) (r : ℕ) : Prop :=
  ∃ S : Fin r → Finset (EuclideanSpace ℝ (Fin d)), (∀ i, S i ⊆ A) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (⋂ i, convexHull ℝ (S i : Set (EuclideanSpace ℝ (Fin d)))).Nonempty

/-- The number `T(d, r)` (p. 200). -/
noncomputable def tverbergNumber (d r : ℕ) : ℕ :=
  sInf {n | ∀ A : Finset (EuclideanSpace ℝ (Fin d)), n ≤ #A → HasTverbergPartition A r}

/-- **Theorem 8.3.1** (p. 200), Tverberg's theorem. Every set of at least `(d + 1) (r - 1) + 1`
points in `ℝ^d` contains `r` pairwise disjoint subsets whose convex hulls have a common point. -/
theorem theorem_8_3_1 {d r : ℕ} (hr : 1 ≤ r) (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : (d + 1) * (r - 1) + 1 ≤ #A) : HasTverbergPartition A r := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := TopComb.exists_tverberg_partition_finset hr A
    (by rwa [mul_comm (r - 1)])
  have hS : ∀ i, S i ⊆ A := fun i => (Set.subset_iUnion S i).trans h1.le
  have hfin : ∀ i, (S i).Finite := fun i => A.finite_toSet.subset (hS i)
  refine ⟨fun i => (hfin i).toFinset, fun i => ?_, fun i j hij => ?_, by simpa using h3⟩
  · exact (hfin i).toFinset_subset.2 (hS i)
  · exact (Set.Finite.disjoint_toFinset).2 (h2 i j hij)

/-- **The lower bound** (p. 200). For `d ≥ 1` and `r ≥ 1` there are `(d + 1) (r - 1)` points in
`ℝ^d` without `r` pairwise disjoint subsets whose convex hulls have a common point. -/
theorem page_200_lower_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)), #A = (d + 1) * (r - 1) ∧
      ¬ HasTverbergPartition A r := by
  classical
  obtain ⟨p, hp⟩ := TopComb.exists_strongGenPos d ((d + 1) * (r - 1))
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    refine hp.not_nonempty_iInter_convexHull one_le_two (![{i}, {j}]) ?_ ?_ ⟨p i, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    · simp [Fin.sum_univ_two]
      omega
    · simp [Fin.forall_fin_two, hij]
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let q : Fin ((d + 1) * (r - 1)) ↪ EuclideanSpace ℝ (Fin d) :=
    ⟨fun i => e (p i), e.injective.comp hinj⟩
  refine ⟨univ.map q, by simp, ?_⟩
  rintro ⟨S, hS, hdisj, x, hx⟩
  have himg : ∀ i, (S i : Set (EuclideanSpace ℝ (Fin d))) =
      e '' (p '' (({k | q k ∈ S i} : Finset (Fin ((d + 1) * (r - 1)))) : Set _)) := by
    intro i
    ext y
    constructor
    · intro hy
      obtain ⟨k, -, rfl⟩ := mem_map.1 (hS i hy)
      exact ⟨_, ⟨k, by simpa using hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact (mem_filter.1 hk).2
  have hdisj' : ∀ i j, i ≠ j → Disjoint ({k | q k ∈ S i} : Finset (Fin ((d + 1) * (r - 1))))
      ({k | q k ∈ S j} : Finset (Fin ((d + 1) * (r - 1)))) := by
    intro i j hij
    rw [disjoint_left]
    intro k hk hk'
    simp only [mem_filter, mem_univ, true_and] at hk hk'
    exact disjoint_left.1 (hdisj i j hij) hk hk'
  refine hp.not_nonempty_iInter_convexHull hr (fun i => {k | q k ∈ S i}) hdisj' ?_
    ⟨e.symm x, Set.mem_iInter.2 fun i => ?_⟩
  · rw [← card_biUnion fun i _ j _ hij => hdisj' i j hij, mul_comm (r - 1)]
    exact (card_le_univ _).trans (by simp)
  · have h1 := Set.mem_iInter.1 hx i
    rw [himg i, show ⇑e = ⇑e.toLinearMap from rfl, ← LinearMap.image_convexHull] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    simpa using hy

/-- **The numbers `T(d, r)`** (p. 200). For `d ≥ 1` and `r ≥ 1` the theorem of Tverberg and the
lower bound give `T(d, r) = (d + 1) (r - 1) + 1`. In particular `T(d, 2) = d + 2`, which is Radon's
lemma. -/
theorem page_200_tverberg_number {d : ℕ} (hd : 1 ≤ d) :
    (∀ r, 1 ≤ r → tverbergNumber d r = (d + 1) * (r - 1) + 1) ∧ tverbergNumber d 2 = d + 2 := by
  have h : ∀ r, 1 ≤ r → tverbergNumber d r = (d + 1) * (r - 1) + 1 := by
    intro r hr
    refine le_antisymm (Nat.sInf_le fun A hA => theorem_8_3_1 hr A hA) ?_
    refine le_csInf ⟨_, fun A hA => theorem_8_3_1 hr A hA⟩ fun n hn => ?_
    by_contra hlt
    obtain ⟨A, hA, hA'⟩ := page_200_lower_bound hd hr
    exact hA' (hn A (by omega))
  exact ⟨h, by rw [h 2 one_le_two]; ring⟩

/-- **Products** (p. 200): `T(d, r₁ r₂) ≤ T(d, r₁) T(d, r₂)`. -/
theorem page_200_products {d r₁ r₂ : ℕ} (hd : 1 ≤ d) (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) :
    tverbergNumber d (r₁ * r₂) ≤ tverbergNumber d r₁ * tverbergNumber d r₂ := by
  obtain ⟨a, rfl⟩ : ∃ a, r₁ = a + 1 := ⟨r₁ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r₂ = b + 1 := ⟨r₂ - 1, by omega⟩
  have h := (page_200_tverberg_number hd).1
  rw [h _ h₁, h _ h₂, h _ (Nat.mul_pos h₁ h₂), Nat.add_sub_cancel, Nat.add_sub_cancel,
    show (a + 1) * (b + 1) - 1 = a * b + a + b by
      rw [show (a + 1) * (b + 1) = a * b + a + b + 1 by ring, Nat.add_sub_cancel]]
  nlinarith [Nat.zero_le (d * (d + 1) * (a * b))]

/-- **The weak bound** (p. 200): `T(d, r) ≤ (r - 1) (d + 1)^2 + 1`. -/
theorem page_200_weak_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    tverbergNumber d r ≤ (r - 1) * (d + 1) ^ 2 + 1 := by
  rw [(page_200_tverberg_number hd).1 r hr]
  nlinarith [Nat.zero_le (d * (d + 1) * (r - 1))]

/-- **Formula (8.1)** (p. 202). For `r ≥ 1` there are linear maps `φ_1, …, φ_r` from `ℝ^(d+1)` to
`ℝ^((d+1)(r-1))` such that `φ_1(u_1) + ⋯ + φ_r(u_r) = 0` if and only if `u_1 = ⋯ = u_r`. -/
theorem formula_8_1 {d r : ℕ} (hr : 1 ≤ r) :
    ∃ φ : Fin r → (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin ((d + 1) * (r - 1)) → ℝ),
      ∀ u : Fin r → Fin (d + 1) → ℝ, ∑ j, φ j (u j) = 0 ↔ ∀ i j, u i = u j := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  let e : (Fin s → Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin ((d + 1) * (s + 1 - 1)) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp [Module.finrank_pi_fintype, mul_comm])
  let ψ : Fin (s + 1) → (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin s → Fin (d + 1) → ℝ) :=
    Fin.lastCases (-LinearMap.pi fun _ => LinearMap.id) fun j =>
      LinearMap.single ℝ (fun _ => Fin (d + 1) → ℝ) j
  have hψ : ∀ u : Fin (s + 1) → Fin (d + 1) → ℝ,
      ∑ j, ψ j (u j) = fun i => u i.castSucc - u (Fin.last s) := by
    intro u
    rw [Fin.sum_univ_castSucc]
    simp only [ψ, Fin.lastCases_castSucc, Fin.lastCases_last]
    funext i
    simp [Finset.sum_apply, sub_eq_add_neg, Pi.single_apply]
  refine ⟨fun j => e.toLinearMap ∘ₗ ψ j, fun u => ?_⟩
  have h : ∑ j, (e.toLinearMap ∘ₗ ψ j) (u j) = e (∑ j, ψ j (u j)) := by simp
  rw [h, hψ, LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h1
    have h2 : ∀ i, u i = u (Fin.last s) := by
      intro i
      induction i using Fin.lastCases with
      | last => rfl
      | cast i => exact sub_eq_zero.1 (congrFun h1 i)
    exact fun i j => (h2 i).trans (h2 j).symm
  · intro h1
    funext i
    exact sub_eq_zero.2 (h1 _ _)

end LecturesOnDiscreteGeometry
