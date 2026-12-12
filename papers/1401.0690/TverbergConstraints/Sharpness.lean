module

public import TopComb.Tverberg.Constraints.Sarkaria
public import TopComb.Tverberg.Constraints.Affine
public import TopComb.Prescribable.Exact
public import TverbergConstraints.Unavoidable
public import TverbergConstraints.Dimensions

@[expose] public section

/-!
# Sharpness of the vertex bound, the negative half of Example 1, and Question 1

* **Discussion before Theorem 6.3**: for `k < d` the bound `N + 1 > ⌊(r−1)/(j−1)⌋ (d+2)` is
  necessary, by Sarkaria's configuration (`TopComb.exists_sarkaria_config`); for `j = 2` the bound
  `N + 1 > (r−1)(d+2)` of Theorem 6.3 is optimal (`optimal_j_two`, `optimal_j_two_affine`).
* **Example 1**, the negative half: ten points of `ℝ³` need not contain three pairwise disjoint
  triples whose convex hulls meet (`example_1_not_ten`), also for ten distinct points
  (`example_1_not_ten_injective`). The distinct points are a small perturbation of Sarkaria's
  configuration: the configurations that admit such triples form a closed set
  (`isClosed_triples_meet`), and injective configurations are dense
  (`exists_injective_mem_of_isOpen`).
* **Question 1** as a proposition (`Question_1`), with the two cases that are known: prime powers
  `r` (`question_1_of_isPrimePow`, from Theorem 4.3) and no constraints (`question_1_of_c_zero`,
  from the affine Tverberg theorem).
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

/-- Sarkaria's configuration for `j = 2` in terms of prescribability: for `k < d` and
`N + 1 ≤ (r − 1)(d + 2)`, the uniform dimension bound `k` is not affinely prescribable on
`Δ_N` (discussion before Theorem 6.3; `TopComb.exists_sarkaria_config_two`). -/
theorem not_affPrescribableAt_of_le {r k d N : ℕ} (hkd : k < d)
    (hN : N + 1 ≤ (r - 1) * (d + 2)) : ¬ AffPrescribableAt r d N (fun _ => k) := by
  obtain ⟨p, hp⟩ := exists_sarkaria_config_two (r := r) hkd hN
  intro h
  obtain ⟨σ, ⟨hσ, hdisj⟩, hmeet⟩ := h p
  exact hp σ (fun i => (hσ i).1) hdisj (fun i => (hσ i).2) hmeet

/-- The bound `N + 1 > (r−1)(d+2)` of **Theorem 6.3** is optimal (discussion before Theorem 6.3):
for a prime power `r`, `k ≥ ⌈(r−1)d/r⌉` and `k < d`, every continuous map `Δ_N → ℝ^d` maps `r`
pairwise disjoint faces of dimension at most `k` to sets with a common point if and only if
`N ≥ (r−1)(d+2)`. -/
theorem optimal_j_two {r d k N : ℕ} (hpp : IsPrimePow r) (hk : (r - 1) * d ≤ r * k)
    (hkd : k < d) : TopPrescribableAt r d N (fun _ => k) ↔ (r - 1) * (d + 2) ≤ N := by
  refine ⟨fun h => ?_, theorem_6_3 hpp hk⟩
  by_contra hN
  exact not_affPrescribableAt_of_le hkd (by omega) h.affPrescribableAt

/-- The affine form of `optimal_j_two`: the same bound is necessary and sufficient for affine
maps. -/
theorem optimal_j_two_affine {r d k N : ℕ} (hpp : IsPrimePow r) (hk : (r - 1) * d ≤ r * k)
    (hkd : k < d) : AffPrescribableAt r d N (fun _ => k) ↔ (r - 1) * (d + 2) ≤ N := by
  refine ⟨fun h => ?_, fun hN => (theorem_6_3 hpp hk hN).affPrescribableAt⟩
  by_contra hN
  exact not_affPrescribableAt_of_le hkd (by omega) h

/-- **Example 1**, the negative half: ten points are not sufficient. There are ten points
`p₀, …, p₉` of `ℝ³` (Sarkaria's configuration, with repeated points) such that no three pairwise
disjoint sets of three of them have convex hulls with a common point. -/
theorem example_1_not_ten : ∃ p : Fin 10 → Fin 3 → ℝ,
    ¬ ∃ X : Fin 3 → Finset (Fin 10), (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, #(X i) = 3) ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin 10)))).Nonempty := by
  obtain ⟨p, hp⟩ := exists_sarkaria_config_two (r := 3) (d := 3) (N := 9) (k := 2)
    (by norm_num) (by norm_num)
  refine ⟨p, fun ⟨X, hdisj, hcard, y, hy⟩ => hp X (fun i => ?_) hdisj
    (fun i => (hcard i).le) ⟨y, fun i => ?_⟩⟩
  · exact Finset.card_pos.1 (by rw [hcard i]; norm_num)
  · rw [affMap_image_face]
    exact Set.mem_iInter.1 hy i

/-- For fixed index sets `X i`, the point configurations whose convex hulls `conv (p '' X i)`
share a point form a closed set. -/
theorem isClosed_triples_meet {n r d : ℕ} (X : Fin r → Finset (Fin n)) :
    IsClosed {p : Fin n → Fin d → ℝ |
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin n)))).Nonempty} := by
  let κ := Σ i : Fin r, {k // k ∈ X i}
  let e := Fintype.equivFin κ
  let c : Fin (Fintype.card κ) → Fin r := fun a => (e.symm a).1
  let Φ : (Fin n → Fin d → ℝ) → Fin (Fintype.card κ) → Fin d → ℝ :=
    fun p a => p (e.symm a).2.1
  have himage : ∀ p i, Φ p '' {a | c a = i} = p '' (X i : Set (Fin n)) := by
    intro p i
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨⟨i', k, hk⟩, rfl⟩ := e.surjective a
      have hi : i' = i := by simpa [c] using ha
      subst hi
      refine ⟨k, hk, ?_⟩
      show p k = p (e.symm (e _)).2.1
      rw [Equiv.symm_apply_apply]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨e ⟨i, ⟨k, hk⟩⟩, by simp [c], ?_⟩
      show p (e.symm (e _)).2.1 = p k
      rw [Equiv.symm_apply_apply]
  have hset : {p : Fin n → Fin d → ℝ |
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin n)))).Nonempty} =
      Φ ⁻¹' {z | ∃ y, ∀ j, y ∈ convexHull ℝ (z '' {k | c k = j})} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, himage, Set.Nonempty, Set.mem_iInter]
  rw [hset]
  exact (isClosed_occursAt c d).preimage (continuous_pi fun a => continuous_apply _)

/-- Injective configurations are dense: every open set of configurations of `n` points of `ℝ^d`,
`d ≥ 1`, contains one with distinct points. -/
theorem exists_injective_mem_of_isOpen {n d : ℕ} (hd : 0 < d) {U : Set (Fin n → Fin d → ℝ)}
    (hU : IsOpen U) {p₀ : Fin n → Fin d → ℝ} (hp₀ : p₀ ∈ U) :
    ∃ p ∈ U, Function.Injective p := by
  let u : Fin n → Fin d → ℝ := fun v _ => ((v : ℕ) : ℝ)
  let γ : ℝ → Fin n → Fin d → ℝ := fun ε => p₀ + ε • u
  have hγ : Continuous γ := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) 0 (by simpa [γ] using hp₀)
  let bad : Set ℝ := ⋃ v : Fin n, ⋃ w : Fin n, ⋃ _ : v ≠ w, {ε | γ ε v = γ ε w}
  have hbad : bad.Finite := by
    refine Set.finite_iUnion fun v => Set.finite_iUnion fun w => Set.finite_iUnion fun hvw => ?_
    refine Set.Subsingleton.finite fun ε₁ h₁ ε₂ h₂ => ?_
    have e₁ := congrFun (h₁ : γ ε₁ v = γ ε₁ w) ⟨0, hd⟩
    have e₂ := congrFun (h₂ : γ ε₂ v = γ ε₂ w) ⟨0, hd⟩
    simp only [γ, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e₁ e₂
    have hvw' : ((v : ℕ) : ℝ) - (w : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun h => hvw (Fin.ext (Nat.cast_injective h))
    have : (ε₁ - ε₂) * (((v : ℕ) : ℝ) - (w : ℕ)) = 0 := by linear_combination e₁ - e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hvw')
  obtain ⟨ε, hε, hεbad⟩ := ((Set.Ioo_infinite hδ).sdiff hbad).nonempty
  refine ⟨γ ε, hball ?_, fun v w hvw => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact hε.2
  · by_contra hne
    exact hεbad (Set.mem_iUnion.2 ⟨v, Set.mem_iUnion.2 ⟨w, Set.mem_iUnion.2 ⟨hne, hvw⟩⟩⟩)

/-- **Example 1**, the negative half, for ten distinct points: there are ten distinct points of
`ℝ³` such that no three pairwise disjoint sets of three of them have convex hulls with a common
point. -/
theorem example_1_not_ten_injective : ∃ p : Fin 10 → Fin 3 → ℝ, Function.Injective p ∧
    ¬ ∃ X : Fin 3 → Finset (Fin 10), (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, #(X i) = 3) ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin 10)))).Nonempty := by
  let P : (Fin 3 → Finset (Fin 10)) → Prop := fun X =>
    (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ i, #(X i) = 3
  have hclosed : IsClosed {p : Fin 10 → Fin 3 → ℝ | ∃ X, P X ∧
      (⋂ i, convexHull ℝ (p '' (X i : Set (Fin 10)))).Nonempty} := by
    have : {p : Fin 10 → Fin 3 → ℝ | ∃ X, P X ∧
        (⋂ i, convexHull ℝ (p '' (X i : Set (Fin 10)))).Nonempty} =
        ⋃ X, {_p : Fin 10 → Fin 3 → ℝ | P X} ∩
          {p | (⋂ i, convexHull ℝ (p '' (X i : Set (Fin 10)))).Nonempty} := by
      ext p
      simp
    rw [this]
    exact isClosed_iUnion_of_finite fun X => isClosed_const.inter (isClosed_triples_meet X)
  obtain ⟨p₀, hp₀⟩ := example_1_not_ten
  obtain ⟨p, hp, hinj⟩ := exists_injective_mem_of_isOpen (by norm_num) hclosed.isOpen_compl
    (p₀ := p₀) (fun ⟨X, hX, hmeet⟩ => hp₀ ⟨X, hX.1, hX.2, hmeet⟩)
  exact ⟨p, hinj, fun ⟨X, hdisj, hcard, hmeet⟩ => hp ⟨X, ⟨hdisj, hcard⟩, hmeet⟩⟩

/-- The conclusion of Theorem 4.3 for affine maps, at fixed `r`, `d`, `c`, `N`: for every affine
map `f : Δ_N → ℝ^d` and Tverberg unavoidable subcomplexes `Σ₁, …, Σ_c` for `f`, there are `r`
pairwise disjoint faces in `Σ₁ ∩ ⋯ ∩ Σ_c` whose images meet. -/
def Question1At (r d c N : ℕ) : Prop :=
  ∀ (p : Fin (N + 1) → Fin d → ℝ) (K : Fin c → Cx N),
    (∀ t, TvUnavoidable r (affMap p) (K t)) →
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition (affMap p) σ ∧ ∀ i t, σ i ∈ (K t).faces

/-- **Question 1**: does Theorem 4.3 remain true for `r` an arbitrary positive integer and `f`
affine? As a proposition: for all `r ≥ 1`, `d ≥ 1`, `c ≥ 1` and `N ≥ (r−1)(d+1+c)`, the affine
conclusion `Question1At r d c N` holds. -/
def Question_1 : Prop :=
  ∀ r d c N : ℕ, 1 ≤ r → 1 ≤ d → 1 ≤ c → (r - 1) * (d + 1 + c) ≤ N → Question1At r d c N

/-- **Question 1** for prime powers `r`: this is Theorem 4.3 for affine maps. -/
theorem question_1_of_isPrimePow {r d c N : ℕ} (hpp : IsPrimePow r)
    (hN : (r - 1) * (d + 1 + c) ≤ N) : Question1At r d c N := fun p K hK =>
  theorem_4_3 hpp hN (affMap p) (continuous_affMap p).continuousOn K hK

/-- **Question 1** without constraints (`c = 0`): this is the affine Tverberg theorem, for every
`r ≥ 1`. -/
theorem question_1_of_c_zero {r d N : ℕ} (hr : 1 ≤ r) (hN : (r - 1) * (d + 1) ≤ N) :
    Question1At r d 0 N := fun p _ _ => by
  obtain ⟨σ, hσ⟩ := affine_tverberg hr hN p
  exact ⟨σ, hσ, fun _ t => t.elim0⟩

end TverbergConstraints
