module

public import TopComb.ColorfulIntersections.Defs
public import TopComb.Convex.StrongGeneralPosition
public import TopComb.Simplicial.Geometric

/-!
# Families of the largest size without Tverberg partition

* `exists_points_not_hasTverbergPartition`: for `t, k ≥ 1` there are `(t + 1) (k - 1)` distinct
  points in `ℝ^t` without Tverberg partition into `k` parts, namely points in strong general
  position.
* `exists_colorful_not_hasTverbergPartition`: for `t, k ≥ 1` there are `m` families of
  `(t + 1) (k - 1)` distinct convex sets in a real vector space of dimension `m t` with the colorful
  intersection property, none of which has a Tverberg partition into `k` parts. The `i`-th family
  consists of the preimages of the points under the `i`-th projection `(ℝ^t)^m → ℝ^t`. So the number
  of sets in the theorem of Dobbins, Holmsen and Lee is optimal if `m` divides `d` (Remark 1.3 of
  arXiv:2403.14909, *Colorful intersections and Tverberg partitions*).
-/

@[expose] public section

open Function Set Module

namespace TopComb.ColorfulIntersections

/-- For every `N` there are `N` points in general position in `ℝ^t`, `t ≥ 1`: at most `t + 1` of
them are affinely independent. They are taken from the moment curve. -/
theorem exists_finset_card_eq_affineIndependent {t : ℕ} (ht : 1 ≤ t) (N : ℕ) :
    ∃ X : Finset (Fin t → ℝ), X.card = N ∧
      ∀ T ⊆ X, T.card ≤ t + 1 → AffineIndependent ℝ ((↑) : T → Fin t → ℝ) := by
  classical
  let p (s : ℝ) : Fin t → ℝ := WithLp.linearEquiv 2 ℝ (Fin t → ℝ) (Polytope.momentPt t s)
  have hp (U : Finset ℝ) (hU : U.card ≤ t + 1) : AffineIndependent ℝ fun s : U => p s :=
    (Simplicial.affineIndependent_momentPt hU).map'
      (WithLp.linearEquiv 2 ℝ (Fin t → ℝ)).toLinearMap.toAffineMap
      (WithLp.linearEquiv 2 ℝ (Fin t → ℝ)).injective
  have hinj : Injective p := fun a b hab => by
    have h := (hp {a, b} (Finset.card_le_two.trans (by omega))).injective
      (a₁ := ⟨a, by simp⟩) (a₂ := ⟨b, by simp⟩) hab
    exact congrArg Subtype.val h
  refine ⟨(Finset.range N).image fun i : ℕ => p i, ?_, fun T hT hTc => ?_⟩
  · exact (Finset.card_image_of_injective _ (hinj.comp Nat.cast_injective)).trans
      (Finset.card_range N)
  · obtain ⟨S, -, rfl⟩ := Finset.subset_image_iff.1 hT
    have hU : ((S.image fun i : ℕ => (i : ℝ)) : Finset ℝ).card ≤ t + 1 := by
      rw [← Finset.card_image_of_injective _ hinj, Finset.image_image]
      exact hTc
    have h := (hp _ hU).range
    have hr : (range fun s : (S.image fun i : ℕ => (i : ℝ) : Finset ℝ) => p s) =
        ((S.image fun i : ℕ => p i : Finset (Fin t → ℝ)) : Set (Fin t → ℝ)) := by
      ext y
      simp
    rw [hr] at h
    exact h

/-- **Points without Tverberg partition**: for `t, k ≥ 1` there are `(t + 1) (k - 1)` distinct
points in `ℝ^t` that have no Tverberg partition into `k` parts. The points are in strong general
position. -/
theorem exists_points_not_hasTverbergPartition {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    ∃ x : Fin ((t + 1) * (k - 1)) → Fin t → ℝ, Injective x ∧
      ¬ HasTverbergPartition (fun v => {x v}) k := by
  classical
  obtain ⟨N, -, hN⟩ :=
    exists_subset_strongGeneralPosition_fullyIndependent t ((t + 1) * (k - 1))
  obtain ⟨X, hXN, hX⟩ := exists_finset_card_eq_affineIndependent ht N
  obtain ⟨P, -, hP, hgen, -⟩ := hN X hXN hX
  let e : Fin ((t + 1) * (k - 1)) ≃ P := (P.equivFinOfCardEq hP).symm
  have hinj : Injective fun v => (e v : Fin t → ℝ) := Subtype.val_injective.comp e.injective
  refine ⟨fun v => e v, hinj, ?_⟩
  rintro ⟨φ, hφ, y, hy⟩
  let s (j : Fin k) : Finset (Fin ((t + 1) * (k - 1))) := {v | φ v = j}
  let Q (j : Fin k) : Finset (Fin t → ℝ) := (s j).image fun v => (e v : Fin t → ℝ)
  have hQ (j : Fin k) : (Q j).card = (s j).card := Finset.card_image_of_injective _ hinj
  have hdisj : Pairwise (Disjoint on Q) := fun i j hij => by
    refine (Finset.disjoint_image hinj).2 (Finset.disjoint_left.2 fun v hi hj => hij ?_)
    exact (Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2
  have hdim := hgen k hk Q (fun j x hx => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact (e v).2) hdisj
  have hyQ : y ∈ ⨅ j, affineSpan ℝ (Q j : Set (Fin t → ℝ)) := by
    rw [AffineSubspace.mem_iInf_iff]
    intro j
    refine convexHull_subset_affineSpan _ (convexHull_mono ?_ (mem_iInter.1 hy j))
    refine iUnion₂_subset fun v hv => singleton_subset_iff.2 ?_
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simpa [s] using hv))
  have h0 : 0 ≤ affDim (⨅ j, affineSpan ℝ (Q j : Set (Fin t → ℝ))) := by
    rw [affDim, ite_eq_left ⟨y, hyQ⟩]
    exact Int.natCast_nonneg _
  have hle (j : Fin k) : affDim (affineSpan ℝ (Q j : Set (Fin t → ℝ))) ≤ (s j).card - 1 := by
    obtain ⟨v, hv⟩ := hφ j
    have hpos : 0 < (s j).card := Finset.card_pos.2 ⟨v, by simpa [s] using hv⟩
    have h := finrank_vectorSpan_image_finset_le ℝ (fun v => (e v : Fin t → ℝ)) (s j)
      (n := (s j).card - 1) (by omega)
    rw [affDim]
    split_ifs
    · rw [direction_affineSpan]
      change ((finrank ℝ (vectorSpan ℝ (Q j : Set (Fin t → ℝ))) : ℕ) : ℤ) ≤ _
      change finrank ℝ (vectorSpan ℝ (Q j : Set (Fin t → ℝ))) ≤ _ at h
      omega
    · omega
  have hsum : ∑ j, (s j).card = (t + 1) * (k - 1) := by
    rw [← Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_coe.2 (Finset.mem_univ (φ v)),
      Finset.card_univ, Fintype.card_fin]
  have hsum' : ∑ j, ((s j).card : ℤ) = (t + 1) * (k - 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) hsum
    push_cast [Nat.cast_sub hk] at h
    exact h
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j
  rw [Finset.sum_sub_distrib, hsum'] at h1
  rw [hdim, Finset.sum_sub_distrib] at h0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0 h1
  rcases le_max_iff.1 h0 with h | h
  · omega
  · linarith

/-- **The number of sets is optimal if `m` divides `d`** (Remark 1.3 of arXiv:2403.14909). For
`t, k ≥ 1` a real vector space of dimension `d = m t` has `m` families of
`(d / m + 1) (k - 1) = (t + 1) (k - 1)` distinct convex sets with the colorful intersection property
such that none of the families has a Tverberg partition into `k` parts. -/
theorem exists_colorful_not_hasTverbergPartition {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {m t k : ℕ} (hE : finrank ℝ E = m * t) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    ∃ C : Fin m → Fin ((t + 1) * (k - 1)) → Set E, (∀ i, Injective (C i)) ∧
      (∀ i v, Convex ℝ (C i v)) ∧ ColorfulIntersectionProperty C ∧
      ∀ i, ¬ HasTverbergPartition (C i) k := by
  obtain ⟨x, hx, hxk⟩ := exists_points_not_hasTverbergPartition ht hk
  let e : E ≃ₗ[ℝ] (Fin m → Fin t → ℝ) := LinearEquiv.ofFinrankEq _ _ (by
    rw [hE, finrank_pi_fintype]
    simp)
  let f (i : Fin m) : E →ₗ[ℝ] (Fin t → ℝ) := LinearMap.proj i ∘ₗ e.toLinearMap
  have hf (y : Fin m → Fin t → ℝ) (i : Fin m) : f i (e.symm y) = y i := by simp [f]
  refine ⟨fun i v => f i ⁻¹' {x v}, fun i v w hvw => ?_, fun i v => ?_, fun a => ?_, fun i h => ?_⟩
  · have h : e.symm (fun _ => x v) ∈ f i ⁻¹' {x v} := hf _ i
    have h' : e.symm (fun _ => x v) ∈ f i ⁻¹' {x w} := by
      rw [← show f i ⁻¹' {x v} = f i ⁻¹' {x w} from hvw]
      exact h
    exact hx ((hf _ i).symm.trans h')
  · exact (convex_singleton _).linear_preimage _
  · exact ⟨e.symm fun i => x (a i), mem_iInter.2 fun i => hf _ i⟩
  · exact hxk ((h.image (f i).toAffineMap).mono fun v => image_preimage_subset _ _)

end TopComb.ColorfulIntersections
