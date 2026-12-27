module

public import TopComb.Convex.GenericConfigurations
public import TopComb.Convex.TverbergCenterSharp
public import TopComb.Por.Occurs
public import TopComb.Prescribable.Exact
public import TopComb.Tverberg.ManyPartitions

/-!
# Chapter 8: The number of Tverberg partitions

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.3, p. 205.
-/

public section

open Finset MeasureTheory TopComb

namespace LecturesOnDiscreteGeometry

/-- For points in strong general position every family of `r` disjoint sets of indices whose convex
hulls have a common point contains all `(d + 1) (r - 1) + 1` indices. -/
private theorem covers_of_strongGenPos {d r : ℕ} (hr : 1 ≤ r)
    {p : Fin ((d + 1) * (r - 1) + 1) → Fin d → ℝ} (hp : StrongGenPos p)
    {T : Finset (Finset (Fin ((d + 1) * (r - 1) + 1)))} (hT : #T = r)
    (hdisj : (T : Set (Finset (Fin ((d + 1) * (r - 1) + 1)))).Pairwise Disjoint)
    (hne : (⋂ F ∈ T, convexHull ℝ (p '' F)).Nonempty) (i) : ∃ F ∈ T, i ∈ F := by
  classical
  by_contra! hi
  let e := (T.equivFinOfCardEq hT).symm
  have hd : ∀ a b, a ≠ b → Disjoint (e a : Finset (Fin ((d + 1) * (r - 1) + 1))) (e b) :=
    fun a b hab => hdisj (e a).2 (e b).2 (Subtype.coe_injective.ne (e.injective.ne hab))
  refine hp.not_nonempty_iInter_convexHull hr (fun a => (e a).1) hd ?_ ?_
  · rw [← card_biUnion fun a _ b _ hab => hd a b hab, mul_comm (r - 1)]
    refine Nat.lt_succ_iff.1 (lt_of_lt_of_eq (card_lt_univ_of_notMem (x := i) ?_) (by simp))
    simpa using fun a => hi _ (e a).2
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, Set.mem_iInter.2 fun a => Set.mem_iInter₂.1 hx _ (e a).2⟩

/-- For a partition `T` of the indices the configurations for which the convex hulls of the parts
have a common point form a closed set. -/
private theorem isClosed_nonempty_iInter {d r n : ℕ} {T : Finset (Finset (Fin n))} (hT : #T = r)
    (hdisj : (T : Set (Finset (Fin n))).Pairwise Disjoint) (hcov : ∀ i, ∃ F ∈ T, i ∈ F) :
    IsClosed {p : Fin n → Fin d → ℝ | (⋂ F ∈ T, convexHull ℝ (p '' F)).Nonempty} := by
  classical
  let e := T.equivFinOfCardEq hT
  choose G hG hiG using hcov
  convert TopComb.isClosed_occursAt (r := r) (fun i => e ⟨G i, hG i⟩) d using 1
  ext p
  have h : ∀ a, {k | e ⟨G k, hG k⟩ = a} = ((e.symm a).1 : Set (Fin n)) := fun a => by
    ext k
    rw [Set.mem_ofPred_eq, ← Equiv.eq_symm_apply, mem_coe, Subtype.ext_iff]
    refine ⟨fun h => h ▸ hiG k, fun h => ?_⟩
    by_contra hne
    exact disjoint_left.1 (hdisj (hG k) (e.symm a).2 hne) (hiG k) h
  simp only [Set.mem_ofPred_eq, h, Set.Nonempty, Set.mem_iInter]
  refine exists_congr fun y => ⟨fun hy a => hy _ (e.symm a).2, fun hy F hF => ?_⟩
  simpa using hy (e ⟨F, hF⟩)

/-- **The bound of Vučić and Živaljević** (p. 205). Let `r` be a prime number and let `p` be a
sequence of `(d + 1) (r - 1) + 1` points in `ℝ^d`. The number of the partitions of the set of all
indices into `r` nonempty sets for which the convex hulls of the corresponding points have a common
point is at least `(1 / (r - 1)!) (r / 2)^((d + 1) (r - 1) / 2)`. No general position is needed. -/
theorem page_205_many_partitions {d r : ℕ} (hr : r.Prime)
    (p : Fin ((d + 1) * (r - 1) + 1) → Fin d → ℝ) :
    1 / ((r - 1).factorial : ℝ) * ((r : ℝ) / 2) ^ ((((d + 1) * (r - 1) : ℕ) : ℝ) / 2) ≤
      {T : Finset (Finset (Fin ((d + 1) * (r - 1) + 1))) | #T = r ∧ (∀ F ∈ T, F.Nonempty) ∧
        (T : Set (Finset (Fin ((d + 1) * (r - 1) + 1)))).Pairwise Disjoint ∧
          (∀ i, ∃ F ∈ T, i ∈ F) ∧ (⋂ F ∈ T, convexHull ℝ (p '' F)).Nonempty}.ncard := by
  classical
  have key : ∀ q : Fin ((d + 1) * (r - 1) + 1) → Fin d → ℝ,
      1 / ((r - 1).factorial : ℝ) * ((r : ℝ) / 2) ^ ((((d + 1) * (r - 1) : ℕ) : ℝ) / 2) ≤
        {T : Finset (Finset (Fin ((d + 1) * (r - 1) + 1))) | #T = r ∧ (∀ F ∈ T, F.Nonempty) ∧
          (T : Set (Finset (Fin ((d + 1) * (r - 1) + 1)))).Pairwise Disjoint ∧
            (⋂ F ∈ T, convexHull ℝ (q '' F)).Nonempty}.ncard := fun q => by
    have h := ManyTverberg.many_tverberg_partitions hr (affMap q) (continuous_affMap _).continuousOn
    simpa only [ManyTverberg.tverbergSets, affMap_image_face] using h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine (key p).trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    rintro T ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun i => ?_, h4⟩
    by_contra! hi
    have h5 : #T ≤ #(T.biUnion fun F => F) := by
      rw [card_biUnion fun a ha b hb hab => h3 ha hb hab, card_eq_sum_ones]
      exact sum_le_sum fun F hF => (h2 F hF).card_pos
    have h6 : #(T.biUnion fun F => F) < Fintype.card (Fin ((0 + 1) * (r - 1) + 1)) :=
      card_lt_univ_of_notMem (x := i) (by simpa using hi)
    have h7 := hr.one_le
    rw [Fintype.card_fin] at h6
    omega
  · let P : Finset (Finset (Fin ((d + 1) * (r - 1) + 1))) → Prop := fun T =>
      #T = r ∧ (T : Set (Finset (Fin ((d + 1) * (r - 1) + 1)))).Pairwise Disjoint ∧
        ∀ i, ∃ F ∈ T, i ∈ F
    let K : Finset (Finset (Fin ((d + 1) * (r - 1) + 1))) →
        Set (Fin ((d + 1) * (r - 1) + 1) → Fin d → ℝ) := fun T =>
      {q | (⋂ F ∈ T, convexHull ℝ (q '' F)).Nonempty}
    let U := ⋂ T ∈ {T | P T ∧ p ∉ K T}, (K T)ᶜ
    have hU : IsOpen U := (Set.toFinite _).isOpen_biInter fun T hT =>
      (isClosed_nonempty_iInter hT.1.1 hT.1.2.1 hT.1.2.2).isOpen_compl
    have hpU : p ∈ U := Set.mem_iInter₂.2 fun T hT => hT.2
    let φ : (Fin ((d + 1) * (r - 1) + 1) → EuclideanSpace ℝ (Fin d)) →
        Fin ((d + 1) * (r - 1) + 1) → Fin d → ℝ := fun q i => WithLp.ofLp (q i)
    have hφ : Continuous φ := by fun_prop
    obtain ⟨q, hqU, hq⟩ := (Measure.dense_of_ae (ae_strongGenPos hd _)).inter_open_nonempty _
      (hU.preimage hφ) ⟨fun i => WithLp.toLp 2 (p i), hpU⟩
    refine (key (φ q)).trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    rintro T ⟨h1, h2, h3, h4⟩
    have h5 := covers_of_strongGenPos hr.one_le hq h1 h3 h4
    refine ⟨h1, h2, h3, h5, ?_⟩
    by_contra h6
    exact Set.mem_iInter₂.1 hqU T ⟨⟨h1, h3, h5⟩, h6⟩ h4

end LecturesOnDiscreteGeometry
