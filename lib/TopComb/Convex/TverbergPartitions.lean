module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

/-!
# Counting Tverberg partitions

For a finite family `x : ι → E` of points, `tverbergPartitions x r` is the set of partitions of the
index set `ι` into `r` nonempty parts whose convex hulls have a common point. The parts are not
labeled. The same partitions with labeled parts are the maps `c : ι → Fin r` for which the convex
hulls of the classes `c⁻¹(j)` have a common point, and every partition has `r!` labelings
(`factorial_mul_ncard_tverbergPartitions`).
-/

noncomputable section

open Finset

namespace TopComb

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The unordered partitions of the index set into `r` nonempty parts whose convex hulls have a
common point. -/
def tverbergPartitions [AddCommGroup E] [Module ℝ E] (x : ι → E) (r : ℕ) :
    Set (Finpartition (univ : Finset ι)) :=
  {P | #P.parts = r ∧ (⋂ S ∈ P.parts, convexHull ℝ (x '' (S : Set ι))).Nonempty}

/-- The convex hulls of the classes `c⁻¹(j)` of `c : ι → Fin r` have a common point. -/
def HullsMeet [AddCommGroup E] [Module ℝ E] (c : ι → Fin r) (x : ι → E) : Prop :=
  ∃ y, ∀ j, y ∈ convexHull ℝ (x '' {k | c k = j})

/-- The labeling of the points of a partition that is given by a numbering of its parts. -/
def labeling (P : Finpartition (univ : Finset ι)) (σ : Fin r ≃ P.parts) : ι → Fin r :=
  fun k => σ.symm ⟨P.part k, P.part_mem.2 (mem_univ k)⟩

theorem filter_labeling (P : Finpartition (univ : Finset ι)) (σ : Fin r ≃ P.parts) (j : Fin r) :
    {k | labeling P σ k = j} = ((σ j : Finset ι) : Set ι) := by
  ext k
  simp only [Set.mem_ofPred_eq, labeling, Equiv.symm_apply_eq, mem_coe, Subtype.ext_iff]
  exact P.part_eq_iff_mem (σ j).2

theorem labeling_injective : Function.Injective
    (fun p : Σ P : Finpartition (univ : Finset ι), Fin r ≃ P.parts => labeling p.1 p.2) := by
  rintro ⟨P, σ⟩ ⟨Q, τ⟩ h
  have h1 : ∀ j, (σ j : Finset ι) = τ j := fun j => by
    rw [← coe_inj, ← filter_labeling, ← filter_labeling]
    simp only at h
    rw [h]
  obtain rfl : P = Q := by
    ext S
    constructor
    · intro hS
      have := h1 (σ.symm ⟨S, hS⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [show S = _ from this]
      exact (τ _).2
    · intro hS
      have := h1 (τ.symm ⟨S, hS⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [← show _ = S from this]
      exact (σ _).2
  obtain rfl : σ = τ := Equiv.ext fun j => Subtype.ext (h1 j)
  rfl

/-- Every map onto `Fin r` is a labeling of the partition into its fibers. -/
theorem exists_labeling {c : ι → Fin r} (hc : Function.Surjective c) :
    ∃ (P : Finpartition (univ : Finset ι)) (σ : Fin r ≃ P.parts), labeling P σ = c := by
  let P : Finpartition (univ : Finset ι) := Finpartition.ofExistsUnique
    (univ.image fun j => ({k | c k = j} : Finset ι)) (fun p _ => subset_univ p)
    (fun k _ => ⟨({k' | c k' = c k} : Finset ι), ⟨mem_image.2 ⟨c k, mem_univ _, rfl⟩, by simp⟩, by
      rintro t ⟨ht, hk⟩
      obtain ⟨j, -, rfl⟩ := mem_image.1 ht
      rw [mem_filter] at hk
      rw [hk.2]⟩)
    (fun h => by
      obtain ⟨j, -, hj⟩ := mem_image.1 h
      obtain ⟨k, hk⟩ := hc j
      exact notMem_empty k (hj ▸ mem_filter.2 ⟨mem_univ _, hk⟩))
  let f : Fin r → P.parts := fun j => ⟨({k | c k = j} : Finset ι), mem_image.2 ⟨j, mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun S => ?_⟩
    · obtain ⟨k, hk⟩ := hc i
      have : k ∈ (f i : Finset ι) := mem_filter.2 ⟨mem_univ _, hk⟩
      rw [hij] at this
      exact hk.symm.trans (mem_filter.1 this).2
    · obtain ⟨j, -, hj⟩ := mem_image.1 S.2
      exact ⟨j, Subtype.ext hj⟩
  refine ⟨P, Equiv.ofBijective f hf, funext fun k => ?_⟩
  have h := filter_labeling P (Equiv.ofBijective f hf) (c k)
  have hk : k ∈ ((Equiv.ofBijective f hf (c k) : Finset ι) : Set ι) := by
    simp [f]
  rwa [← h] at hk

/-- **Labeled and unlabeled Tverberg partitions**: every partition into `r` parts whose
convex hulls meet comes from `r!` maps `c : ι → Fin r`. -/
theorem factorial_mul_ncard_tverbergPartitions [AddCommGroup E] [Module ℝ E] (x : ι → E) (r : ℕ) :
    r.factorial * (tverbergPartitions x r).ncard =
      {c : ι → Fin r | HullsMeet c x}.ncard := by
  classical
  have key : {c : ι → Fin r | HullsMeet c x} =
      (fun p : Σ P : Finpartition (univ : Finset ι), Fin r ≃ P.parts => labeling p.1 p.2) ''
        {p | p.1 ∈ tverbergPartitions x r} := by
    ext c
    constructor
    · rintro ⟨y, hy⟩
      have hc : Function.Surjective c := fun j => by
        obtain ⟨_, ⟨k, hk, -⟩⟩ := convexHull_nonempty_iff.1 ⟨y, hy j⟩
        exact ⟨k, hk⟩
      obtain ⟨P, σ, rfl⟩ := exists_labeling hc
      refine ⟨⟨P, σ⟩, ⟨?_, y, ?_⟩, rfl⟩
      · rw [← Fintype.card_coe, ← Fintype.card_congr σ, Fintype.card_fin]
      · refine Set.mem_iInter₂.2 fun S hS => ?_
        have := hy (σ.symm ⟨S, hS⟩)
        rwa [filter_labeling, Equiv.apply_symm_apply] at this
    · rintro ⟨⟨P, σ⟩, ⟨-, y, hy⟩, rfl⟩
      refine ⟨y, fun j => ?_⟩
      rw [filter_labeling]
      exact Set.mem_iInter₂.1 hy _ (σ j).2
  rw [key, Set.ncard_image_of_injective _ labeling_injective, Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card']
  have h1 : ({p : Σ P : Finpartition (univ : Finset ι), Fin r ≃ P.parts |
      p.1 ∈ tverbergPartitions x r}).toFinset =
      (tverbergPartitions x r).toFinset.sigma fun _ => univ := by
    ext p
    simp
  rw [h1, card_sigma, sum_const_nat (m := r.factorial), mul_comm]
  intro P hP
  have hP' : #P.parts = r := (Set.mem_toFinset.1 hP).1
  rw [card_univ, Fintype.card_equiv (finCongr hP'.symm |>.trans (Fintype.equivFinOfCardEq
    (Fintype.card_coe _)).symm), Fintype.card_fin]

end TopComb
