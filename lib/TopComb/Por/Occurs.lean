module

public import TopComb.Prescribable.Inputs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Occurring partitions form a closed set (the limiting argument for Pór's theorem)

* `mem_convexHull_image_iff`: weights for a point of the convex hull of an indexed family.
* `isClosed_occurs`: the set of sequences in which a partition occurs is closed. With the density
  from Pór's theorem (`PorStatement`), a colorful partition then occurs in **every** sequence of
  length `M` (the "standard limiting argument" of arXiv:2612.02152, §9), including sequences with
  repeated points.
* `porInput_one`: sanity check, Pór's input holds trivially for `r = 1`.

These were proved for 2612.02152 (`Results/Affine.lean` of that formalization), where they give
Theorems 9.2 and 1.8; `exists_dense_occurs_of_colorful` (`Por/Main.lean`) is Pór's theorem.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-- Weights for a point of the convex hull of an indexed finite family: `y ∈ conv (z '' A)` iff
`y` is a convex combination of the `z k` with weights supported on `A`. (The family `z` need not
be injective.) -/
theorem mem_convexHull_image_iff {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (z : ι → E) (A : Set ι) (y : E) :
    y ∈ convexHull ℝ (z '' A) ↔ ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ A → w k = 0) ∧
      ∑ k, w k = 1 ∧ ∑ k, w k • z k = y := by
  classical
  constructor
  · intro hy
    suffices H : convexHull ℝ (z '' A) ⊆ {y' | ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧
        (∀ k, k ∉ A → w k = 0) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • z k = y'} from H hy
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨Pi.single k 1, fun i => ?_, fun i hi => ?_, by simp, by simp [Pi.single_apply]⟩
      · by_cases h : i = k
        · subst h
          simp
        · simp [h]
      · have : i ≠ k := by
          rintro rfl
          exact hi hk
        simp [this]
    · rintro _ ⟨w₁, h0₁, hA₁, h1₁, rfl⟩ _ ⟨w₂, h0₂, hA₂, h1₂, rfl⟩ a b ha hb hab
      refine ⟨a • w₁ + b • w₂, fun k => ?_, fun k hk => ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (h0₁ k)) (mul_nonneg hb (h0₂ k))
      · simp [hA₁ k hk, hA₂ k hk]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, hab]
      · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨w, h0, hA, h1, rfl⟩
    have e1 : ∑ k ∈ univ.filter (· ∈ A), w k = ∑ k, w k :=
      Finset.sum_filter_of_ne fun k _ hk => by
        by_contra h
        exact hk (hA k h)
    have e2 : ∑ k ∈ univ.filter (· ∈ A), w k • z k = ∑ k, w k • z k :=
      Finset.sum_filter_of_ne fun k _ hk => by
        by_contra h
        exact hk (by rw [hA k h, zero_smul])
    rw [← e2]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => h0 k) (by rw [e1, h1])
      fun k hk => subset_convexHull ℝ _ ⟨k, (Finset.mem_filter.1 hk).2, rfl⟩

/-- The weight systems for `r` classes of `c`: for each class `j` a probability vector supported
on `c⁻¹(j)`. They form a compact set. -/
theorem isCompact_weights {n : ℕ} (c : Fin n → Fin r) :
    IsCompact {W : Fin r → Fin n → ℝ | (∀ j k, 0 ≤ W j k) ∧ (∀ j k, c k ≠ j → W j k = 0) ∧
      ∀ j, ∑ k, W j k = 1} := by
  have h1 : IsClosed {W : Fin r → Fin n → ℝ | ∀ j k, 0 ≤ W j k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {W : Fin r → Fin n → ℝ | ∀ j k, c k ≠ j → W j k = 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun k => ?_
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {W : Fin r → Fin n → ℝ | ∀ j, ∑ k, W j k = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc (a := (0 : Fin r → Fin n → ℝ)) (b := 1)).of_isClosed_subset
    (h1.inter (h2.inter h3)) fun W hW => ⟨fun j k => hW.1 j k, fun j k => ?_⟩
  have := Finset.single_le_sum (f := W j) (fun i _ => hW.1 j i) (Finset.mem_univ k)
  rw [hW.2.2 j] at this
  exact this

/-- The set of point families `z` of `ℝ^d` such that the convex hulls of the classes of `c` share
a point is closed. -/
theorem isClosed_occursAt {n : ℕ} (c : Fin n → Fin r) (d : ℕ) :
    IsClosed {z : Fin n → Fin d → ℝ | ∃ y, ∀ j, y ∈ convexHull ℝ (z '' {k | c k = j})} := by
  set K := {W : Fin r → Fin n → ℝ | (∀ j k, 0 ≤ W j k) ∧ (∀ j k, c k ≠ j → W j k = 0) ∧
      ∀ j, ∑ k, W j k = 1}
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_weights c)
  set S := {p : (Fin n → Fin d → ℝ) × K | ∀ j j',
      ∑ k, (p.2 : Fin r → Fin n → ℝ) j k • p.1 k = ∑ k, (p.2 : Fin r → Fin n → ℝ) j' k • p.1 k}
    with hS
  have hcont : ∀ j, Continuous fun p : (Fin n → Fin d → ℝ) × K =>
      ∑ k, (p.2 : Fin r → Fin n → ℝ) j k • p.1 k := fun j =>
    continuous_finsetSum _ fun k _ =>
      Continuous.smul (f := fun p : (Fin n → Fin d → ℝ) × K => (p.2 : Fin r → Fin n → ℝ) j k)
        (g := fun p => p.1 k)
        ((continuous_apply k).comp ((continuous_apply j).comp
          (continuous_subtype_val.comp continuous_snd)))
        ((continuous_apply k).comp continuous_fst)
  have hSc : IsClosed S := by
    simp only [hS, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun j' => isClosed_eq (hcont j) (hcont j')
  have hT : {z : Fin n → Fin d → ℝ | ∃ y, ∀ j, y ∈ convexHull ℝ (z '' {k | c k = j})} =
      Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨y, hy⟩
      have : ∀ j, ∃ w : Fin n → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, k ∉ {k | c k = j} → w k = 0) ∧
          ∑ k, w k = 1 ∧ ∑ k, w k • z k = y := fun j => (mem_convexHull_image_iff _ _ _).1 (hy j)
      choose W hW0 hWA hW1 hWy using this
      refine ⟨(z, ⟨W, hW0, fun j k hk => hWA j k hk, hW1⟩), fun j j' => ?_, rfl⟩
      simp only
      rw [hWy j, hWy j']
    · rintro ⟨⟨z', ⟨W, hW0, hWA, hW1⟩⟩, hSz, rfl⟩
      rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j0⟩⟩
      · exact ⟨0, fun j => isEmptyElim j⟩
      · exact ⟨∑ k, W j0 k • z' k, fun j => (mem_convexHull_image_iff _ _ _).2
          ⟨W j, hW0 j, fun k hk => hWA j k hk, hW1 j, hSz j j0⟩⟩
  rw [hT]
  exact isClosedMap_fst_of_compactSpace _ hSc

/-- The set of sequences of length `M` in which the partition `c` occurs as a Tverberg partition
is closed. -/
theorem isClosed_occurs {n : ℕ} (c : Fin n → Fin r) (M d : ℕ) :
    IsClosed {x : Fin M → Fin d → ℝ | Occurs c x} := by
  have : {x : Fin M → Fin d → ℝ | Occurs c x} = ⋃ e : Fin n ↪o Fin M,
      (fun x : Fin M → Fin d → ℝ => x ∘ e) ⁻¹'
        {z : Fin n → Fin d → ℝ | ∃ y, ∀ j, y ∈ convexHull ℝ (z '' {k | c k = j})} := by
    ext x
    simp only [Occurs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  rw [this]
  have : Finite (Fin n ↪o Fin M) :=
    Finite.of_injective (fun e : Fin n ↪o Fin M => (e : Fin n → Fin M)) DFunLike.coe_injective
  exact isClosed_iUnion_of_finite fun e =>
    (isClosed_occursAt c d).preimage (continuous_pi fun k => continuous_apply (e k))

/-- Sanity check of `PorStatement`: for `r = 1` there is a single class, which occurs in every
sequence of length `1`. -/
theorem porInput_one (d : ℕ) : PorStatement 1 d := by
  intro c _
  refine ⟨1, ?_⟩
  have h : (1 - 1) * (d + 1) + 1 = 1 := by simp
  have : {x : Fin 1 → Fin d → ℝ | Occurs c x} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact ⟨(Fin.castOrderIso h).toOrderEmbedding, x 0, fun j =>
      subset_convexHull ℝ _ ⟨⟨0, by omega⟩, Subsingleton.elim _ _, rfl⟩⟩
  rw [this]
  exact dense_univ

end TopComb

end
