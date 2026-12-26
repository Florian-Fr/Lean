module

public import TopComb.QuasiIsometries.FiniteIndex
public import TopComb.QuasiIsometries.Growth
public import TauCeti.GroupTheory.FreeGroup.Schreier
public import TauCeti.GroupTheory.FreeGroup.Rank
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.Data.ZMod.Basic

/-!
# Free groups and lattices up to quasi-isometry

The free groups of finite rank at least `2` are quasi-isometric to each other: the free group of
rank `2` has a subgroup of index `n - 1`, which is free of rank `n` by Schreier's index formula, and
a subgroup of finite index is quasi-isometric to the group (Example 8.3.15 and Exercise 8.3.17 of D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001).

A free group of rank at least `2` has at least `2 ^ n` elements of word length at most `n`. So it
has no quasi-isometric embedding into a group of polynomial growth or into a finite-dimensional
normed space. On the other hand `ℤ ^ n` is quasi-isometric to `ℝ ^ n`.

## Main results

* `exists_injective_freeGroup_hom_finiteIndex`, `isQuasiIsometric_freeGroup`
* `card_pow_le_wordGrowth_freeGroup`, `not_hasPolynomialGrowthLE_freeGroup`,
  `not_isQuasiIsometricEmbedding_freeGroup_normedSpace`
* `isQuasiIsometric_int_pi`: `ℤ ^ n` and `ℝ ^ n`.
-/

@[expose] public section

open Set Metric Group Module
open scoped Pointwise

namespace TopComb.QuasiIsometries

/-! ### Subgroups of finite index -/

/-- The free group of rank `n ≥ 2` is isomorphic to a subgroup of finite index of the free group of
rank `2`. -/
theorem exists_injective_freeGroup_hom_finiteIndex {n : ℕ} (hn : 2 ≤ n) :
    ∃ φ : FreeGroup (Fin n) →* FreeGroup (Fin 2),
      Function.Injective φ ∧ φ.range.index = n - 1 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  let ψ : FreeGroup (Fin 2) →* Multiplicative (ZMod (n - 1)) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  have hψ : Function.Surjective ψ := by
    intro z
    obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective z.toAdd
    refine ⟨FreeGroup.of 0 ^ k, ?_⟩
    rw [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul, nsmul_one, hk, ofAdd_toAdd]
  have hindex : ψ.ker.index = n - 1 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hψ, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : ψ.ker.FiniteIndex := ⟨by rw [hindex]; omega⟩
  have h1 := Subgroup.rank_add_index_eq_index_mul_natCard_add_one ψ.ker
  rw [hindex, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  let b := IsFreeGroup.basis ψ.ker
  have : Finite (IsFreeGroup.Generators ψ.ker) := b.finite_of_fg
  have h2 : Nat.card (IsFreeGroup.Generators ψ.ker) = Nat.card (Fin n) := by
    rw [← b.rank_eq_nat_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  let e : FreeGroup (Fin n) ≃* ψ.ker :=
    (FreeGroup.freeGroupCongr (Classical.choice (Finite.card_eq.1 h2)).symm).trans b.repr.symm
  refine ⟨ψ.ker.subtype.comp e.toMonoidHom, ψ.ker.subtype_injective.comp e.injective, ?_⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype, hindex]

/-- **Free groups of finite rank at least `2` are quasi-isometric**, for all word metrics given by
finite generating sets. -/
theorem isQuasiIsometric_freeGroup {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {S : Set (FreeGroup (Fin m))}
    {T : Set (FreeGroup (Fin n))} (hS : S.Finite) (hT : T.Finite) [Fact (Subgroup.closure S = ⊤)]
    [Fact (Subgroup.closure T = ⊤)] : IsQuasiIsometric (WithWordDist S) (WithWordDist T) := by
  have : Fact (Subgroup.closure (range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) = ⊤) :=
    ⟨FreeGroup.closure_range_of _⟩
  have key {k : ℕ} (hk : 2 ≤ k) {R : Set (FreeGroup (Fin k))} (hR : R.Finite)
      [Fact (Subgroup.closure R = ⊤)] : IsQuasiIsometric (WithWordDist R)
        (WithWordDist (range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))) := by
    obtain ⟨φ, hφ, hindex⟩ := exists_injective_freeGroup_hom_finiteIndex hk
    have : φ.range.FiniteIndex := ⟨by rw [hindex]; omega⟩
    have : Finite φ.ker := by rw [(MonoidHom.ker_eq_bot_iff _).2 hφ]; infer_instance
    obtain ⟨_, _, h⟩ := exists_isQuasiIsometry_monoidHom φ hR
      (finite_range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)))
    exact h.isQuasiIsometric
  exact (key hm hS).trans (key hn hT).symm

/-! ### Exponential growth -/

/-- The free group on `α` has at least `|α| ^ n` elements of word length at most `n`: the products
of `n` free generators. -/
theorem card_pow_le_wordGrowth_freeGroup (α : Type*) [Fintype α] (n : ℕ) :
    Fintype.card α ^ n ≤ wordGrowth (range (FreeGroup.of : α → FreeGroup α)) n := by
  classical
  let f (v : Fin n → α) : FreeGroup α := FreeGroup.mk ((List.ofFn v).map fun a ↦ (a, true))
  have hf : Function.Injective f := by
    intro v w hvw
    have h1 (v : Fin n → α) : (f v).toWord = (List.ofFn v).map fun a ↦ (a, true) := by
      rw [FreeGroup.toWord_mk]
      refine FreeGroup.IsReduced.reduce_eq ?_
      rw [FreeGroup.IsReduced, List.isChain_map]
      exact (List.pairwise_of_forall (R := fun _ _ ↦ _) fun _ _ _ ↦ rfl).isChain
    have h2 := congrArg FreeGroup.toWord hvw
    rw [h1, h1] at h2
    exact List.ofFn_injective ((List.map_injective_iff.2 fun a b h ↦ congrArg Prod.fst h) h2)
  have hlen (v : Fin n → α) : wordLength (range (FreeGroup.of : α → FreeGroup α)) (f v) ≤ n := by
    refine wordLength_le_of_mem_symmUnit_pow ?_
    have h3 (l : List α) : FreeGroup.mk (l.map fun a ↦ (a, true)) ∈
        symmUnit (range (FreeGroup.of : α → FreeGroup α)) ^ l.length := by
      induction l with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons a l ih =>
        rw [List.length_cons, pow_succ']
        exact ⟨FreeGroup.of a, subset_symmUnit _ (mem_range_self a), _, ih, by
          simp [FreeGroup.of]⟩
    have h5 := h3 (List.ofFn v)
    rwa [List.length_ofFn] at h5
  have h4 : range f ⊆ {g | wordLength (range (FreeGroup.of : α → FreeGroup α)) g ≤ n} := by
    rintro _ ⟨v, rfl⟩
    exact hlen v
  calc Fintype.card α ^ n = (range f).ncard := by
        rw [← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card]
        simp
    _ ≤ _ := ncard_le_ncard h4 (finite_setOf_wordLength_le (FreeGroup.closure_range_of _)
        (finite_range _) n)

/-- A free group of finite rank at least `2` does not have polynomial growth. -/
theorem not_hasPolynomialGrowthLE_freeGroup {α : Type*} [Finite α] [Nontrivial α]
    {S : Set (FreeGroup α)}
    (hS : S.Finite) (hS' : Subgroup.closure S = ⊤) (d : ℕ) : ¬ HasPolynomialGrowthLE S d := by
  have := Fintype.ofFinite α
  rw [hasPolynomialGrowthLE_iff_of_closure_eq_top hS (finite_range FreeGroup.of) hS'
    (FreeGroup.closure_range_of α)]
  exact not_hasPolynomialGrowthLE_of_two_pow_le (fun n ↦ (Nat.pow_le_pow_left
    Fintype.one_lt_card n).trans (card_pow_le_wordGrowth_freeGroup α n)) d

/-- **A free group of finite rank at least `2` has no quasi-isometric embedding into a
finite-dimensional normed space.** -/
theorem not_isQuasiIsometricEmbedding_freeGroup_normedSpace {α : Type*} [Finite α] [Nontrivial α]
    {S : Set (FreeGroup α)} (hS : S.Finite) [hS' : Fact (Subgroup.closure S = ⊤)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L C : ℝ}
    (f : WithWordDist S → E) :
    ¬ IsQuasiIsometricEmbedding L C f := fun hf ↦
  not_hasPolynomialGrowthLE_freeGroup hS hS'.out _
    (hasPolynomialGrowthLE_of_embedding_normedSpace hS hf)

/-! ### Lattices -/

section Lattice

variable (ι : Type*)

/-- The action of `ℤ ^ ι`, written multiplicatively, on `ℝ ^ ι` by translations. -/
@[instance_reducible]
def latticeMulAction : MulAction (Multiplicative (ι → ℤ)) (ι → ℝ) where
  smul a v i := (a.toAdd i : ℝ) + v i
  one_smul v := by
    funext i
    change (((1 : Multiplicative (ι → ℤ)).toAdd i : ℤ) : ℝ) + v i = v i
    simp
  mul_smul a b v := by
    funext i
    change (((a * b).toAdd i : ℤ) : ℝ) + v i = (a.toAdd i : ℝ) + ((b.toAdd i : ℝ) + v i)
    simp [add_assoc]

variable [Fintype ι]

/-- **The inclusion of `ℤ ^ ι` into `ℝ ^ ι` is a quasi-isometry** for the word metric of an
arbitrary finite generating set. -/
theorem exists_isQuasiIsometry_int_pi {S : Set (Multiplicative (ι → ℤ))} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] :
    ∃ L C : ℝ, IsQuasiIsometry L C
      (fun (a : WithWordDist S) (i : ι) ↦ (a.toGroup.toAdd i : ℝ)) := by
  let := latticeMulAction ι
  have hsmul (a : Multiplicative (ι → ℤ)) (v : ι → ℝ) (i : ι) :
      (a • v) i = (a.toAdd i : ℝ) + v i := rfl
  have : IsIsometricSMul (Multiplicative (ι → ℤ)) (ι → ℝ) := by
    refine ⟨fun a ↦ Isometry.of_dist_eq fun v w ↦ ?_⟩
    simp only [dist_pi_def, hsmul, nndist_add_left]
  have hsmul0 (a : Multiplicative (ι → ℤ)) : a • (0 : ι → ℝ) = fun i ↦ (a.toAdd i : ℝ) := by
    funext i
    simp [hsmul]
  obtain ⟨L, C, h⟩ := exists_isQuasiIsometry_smul (G := Multiplicative (ι → ℤ)) (x := (0 : ι → ℝ))
    ⟨1, fun v ↦ ⟨Multiplicative.ofAdd fun i ↦ ⌊v i⌋, by
      rw [hsmul0, dist_pi_le_iff zero_le_one]
      intro i
      rw [toAdd_ofAdd, dist_comm, Real.dist_eq, Int.self_sub_floor,
        abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le⟩⟩ (fun r ↦ by
      have h1 : (closedBall (0 : ι → ℤ) r).Finite :=
        (isCompact_closedBall _ _).finite ⟨inferInstance⟩
      refine (h1.image Multiplicative.ofAdd).subset fun a ha ↦ ⟨a.toAdd, ?_, by simp⟩
      rw [mem_displacementSet, hsmul0, dist_comm] at ha
      rw [mem_closedBall]
      refine le_trans (le_of_eq ?_) ha
      simp only [dist_pi_def, nndist_dist, Pi.zero_apply, Int.dist_eq, Real.dist_eq,
        Int.cast_zero]) hS
  exact ⟨L, C, by simpa only [hsmul0] using h⟩

/-- `ℤ ^ ι`, with the word metric of an arbitrary finite generating set, is quasi-isometric to
`ℝ ^ ι`. -/
theorem isQuasiIsometric_int_pi {S : Set (Multiplicative (ι → ℤ))} (hS : S.Finite)
    [Fact (Subgroup.closure S = ⊤)] : IsQuasiIsometric (WithWordDist S) (ι → ℝ) :=
  let ⟨_, _, h⟩ := exists_isQuasiIsometry_int_pi ι hS
  h.isQuasiIsometric

end Lattice

end TopComb.QuasiIsometries
