import SphericalRips.RipsThresholdBand
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Pentagon threshold: the labelled polygon type is locally constant

Lemma `lem:band`(2) of the manuscript (`SphericalRips.tex`) for configurations of
`d + 3` points: whether two labels `a, b` are the zero coordinates of a vertex of the balancing
polytope (`ZP x a b`) is a closed condition on the configuration (`isClosed_ZP`), and in the
no-small-circuit band it is also an open condition (`BandConfig.eventually_ZP`: "a positive
basis persists under small perturbation").
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real Filter Topology Matrix
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels `a, b` are the two zero coordinates of a vertex of `P(X)`. -/
def ZP (x : ι → Eu d) (a b : ι) : Prop := ∃ p, Balanced x p ∧ p a = 0 ∧ p b = 0

/-- `ZP` is a closed condition (limits of balanced probability vectors are balanced). -/
theorem isClosed_ZP (a b : ι) : IsClosed {x : ι → Eu d | ZP x a b} := by
  set K : Set (ι → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have hKc : IsClosed K := by
    show IsClosed ({p : ι → ℝ | ∀ i, 0 ≤ p i} ∩ {p | ∑ i, p i = 1})
    refine IsClosed.inter ?_ (isClosed_eq (continuous_finsetSum (f := fun i (p : ι → ℝ) => p i)
      univ fun i _ => continuous_apply i) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hKs : K ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    intro p hp i _
    exact ⟨hp.1 i, by rw [← hp.2]; exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)⟩
  have hK : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hKc hKs)
  set S : Set ((ι → Eu d) × K) :=
    {q | ∑ i, (q.2 : ι → ℝ) i • q.1 i = 0 ∧ (q.2 : ι → ℝ) a = 0 ∧ (q.2 : ι → ℝ) b = 0}
  have hS : IsClosed S := by
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const))
    · refine continuous_finsetSum _ fun i _ => ?_
      exact (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd).smul
        ((continuous_apply i).comp continuous_fst)
    · exact ((continuous_apply a).comp continuous_subtype_val).comp continuous_snd
    · exact ((continuous_apply b).comp continuous_subtype_val).comp continuous_snd
  have himg : {x : ι → Eu d | ZP x a b} = Prod.fst '' S := by
    ext x; constructor
    · rintro ⟨p, ⟨hp0, hp1, hp2⟩, ha, hb⟩
      exact ⟨(x, ⟨p, hp0, hp1⟩), ⟨hp2, ha, hb⟩, rfl⟩
    · rintro ⟨⟨y, ⟨p, hp0, hp1⟩⟩, ⟨hp2, ha, hb⟩, rfl⟩
      exact ⟨p, ⟨hp0, hp1, hp2⟩, ha, hb⟩
  rw [himg]; exact isClosedMap_fst_of_compactSpace _ hS

variable {x : ι → Eu d} {α : ℝ}

/-- **A positive basis persists under small perturbation** (Lemma `lem:band`(2)). -/
theorem BandConfig.eventually_ZP (hB : BandConfig x α) {a b : ι} (hab : a ≠ b)
    (h : ZP x a b) : ∀ᶠ y in 𝓝 x, ZP y a b := by
  obtain ⟨p₀, hp₀, hp₀a, hp₀b⟩ := h
  set B := {k // k ≠ a ∧ k ≠ b}
  have hcardB : Fintype.card (Option (Fin d)) = Fintype.card B := by
    rw [Fintype.card_option, Fintype.card_fin, Fintype.card_subtype]
    have : (univ.filter fun k : ι => k ≠ a ∧ k ≠ b) = univ \ {a, b} := by
      ext k; simp [not_or]
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, hB.card, card_pair hab]; omega
  set e : Option (Fin d) ≃ B := Fintype.equivOfCardEq hcardB
  set A : (ι → Eu d) → Matrix (Option (Fin d)) (Option (Fin d)) ℝ :=
    fun y r s => Option.elim r 1 (fun i => y (e s) i) with hA
  have hAcont : Continuous A := by
    refine continuous_pi fun r => continuous_pi fun s => ?_
    cases r with
    | none => exact continuous_const
    | some i => exact (EuclideanSpace.proj i).continuous.comp (continuous_apply ((e s : B) : ι))
  -- extension of a vector on `B` by zeros
  set ext : (Option (Fin d) → ℝ) → ι → ℝ :=
    fun q k => ∑ s, q s * (if ((e s : B) : ι) = k then 1 else 0) with hext
  have ext_sum : ∀ q, ∑ k, ext q k = ∑ s, q s := by
    intro q; simp only [hext]; rw [sum_comm]
    exact sum_congr rfl fun s _ => by simp
  have ext_vec : ∀ (q : Option (Fin d) → ℝ) (y : ι → Eu d),
      ∑ k, ext q k • y k = ∑ s, q s • y (e s) := by
    intro q y; simp only [hext, sum_smul]; rw [sum_comm]
    exact sum_congr rfl fun s _ => by simp [ite_smul]
  have ext_a : ∀ q, ext q a = 0 := fun q => sum_eq_zero fun s _ => by
    simp [(e s).2.1]
  have ext_b : ∀ q, ext q b = 0 := fun q => sum_eq_zero fun s _ => by
    simp [(e s).2.2]
  have ext_at : ∀ q s, ext q (e s) = q s := by
    intro q s; simp only [hext]
    rw [sum_eq_single s (fun t _ hts => by
      have : ((e t : B) : ι) ≠ (e s : B) := fun h' => hts (e.injective (Subtype.ext h'))
      simp [this]) (by simp)]
    simp
  have ext_nn : ∀ q, (∀ s, 0 ≤ q s) → ∀ k, 0 ≤ ext q k := fun q hq k =>
    sum_nonneg fun s _ => mul_nonneg (hq s) (by split_ifs <;> norm_num)
  -- the matrix–vector products
  have hmv_none : ∀ y q, (A y *ᵥ q) none = ∑ s, q s := fun y q => by
    simp [hA, mulVec, dotProduct]
  have hmv_some : ∀ y q (i : Fin d), (A y *ᵥ q) (some i) = (∑ s, q s • y (e s)) i := by
    intro y q i
    simp only [hA, mulVec, dotProduct, Option.elim]
    rw [show (∑ s, q s • y (e s)) i = ∑ s, q s * y (e s) i by simp]
    exact sum_congr rfl fun s _ => by ring
  have hbal_of : ∀ y q, A y *ᵥ q = Pi.single none 1 → (∀ s, 0 ≤ q s) → Balanced y (ext q) := by
    intro y q hq hq0
    refine ⟨ext_nn q hq0, ?_, ?_⟩
    · rw [ext_sum, ← hmv_none y q, hq]; simp
    · rw [ext_vec]; ext i
      rw [← hmv_some y q i, hq]; simp
  -- the vertex of `x`
  set E : Option (Fin d) → ℝ := Pi.single none 1
  set q₀ : Option (Fin d) → ℝ := fun s => p₀ (e s)
  have hext₀ : ext q₀ = p₀ := by
    funext k
    by_cases hk : k ≠ a ∧ k ≠ b
    · have := ext_at q₀ (e.symm ⟨k, hk⟩); simpa [q₀] using this
    · have : k = a ∨ k = b := by tauto
      rcases this with rfl | rfl
      · rw [ext_a, hp₀a]
      · rw [ext_b, hp₀b]
  have hAq₀ : A x *ᵥ q₀ = E := by
    funext r
    cases r with
    | none => rw [hmv_none, ← ext_sum, hext₀, hp₀.2.1]; simp [E]
    | some i =>
      rw [hmv_some, ← ext_vec, hext₀, hp₀.2.2]; simp [E]
  -- `A x` is invertible
  have hdet : (A x).det ≠ 0 := by
    intro h0
    obtain ⟨q, hq0, hq⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have hv : ext q ∈ V0 x := by
      rw [mem_V0]; constructor
      · rw [ext_vec]; ext i; rw [← hmv_some x q i, hq]; simp
      · rw [ext_sum, ← hmv_none x q, hq]; simp
    have := hB.eq_zero_of_vertex hp₀ hab hp₀a hp₀b hv (ext_a q) (ext_b q)
    apply hq0; funext s; rw [← ext_at q s, this]; rfl
  have hq₀pos : ∀ s, 0 < q₀ s := by
    intro s
    refine lt_of_le_of_ne (hp₀.1 _) (fun h0 => ?_)
    exact hB.no_three_zeros hp₀.1 hp₀.sum_pos hp₀.2.2 hab (e s).2.1.symm (e s).2.2.symm hp₀a
      hp₀b h0.symm
  -- continuity of the balancing weights
  have hinv : ContinuousAt (fun y => (A y)⁻¹) x := by
    have hri : ContinuousAt Ring.inverse (A x).det := by
      have : (Ring.inverse : ℝ → ℝ) = fun c => c⁻¹ := funext Ring.inverse_eq_inv
      rw [this]; exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv _ hri).comp hAcont.continuousAt
  have hq : ContinuousAt (fun y => (A y)⁻¹ *ᵥ E) x :=
    (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp hinv
  have hqx : (A x)⁻¹ *ᵥ E = q₀ := by
    rw [← hAq₀, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hev1 : ∀ᶠ y in 𝓝 x, (A y).det ≠ 0 :=
    ((continuous_id.matrix_det).comp hAcont).continuousAt.eventually_ne hdet
  have hev2 : ∀ᶠ y in 𝓝 x, ∀ s, 0 < ((A y)⁻¹ *ᵥ E) s := by
    rw [eventually_all]; intro s
    have hc : ContinuousAt (fun y => ((A y)⁻¹ *ᵥ E) s) x :=
      (continuous_apply s).continuousAt.comp hq
    exact hc.eventually (lt_mem_nhds (by show 0 < ((A x)⁻¹ *ᵥ E) s; rw [hqx]; exact hq₀pos s))
  filter_upwards [hev1, hev2] with y hy1 hy2
  refine ⟨ext ((A y)⁻¹ *ᵥ E), hbal_of y _ ?_ (fun s => (hy2 s).le), ext_a _, ext_b _⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy1), one_mulVec]

end SphericalRips
