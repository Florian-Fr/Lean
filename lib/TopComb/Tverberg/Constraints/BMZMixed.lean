module

public import TopComb.Tverberg.Constraints.BMZ
public import TopComb.Tverberg.Constraints.Distance
public import TopComb.Prescribable.Exact

@[expose] public section

/-!
# The mixed-color deduction from optimal colored Tverberg

Theorem 9.2 of *Tverberg plus constraints*. Small classes are retained in
the BMZ coloring, large classes are split into singleton colors, and a
distance constraint enforces the original large colors. A finite vertex
selection reduces arbitrarily large classes to `2r-1` vertices.

Every theorem using the optimal colored Tverberg theorem retains an
explicit `BMZStatement` hypothesis. For prime multiplicities this hypothesis is
proved by `TopComb.exists_colored_tverberg_partition` in `TopComb.ColoredTverberg.Main`.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N ℓ k : ℕ}

/-- Retain the first `ℓ` colors and give each vertex in a remaining class
its own new color. -/
def splitLargeColors (col : Fin (N + 1) → Fin (ℓ + k)) :
    Fin (N + 1) → Fin (ℓ + (N + 1)) :=
  fun v => Fin.addCases (Fin.castAdd (N + 1)) (fun _ => Fin.natAdd ℓ v) (col v)

theorem splitLargeColors_eq_left_iff (col : Fin (N + 1) → Fin (ℓ + k))
    (v : Fin (N + 1)) (t : Fin ℓ) :
    splitLargeColors col v = Fin.castAdd (N + 1) t ↔ col v = Fin.castAdd k t := by
  induction hc : col v using Fin.addCases with
  | left a => simp [splitLargeColors, hc]
  | right b =>
    simp only [splitLargeColors, hc, Fin.addCases_right]
    constructor <;> intro h <;> exfalso
    all_goals
      have heq := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at heq
      omega

theorem eq_of_splitLargeColors_eq_right (col : Fin (N + 1) → Fin (ℓ + k))
    {v w : Fin (N + 1)} (h : splitLargeColors col v = Fin.natAdd ℓ w) : v = w := by
  induction hc : col v using Fin.addCases with
  | left a =>
    have heq := congrArg Fin.val h
    simp [splitLargeColors, hc] at heq
    omega
  | right b => simpa [splitLargeColors, hc] using h

/-- Mixed classes bounded by `r-1` and `2r-1`, respectively, at the
constraint-method threshold. -/
theorem BMZStatement.mixed_of_bounded (hBMZ : BMZStatement r (d + k)) (hr : 2 ≤ r)
    (hN : (r - 1) * (d + 1 + k) ≤ N)
    (col : Fin (N + 1) → Fin (ℓ + k))
    (hsmall : ∀ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card ≤ r - 1)
    (hlarge : ∀ t : Fin k, (univ.filter fun v => col v = Fin.natAdd ℓ t).card ≤ 2 * r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1))) := by
  classical
  let col' := splitLargeColors col
  have hcol' : ∀ t, (univ.filter fun v => col' v = t).card ≤ r - 1 := by
    intro t
    induction t using Fin.addCases with
    | left t =>
      have heq : (univ.filter fun v => col' v = Fin.castAdd (N + 1) t) =
          (univ.filter fun v => col v = Fin.castAdd k t) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, col', splitLargeColors_eq_left_iff]
      rw [heq]
      exact hsmall t
    | right v =>
      have hsub : (univ.filter fun w => col' w = Fin.natAdd ℓ v) ⊆ {v} := by
        intro w hw
        exact mem_singleton.mpr (eq_of_splitLargeColors_eq_right col (mem_filter.mp hw).2)
      have := card_le_card hsub
      simp only [card_singleton] at this
      omega
  let K : Fin k → Cx N := fun t =>
    cxAtMost (univ.filter fun v => col v = Fin.natAdd ℓ t) 1
  have hK : ∀ t, TvUnavoidable r f (K t) := fun t =>
    tvUnavoidable_cxAtMost_one _ (by have := hlarge t; omega) f
  let g : (Fin (N + 1) → ℝ) → Fin k → ℝ :=
    fun x t => Metric.infDist x (K t).space
  have hg : Continuous g := continuous_pi fun t => Metric.continuous_infDist_pt (K t).space
  obtain ⟨σ, x, _, hdisj, hx, hfeq, hgeq, hrain⟩ :=
    hBMZ.equal_constraints hN col' hcol' f g hf hg.continuousOn
  have hrpos : 0 < r := by omega
  have hmem := supports_mem_unavoidable_of_equal_infDist hrpos hdisj hx hfeq K hK
    (fun i j t => congrFun (hgeq i j) t)
  refine ⟨fun i => supp (x i), IsTvPartition.supports hrpos hdisj hx hfeq, ?_⟩
  intro i v hv w hw heq
  induction hc : col v using Fin.addCases with
  | left t =>
    apply hrain i ((hx i).2 hv) ((hx i).2 hw)
    exact ((splitLargeColors_eq_left_iff col v t).mpr hc).trans
      ((splitLargeColors_eq_left_iff col w t).mpr (heq.symm.trans hc)).symm
  | right t =>
    have hcard : (supp (x i) ∩ (univ.filter fun v => col v = Fin.natAdd ℓ t)).card ≤ 1 :=
      (hmem i t).2
    exact card_le_one.mp hcard v (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, hc⟩⟩)
      w (mem_inter.mpr ⟨hw, mem_filter.mpr ⟨mem_univ _, heq.symm.trans hc⟩⟩)

@[deprecated (since := "2026-12-13")] alias BMZInput.mixed_of_bounded :=
  BMZStatement.mixed_of_bounded

/-- Select any prescribed number of vertices from each color class. -/
theorem exists_subset_color_counts {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (col : V → C) (b : C → ℕ)
    (hb : ∀ t, b t ≤ (univ.filter fun v => col v = t).card) :
    ∃ S : Finset V, S.card = ∑ t, b t ∧
      ∀ t, (S.filter fun v => col v = t).card = b t := by
  classical
  choose A hA hcard using fun t => exists_subset_card_eq (hb t)
  let S := univ.biUnion A
  have hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro v hi hj
    exact hij ((mem_filter.mp (hA i hi)).2.symm.trans (mem_filter.mp (hA j hj)).2)
  have heq (t : C) : S.filter (fun v => col v = t) = A t := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_filter.mp hv).1
      have hit : i = t := (mem_filter.mp (hA i hi)).2.symm.trans (mem_filter.mp hv).2
      exact hit ▸ hi
    · intro hv
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨t, mem_univ _, hv⟩,
        (mem_filter.mp (hA t hv)).2⟩
  refine ⟨S, ?_, fun t => (congrArg card (heq t)).trans (hcard t)⟩
  rw [show S = univ.biUnion A from rfl,
    card_biUnion (fun i _ j _ hij => hdisj i j hij)]
  exact sum_congr rfl fun t _ => hcard t

/-- Theorem 9.2, conditional on BMZ in dimension `d+k`.

The paper's integer inequality
`smallMass > (r-1)(d-k+1)-k` is written in the equivalent form below,
which does not use truncated subtraction on natural numbers. -/
theorem BMZStatement.mixed (hBMZ : BMZStatement r (d + k)) (hr : 2 ≤ r)
    (col : Fin (N + 1) → Fin (ℓ + k))
    (hsmall : ∀ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card ≤ r - 1)
    (hlarge : ∀ t : Fin k, 2 * r - 1 ≤ (univ.filter fun v => col v = Fin.natAdd ℓ t).card)
    (hmass : (r - 1) * (d + k + 1) <
      (∑ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card) + k * (2 * r - 1))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
      ∀ i, Set.InjOn col (σ i : Set (Fin (N + 1))) := by
  classical
  let b : Fin (ℓ + k) → ℕ := Fin.addCases
    (fun t => (univ.filter fun v => col v = Fin.castAdd k t).card) (fun _ => 2 * r - 1)
  have hb : ∀ t, b t ≤ (univ.filter fun v => col v = t).card := by
    intro t
    induction t using Fin.addCases with
    | left t => simp [b]
    | right t => simpa [b] using hlarge t
  obtain ⟨S, hScard, hScolor⟩ := exists_subset_color_counts col b hb
  have hsum : ∑ t, b t =
      (∑ t : Fin ℓ, (univ.filter fun v => col v = Fin.castAdd k t).card) + k * (2 * r - 1) := by
    rw [Fin.sum_univ_add]
    simp [b]
  have hSpos : 0 < S.card := by omega
  let M := S.card - 1
  have hSM : S.card = M + 1 := by omega
  let e' : Fin (M + 1) ≃ S := (S.equivFinOfCardEq hSM).symm
  let e : Fin (M + 1) ↪ Fin (N + 1) :=
    ⟨fun v => (e' v).val, fun _ _ h => e'.injective (Subtype.ext h)⟩
  have hmap (t : Fin (ℓ + k)) :
      (univ.filter fun v => col (e v) = t).map e = S.filter (fun v => col v = t) := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨(e' w).property, (mem_filter.mp hw).2⟩
    · intro hv
      let w := e'.symm ⟨v, (mem_filter.mp hv).1⟩
      have hew : e w = v := congrArg (fun z : S => z.val)
        (e'.apply_symm_apply ⟨v, (mem_filter.mp hv).1⟩)
      exact mem_map.mpr ⟨w, mem_filter.mpr
        ⟨mem_univ _, (congrArg col hew).trans (mem_filter.mp hv).2⟩, hew⟩
  have hcount (t : Fin (ℓ + k)) : (univ.filter fun v => col (e v) = t).card = b t := by
    rw [← hScolor t, ← hmap t, card_map]
  have hM : (r - 1) * (d + 1 + k) ≤ M := by
    rw [show d + 1 + k = d + k + 1 by omega]
    omega
  obtain ⟨σ, hσ, hrain⟩ := hBMZ.mixed_of_bounded hr hM (col ∘ e)
    (fun t => by simpa [Function.comp_def, hcount, b] using hsmall t)
    (fun t => by simp [hcount, b]) (f ∘ pushVert e)
    (hf.comp (continuous_pushVert e).continuousOn (fun _ hx => pushVert_mem_Simplex e hx))
  refine ⟨fun i => (σ i).map e,
    ⟨fun i => (hσ.1 i).map,
      fun i j hij => by simpa only [disjoint_map] using hσ.2.1 i j hij,
      hσ.2.2.push e⟩, ?_⟩
  intro i v hv w hw heq
  obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
  obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
  exact congrArg e (hrain i hv' hw' heq)

@[deprecated (since := "2026-12-13")] alias BMZInput.mixed := BMZStatement.mixed

/-- The mixed-color hypothesis in its printed integer form is equivalent
to the vertex count used after truncating the large classes. -/
theorem mixed_mass_condition_iff (hr : 2 ≤ r) (m : ℕ) :
    ((r : ℤ) - 1) * ((d : ℤ) - k + 1) - k < m ↔
      (r - 1) * (d + k + 1) < m + k * (2 * r - 1) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : 1 ≤ 2 * r := by omega
  constructor
  · intro h
    zify [hr1, hr2]
    nlinarith
  · intro h
    zify [hr1, hr2] at h
    nlinarith

end TopComb
