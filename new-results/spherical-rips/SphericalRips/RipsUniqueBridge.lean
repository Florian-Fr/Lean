import SphericalRips.RipsUniqueStress
import SphericalRips.RipsCardinalEq
import SphericalRips.RipsThresholdCore

/-!
# Proposition `prop:pentstress` in full, and its consequences

This module combines the parallel pentagon-threshold development (`RipsThresholdCore`,
`PosStressSupport.pentstress`: the non-tight graph of a positively stressed configuration of
`d + 3` points in the band with five vertices contains a five-cycle carrying all variations of
`P(X)`) with the final steps proved in `RipsUniqueStress` and `RipsUnique`.

* `pentstress_uniqueness`: **Proposition `prop:pentstress`** (manuscript): a positively
  stressed configuration of `d + 3` points in the no-small-circuit band whose balancing polytope
  has at least five vertices has `α = α*_n` and is congruent to `X^*_d`.
* `stressedSet_eq_crit`: **Proposition `prop:nopentstat`, second part**: a positively stressed
  set of at most `d + 3` points in the band, not a regular simplex (`α d ≠ 1`), has exactly
  `d + 3` points, `α = α*_n`, and is congruent to `X^*_d`.
* `stressedSet_six_s2`: **Proposition `prop:seven`, first part**, and **Theorem
  `thm:cardinal`, equality case `p = 5`** without cited inputs: on `S²`, in the band
  `1/3 < a < 1/2`, a positively stressed set of at most six points is the regular pentagonal
  pyramid, at `a = a_5`.

This module depends on the current interface of `RipsThresholdCore` (read-only).
-/

noncomputable section

open Finset Module Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-- **Proposition `prop:pentstress`** (full). Let `k + 5 = d + 3` unit vectors of `ℝ^{k+2}` in
the no-small-circuit band carry an equilibrium stress with positive degree at every point, and
let their balancing polytope have five distinct vertices. Then `α = α*_{k+1}` and the
configuration is `X^*_{k+2}` up to a linear isometry and a relabelling. -/
theorem pentstress_uniqueness {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → Eu (k + 2)} {α : ℝ} {w : ι → ι → ℝ} (hS : PosStressSupport x α w)
    (hV : FiveVertices x) :
    α = alphaStar (k + 1) ∧
      ∃ σ : Idx k ≃ ι, ∃ T : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, T (crit k i) = x (σ i) := by
  obtain ⟨-, u, hiff, hNT, hV0, -⟩ := hS.pentstress hV
  set c : Fin 5 → ι := fun t => u t.val with hc
  have hu5 : ∀ a, u (a % 5) = u a := fun a => (hiff _ _).mpr (Nat.mod_mod _ _)
  have hcinj : Function.Injective c := by
    intro t t' e
    have := (hiff _ _).mp e
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt t.2, Nat.mod_eq_of_lt t'.2] at this)
  have hcsucc : ∀ t : Fin 5, c (t + 1) = u (t.val + 1) := by
    intro t
    simp only [hc, Fin.val_add, Fin.val_one]
    rw [hu5]
  have hnt : ∀ t, -α < ⟪x (c t), x (c (t + 1))⟫ := by
    intro t
    rw [hcsucc]
    obtain ⟨hne, hne'⟩ := hNT t.val
    exact lt_of_le_of_ne (hS.pair _ _ hne) (Ne.symm hne')
  have hconst : ∀ p q, IsBal x univ p → IsBal x univ q → ∀ i, i ∉ Set.range c → p i = q i := by
    intro p q hp hq i hi
    have hmem : p - q ∈ V0 x := by
      rw [mem_V0]
      refine ⟨?_, ?_⟩
      · simp [sub_smul, sum_sub_distrib, hp.2.2.2, hq.2.2.2]
      · simp [sum_sub_distrib, hp.2.2.1, hq.2.2.1]
    have := hV0 _ hmem i (fun t ht => hi ⟨⟨t % 5, Nat.mod_lt _ (by norm_num)⟩, by
      simp only [hc]; rw [hu5, ht]⟩)
    simpa [sub_eq_zero] using this
  have hcard : Fintype.card ι = k + 5 := by rw [hS.card]
  have hk : α * ((k : ℝ) + 1) < 1 := by
    have := hS.band; push_cast at this; linarith
  exact pentstress_final hcard hS.unit hS.pos hk hS.pair hS.stress hS.deg hcinj hnt hconst

/-! ## Positively stressed sets of `d + 3` points -/

section Sets

variable {k : ℕ}

/-- A positively stressed set of `k + 5` points in `ℝ^{k+2}`, in the band, is `X^*_{k+2}`. -/
theorem stressedSet_eq_crit_of_card {S : Finset (Eu (k + 2))} {α : ℝ}
    (hS : IsStressedSet S α) (hα : 0 < α) (hk : α * ((k : ℝ) + 1) < 1)
    (hcard : S.card = k + 5) :
    α = alphaStar (k + 1) ∧ ∃ e : Idx k ≃ S, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2),
      ∀ i, L (crit k i) = e i := by
  classical
  have hk' : α * (((k + 2 : ℕ) : ℝ) - 1) < 1 := by push_cast; linarith
  -- a pentagonal two-face exists: otherwise `S` would be a simplex of `k + 3` points
  have hnotF : ¬ FewVerts id S := by
    intro hF
    have := (hS.small_of_fewVerts hα hk' hF).2.1
    omega
  simp only [FewVerts, not_forall, not_le] at hnotF
  obtain ⟨T, hTS, hTcard, hT5⟩ := hnotF
  have hTeq : T = S := eq_of_subset_of_card_le hTS (by omega)
  subst hTeq
  -- five distinct vertices of `P(S)`
  obtain ⟨t, htsub, htcard⟩ := exists_subset_card_eq (show 5 ≤ (vertSupps id T T).card by omega)
  have hmem : ∀ B ∈ t, ∃ p, IsVert id T p ∧ spt T p = B := fun B hB =>
    (mem_vertSupps.mp (htsub hB)).2
  choose! P hP using hmem
  let e5 : Fin 5 ≃ t := (t.equivFin.trans (finCongr htcard)).symm
  let Bk : Fin 5 → Finset (Eu (k + 2)) := fun j => (e5 j).1
  -- the labelled configuration on `T`
  obtain ⟨hne, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, hWsym⟩ := hS
  let x : T → Eu (k + 2) := Subtype.val
  have hsumT : ∀ f : Eu (k + 2) → ℝ, ∑ i : T, f i = ∑ v ∈ T, f v :=
    fun f => sum_coe_sort T f
  have hsumT' : ∀ f : Eu (k + 2) → Eu (k + 2), ∑ i : T, f i = ∑ v ∈ T, f v :=
    fun f => sum_coe_sort T f
  have hband : BandConfig x α :=
    { unit := fun i => hunit i i.2
      card := by rw [Fintype.card_coe, hTcard]
      pos := hα
      band := hk'
      pair := fun i j hij => hpair i i.2 j j.2 (fun e => hij (Subtype.ext e)) }
  have hstress : IsStress x α (fun i j => W i j) := by
    refine ⟨fun i j => hWsym i j, fun i j => hW0 i j, fun i j h => ⟨fun e => (hWt i j h).2.1
      (congrArg Subtype.val e), (hWt i j h).2.2⟩, fun i => ?_⟩
    have := hWeq i i.2
    rw [hsumT' (fun u => W i u • u), hsumT (fun u => W i u)]
    exact this
  have hdeg : ∀ i : T, 0 < ∑ j : T, W i j := fun i => by
    rw [hsumT (fun u => W i u)]; exact hWdeg i i.2
  have hPS : PosStressSupport x α (fun i j => W i j) :=
    { toBandConfig := hband, stress := hstress, deg := hdeg }
  -- the five vertices as labelled balanced vectors with two zeros
  have hV : FiveVertices x := by
    refine ⟨fun j i => P (Bk j) i, fun j j' hjj' => ?_, fun j => ?_⟩
    · have hj := hP (Bk j) (e5 j).2
      have hj' := hP (Bk j') (e5 j').2
      have hfun : P (Bk j) = P (Bk j') := by
        funext v
        by_cases hv : v ∈ T
        · exact congrFun hjj' ⟨v, hv⟩
        · rw [hj.1.1.2.1 v hv, hj'.1.1.2.1 v hv]
      have : Bk j = Bk j' := by rw [← hj.2, ← hj'.2, hfun]
      exact e5.injective (Subtype.ext this)
    · obtain ⟨hv, hspt⟩ := hP (Bk j) (e5 j).2
      refine ⟨⟨fun i => hv.1.1 i, ?_, ?_⟩, ?_⟩
      · rw [hsumT (P (Bk j))]; exact hv.1.2.2.1
      · rw [hsumT' (fun u => P (Bk j) u • u)]; exact hv.1.2.2.2
      · have h2 : (T \ spt T (P (Bk j))).card = 2 := by
          rw [card_sdiff_of_subset (spt_subset _), hTcard, hv.2]; omega
        obtain ⟨a, b, hab, hab'⟩ := card_eq_two.mp h2
        have ha : a ∈ T \ spt T (P (Bk j)) := by rw [hab']; simp
        have hb : b ∈ T \ spt T (P (Bk j)) := by rw [hab']; simp
        refine ⟨⟨a, (mem_sdiff.mp ha).1⟩, ⟨b, (mem_sdiff.mp hb).1⟩,
          fun e => hab (congrArg Subtype.val e), ?_, ?_⟩
        · exact hv.1.eq_zero_of_not_mem (mem_sdiff.mp ha).2
        · exact hv.1.eq_zero_of_not_mem (mem_sdiff.mp hb).2
  obtain ⟨hαeq, σ, L, hL⟩ := pentstress_uniqueness hPS hV
  exact ⟨hαeq, σ, L, hL⟩

/-- **Proposition `prop:nopentstat`, second part.** A positively stressed set of at most
`d + 3 = k + 5` points of `ℝ^{k+2}` in the band, which is not a regular simplex (`α d ≠ 1`,
i.e. diameter `≠ ζ_n`), has exactly `d + 3` points, diameter `r*_n`, and is congruent to
`X^*_d`. -/
theorem stressedSet_eq_crit {S : Finset (Eu (k + 2))} {α : ℝ} (hS : IsStressedSet S α)
    (hα : 0 < α) (hk : α * ((k : ℝ) + 1) < 1) (hne : α * ((k : ℝ) + 2) ≠ 1)
    (hcard : S.card ≤ k + 5) :
    S.card = k + 5 ∧ α = alphaStar (k + 1) ∧
      ∃ e : Idx k ≃ S, ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i := by
  classical
  have hk' : α * (((k + 2 : ℕ) : ℝ) - 1) < 1 := by push_cast; linarith
  have hnotF : ¬ FewVerts id S := by
    intro hF
    have := (hS.small_of_fewVerts hα hk' hF).1
    push_cast at this; exact hne this
  simp only [FewVerts, not_forall, not_le] at hnotF
  obtain ⟨T, hTS, hTcard, -⟩ := hnotF
  have hc : S.card = k + 5 := le_antisymm hcard (by have := card_le_card hTS; omega)
  exact ⟨hc, stressedSet_eq_crit_of_card hS hα hk hc⟩

end Sets

/-- **Proposition `prop:seven`, first part, and Theorem `thm:cardinal` for `p = 5`.** On `S²`,
a positively stressed set of at most six points with pair bound `-a`, `1/3 < a < 1/2` (diameter
in the band `(ζ₂, 2π/3)`), has six points, `a = a_5`, and is the regular pentagonal pyramid. -/
theorem stressedSet_six_s2 {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (h13 : 1 / 3 < a) (h12 : a < 1 / 2) (hcard : S.card ≤ 6) :
    S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i := by
  obtain ⟨hc, ha, e, L, hL⟩ := stressedSet_eq_crit (k := 1) hS (by linarith)
    (by push_cast; linarith) (by push_cast; intro h; linarith) hcard
  refine ⟨hc, ha.trans alphaStar_two, e, L, fun i => ?_⟩
  rw [← crit_one_eq_pyramid]; exact hL i

/-- The stressed support of every stationary configuration on `S^n` (stress form, any labels)
with diameter in `(ζ_n, ζ_{n-1})` and at most `d + 3` stressed points is `X^*_d`, at diameter
`r*_n` (Proposition `prop:nopentstat`, second part, labelled form). -/
theorem stressedSupport_eq_crit {k : ℕ} {ι : Type*} [Fintype ι] (x : ι → Eu (k + 2))
    (hx : IsUnit x) {D : ℝ} (h1 : zeta (k + 1) < D) (h2 : D < zeta k)
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ} (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0)
    (hcard : (stressedSupport x w).card ≤ k + 5) :
    D = rStar (k + 1) ∧ ∃ e : Idx k ≃ stressedSupport x w,
      ∃ L : Eu (k + 2) ≃ₗᵢ[ℝ] Eu (k + 2), ∀ i, L (crit k i) = e i := by
  obtain ⟨hlo, hhi⟩ := band_of_mem (n := k + 1) (by omega) h1 (by simpa using h2)
  have hpos : 0 < -cos D := lt_of_le_of_lt (by positivity) hlo
  have hS := isStressedSet_stressedSupport x hx (by linarith) hb hw hw0
  have hne : -cos D * ((k : ℝ) + 2) ≠ 1 := by
    intro h
    have : 1 < -cos D * ((k : ℝ) + 2) := by
      push_cast at hlo; rw [div_lt_iff₀ (by positivity)] at hlo; linarith
    linarith
  obtain ⟨-, hα, e, L, hL⟩ := stressedSet_eq_crit hS hpos (by push_cast at hhi; linarith) hne
    hcard
  refine ⟨?_, e, L, hL⟩
  have hD0 : 0 ≤ D := (arccos_nonneg _).trans h1.le
  have hDpi : D ≤ π := h2.le.trans (arccos_le_pi _)
  rw [rStar_eq, ← hα, neg_neg, arccos_cos hD0 hDpi]

end SphericalRips
