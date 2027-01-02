import HananiTutteGenusThree.LowerExtract

/-!
# The unconditional lower bound for rotation systems of K

Every rotation system of the explicit graph K (a `GridRotation`, that is a `RibbonData` structure
on the darts of K with the given incidences) has capped ribbon surface of Euler characteristic at
most `-6`, i.e. of genus at least four.
-/

namespace HananiTutteGenusThree.Grid

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open HananiTutteGenusThree.RotationMinor
open HananiTutteGenusThree.Ribbon
open HananiTutteGenusThree.Comb
open Equiv Equiv.Perm
open TopComb.TriangulatedSurfaces

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1024

variable {F : Type} [DecidableEq F] [Fintype F]

theorem crev_start_finish : ∀ k : Fin 28,
    crev (startDart k) = finishDart k ∧ crev (finishDart k) = startDart k := by decide

section
variable (b : Block)

theorem combDart_target (q : Fin 56) : IsTarget b (combDart b q) := by
  rcases dart_cases q with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rw [hq]
  · rw [combDart_start]
    exact ⟨_, _, by have := len_pos b (edgeIdx q); omega, .inl rfl⟩
  · rw [combDart_finish]
    exact ⟨_, _, by have := len_pos b (edgeIdx q); omega, .inr rfl⟩

theorem combDart_injective : Function.Injective (combDart b) := by
  have hD := combChains_distinct b
  intro q q' h
  rcases dart_cases q with ⟨_, hq⟩ | ⟨_, hq⟩ <;>
    rcases dart_cases q' with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;>
    rw [hq, hq'] at h
  · rw [combDart_start, combDart_start] at h
    have := (hD.fw_inj _ _ _ _ (by have := len_pos b (edgeIdx q); omega)
      (by have := len_pos b (edgeIdx q'); omega) h).1
    rw [hq, hq', this]
  · rw [combDart_start, combDart_finish] at h
    exact False.elim (hD.fw_ne_bw _ _ _ _ (by have := len_pos b (edgeIdx q); omega)
      (by have := len_pos b (edgeIdx q'); omega) h)
  · rw [combDart_finish, combDart_start] at h
    exact False.elim (hD.fw_ne_bw _ _ _ _ (by have := len_pos b (edgeIdx q'); omega)
      (by have := len_pos b (edgeIdx q); omega) h.symm)
  · rw [combDart_finish, combDart_finish] at h
    have := (hD.bw_inj _ _ _ _ (by have := len_pos b (edgeIdx q); omega)
      (by have := len_pos b (edgeIdx q'); omega) h).1
    rw [hq, hq', this]

theorem combDart_rev (q : Fin 56) : rev (combDart b q) = combDart b (crev q) := by
  rcases dart_cases q with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rw [hq]
  · rw [(crev_start_finish _).1, combDart_start, combDart_finish, bw_eq_rev]
  · rw [(crev_start_finish _).2, combDart_start, combDart_finish, bw_eq_rev, rev_rev]

theorem combDart_not_dead (q : Fin 56) :
    ¬(combChains b).Dead (fun k => (combChains b).len k - 1) (combDart b q) := by
  have hD := combChains_distinct b
  rintro ⟨c, i, hi, h | h⟩ <;> rcases dart_cases q with ⟨_, hq⟩ | ⟨_, hq⟩ <;>
    rw [hq] at h <;>
    simp only at hi
  · rw [combDart_start] at h
    have := hD.fw_inj _ _ _ _ (by have := len_pos b (edgeIdx q); omega) (by omega) h
    obtain ⟨rfl, h2⟩ := this
    omega
  · rw [combDart_finish] at h
    exact hD.fw_ne_bw _ _ _ _ (by omega) (by have := len_pos b (edgeIdx q); omega) h.symm
  · rw [combDart_start] at h
    exact hD.fw_ne_bw _ _ _ _ (by have := len_pos b (edgeIdx q); omega) (by omega) h
  · rw [combDart_finish] at h
    have := hD.bw_inj _ _ _ _ (by have := len_pos b (edgeIdx q); omega) (by omega) h
    obtain ⟨rfl, h2⟩ := this
    omega

end

variable (R : GridRotation F) (b : Block)

/-- The suppressed state: its rotation on the comb darts and on all other darts. -/
theorem suppressed_state : ∃ S : RotationState Dart,
    Relation.ReflTransGen MinorStep (trimmed R b) S ∧
    (∀ q q', (trimmed R b).σ (psi b q) = psi b q' → S.σ (combDart b q) = combDart b q') ∧
    (∀ q, S.α (combDart b q) = combDart b (crev q)) ∧
    (∀ x, x ∉ Set.range (combDart b) → S.σ x = x ∧ S.α x = x) ∧ S.Good := by
  have hF := trimmed_fits R b
  have hD := combChains_distinct b
  obtain ⟨S, hmin, hout, hdead, hrev, hgood⟩ := (combChains b).suppress hF
  let m := fun k => (combChains b).len k - 1
  have hαc : ∀ q, S.α (combDart b q) = combDart b (crev q) := by
    intro q
    rw [hrev _ (combDart_not_dead b q), trimmed_alpha R b (combDart_target b q), combDart_rev]
  refine ⟨S, hmin, ?_, hαc, ?_, hgood⟩
  · intro q q' h
    have h1 := hout (psi b q) (psi_outer b q)
    unfold combDart
    rw [h1, h]
  · intro x hx
    by_cases ht : IsTarget b x
    · obtain ⟨k, i, hi, rfl | rfl⟩ := ht
      · by_cases hl : i < (combChains b).len k - 1
        · exact ⟨(hdead k i hl).1, (hdead k i hl).2.1⟩
        · exfalso
          apply hx
          refine ⟨startDart k, ?_⟩
          rw [combDart_start]
          congr 1
          omega
      · by_cases hl : i < (combChains b).len k - 1
        · exact ⟨(hdead k i hl).2.2.1, (hdead k i hl).2.2.2⟩
        · exfalso
          apply hx
          refine ⟨finishDart k, ?_⟩
          rw [combDart_finish]
          congr 1
          omega
    · have hnotstart : ∀ c, (combChains b).fw c 0 ≠ x := fun c h =>
        ht (h ▸ ⟨c, 0, len_pos b c, .inl rfl⟩)
      have hnin : ¬(combChains b).Inner x := by
        rintro ⟨c, k, _, hk, h | h⟩
        · exact ht ⟨c, k - 1, by omega, .inr h⟩
        · exact ht ⟨c, k, hk, .inl h⟩
      have hnd : ¬(combChains b).Dead m x := by
        rintro ⟨c, i, hi, h | h⟩ <;> change i < (combChains b).len c - 1 at hi
        · exact ht ⟨c, i, by omega, .inl h⟩
        · exact ht ⟨c, i, by omega, .inr h⟩
      have h1 := hout x hnin
      rw [Chains.rep_other _ hnotstart, trimmed_off_sigma R b ht,
        Chains.rep_other _ hnotstart] at h1
      exact ⟨h1, (hrev x hnd).trans (trimmed_off_alpha R b ht)⟩

/-- The comb darts as an embedding. -/
noncomputable def combEmb : Fin 56 ↪ Dart := ⟨combDart b, combDart_injective b⟩

theorem card_outside : Nat.card {x : Dart // x ∉ Set.range (combEmb b)} = 4003936 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, card_darts]
  have : Fintype.card {x : Dart // x ∈ Set.range (combEmb b)} = 56 := by
    have h := Fintype.card_range (combEmb b)
    rw [Fintype.card_fin] at h
    convert h
  rw [this]

/-- **The comb extraction witness** for every rotation with an all-facial block. -/
theorem combExtraction_nonempty (hgood : ∀ u, blockCell b u ∈ R.goodCells) :
    Nonempty (CombExtraction R) := by
  classical
  obtain ⟨a0, a1, a2, hrot⟩ := trimmed_comb_rotation R b hgood
  obtain ⟨S, hmin, hstep, hαc, hout, hgoodS⟩ := suppressed_state R b
  have hminor : Relation.ReflTransGen MinorStep (RotationMinor.RibbonData.asState R.ribbon) S := by
    rw [← gridState_eq R]
    exact (trimmed_minor R b).trans hmin
  have hfix : ∀ x, S.α x = x ↔ x ∉ Set.range (combEmb b) := by
    intro x
    constructor
    · rintro h ⟨q, rfl⟩
      change S.α (combDart b q) = combDart b q at h
      rw [hαc] at h
      exact crev_ne q (combDart_injective b h)
    · intro h
      exact (hout x h).2
  have hcount : S.r = Nat.card {x : Dart // x ∉ Set.range (combEmb b)} := by
    rw [hgoodS.1, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hfix)
  have he : S.e = 28 := by
    have h2 := hgoodS.2
    rw [hcount, card_outside, card_darts] at h2
    omega
  rcases hrot with h | h
  · refine ⟨⟨S, ⟨cnextPerm a0 a1 a2, crevPerm, 28, 0⟩, combEmb b, hminor, ?_, ?_, ?_, ?_,
      he,
      hcount, rfl, rfl, cnextPerm_cycleCard a0 a1 a2, a0, a1, a2, crev_crev, ?_⟩⟩
    · intro q
      exact hstep q _ (h q)
    · intro q
      exact hαc q
    · exact fun x hx => (hout x hx).1
    · exact fun x hx => (hout x hx).2
    · exact .inl (cnextPerm_order a0 a1 a2)
  · refine ⟨⟨S, ⟨(cnextPerm a0 a1 a2)⁻¹, crevPerm, 28, 0⟩, combEmb b, hminor, ?_, ?_,
      ?_, ?_, he,
      hcount, rfl, rfl, ?_, a0, a1, a2, crev_crev, ?_⟩⟩
    · intro q
      apply hstep q
      have h' := h ((cnextPerm a0 a1 a2)⁻¹ q)
      have e : cnext a0 a1 a2 ((cnextPerm a0 a1 a2)⁻¹ q) = q := by
        change (cnextPerm a0 a1 a2) ((cnextPerm a0 a1 a2)⁻¹ q) = q
        simp
      rw [e] at h'
      exact h'
    · intro q
      exact hαc q
    · exact fun x hx => (hout x hx).1
    · exact fun x hx => (hout x hx).2
    · change cycleCard (cnextPerm a0 a1 a2)⁻¹ = 19
      rw [cycleCard_inv, cnextPerm_cycleCard]
    · refine .inr fun d => ?_
      change ((((cnextPerm a0 a1 a2)⁻¹)⁻¹ * crevPerm) d).val = _
      rw [inv_inv]
      exact cnextPerm_order a0 a1 a2 d

/-- The vertices of K are connected through the darts of any rotation. -/
theorem gridRotation_connected (x y : KVertex) :
    Relation.ReflTransGen (fun a c => ∃ d, R.ribbon.vertex d = a ∧
      R.ribbon.vertex (R.ribbon.rev d) = c) x y := by
  have h := KGraph_connected.preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  refine Relation.ReflTransGen.mono ?_ x y h
  intro a c hac
  obtain ⟨d, hd1, hd2⟩ := hac
  refine ⟨d, by rw [R.vertex_eq, hd1], ?_⟩
  rw [R.vertex_eq, R.rev_eq]
  exact hd2

/-- The capped ribbon surface of a rotation of K is an orientable closed surface, so its Euler
characteristic is `2 - 2g`. -/
theorem gridRotation_eulerChar_genus :
    ∃ g : ℕ, R.ribbon.surface.eulerChar = 2 - 2 * (g : ℤ) := by
  have hsurf := R.ribbon.isTriangulatedSurface
  have hconn := R.ribbon.connected_of_ribbon_connected (gridRotation_connected R)
  obtain ⟨t, ⟨q⟩, -⟩ := hsurf.existsUnique_surfaceType hconn
  have ho := (hsurf.isOrientable_iff_surfaceType hconn q).1 R.ribbon.isOrientable
  have hχ := hsurf.eulerChar_surfaceType q
  cases t with
  | orientable g => exact ⟨g, hχ.symm⟩
  | nonorientable k => exact False.elim ho

/-- **Lower bound for rotation systems of K.** Every rotation system of the explicit graph K has
capped ribbon surface of Euler characteristic at most `-6`. -/
theorem gridRotation_eulerChar_le (R : GridRotation F) : R.ribbon.surface.eulerChar ≤ -6 := by
  by_contra h
  obtain ⟨g, hg⟩ := gridRotation_eulerChar_genus R
  have hg3 : g ≤ 3 := by omega
  obtain ⟨b, hb⟩ := R.exists_all_facial_block g hg3 hg
  obtain ⟨W⟩ := combExtraction_nonempty R b hb
  exact h (comb_extraction_implies_lower R W)

/-- Equivalently, the capped ribbon surface of every rotation system of K has genus at least
four. -/
theorem gridRotation_genus_ge_four (R : GridRotation F) (g : ℕ)
    (hg : R.ribbon.surface.eulerChar = 2 - 2 * (g : ℤ)) : 4 ≤ g := by
  have := gridRotation_eulerChar_le R
  omega

end HananiTutteGenusThree.Grid
