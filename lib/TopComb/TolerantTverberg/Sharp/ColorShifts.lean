module

public import TopComb.TolerantTverberg.ColorDeletion
public import TopComb.TolerantTverberg.Sharp.MarkedNets
import TopComb.TolerantTverberg.Sharp.Main

/-!
# Deletion of color classes with equal barycentric coefficients

The vertex set is `κ × Fin r`, where `r` is a prime power, with a color class of `r` vertices for
each `a ∈ κ`. A rainbow partition is given by a shift of the labels of every color class.

* `TopComb.TolerantTverberg.badShifts`: the partial assignments of shifts for which the points of
  the `r` parts with equal coefficients never have the same image.
* `TopComb.TolerantTverberg.exists_forall_exists_perm_colorPoint_eq_rpow`: Theorem 6.2 (ii), that is
  `r t + O(t ^ (1 / 2 - 1 / (2 m)))` color classes suffice for the deletion of `t` color classes,
  `m = (r - 1) d`.

A test `g` of the avoidance net hits the shift `g a` at the color `a`. If all patterns of hits of a
shift `s` on `m + 1` colors occurred for unmarked tests, then a test would avoid a good assignment
on these colors, which contradicts the choice of the marks. So these traces have VC dimension at
most `m`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 6.
-/

@[expose] public section

open Finset TopComb.Discrepancy TopComb.VCDimension

namespace TopComb.TolerantTverberg

section Shifts

variable {κ : Type*} [Fintype κ] {r d : ℕ} {G : Type*} [Group G]

/-- The bad partial assignments of shifts: there are no coefficients on the colors with a shift such
that the points of the `r` parts with these coefficients have the same image. -/
def badShifts (e : G ≃ Fin r) (f : (κ × Fin r → ℝ) → Fin d → ℝ) : Set (κ → Option G) :=
  {h | ¬ ∃ w ∈ simplex κ, (∀ a, h a = none → w a = 0) ∧
    ∀ i j, f (colorPoint (fun a => shiftPerm e ((h a).getD 1)) w i) =
      f (colorPoint (fun a => shiftPerm e ((h a).getD 1)) w j)}

variable {e : G ≃ Fin r} {f : (κ × Fin r → ℝ) → Fin d → ℝ}

theorem notMem_badShifts {h : κ → Option G} : h ∉ badShifts e f ↔
    ∃ w ∈ simplex κ, (∀ a, h a = none → w a = 0) ∧
      ∀ i j, f (colorPoint (fun a => shiftPerm e ((h a).getD 1)) w i) =
        f (colorPoint (fun a => shiftPerm e ((h a).getD 1)) w j) := by
  simp only [badShifts, Set.mem_ofPred_eq, not_not]

/-- An assignment is good if it contains shifts `s a` with coefficients that give points with the
same image. -/
theorem notMem_badShifts_of_forall {h : κ → Option G} {s : κ → G} {w : κ → ℝ} (hw : w ∈ simplex κ)
    (hs : ∀ a, w a ≠ 0 → h a = some (s a))
    (hf : ∀ i j, f (colorPoint (fun a => shiftPerm e (s a)) w i) =
      f (colorPoint (fun a => shiftPerm e (s a)) w j)) : h ∉ badShifts e f := by
  have h1 : ∀ i, colorPoint (fun a => shiftPerm e ((h a).getD 1)) w i =
      colorPoint (fun a => shiftPerm e (s a)) w i :=
    colorPoint_congr fun a ha => by rw [hs a ha, Option.getD_some]
  refine notMem_badShifts.2 ⟨w, hw, fun a ha => ?_, fun i j => ?_⟩
  · by_contra h0
    rw [hs a h0] at ha
    exact Option.some_ne_none _ ha
  · rw [h1, h1]
    exact hf i j

/-- Good assignments stay good if more shifts are assigned. -/
theorem notMem_badShifts_mono {h h' : κ → Option G} (hh : h ∉ badShifts e f)
    (hle : ∀ a g, h a = some g → h' a = some g) : h' ∉ badShifts e f := by
  obtain ⟨w, hw, hw0, hf⟩ := notMem_badShifts.1 hh
  refine notMem_badShifts_of_forall hw (fun a ha => ?_) hf
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (mt (hw0 a) ha)
  rw [hle a g hg, hg, Option.getD_some]

end Shifts

variable {r d : ℕ}

/-- **Theorem 6.2 (ii) of arXiv:2612.30206.** Let `r` be a prime power, `d ≥ 2` and `m = (r - 1) d`.
For a constant `C` and all `t ≥ 1`, every number of at least `r t + C t ^ (1 / 2 - 1 / (2 m))` color
classes of `r` vertices has the following property. For every continuous map to `ℝ^d` there is a
rainbow partition such that after the deletion of any `t` color classes there are points of the
faces spanned by the `r` parts with the same image and with equal barycentric coefficients. -/
theorem exists_forall_exists_perm_colorPoint_eq_rpow (hr : IsPrimePow r) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (t : ℕ) (κ : Type) [Fintype κ], 1 ≤ t →
      r * t + C * (t : ℝ) ^ alpha ((r - 1) * d) ≤ Fintype.card κ →
      ∀ f : (κ × Fin r → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (κ × Fin r)) →
        ∃ σ : κ → Equiv.Perm (Fin r), ∀ I : Finset κ, #I ≤ t →
          ∃ w ∈ simplex κ, (∀ a ∈ I, w a = 0) ∧
            ∀ i j, f (colorPoint σ w i) = f (colorPoint σ w j) := by
  classical
  obtain ⟨p, hp, G, _, _, _, hG, hcard⟩ := exists_commGroup_card_eq hr
  let e : G ≃ Fin r := Fintype.equivFinOfCardEq hcard
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  set m := (r - 1) * d with hm
  have hm2 : 2 ≤ m := hd.trans (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hr.one_lt))
  obtain ⟨C', -, key⟩ := exists_forall_deleteLabels_notMem_of_card_cleanTraces_le r m (m + 1)
    hr.pos hm2 (by omega) (2 * r * m) 1 (1 / r) 1 one_pos
  obtain ⟨C, -, hinv⟩ := exists_forall_lt_sub_rpow (p := 1 / r) (by positivity)
    (alpha_nonneg (by omega : 1 ≤ m)) (alpha_le_half m) C' ((m + 1 : ℕ) : ℝ)
  refine ⟨C, fun t κ _ ht hκ f hf => ?_⟩
  obtain ⟨hn, htn⟩ := hinv t (Fintype.card κ) ht (by
    rwa [div_div_eq_mul_div, div_one, mul_comm (t : ℝ)])
  have hn : m + 1 ≤ Fintype.card κ := by exact_mod_cast hn
  -- good assignments on `m + 1` colors
  have hgood : ∀ W : Finset κ, #W = m + 1 → ∃ s : κ → G, ∀ h : κ → Option G,
      (∀ a ∈ W, h a = some (s a)) → h ∉ badShifts e f := by
    intro W hW
    obtain ⟨s, w, hw, hw0, hwf⟩ := exists_shift hp hG e hW hf
    exact ⟨s, fun h hh => notMem_badShifts_of_forall hw
      (fun a ha => hh a (by by_contra haW; exact ha (hw0 a haW))) hwf⟩
  obtain ⟨F, hF, hFc⟩ := exists_isAvoidanceNet_log_le hr.one_lt hcard rfl (by omega : 1 ≤ m)
    (by omega) (badShifts e f) fun W hW hsh => by
      obtain ⟨s, hs⟩ := hgood W hW
      obtain ⟨h, hh, hhs⟩ := hsh fun a => s a
      exact hs h (fun a ha => hhs ⟨a, ha⟩) hh
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog : Real.log (2 * Fintype.card F) ≤
      2 * r * m * Real.log (Real.exp 1 * Fintype.card κ) ^ 2 := by
    rw [Fintype.card_coe]
    refine hFc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : (m : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega)
    have h2 := one_le_log_exp_mul_div (by linarith : (0 : ℝ) < m) h1
    have h3 : (0 : ℝ) < Fintype.card κ := by linarith
    exact pow_le_pow_left₀ (by linarith) (Real.log_le_log (by positivity)
      (div_le_self (by positivity) hm0)) 2
  obtain ⟨χ, hχ⟩ := key κ F G (fun g s a => decide (g.1 a = s)) (fun _ => ∅) (badShifts e f)
    (by omega) hcard hlog
    (fun g a => by
      rw [one_div_mul_cancel hr0.ne']
      have : ({s | decide (g.1 a = s) = true} : Finset G) = {g.1 a} := by
        ext s
        simp [eq_comm]
      rw [this]
      simp)
    (fun g a ha => by simp at ha)
    (fun h hh => by
      obtain ⟨g, hg, hgh⟩ := hF h hh
      refine ⟨⟨g, hg⟩, fun a s hs => decide_eq_false fun h0 => hgh a ?_⟩
      exact hs.trans (congrArg some h0.symm))
    (fun h hh h' hle => notMem_badShifts_mono hh hle)
    (fun h hh => by
      obtain ⟨w, hw, hw0, -⟩ := notMem_badShifts.1 hh
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have : ∀ a, w a = 0 := fun a => hw0 a <| by
        by_contra h0
        have : a ∈ assigned h := by simpa [assigned, Option.isSome_iff_ne_none] using h0
        simp [hemp] at this
      simpa [this] using hw.2)
    (fun T _ hT s l ω => by
      have hvc : PartialVC (fun (g : F) a => decide (g.1 a = s)) (fun g a => a ∈ T g) m := by
        intro ω hω
        have hinj := injective_of_cleanTraces_eq_univ hω
        obtain ⟨σ, hσ⟩ := hgood (univ.image ω) (by rw [card_image_of_injective _ hinj]; simp)
        obtain ⟨g, hgT, hg⟩ := exists_eq_of_cleanTraces_eq_univ hω fun j => decide (σ (ω j) ≠ s)
        let h : κ → Option G := fun a => if a ∈ univ.image ω then some (σ a) else none
        have hsupp : assigned h = univ.image ω := by
          ext a
          by_cases ha : a ∈ univ.image ω <;> simp only [assigned, mem_filter, mem_univ, true_and, h,
            ha, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true]
        refine hT g h (hσ h fun a ha => by simp only [h, ha, ↓reduceIte])
          (by rw [hsupp, card_image_of_injective _ hinj]; simp) (fun a b hab => ?_) ?_
        · by_cases ha : a ∈ univ.image ω
          · simp only [h, ha, ↓reduceIte, Option.some.injEq] at hab
            obtain ⟨j, -, rfl⟩ := mem_image.1 ha
            have h1 := decide_eq_decide.1 (hg j)
            refine decide_eq_false fun h2 => ?_
            rw [h2, ← hab] at h1
            by_cases h3 : σ (ω j) = s
            · exact h1.1 h3 h3
            · exact h3 (h1.2 h3)
          · rw [show h a = none from ite_eq_right ha] at hab
            exact (Option.some_ne_none _ hab.symm).elim
        · rw [hsupp, disjoint_left]
          intro a ha
          obtain ⟨j, -, rfl⟩ := mem_image.1 ha
          exact hgT j
      have := card_cleanTraces_le_pow hvc ω
      rw [one_mul, add_comm]
      exact_mod_cast this)
  refine ⟨fun a => shiftPerm e (χ a), fun I hI => ?_⟩
  obtain ⟨w, hw, hw0, hwf⟩ := notMem_badShifts.1 (hχ t htn I hI)
  have hwI : ∀ a ∈ I, w a = 0 := fun a ha => hw0 a (by simp [deleteLabels, ha])
  refine ⟨w, hw, hwI, ?_⟩
  have h1 : ∀ i, colorPoint (fun a => shiftPerm e (χ a)) w i =
      colorPoint (fun a => shiftPerm e ((deleteLabels χ I a).getD 1)) w i :=
    colorPoint_congr fun a ha => by
      have : a ∉ I := fun haI => ha (hwI a haI)
      simp [deleteLabels, this]
  intro i j
  rw [h1, h1]
  exact hwf i j

end TopComb.TolerantTverberg
