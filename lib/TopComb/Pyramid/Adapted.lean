module

public import TopComb.Pyramid.Relative

/-!
# Basis extension for upper-band pairs

The relative group has a canonical family of vectors from the full
band. Complete them using any lifts of upper-band labels in the
kernel. A prescribed property of these lifts is retained.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {f : X → ℝ} {s : ℕ → ℝ} {i j a b l r n : ℕ}
open TopComb.BandPairs

variable {hs : Monotone s} (G : Grid k β f hs n) {p : ℕ}

namespace Grid

variable (hi : i ≤ n)
include hi

theorem kernel_label (p : ℕ) (z : I) (h : (β z).lost p n i) :
    (G.upper hi p).vec z ∈ LinearMap.range (connect k p f (hs (Nat.zero_le i)) (s n)) := by
  apply ((exact_upper k p f (hs (Nat.zero_le i)) (s n)) _).mp
  rw [G.upper_full hi p z h.1,(G.full p).off h.2]

theorem rel_zero :
    ∃ F : Frame k (Rel k 0 f (hs (Nat.zero_le i)) (s n))
        (fun z => (β z).relative n i 0), ∀ z, (β z).quotient 0 n i →
      F.vec z = fromFull k 0 f (hs (Nat.zero_le i)) (s n) ((G.full 0).vec z) := by
  have hp := quotient_part (G.upper_full hi 0) (exact_full k 0 f (hs (Nat.zero_le i)) (s n))
  rw [LinearMap.range_eq_top.mpr (surj k f (hs (Nat.zero_le i)) (s n))] at hp
  exact complete _ hp

/-- Any choice of lifts works at a single cut. -/
theorem build (P : ∀ p, I → Rel k (p+1) f (hs (Nat.zero_le i)) (s n) → Prop)
    (h : ∀ p z, (β z).lost p n i → ∃ x,
      connect k p f (hs (Nat.zero_le i)) (s n) x = (G.upper hi p).vec z ∧ P p z x) :
    ∃ F : Relative k β f hs n i, G.Adapted hi F ∧
      ∀ p z, (β z).lost p n i → P p z ((F (p+1)).vec z) := by
  let δ (p : ℕ) := connect k p f (hs (Nat.zero_le i)) (s n)
  let π (p : ℕ) := fromFull k p f (hs (Nat.zero_le i)) (s n)
  have get (p : ℕ) (z : I) : ∃ x, (β z).lost p n i →
      δ p x = (G.upper hi p).vec z ∧ P p z x := by
    by_cases hz : (β z).lost p n i
    · obtain ⟨x,hx⟩ := h p z hz
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun hh => (hz hh).elim⟩
  choose b hb using get
  have step (p : ℕ) :
      ∃ F : Frame k (Rel k (p+1) f (hs (Nat.zero_le i)) (s n))
          (fun z => (β z).relative n i (p+1)),
        (∀ z, (β z).quotient (p+1) n i → F.vec z = π (p+1) ((G.full (p+1)).vec z)) ∧
        ∀ z, (β z).lost p n i → F.vec z = b p z := by
    have hp := quotient_part (G.upper_full hi (p+1))
      (exact_full k (p+1) f (hs (Nat.zero_le i)) (s n))
    rw [← (exact_rel k p f (hs (Nat.zero_le i)) (s n)).linearMap_ker_eq] at hp
    apply splice (δ p) (G.upper hi p) _ (b p) hp (K := fun z => (β z).lost p n i)
      (fun z hz => hz.1) _ (fun z hz => (hb p z hz).1)
      (fun z hz hl => (β z).separate hz.1 hl.1) (fun z => Iff.rfl)
    intro x z hz hn
    refine ⟨hz,fun hf => hn ?_⟩
    rw [← (G.upper_full hi p).coordinate hz hf]
    unfold δ
    rw [(exact_upper k p f (hs (Nat.zero_le i)) (s n)).apply_apply_eq_zero,map_zero]
  choose H hH hB using step
  obtain ⟨F₀,hF₀⟩ := G.rel_zero hi
  let F : Relative k β f hs n i := fun
    | 0 => F₀
    | p+1 => H p
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro p
    apply G.proj p _ hi
    cases p with
    | zero => exact hF₀
    | succ p => exact hH p
  · intro p z
    change δ p ((H p).vec z) = _
    by_cases hz : (β z).lost p n i
    · rw [ite_eq_left hz,hB p z hz]
      exact (hb p z hz).1
    rw [ite_eq_right hz]
    by_cases hq : (β z).quotient (p+1) n i
    · rw [hH p z hq]
      exact (exact_rel k p f (hs (Nat.zero_le i)) (s n)).apply_apply_eq_zero _
    rw [(H p).off (fun hv => hv.elim hq hz),map_zero]
  intro p z hz
  change P p z ((H p).vec z)
  rw [hB p z hz]
  exact (hb p z hz).2

end Grid

end TopComb.Pyramid
