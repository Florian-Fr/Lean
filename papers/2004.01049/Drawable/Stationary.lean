module

public import Drawable.Defs

/-! # Stationary numbers and encircling

Definition 3.1 and Lemma 3.3 of arXiv:2004.01049. A stationary number records the first
covering stroke or the last subsequent color change. An untouched point has number zero.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace Drawable

attribute [local instance] Classical.propDecidable

/-- Definition 3.1 of arXiv:2004.01049, with zero for untouched points. -/
def SNWith (op : Set P → Set P) (w : ℕ → Set P) : ℕ → P → ℕ
  | 0, _ => 0
  | n + 1, x => if (x ∈ stageWith op w (n + 1) ↔ x ∈ stageWith op w n) ∧
      (SNWith op w n x = 0 → x ∉ op (w n))
      then SNWith op w n x else n + 1

abbrev SN := SNWith N
abbrev SNLe := SNWith Nle

theorem stationary_le (op : Set P → Set P) (w : ℕ → Set P) (n : ℕ) (x : P) :
    SNWith op w n x ≤ n := by
  induction n with
  | zero => simp [SNWith]
  | succ n ih =>
    simp only [SNWith]
    split
    · omega
    · exact le_rfl

/-- The color is constant after its stationary number. -/
theorem stationary_stable (op : Set P → Set P) (w : ℕ → Set P) {n k : ℕ} (x : P)
    (hk : k ≤ n) (hs : SNWith op w n x ≤ k) :
    (x ∈ stageWith op w k ↔ x ∈ stageWith op w n) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases he : (x ∈ stageWith op w (n + 1) ↔ x ∈ stageWith op w n) ∧
        (SNWith op w n x = 0 → x ∉ op (w n))
    · have hs' : SNWith op w n x ≤ k := by
        simpa only [SNWith, ite_eq_left he] using hs
      by_cases hk' : k ≤ n
      · exact (ih hk' hs').trans he.1.symm
      · have : k = n + 1 := by omega
        subst k
        rfl
    · have hs' : n + 1 ≤ k := by simpa only [SNWith, ite_eq_right he] using hs
      have : k = n + 1 := le_antisymm hk hs'
      subst k
      rfl

theorem stationary_pos_of_black (op : Set P → Set P) (w : ℕ → Set P) {n : ℕ} {x : P}
    (hx : x ∈ stageWith op w n) : 0 < SNWith op w n x := by
  by_contra h
  have hs : SNWith op w n x ≤ 0 := by omega
  have := (stationary_stable op w x (Nat.zero_le n) hs).mpr hx
  simp at this

theorem stationary_zero_white (op : Set P → Set P) (w : ℕ → Set P) {n : ℕ} {x : P}
    (hx : SNWith op w n x = 0) : x ∉ stageWith op w n := by
  intro h
  have := stationary_pos_of_black op w h
  omega

theorem color_unchanged_of_not_covered (op : Set P → Set P) (w : ℕ → Set P)
    (n : ℕ) {x : P} (hx : x ∉ op (w n)) :
    (x ∈ stageWith op w (n + 1) ↔ x ∈ stageWith op w n) := by
  simp only [stageWith]
  split <;> simp [hx]

/-- The zero convention in Definition 3.1 applies exactly to points that no stroke covers. -/
theorem stationary_zero_iff_untouched (op : Set P → Set P) (w : ℕ → Set P)
    (n : ℕ) (x : P) :
    SNWith op w n x = 0 ↔ ∀ k < n, x ∉ op (w k) := by
  induction n with
  | zero => simp [SNWith]
  | succ n ih =>
    by_cases he : (x ∈ stageWith op w (n + 1) ↔ x ∈ stageWith op w n) ∧
        (SNWith op w n x = 0 → x ∉ op (w n))
    · rw [SNWith, ite_eq_left he]
      constructor
      · intro hs k hk
        by_cases hkn : k < n
        · exact ih.mp hs k hkn
        · have : k = n := by omega
          subst k
          exact he.2 hs
      · intro h
        exact ih.mpr fun k hk => h k (by omega)
    · rw [SNWith, ite_eq_right he]
      constructor
      · omega
      · intro h
        have hn : x ∉ op (w n) := h n (by omega)
        exact False.elim (he ⟨color_unchanged_of_not_covered op w n hn, fun _ => hn⟩)

/-- A positive stationary number identifies a stroke covering the point. -/
theorem stationary_covered (op : Set P → Set P) (w : ℕ → Set P) {n : ℕ} {x : P}
    (hp : 0 < SNWith op w n x) :
    x ∈ op (w (SNWith op w n x - 1)) := by
  induction n with
  | zero => simp [SNWith] at hp
  | succ n ih =>
    by_cases he : (x ∈ stageWith op w (n + 1) ↔ x ∈ stageWith op w n) ∧
        (SNWith op w n x = 0 → x ∉ op (w n))
    · simpa only [SNWith, ite_eq_left he] using
        ih (by simpa only [SNWith, ite_eq_left he] using hp)
    · simp only [SNWith, ite_eq_right he, Nat.add_sub_cancel]
      by_contra hx
      exact he ⟨color_unchanged_of_not_covered op w n hx, fun _ => hx⟩

theorem covered_same_color (op : Set P → Set P) (w : ℕ → Set P) (n : ℕ) {x y : P}
    (hx : x ∈ op (w n)) (hy : y ∈ op (w n)) :
    (x ∈ stageWith op w (n + 1) ↔ y ∈ stageWith op w (n + 1)) := by
  simp only [stageWith]
  split <;> simp [hx, hy]

/-- Encircling remains valid when the disks have an arbitrary set of centers. -/
theorem EncirclesWith.covered {B : P → Set P} {S T A : Set P}
    (h : EncirclesWith B S T) {y : P} (hy : y ∈ T)
    (ha : y ∈ neighborhood B A) : ∃ x ∈ S, x ∈ neighborhood B A := by
  obtain ⟨c, hc, hyc⟩ := mem_neighborhood.mp ha
  by_contra hn
  have hd : Disjoint (B c) S := by
    apply Set.disjoint_left.mpr
    intro x hx hs
    exact hn ⟨x, hs, mem_neighborhood.mpr ⟨c, hc, hx⟩⟩
  exact Set.disjoint_left.mp (h c hd) hyc hy

/-- Lemma 3.3 of arXiv:2004.01049, for any family of drawing disks. -/
theorem stationary_max_lt (B : P → Set P) (w : ℕ → Set P) (n : ℕ)
    {S T : Finset P} (hS : S.Nonempty) (hT : T.Nonempty)
    (henc : EncirclesWith B (S : Set P) T)
    (hcol : Opposite (stageWith (neighborhood B) w n) S T) :
    T.sup (SNWith (neighborhood B) w n) < S.sup (SNWith (neighborhood B) w n) := by
  obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup T hT (SNWith (neighborhood B) w n)
  rw [hmax]
  by_cases hz : SNWith (neighborhood B) w n y = 0
  · obtain ⟨x, hx⟩ := hS
    have hyw := stationary_zero_white (neighborhood B) w hz
    have hxb := (hcol x hx y hy).mpr hyw
    rw [hz]
    exact lt_of_lt_of_le (stationary_pos_of_black (neighborhood B) w hxb)
      (Finset.le_sup hx)
  · have hp : 0 < SNWith (neighborhood B) w n y := Nat.pos_of_ne_zero hz
    have hyc := stationary_covered (neighborhood B) w hp
    obtain ⟨x, hx, hxc⟩ := henc.covered hy hyc
    have hxy : SNWith (neighborhood B) w n y < SNWith (neighborhood B) w n x := by
      by_contra hn
      have hsx : SNWith (neighborhood B) w n x ≤ SNWith (neighborhood B) w n y :=
        Nat.le_of_not_gt hn
      have hk := stationary_le (neighborhood B) w n y
      have hxs := stationary_stable (neighborhood B) w x hk hsx
      have hys := stationary_stable (neighborhood B) w y hk le_rfl
      have hc := covered_same_color (neighborhood B) w
        (SNWith (neighborhood B) w n y - 1) hxc hyc
      have hpred : SNWith (neighborhood B) w n y - 1 + 1 =
          SNWith (neighborhood B) w n y := by omega
      rw [hpred] at hc
      have hsame := hxs.symm.trans (hc.trans hys)
      have hop := hcol x hx y hy
      exact iff_not_self (hsame.symm.trans hop)
    exact lt_of_lt_of_le hxy (Finset.le_sup hx)

/-- Lemma 3.3 of arXiv:2004.01049. -/
theorem lemma_3_3 (w : ℕ → Set P) (n : ℕ) {S T : Finset P}
    (hS : S.Nonempty) (hT : T.Nonempty) (henc : Encircles S T)
    (hcol : Opposite (stage w n) S T) : T.sup (SN w n) < S.sup (SN w n) :=
  stationary_max_lt _ w n hS hT henc hcol

/-- The closed-disk form of Lemma 3.3 of arXiv:2004.01049. -/
theorem lemma_3_3_le (w : ℕ → Set P) (n : ℕ) {S T : Finset P}
    (hS : S.Nonempty) (hT : T.Nonempty) (henc : EncirclesLe S T)
    (hcol : Opposite (stageLe w n) S T) : T.sup (SNLe w n) < S.sup (SNLe w n) :=
  stationary_max_lt _ w n hS hT henc hcol

/-- A family of finite opposite-colored encircling configurations excludes a finite drawing. -/
theorem not_drawableWith_of_encircling_descent {ι : Type*} [Nonempty ι]
    (B : P → Set P) (A : Set P) (F : ι → Finset P)
    (hne : ∀ i, (F i).Nonempty)
    (hnext : ∀ i, ∃ j, EncirclesWith B (F i : Set P) (F j) ∧ Opposite A (F i) (F j)) :
    ¬ DrawableWith (neighborhood B) A := by
  rintro ⟨n, _, w, hw⟩
  let M (i : ι) := (F i).sup (SNWith (neighborhood B) w n)
  have hbad : ∀ k : ℕ, ∀ i : ι, M i = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      obtain ⟨j, hj, hc⟩ := hnext i
      have hc' : Opposite (stageWith (neighborhood B) w n) (F i) (F j) := by
        simpa only [hw] using hc
      have hlt := stationary_max_lt B w n (hne i) (hne j) hj hc'
      exact ih (M j) (by change M j < M i at hlt; simpa only [hi] using hlt) j rfl
  exact hbad _ (Classical.choice ‹Nonempty ι›) rfl

/-- Arbitrarily small finite clouds of both colors, each encircling a common neighborhood,
exclude a finite drawing. This is the descent used in Theorem 4.6 of arXiv:2004.01049. -/
theorem not_drawableWith_of_small_clouds (K : P → Set P) (A : Set P) (U : ℝ → Set P)
    (hcloud : ∀ r : ℝ, 0 < r → ∃ B W : Finset P,
      B.Nonempty ∧ W.Nonempty ∧ (B : Set P) ⊆ A ∧ (W : Set P) ⊆ Aᶜ ∧
      (B : Set P) ⊆ U r ∧ (W : Set P) ⊆ U r ∧
      ∃ ρ : ℝ, 0 < ρ ∧ EncirclesWith K (B : Set P) (U ρ) ∧
        EncirclesWith K (W : Set P) (U ρ)) :
    ¬ DrawableWith (neighborhood K) A := by
  let Good (S : Finset P) : Prop := S.Nonempty ∧
    ((S : Set P) ⊆ A ∨ (S : Set P) ⊆ Aᶜ) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ EncirclesWith K (S : Set P) (U ρ)
  obtain ⟨B₀, W₀, hB₀, _, hcB₀, _, _, _, ρ₀, hp₀, heB₀, _⟩ := hcloud 1 zero_lt_one
  have hgood : Good B₀ := ⟨hB₀, Or.inl hcB₀, ρ₀, hp₀, heB₀⟩
  let : Nonempty {S : Finset P // Good S} := ⟨⟨B₀, hgood⟩⟩
  apply not_drawableWith_of_encircling_descent (ι := {S : Finset P // Good S}) K A
    Subtype.val (fun S => S.property.1)
  intro S
  obtain ⟨ρ, hρ, henc⟩ := S.property.2.2
  obtain ⟨B, W, hB, hW, hcB, hcW, huB, huW, σ, hσ, heB, heW⟩ := hcloud ρ hρ
  rcases S.property.2.1 with hblack | hwhite
  · refine ⟨⟨W, hW, Or.inr hcW, σ, hσ, heW⟩, ?_, ?_⟩
    · intro c hc
      exact (henc c hc).mono_right huW
    · intro x hx y hy
      exact ⟨fun _ => hcW hy, fun _ => hblack hx⟩
  · refine ⟨⟨B, hB, Or.inl hcB, σ, hσ, heB⟩, ?_, ?_⟩
    · intro c hc
      exact (henc c hc).mono_right huB
    · intro x hx y hy
      exact ⟨fun hxA => False.elim (hwhite hx hxA),
        fun hyA => False.elim (hyA (hcB hy))⟩

end Drawable
