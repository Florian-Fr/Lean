module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.PEquiv
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith

/-!
# Matchings of barcodes and the bottleneck distance

A barcode over the real line is a family `I : A → Set ℝ` of intervals, which may be open, closed,
half-open or unbounded.

* `IsClose δ S T`: every point of `S` has distance at most `δ` from a point of `T` and conversely.
  For intervals with end points this says that corresponding end points differ by at most `δ`, with
  a condition on the kinds of the end points if they differ by exactly `δ`. For half-open intervals
  this condition is satisfied, see `isClose_Ico_iff` and `isClose_Ici_iff`.
* `IsShort δ S`: the set `S` contains no two points `t` and `t + 2δ`.
* `IsBarMatching δ I J m`: the partial matching `m : A ≃. B` (Mathlib's `PEquiv`) is a
  *`δ`-matching*: matched bars are `δ`-close, and unmatched bars are `δ`-short.
* `bottleneckDist I J`: the infimum of the `δ` for which there is a `δ`-matching, with the triangle
  inequality `bottleneckDist_triangle`.
* `exists_pequiv_of_injective`: two injections, from `A₀ ⊆ A` to `B` and from `B₀ ⊆ B` to `A`, that
  respect a relation can be combined to one partial matching that covers `A₀` and `B₀` (the theorem
  of Mendelsohn and Dulmage).
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical NNReal ENNReal

namespace TopComb.PersistenceModules

section Combine

variable {A B : Type*}

private theorem mem_dite_choose {X : Type*} (p : X → Prop) (hp : ∀ x y, p x → p y → x = y)
    (x : X) : x ∈ (if h : ∃ x, p x then some h.choose else none) ↔ p x := by
  constructor
  · intro h
    split_ifs at h with h'
    · exact Option.mem_some_iff.1 h ▸ h'.choose_spec
    · exact absurd h (by simp)
  · intro hx
    have h : ∃ x, p x := ⟨x, hx⟩
    rw [dite_eq_left h]
    exact Option.mem_some_iff.2 (hp _ _ h.choose_spec hx)

/-- The partial matching of a relation that is single-valued in both directions. -/
def pequivOfRel (M : A → B → Prop) (h₁ : ∀ a b b', M a b → M a b' → b = b')
    (h₂ : ∀ a a' b, M a b → M a' b → a = a') : A ≃. B where
  toFun a := if h : ∃ b, M a b then some h.choose else none
  invFun b := if h : ∃ a, M a b then some h.choose else none
  inv a b := by
    exact (mem_dite_choose (fun a ↦ M a b) (fun a a' ↦ h₂ a a' b) a).trans
      (mem_dite_choose (fun b ↦ M a b) (fun b b' ↦ h₁ a b b') b).symm

theorem mem_pequivOfRel {M : A → B → Prop} {h₁ h₂} {a : A} {b : B} :
    b ∈ pequivOfRel M h₁ h₂ a ↔ M a b :=
  mem_dite_choose (fun b ↦ M a b) (fun b b' ↦ h₁ a b b') b

/-- **Combining two injections to a matching** (N. S. Mendelsohn and A. L. Dulmage, 1958). Let `R`
be a relation between `A` and `B`, let `f` be an injection of a subset of `A` into `B` and `g` an
injection of a subset of `B` into `A` that respect `R`. Then there is a partial matching within `R`
that covers both subsets. -/
theorem exists_pequiv_of_injective {R : A → B → Prop} {p : A → Prop} {q : B → Prop}
    (f : Subtype p → B) (hf : Function.Injective f) (hfR : ∀ a : Subtype p, R a (f a))
    (g : Subtype q → A) (hg : Function.Injective g) (hgR : ∀ b : Subtype q, R (g b) b) :
    ∃ m : A ≃. B, (∀ a b, b ∈ m a → R a b) ∧ (∀ a, p a → ∃ b, b ∈ m a) ∧
      ∀ b, q b → ∃ a, b ∈ m a := by
  -- `X = {a | p a} ∖ g ({b | q b} ∖ f X)`
  let Φ : Set A →o Set A :=
    { toFun X := {a | p a ∧ ∀ b : Subtype q, g b = a → ∃ a' : Subtype p, a'.1 ∈ X ∧ f a' = b}
      monotone' X Y h a ha := ⟨ha.1, fun b hb ↦ (ha.2 b hb).imp fun _ h' ↦ ⟨h h'.1, h'.2⟩⟩ }
  let X := Φ.lfp
  have hX (a : A) : a ∈ X ↔
      p a ∧ ∀ b : Subtype q, g b = a → ∃ a' : Subtype p, a'.1 ∈ X ∧ f a' = b :=
    Set.ext_iff.1 Φ.map_lfp.symm a
  let M (a : A) (b : B) : Prop := (∃ h : p a, a ∈ X ∧ f ⟨a, h⟩ = b) ∨
    ∃ h : q b, g ⟨b, h⟩ = a ∧ ∀ a' : Subtype p, a'.1 ∈ X → f a' ≠ b
  have hM₁ (a : A) (b b' : B) (h : M a b) (h' : M a b') : b = b' := by
    rcases h with ⟨h, haX, rfl⟩ | ⟨h, rfl, hb⟩ <;> rcases h' with ⟨h', haX', rfl⟩ | ⟨h', hg', hb'⟩
    · rfl
    · obtain ⟨a', ha', hfa⟩ := ((hX a).1 haX).2 _ hg'
      exact absurd hfa (hb' a' ha')
    · obtain ⟨a', ha', hfa⟩ := ((hX _).1 haX').2 _ rfl
      exact absurd hfa (hb a' ha')
    · exact (congrArg Subtype.val (hg hg')).symm
  have hM₂ (a a' : A) (b : B) (h : M a b) (h' : M a' b) : a = a' := by
    rcases h with ⟨h, haX, rfl⟩ | ⟨h, rfl, hb⟩ <;> rcases h' with ⟨h', haX', hf'⟩ | ⟨h', hg', hb'⟩
    · exact (congrArg Subtype.val (hf hf')).symm
    · exact absurd rfl (hb' ⟨a, h⟩ haX)
    · exact absurd hf' (hb ⟨a', h'⟩ haX')
    · exact hg'
  refine ⟨pequivOfRel M hM₁ hM₂, fun a b h ↦ ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases mem_pequivOfRel.1 h with ⟨ha, -, rfl⟩ | ⟨hb, rfl, -⟩
    exacts [hfR ⟨a, ha⟩, hgR ⟨b, hb⟩]
  · by_cases haX : a ∈ X
    · exact ⟨_, mem_pequivOfRel.2 (Or.inl ⟨ha, haX, rfl⟩)⟩
    · have := mt (hX a).2 haX
      push Not at this
      obtain ⟨b, hb, hb'⟩ := this ha
      exact ⟨b, mem_pequivOfRel.2 (Or.inr ⟨b.2, hb, hb'⟩)⟩
  · by_cases h : ∃ a' : Subtype p, a'.1 ∈ X ∧ f a' = b
    · obtain ⟨a', ha', rfl⟩ := h
      exact ⟨a', mem_pequivOfRel.2 (Or.inl ⟨a'.2, ha', rfl⟩)⟩
    · push Not at h
      exact ⟨_, mem_pequivOfRel.2 (Or.inr ⟨hb, rfl, h⟩)⟩

end Combine

section Close

variable {δ ε : ℝ} {S T U : Set ℝ}

/-- Two sets of real numbers are `δ`-close if every point of each set has distance at most `δ` from
a point of the other set. -/
def IsClose (δ : ℝ) (S T : Set ℝ) : Prop :=
  (∀ s ∈ S, ∃ t ∈ T, |s - t| ≤ δ) ∧ ∀ t ∈ T, ∃ s ∈ S, |s - t| ≤ δ

/-- A set of real numbers is `δ`-short if it contains no two points `t` and `t + 2δ`. -/
def IsShort (δ : ℝ) (S : Set ℝ) : Prop := ∀ t ∈ S, t + δ + δ ∉ S

theorem IsClose.symm (h : IsClose δ S T) : IsClose δ T S :=
  ⟨fun t ht ↦ (h.2 t ht).imp fun s hs ↦ ⟨hs.1, abs_sub_comm s t ▸ hs.2⟩,
    fun s hs ↦ (h.1 s hs).imp fun t ht ↦ ⟨ht.1, abs_sub_comm s t ▸ ht.2⟩⟩

theorem IsClose.refl (hδ : 0 ≤ δ) (S : Set ℝ) : IsClose δ S S :=
  ⟨fun s hs ↦ ⟨s, hs, by simpa using hδ⟩, fun s hs ↦ ⟨s, hs, by simpa using hδ⟩⟩

theorem IsClose.trans (h : IsClose δ S T) (h' : IsClose ε T U) : IsClose (δ + ε) S U := by
  constructor
  · intro s hs
    obtain ⟨t, ht, hst⟩ := h.1 s hs
    obtain ⟨u, hu, htu⟩ := h'.1 t ht
    exact ⟨u, hu, (abs_sub_le s t u).trans (add_le_add hst htu)⟩
  · intro u hu
    obtain ⟨t, ht, htu⟩ := h'.2 u hu
    obtain ⟨s, hs, hst⟩ := h.2 t ht
    exact ⟨s, hs, (abs_sub_le s t u).trans (add_le_add hst htu)⟩

theorem IsClose.mono (h : IsClose δ S T) (hδε : δ ≤ ε) : IsClose ε S T :=
  ⟨fun s hs ↦ (h.1 s hs).imp fun _ ht ↦ ⟨ht.1, ht.2.trans hδε⟩,
    fun t ht ↦ (h.2 t ht).imp fun _ hs ↦ ⟨hs.1, hs.2.trans hδε⟩⟩

/-- If an interval `T` is `δ`-close to a set that contains `t` and `r ≥ t + 2δ`, then `T` contains
the points between `t + δ` and `r - δ`. -/
theorem IsClose.mem_of_mem (h : IsClose δ S T) (hT : T.OrdConnected) {t r u : ℝ} (ht : t ∈ S)
    (hr : r ∈ S) (htu : t + δ ≤ u) (hur : u + δ ≤ r) : u ∈ T := by
  obtain ⟨x, hx, htx⟩ := h.1 t ht
  obtain ⟨y, hy, hry⟩ := h.1 r hr
  rw [abs_le] at htx hry
  exact hT.out hx hy ⟨by linarith, by linarith⟩

theorem IsShort.mono (hS : S.OrdConnected) (h : IsShort δ S) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) :
    IsShort ε S := fun t ht ht' ↦
  h t ht (hS.out ht ht' ⟨by linarith, by linarith⟩)

theorem IsShort.of_isClose (hT : T.OrdConnected) (h : IsShort ε T) (hST : IsClose δ S T)
    (hε : 0 ≤ ε) : IsShort (δ + ε) S := fun t ht ht' ↦
  h (t + δ) (hST.mem_of_mem hT ht ht' le_rfl (by linarith))
    (hST.mem_of_mem hT ht ht' (by linarith) (by linarith))

/-- Two half-open intervals are `δ`-close if and only if corresponding end points differ by at most
`δ`. -/
theorem isClose_Ico_iff {b d b' d' : ℝ} (h : b < d) (h' : b' < d') :
    IsClose δ (Ico b d) (Ico b' d') ↔ |b - b'| ≤ δ ∧ |d - d'| ≤ δ := by
  have aux {b d b' d' : ℝ} (h : b < d)
      (hc : ∀ s ∈ Ico b d, ∃ t ∈ Ico b' d', |s - t| ≤ δ) : b' ≤ b + δ ∧ d ≤ d' + δ := by
    constructor
    · obtain ⟨t, ht, hbt⟩ := hc b ⟨le_rfl, h⟩
      linarith [(abs_le.1 hbt).1, ht.1]
    · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
      obtain ⟨t, ht, hbt⟩ := hc (max b x) ⟨le_max_left _ _, max_lt h hx⟩
      linarith [(abs_le.1 hbt).2, ht.2, le_max_right b x]
  have aux' {b d b' d' : ℝ} (h' : b' < d') (hb : |b - b'| ≤ δ) (hd : |d - d'| ≤ δ) :
      ∀ s ∈ Ico b d, ∃ t ∈ Ico b' d', |s - t| ≤ δ := by
    intro s hs
    rw [abs_le] at hb hd
    have hδ : 0 ≤ δ := by linarith
    by_cases h1 : s < b'
    · exact ⟨b', ⟨le_rfl, h'⟩, abs_le.2 ⟨by linarith [hs.1], by linarith⟩⟩
    by_cases h2 : s < d'
    · exact ⟨s, ⟨not_lt.1 h1, h2⟩, by simpa using hδ⟩
    -- `s ≥ d'`, but `s - δ < d'`
    · push Not at h1 h2
      refine ⟨max b' (s - δ), ⟨le_max_left _ _, max_lt h' (by linarith [hs.2])⟩, abs_le.2 ⟨?_, ?_⟩⟩
      · linarith [max_le h1 (sub_le_self s hδ)]
      · linarith [le_max_right b' (s - δ)]
  constructor
  · intro hc
    have h1 := aux h hc.1
    have h2 := aux h' hc.symm.1
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hb, hd⟩
    exact ⟨aux' h' hb hd, (IsClose.symm (S := Ico b' d') ⟨aux' h (abs_sub_comm b b' ▸ hb)
      (abs_sub_comm d d' ▸ hd), by
        intro s hs
        obtain ⟨t, ht, h1⟩ := aux' h' hb hd s hs
        exact ⟨t, ht, abs_sub_comm s t ▸ h1⟩⟩).2⟩

/-- Two closed half-lines are `δ`-close if and only if their end points differ by at most `δ`. -/
theorem isClose_Ici_iff {b b' : ℝ} : IsClose δ (Ici b) (Ici b') ↔ |b - b'| ≤ δ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, h1⟩ := h1 b self_mem_Ici
    obtain ⟨s, hs, h2⟩ := h2 b' self_mem_Ici
    rw [abs_le] at h1 h2 ⊢
    exact ⟨by linarith [mem_Ici.1 ht], by linarith [mem_Ici.1 hs]⟩
  · intro h
    rw [abs_le] at h
    refine ⟨fun s hs ↦ ⟨max s b', le_max_right _ _, ?_⟩, fun s hs ↦ ⟨max s b, le_max_right _ _, ?_⟩⟩
    all_goals
      rw [mem_Ici] at hs
      rcases max_cases s b' with h1 | h1 <;> rcases max_cases s b with h2 | h2 <;>
        rw [abs_le] <;> constructor <;> linarith

/-- A nonempty half-open interval is `δ`-short if and only if its length is at most `2δ`. -/
theorem isShort_Ico_iff {b d : ℝ} (h : b < d) (hδ : 0 ≤ δ) :
    IsShort δ (Ico b d) ↔ d - b ≤ 2 * δ := by
  refine ⟨fun hs ↦ ?_, fun hd t ht ht' ↦ by linarith [ht.1, ht'.2]⟩
  by_contra h'
  exact hs b ⟨le_rfl, h⟩ ⟨by linarith, by linarith⟩

/-- A closed half-line is not `δ`-short. -/
theorem not_isShort_Ici {b : ℝ} (hδ : 0 ≤ δ) : ¬ IsShort δ (Ici b) := fun h ↦
  h b self_mem_Ici (mem_Ici.2 (by linarith))

end Close

section Matching

variable {A B C : Type*} {I : A → Set ℝ} {J : B → Set ℝ} {K : C → Set ℝ} {δ ε : ℝ}

/-- A partial matching `m` of two barcodes is a `δ`-matching if matched bars are `δ`-close and
unmatched bars are `δ`-short. -/
structure IsBarMatching (δ : ℝ) (I : A → Set ℝ) (J : B → Set ℝ) (m : A ≃. B) : Prop where
  isClose {a : A} {b : B} (h : b ∈ m a) : IsClose δ (I a) (J b)
  isShort_left (a : A) (h : ∀ b, b ∉ m a) : IsShort δ (I a)
  isShort_right (b : B) (h : ∀ a, b ∉ m a) : IsShort δ (J b)

namespace IsBarMatching

theorem refl (hδ : 0 ≤ δ) (I : A → Set ℝ) : IsBarMatching δ I I (PEquiv.refl A) where
  isClose h := by
    obtain rfl := Option.mem_some_iff.1 h
    exact IsClose.refl hδ _
  isShort_left a h := absurd (Option.mem_some_iff.2 rfl) (h a)
  isShort_right a h := absurd (Option.mem_some_iff.2 rfl) (h a)

theorem symm {m : A ≃. B} (h : IsBarMatching δ I J m) : IsBarMatching δ J I m.symm where
  isClose hb := (h.isClose (m.mem_iff_mem.1 hb)).symm
  isShort_left b hb := h.isShort_right b fun a ha ↦ hb a (m.mem_iff_mem.2 ha)
  isShort_right a ha := h.isShort_left a fun b hb ↦ ha b (m.mem_iff_mem.2 hb)

theorem mono {m : A ≃. B} (h : IsBarMatching δ I J m) (hI : ∀ a, (I a).OrdConnected)
    (hJ : ∀ b, (J b).OrdConnected) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) : IsBarMatching ε I J m where
  isClose hb := (h.isClose hb).mono hδε
  isShort_left a ha := (h.isShort_left a ha).mono (hI a) hδ hδε
  isShort_right b hb := (h.isShort_right b hb).mono (hJ b) hδ hδε

theorem trans {m : A ≃. B} {n : B ≃. C} (h : IsBarMatching δ I J m) (h' : IsBarMatching ε J K n)
    (hI : ∀ a, (I a).OrdConnected) (hJ : ∀ b, (J b).OrdConnected) (hK : ∀ c, (K c).OrdConnected)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : IsBarMatching (δ + ε) I K (m.trans n) where
  isClose hc := by
    obtain ⟨b, hb, hc⟩ := (PEquiv.mem_trans m n _ _).1 hc
    exact (h.isClose hb).trans (h'.isClose hc)
  isShort_left a ha := by
    by_cases hb : ∃ b, b ∈ m a
    · obtain ⟨b, hb⟩ := hb
      exact (h'.isShort_left b fun c hc ↦
        ha c ((PEquiv.mem_trans m n _ _).2 ⟨b, hb, hc⟩)).of_isClose (hJ b) (h.isClose hb) hε
    · push Not at hb
      exact (h.isShort_left a hb).mono (hI a) hδ (le_add_of_nonneg_right hε)
  isShort_right c hc := by
    by_cases hb : ∃ b, c ∈ n b
    · obtain ⟨b, hb⟩ := hb
      rw [add_comm]
      exact (h.isShort_right b fun a ha ↦
        hc a ((PEquiv.mem_trans m n _ _).2 ⟨b, ha, hb⟩)).of_isClose (hJ b) (h'.isClose hb).symm hδ
    · push Not at hb
      exact (h'.isShort_right c hb).mono (hK c) hε (le_add_of_nonneg_left hδ)

end IsBarMatching

/-- The bottleneck distance of two barcodes: the infimum of the `δ ≥ 0` for which there is a
`δ`-matching. -/
def bottleneckDist (I : A → Set ℝ) (J : B → Set ℝ) : ℝ≥0∞ :=
  sInf ((fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) '' {δ : ℝ≥0 | ∃ m : A ≃. B, IsBarMatching δ I J m})

theorem bottleneckDist_le {δ : ℝ≥0} {m : A ≃. B} (h : IsBarMatching δ I J m) :
    bottleneckDist I J ≤ δ := sInf_le ⟨δ, ⟨m, h⟩, rfl⟩

theorem bottleneckDist_lt_iff {r : ℝ≥0∞} :
    bottleneckDist I J < r ↔ ∃ δ : ℝ≥0, (δ : ℝ≥0∞) < r ∧ ∃ m : A ≃. B, IsBarMatching δ I J m := by
  rw [bottleneckDist, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨δ, h, rfl⟩, hr⟩ ↦ ⟨δ, hr, h⟩, fun ⟨δ, hr, h⟩ ↦ ⟨_, ⟨δ, h, rfl⟩, hr⟩⟩

theorem bottleneckDist_self (I : A → Set ℝ) : bottleneckDist I I = 0 :=
  le_antisymm ((bottleneckDist_le (δ := 0) (IsBarMatching.refl le_rfl I)).trans_eq
    ENNReal.coe_zero) bot_le

theorem bottleneckDist_comm (I : A → Set ℝ) (J : B → Set ℝ) :
    bottleneckDist I J = bottleneckDist J I := by
  refine congrArg sInf (congrArg _ (Set.ext fun δ ↦ ?_))
  exact ⟨fun ⟨m, h⟩ ↦ ⟨m.symm, h.symm⟩, fun ⟨m, h⟩ ↦ ⟨m.symm, h.symm⟩⟩

theorem bottleneckDist_triangle (hI : ∀ a, (I a).OrdConnected) (hJ : ∀ b, (J b).OrdConnected)
    (hK : ∀ c, (K c).OrdConnected) :
    bottleneckDist I K ≤ bottleneckDist I J + bottleneckDist J K := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hε' : (0 : ℝ≥0∞) < (ε / 2 : ℝ≥0) := ENNReal.coe_pos.2 (half_pos hε)
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.1 hfin
  obtain ⟨δ₁, hδ₁, m, hm⟩ := bottleneckDist_lt_iff.1 (ENNReal.lt_add_right h1.ne hε'.ne')
  obtain ⟨δ₂, hδ₂, n, hn⟩ := bottleneckDist_lt_iff.1 (ENNReal.lt_add_right h2.ne hε'.ne')
  have h := bottleneckDist_le (δ := δ₁ + δ₂) (m := m.trans n)
    (by simpa using hm.trans hn hI hJ hK δ₁.2 δ₂.2)
  refine h.trans ?_
  rw [ENNReal.coe_add]
  refine (add_le_add hδ₁.le hδ₂.le).trans_eq ?_
  rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

end Matching

end TopComb.PersistenceModules
