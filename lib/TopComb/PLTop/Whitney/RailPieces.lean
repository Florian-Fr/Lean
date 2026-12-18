module

public import TopComb.PLTop.Whitney.RailTube

@[expose] public section

/-!
# Common breakpoints of the rails

The rails of the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) are
piecewise affine functions of `t` with different breakpoints: those of the arc `α` of `F`, of the
path of the slab along `G`, of its frame, of the depth and of the `c`-rail. The rail surface
(`railW`, `PLTop/Whitney/RailTube.lean`) needs common breakpoints `τ₀ < ⋯ < τ_N` with slopes on
each piece.

* `AffOff f B a b`: `f` is affine on every `[p, q] ⊆ [a, b]` without points of `B` inside.
* `exists_sorted_finset`: a finite set containing `a < b`, inside `[a, b]`, sorted.
* `exists_common_pieces`: finitely many such functions are affine, with slopes, on the pieces of
  one partition of `[a, b]` with a positive minimal gap.
* `slope_eq_of_local`: the slope of a piece through `t` is the slope of any affine formula that
  holds near `t` on the piece (one-sided derivatives are local).
-/

noncomputable section

open Set

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `f` is affine on every `[p, q] ⊆ [a, b]` that contains no point of `B` in its interior. -/
def AffOff (f : ℝ → V) (B : Finset ℝ) (a b : ℝ) : Prop :=
  ∀ p q, a ≤ p → p < q → q ≤ b → (∀ x ∈ B, x ≤ p ∨ q ≤ x) →
    ∃ s : V, ∀ x ∈ Icc p q, f x = f p + (x - p) • s

/-- **Sorted breakpoints.** A finite set `B ⊆ [a, b]` containing `a < b` is
`{τ₀ < τ₁ < ⋯ < τ_N}`, `τ₀ = a`, `τ_N = b`. -/
theorem exists_sorted_finset {B : Finset ℝ} {a b : ℝ} (hab : a < b) (ha : a ∈ B) (hb : b ∈ B)
    (hB : ∀ x ∈ B, x ∈ Icc a b) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), 0 < N ∧ (∀ k < N, τ k < τ (k + 1)) ∧ τ 0 = a ∧ τ N = b ∧
      (∀ k, τ k ∈ B) ∧ ∀ k < N, ∀ x ∈ B, x ≤ τ k ∨ τ (k + 1) ≤ x := by
  classical
  set f := B.orderEmbOfFin rfl
  have hcard : 1 < B.card := Finset.one_lt_card.2 ⟨a, ha, b, hb, hab.ne⟩
  set N := B.card - 1 with hNdef
  have hN : 0 < N := by omega
  let τ : ℕ → ℝ := fun i => f ⟨min i N, lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  have hτf : ∀ i (hi : i ≤ N), τ i = f ⟨i, by omega⟩ := fun i hi => by
    simp only [τ, min_eq_left hi]
  refine ⟨N, τ, hN, fun i hi => ?_, ?_, ?_, fun k => Finset.orderEmbOfFin_mem B rfl _, ?_⟩
  · rw [hτf i hi.le, hτf (i + 1) hi]
    exact f.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  · rw [hτf 0 (Nat.zero_le _), Finset.orderEmbOfFin_zero (s := B) rfl (by omega)]
    exact le_antisymm (B.min'_le a ha) ((hB _ (B.min'_mem _)).1)
  · rw [hτf N le_rfl, show (⟨N, _⟩ : Fin B.card) = ⟨B.card - 1, by omega⟩ from rfl,
      Finset.orderEmbOfFin_last (s := B) rfl (by omega)]
    exact le_antisymm ((hB _ (B.max'_mem _)).2) (B.le_max' b hb)
  · intro j hj r hr
    have : r ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hr
    obtain ⟨⟨k, hk⟩, rfl⟩ := this
    rw [hτf j hj.le, hτf (j + 1) hj]
    rcases le_or_gt k j with hkj | hkj
    · exact .inl (f.monotone (Fin.mk_le_mk.2 hkj))
    · exact .inr (f.monotone (Fin.mk_le_mk.2 (by omega)))

/-- **Common breakpoints.** Finitely many functions, each affine off a finite set of breakpoints
on `[a, b]`, are affine with slopes on the pieces of one partition `a = τ₀ < ⋯ < τ_N = b` whose
pieces have length at least `g > 0`. -/
theorem exists_common_pieces {m : ℕ} {f : Fin m → ℝ → V} {B : Fin m → Finset ℝ} {a b : ℝ}
    (hab : a < b) (hf : ∀ i, AffOff (f i) (B i) a b) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (g : ℝ) (s : Fin m → ℕ → V), 0 < N ∧ 0 < g ∧
      (∀ k < N, g ≤ τ (k + 1) - τ k) ∧ τ 0 = a ∧ τ N = b ∧
      ∀ i, ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)), f i x = f i (τ k) + (x - τ k) • s i k := by
  classical
  set B' : Finset ℝ := {a, b} ∪ (Finset.univ.biUnion B).filter (· ∈ Ioo a b) with hB'
  have hB'I : ∀ x ∈ B', x ∈ Icc a b := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨le_rfl, hab.le⟩
      · rw [Finset.mem_singleton.1 h]; exact ⟨hab.le, le_rfl⟩
    · exact Ioo_subset_Icc_self (Finset.mem_filter.1 h).2
  obtain ⟨N, τ, hN, hτ, hτ0, hτN, hτB, hcons⟩ := exists_sorted_finset hab
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hB'I
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image (Finset.range N) (fun k => τ (k + 1) - τ k)
    ⟨0, Finset.mem_range.2 hN⟩
  have hsl : ∀ i, ∀ k, k < N → ∃ s : V, ∀ x ∈ Icc (τ k) (τ (k + 1)),
      f i x = f i (τ k) + (x - τ k) • s := by
    intro i k hk
    refine hf i _ _ (hB'I _ (hτB k)).1 (hτ k hk) (hB'I _ (hτB (k + 1))).2 fun x hx => ?_
    by_cases hxI : x ∈ Ioo a b
    · exact hcons k hk x (Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩, hxI⟩))
    · rcases not_and_or.1 hxI with h | h
      · exact .inl ((not_lt.1 h).trans (hB'I _ (hτB k)).1)
      · exact .inr ((hB'I _ (hτB (k + 1))).2.trans (not_lt.1 h))
  choose! s hs using hsl
  exact ⟨N, τ, τ (k₀ + 1) - τ k₀, s, hN, sub_pos.2 (hτ k₀ (Finset.mem_range.1 hk₀)),
    fun k hk => hmin k (Finset.mem_range.2 hk), hτ0, hτN, hs⟩

/-- **One-sided slopes are local.** If `f` is affine with slope `s` on `[p, q]` and agrees with an
affine function of slope `s'` on the points of `[p, q]` within `δ > 0` of some `t ∈ [p, q]`, then
`s = s'`. -/
theorem slope_eq_of_local {f : ℝ → V} {p q t δ x₀ : ℝ} {s s' y₀ : V} (hpq : p < q)
    (ht : t ∈ Icc p q) (hδ : 0 < δ) (hf : ∀ x ∈ Icc p q, f x = f p + (x - p) • s)
    (hloc : ∀ x ∈ Icc p q, |x - t| ≤ δ → f x = y₀ + (x - x₀) • s') : s = s' := by
  set x₁ := max p (t - δ)
  set x₂ := min q (t + δ)
  have h12 : x₁ < x₂ := max_lt (lt_min hpq (by linarith [ht.1])) (lt_min (by linarith [ht.2])
    (by linarith))
  have hx₁ : x₁ ∈ Icc p q := ⟨le_max_left _ _, max_le hpq.le (by linarith [ht.2])⟩
  have hx₂ : x₂ ∈ Icc p q := ⟨le_min hpq.le (by linarith [ht.1]), min_le_left _ _⟩
  have hd₁ : |x₁ - t| ≤ δ := abs_le.2 ⟨by linarith [le_max_right p (t - δ)],
    by linarith [h12, min_le_right q (t + δ)]⟩
  have hd₂ : |x₂ - t| ≤ δ := abs_le.2 ⟨by linarith [h12, le_max_right p (t - δ)],
    by linarith [min_le_right q (t + δ)]⟩
  have e1 : f x₂ - f x₁ = (x₂ - x₁) • s := by
    rw [hf x₂ hx₂, hf x₁ hx₁]; module
  have e2 : f x₂ - f x₁ = (x₂ - x₁) • s' := by
    rw [hloc x₂ hx₂ hd₂, hloc x₁ hx₁ hd₁]; module
  exact smul_right_injective V (sub_pos.2 h12).ne' (e1.symm.trans e2)

/-! ### Operations on functions affine off breakpoints -/

theorem AffOff.mono {f : ℝ → V} {B B' : Finset ℝ} {a b : ℝ} (hf : AffOff f B a b)
    (h : B ⊆ B') : AffOff f B' a b :=
  fun p q hp hpq hq hB => hf p q hp hpq hq fun x hx => hB x (h hx)

theorem AffOff.mono_Icc {f : ℝ → V} {B : Finset ℝ} {a b a' b' : ℝ} (hf : AffOff f B a b)
    (ha : a ≤ a') (hb : b' ≤ b) : AffOff f B a' b' :=
  fun p q hp hpq hq hB => hf p q (ha.trans hp) hpq (hq.trans hb) hB

/-- An affine function is affine off any set. -/
theorem affOff_of_eq {f : ℝ → V} (v w : V) (c₀ : ℝ) (hf : ∀ t, f t = v + (t - c₀) • w)
    (B : Finset ℝ) (a b : ℝ) : AffOff f B a b :=
  fun p _ _ _ _ _ => ⟨w, fun x _ => by rw [hf x, hf p]; module⟩

theorem affOff_const (v : V) (B : Finset ℝ) (a b : ℝ) : AffOff (fun _ => v) B a b :=
  affOff_of_eq v 0 0 (fun _ => by simp) B a b

theorem AffOff.add {f g : ℝ → V} {B : Finset ℝ} {a b : ℝ} (hf : AffOff f B a b)
    (hg : AffOff g B a b) : AffOff (fun t => f t + g t) B a b := by
  intro p q hp hpq hq hB
  obtain ⟨s, hs⟩ := hf p q hp hpq hq hB
  obtain ⟨s', hs'⟩ := hg p q hp hpq hq hB
  exact ⟨s + s', fun x hx => by beta_reduce; rw [hs x hx, hs' x hx]; module⟩

/-- A product `φ t • f t` is affine off `B` if on every piece one of the factors is constant. -/
theorem AffOff.smul {φ : ℝ → ℝ} {f : ℝ → V} {B : Finset ℝ} {a b : ℝ} (hφ : AffOff φ B a b)
    (hf : AffOff f B a b)
    (hc : ∀ p q, a ≤ p → p < q → q ≤ b → (∀ x ∈ B, x ≤ p ∨ q ≤ x) →
      (∀ x ∈ Icc p q, φ x = φ p) ∨ ∀ x ∈ Icc p q, f x = f p) :
    AffOff (fun t => φ t • f t) B a b := by
  intro p q hp hpq hq hB
  obtain ⟨s, hs⟩ := hφ p q hp hpq hq hB
  obtain ⟨s', hs'⟩ := hf p q hp hpq hq hB
  rcases hc p q hp hpq hq hB with h | h
  · exact ⟨φ p • s', fun x hx => by beta_reduce; rw [h x hx, hs' x hx]; module⟩
  · exact ⟨s • f p, fun x hx => by beta_reduce; rw [h x hx, hs x hx]; module⟩

theorem AffOff.smul_const {φ : ℝ → ℝ} {B : Finset ℝ} {a b : ℝ} (hφ : AffOff φ B a b) (v : V) :
    AffOff (fun t => φ t • v) B a b :=
  hφ.smul (affOff_const v B a b) fun _ _ _ _ _ _ => .inr fun _ _ => rfl

theorem AffOff.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → V} {B : Finset ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, AffOff (f i) B a b) : AffOff (fun t => ∑ i ∈ S, f i t) B a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using affOff_const (0 : V) B a b
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Gluing at a breakpoint.** -/
theorem AffOff.ite {f g : ℝ → V} {B : Finset ℝ} {a b c : ℝ} (hf : AffOff f B a b)
    (hg : AffOff g B a b) (hfg : f c = g c) :
    AffOff (fun t => if t ≤ c then f t else g t) (insert c B) a b := by
  intro p q hp hpq hq hB
  have hB' : ∀ x ∈ B, x ≤ p ∨ q ≤ x := fun x hx => hB x (Finset.mem_insert_of_mem hx)
  rcases hB c (Finset.mem_insert_self _ _) with hc | hc
  · obtain ⟨s, hs⟩ := hg p q hp hpq hq hB'
    have e : ∀ x ∈ Icc p q, (if x ≤ c then f x else g x) = g x := fun x hx => by
      split_ifs with h
      · rw [show x = c by linarith [hx.1], hfg]
      · rfl
    exact ⟨s, fun x hx => by beta_reduce; rw [e x hx, e p ⟨le_rfl, hpq.le⟩, hs x hx]⟩
  · obtain ⟨s, hs⟩ := hf p q hp hpq hq hB'
    have e : ∀ x ∈ Icc p q, (if x ≤ c then f x else g x) = f x := fun x hx => by
      simp [hx.2.trans hc]
    exact ⟨s, fun x hx => by beta_reduce; rw [e x hx, e p ⟨le_rfl, hpq.le⟩, hs x hx]⟩

/-- **Composition with an affine reparametrization** `t ↦ s₀ + ω t`, `ω ≠ 0`. -/
theorem AffOff.comp_affine {f : ℝ → V} {B : Finset ℝ} {a' b' a b s₀ ω : ℝ}
    (hf : AffOff f B a' b') (hω : ω ≠ 0) (hI : ∀ t ∈ Icc a b, s₀ + ω * t ∈ Icc a' b') :
    AffOff (fun t => f (s₀ + ω * t)) (B.image fun x => (x - s₀) / ω) a b := by
  intro p q hp hpq hq hB
  have hpI : s₀ + ω * p ∈ Icc a' b' := hI p ⟨hp, hpq.le.trans hq⟩
  have hqI : s₀ + ω * q ∈ Icc a' b' := hI q ⟨hp.trans hpq.le, hq⟩
  have hBx : ∀ x ∈ B, (x - s₀) / ω ≤ p ∨ q ≤ (x - s₀) / ω := fun x hx =>
    hB _ (Finset.mem_image_of_mem _ hx)
  rcases hω.lt_or_gt with hneg | hpos
  · have hlt : s₀ + ω * q < s₀ + ω * p := by nlinarith
    obtain ⟨s, hs⟩ := hf _ _ hqI.1 hlt hpI.2 fun x hx => by
      rcases hBx x hx with h | h
      · right; rw [div_le_iff_of_neg hneg] at h; linarith
      · left; rw [le_div_iff_of_neg hneg] at h; linarith
    refine ⟨ω • s, fun x hx => ?_⟩
    have h1 := hs (s₀ + ω * x) ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
    have h2 := hs (s₀ + ω * p) ⟨hlt.le, le_rfl⟩
    beta_reduce
    rw [h1, h2]; module
  · have hlt : s₀ + ω * p < s₀ + ω * q := by nlinarith
    obtain ⟨s, hs⟩ := hf _ _ hpI.1 hlt hqI.2 fun x hx => by
      rcases hBx x hx with h | h
      · left; rw [div_le_iff₀ hpos] at h; linarith
      · right; rw [le_div_iff₀ hpos] at h; linarith
    refine ⟨ω • s, fun x hx => ?_⟩
    have h1 := hs (s₀ + ω * x) ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    beta_reduce
    rw [h1]; module

/-- The clamped ramp from `0` at `l` to `1` at `h`, as a case distinction. -/
theorem clamp_eq_ite {l h : ℝ} (hlh : l < h) (s : ℝ) :
    max 0 (min 1 ((s - l) / (h - l))) =
      if s ≤ l then 0 else if s ≤ h then (s - l) / (h - l) else 1 := by
  have hhl : 0 < h - l := sub_pos.2 hlh
  split_ifs with h1 h2
  · exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hhl.le))
  · rw [min_eq_right ((div_le_one hhl).2 (by linarith)),
      max_eq_right (div_nonneg (by linarith) hhl.le)]
  · rw [min_eq_left ((one_le_div hhl).2 (by linarith)), max_eq_right zero_le_one]

/-- The clamped ramp is affine off its two corners. -/
theorem affOff_clamp {l h : ℝ} (hlh : l < h) (a b : ℝ) :
    AffOff (fun s => max 0 (min 1 ((s - l) / (h - l)))) {l, h} a b := by
  have hhl : 0 < h - l := sub_pos.2 hlh
  have e : (fun s : ℝ => max 0 (min 1 ((s - l) / (h - l)))) =
      fun s => if s ≤ l then (0 : ℝ) else if s ≤ h then (s - l) / (h - l) else 1 :=
    funext (clamp_eq_ite hlh)
  rw [e]
  have h1 : AffOff (fun s : ℝ => if s ≤ h then (s - l) / (h - l) else 1) (insert h ∅) a b :=
    AffOff.ite (affOff_of_eq (0 : ℝ) (h - l)⁻¹ l (fun t => by
      rw [smul_eq_mul, div_eq_mul_inv, zero_add]) _ a b) (affOff_const 1 _ a b)
      (by rw [div_self hhl.ne'])
  refine (AffOff.ite (affOff_const 0 _ a b) h1 (by simp [hlh.le])).mono fun x hx => ?_
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
  simp [hx]

/-! ### A partition containing given points -/

/-- **A partition through given points.** For a finite set `B` and `a < b` there is a partition
`a = τ₀ < ⋯ < τ_N = b` with a positive minimal gap that contains the points of `B ∩ [a, b]`, and
no point of `B` lies inside a piece. -/
theorem exists_partition (B : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (g : ℝ), 0 < N ∧ 0 < g ∧ (∀ k < N, g ≤ τ (k + 1) - τ k) ∧
      τ 0 = a ∧ τ N = b ∧ (∀ k, τ k ∈ Icc a b) ∧
      (∀ x ∈ B, x ∈ Icc a b → ∃ k ≤ N, τ k = x) ∧
      ∀ k < N, ∀ x ∈ B, x ≤ τ k ∨ τ (k + 1) ≤ x := by
  classical
  set B' : Finset ℝ := {a, b} ∪ B.filter (· ∈ Icc a b) with hB'
  have hB'I : ∀ x ∈ B', x ∈ Icc a b := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨le_rfl, hab.le⟩
      · rw [Finset.mem_singleton.1 h]; exact ⟨hab.le, le_rfl⟩
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨N, τ, hN, hτ, hτ0, hτN, hτB, hcons⟩ := exists_sorted_finset hab
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hB'I
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image (Finset.range N) (fun k => τ (k + 1) - τ k)
    ⟨0, Finset.mem_range.2 hN⟩
  have hBB' : ∀ x ∈ B, x ∈ Icc a b → x ∈ B' := fun x hx hxI =>
    Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hxI⟩)
  refine ⟨N, τ, τ (k₀ + 1) - τ k₀, hN, sub_pos.2 (hτ k₀ (Finset.mem_range.1 hk₀)),
    fun k hk => hmin k (Finset.mem_range.2 hk), hτ0, hτN, fun k => hB'I _ (hτB k), ?_, ?_⟩
  · intro x hx hxI
    rw [← hτ0, ← hτN] at hxI
    obtain ⟨k, hk, hxk⟩ := exists_piece hN hxI
    rcases hcons k hk x (hBB' x hx (by rw [← hτ0, ← hτN]; exact hxI)) with h | h
    · exact ⟨k, hk.le, le_antisymm hxk.1 h⟩
    · exact ⟨k + 1, hk, le_antisymm h hxk.2⟩
  · intro k hk x hx
    by_cases hxI : x ∈ Icc a b
    · exact hcons k hk x (hBB' x hx hxI)
    · rcases not_and_or.1 hxI with h | h
      · exact .inl ((not_le.1 h).le.trans (hB'I _ (hτB k)).1)
      · exact .inr ((hB'I _ (hτB (k + 1))).2.trans (not_le.1 h).le)

/-- The slopes of a function affine off `B` on the pieces of a partition avoiding `B`. -/
theorem AffOff.exists_slopes {f : ℝ → V} {B : Finset ℝ} {a b : ℝ} (hf : AffOff f B a b)
    {N : ℕ} {τ : ℕ → ℝ} (hτ : ∀ k < N, τ k < τ (k + 1)) (hτI : ∀ k, τ k ∈ Icc a b)
    (hcons : ∀ k < N, ∀ x ∈ B, x ≤ τ k ∨ τ (k + 1) ≤ x) :
    ∃ s : ℕ → V, ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)), f x = f (τ k) + (x - τ k) • s k := by
  have : ∀ k, k < N → ∃ s : V, ∀ x ∈ Icc (τ k) (τ (k + 1)), f x = f (τ k) + (x - τ k) • s :=
    fun k hk => hf _ _ (hτI k).1 (hτ k hk) (hτI (k + 1)).2 (hcons k hk)
  choose! s hs using this
  exact ⟨s, hs⟩

end InjMove

end TopComb
