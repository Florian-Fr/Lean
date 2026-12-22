module

public import FanCovering.SeveralOrders
import Mathlib.Order.PiLex

/-!
# Sharpness of the alternating pattern bounds

The lexicographic construction of Chornomaz, arXiv:2507.22184, Proposition 1,
bounds the length of every simultaneous monotone sequence, regardless of signs.
Combining it with covers of the sphere of minimum size gives exact thresholds.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Examples Finset
open scoped Classical

namespace FanCovering.SeveralOrders

variable {M d h n : ℕ}

private theorem exists_order {α : Type*} [LinearOrder α] {f : Fin M → α}
    (hf : Function.Injective f) :
    ∃ e : Equiv.Perm (Fin M), ∀ i j, e i < e j ↔ f i < f j := by
  let S (i : Fin M) := univ.filter fun j => f j < f i
  have hS (i : Fin M) : (S i).card < M := by
    refine lt_of_lt_of_eq ?_ (card_fin M)
    apply card_lt_card
    exact (ssubset_iff_of_subset (subset_univ (S i))).mpr ⟨i, mem_univ i, by simp [S]⟩
  let e (i : Fin M) : Fin M := ⟨_, hS i⟩
  have hlt (i j) (h : f i < f j) : e i < e j := by
    change (S i).card < (S j).card
    have hs : S i ⊆ S j := fun _ hm => mem_filter.mpr
      ⟨mem_univ _, lt_trans (mem_filter.mp hm).2 h⟩
    exact card_lt_card ((ssubset_iff_of_subset hs).mpr
      ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩, by simp [S]⟩)
  have hinj : Function.Injective e := by
    intro i j he
    rcases lt_trichotomy (f i) (f j) with hl | hg | hl
    · exact ((hlt i j hl).ne he).elim
    · exact hf hg
    · exact ((hlt j i hl).ne he.symm).elim
  refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, rfl⟩),
    fun i j => ⟨fun (h : e i < e j) => ?_, hlt i j⟩⟩
  rcases lt_trichotomy (f i) (f j) with hl | hg | hl
  · exact hl
  · exact (h.ne (congrArg e (hf hg))).elim
  · exact (h.not_ge (hlt j i hl).le).elim

private def twist {q : ℕ} (b : Fin q → Bool) (w : Fin q → Fin h) :
    Lex (Fin q → Fin h) :=
  toLex fun a => if b a then w a else (w a).rev

private theorem twist_injective {q : ℕ} (b : Fin q → Bool) :
    Function.Injective (twist (h := h) b) := by
  intro u v he
  funext i
  have h := congrArg (fun w : Lex (Fin q → Fin _) => ofLex w i) he
  cases hb : b i with
  | true => simpa [twist, hb] using h
  | false => exact Fin.rev_injective (by simpa [twist, hb] using h)

/-- The direction of comparison is determined by the first differing digit. -/
private theorem compare_twist {q : ℕ} {w z : Fin q → Fin h} {i : Fin q}
    (he : ∀ j, j < i → w j = z j) (hl : w i < z i) (b : Fin q → Bool) :
    if b i then twist b w < twist b z else twist b z < twist b w := by
  split
  · rename_i hb
    exact ⟨i, fun j hj => by simp [twist, he j hj], by simpa [twist, hb] using hl⟩
  · rename_i hb
    exact ⟨i, fun j hj => by simp [twist, he j hj], by simpa [twist, hb] using hl⟩

/-- Chornomaz, Proposition 1. If the number of indices is at most `h^(2^d)`,
there are `d+1` orders making every simultaneous monotone sequence of
distinct indices have at most `h` terms, with the first order taken increasing. -/
theorem exists_short_orders (hcard : M + 1 ≤ h ^ (2 ^ d)) :
    ∃ O : Orders M d, ∀ (r : Direction d) (m : ℕ) (f : Fin (m + 1) → Fin (M + 1)),
      (∀ a : Fin m, Before O r (f a.castSucc) (f a.succ)) → m + 1 ≤ h := by
  let e : Fin (2 ^ d) ≃ Direction d :=
    Fintype.equivOfCardEq (by simp [Direction])
  obtain ⟨w⟩ : Nonempty (Fin (M + 1) ↪ (Fin (2 ^ d) → Fin h)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hcard)
  let b (a : Fin (d + 1)) (k : Fin (2 ^ d)) : Bool := Fin.cases true (e k) a
  choose O hO using fun a => exists_order ((twist_injective (h := h) (b a)).comp w.injective)
  have hstep {r : Direction d} {i j} (hi : Before O r i j) : w i (e.symm r) < w j (e.symm r) := by
    have hfirst : toLex (w i) < toLex (w j) := by
      have hc := (hO 0 i j).mp hi.1
      simp [b, twist] at hc
      exact hc
    obtain ⟨k, he, hl⟩ := hfirst
    have hdir : e k = r := by
      funext a
      have hc := compare_twist (w := w i) (z := w j) (i := k) he hl (b a.succ)
      simp only [b, Fin.cases_succ] at hc
      have hother := hi.2 a
      rw [hO, hO] at hother
      simp only [Function.comp_apply, b, Fin.cases_succ] at hother
      cases hh : e k a <;> cases hr : r a <;> simp [hh, hr] at hc hother ⊢
      · exact hc.not_gt hother
      · exact hc.not_gt hother
    rw [← hdir, e.symm_apply_apply]
    exact hl
  refine ⟨O, fun r m f hf => ?_⟩
  have hs : StrictMono (fun a => w (f a) (e.symm r)) :=
    Fin.strictMono_iff_lt_succ.mpr fun a => hstep (hf a)
  simpa using Fintype.card_le_of_injective _ hs.injective

/-! ## Covers attaining the bound -/

private theorem sphere_coord_ne_zero (x : Sphere n) : ∃ j, x.val j ≠ 0 := by
  by_contra! hz
  have hx : x.val = 0 := PiLp.ext hz
  have hv := x.property
  simp [hx] at hv

private def coord (i : Fin (n + 2)) (x : Sphere n) : ℝ :=
  Fin.cases 0 (fun j => x.val j) i

private theorem coord_continuous (i : Fin (n + 2)) : Continuous (coord i) := by
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    rw [show coord i.succ = fun x : Sphere n => x.val i by ext x; simp [coord]]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val

private theorem coord_neg (i : Fin (n + 2)) (x : Sphere n) : coord i (-x) = -coord i x := by
  cases i using Fin.cases with
  | zero => simp [coord]
  | succ i => simp [coord]

private theorem small_cover (n : ℕ) :
    ∃ C : AntipodalCover n (n + 1), ∀ x, ∃ i, x ∈ C.A i := by
  let A (i : Fin (n + 2)) : Set (Sphere n) := ⋂ j : Fin (n + 2), {x | coord j x ≤ coord i x}
  have hc (x : Sphere n) : ∃ i, x ∈ A i := by
    obtain ⟨i, -, hi⟩ := univ.exists_max_image (fun j => coord j x) univ_nonempty
    exact ⟨i, Set.mem_iInter.mpr fun j => hi j (mem_univ _)⟩
  have hd (i) (x : Sphere n) (h : x ∈ A i) (h' : -x ∈ A i) : False := by
    have he (j) : coord j x = coord i x := by
      refine le_antisymm (Set.mem_iInter.mp h j) ?_
      have hk : coord j (-x) ≤ coord i (-x) := Set.mem_iInter.mp h' j
      simpa only [coord_neg, neg_le_neg_iff] using hk
    obtain ⟨j, hj⟩ := sphere_coord_ne_zero x
    exact hj (by simpa [coord] using (he j.succ).trans (he 0).symm)
  refine ⟨⟨A, fun i => ?_, hd, fun x => ?_⟩, hc⟩
  · exact isClosed_iInter fun j => isClosed_le (coord_continuous j) (coord_continuous i)
  · obtain ⟨i, hi⟩ := hc x
    exact ⟨i, .inl hi⟩

private theorem small_signed_cover (n : ℕ) : Nonempty (AntipodalCover n n) := by
  let A (i : Fin (n + 1)) : Set (Sphere n) :=
    ⋂ j : Fin (n + 1), {x : Sphere n | |x.val j| ≤ x.val i}
  have hcoord (i) : Continuous (fun x : Sphere n => x.val i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  refine ⟨⟨A, fun i => isClosed_iInter fun j => isClosed_le (hcoord j).abs (hcoord i),
    fun i x hx hn => ?_, fun x => ?_⟩⟩
  · obtain ⟨j, hj⟩ := sphere_coord_ne_zero x
    have h₁ : |x.val j| ≤ x.val i := Set.mem_iInter.mp hx j
    have h₂ : |(-x).val j| ≤ (-x).val i := Set.mem_iInter.mp hn j
    change |-(x.val j)| ≤ -(x.val i) at h₂
    rw [abs_neg] at h₂
    have hp := abs_pos.mpr hj
    exact (not_lt_of_ge (h₂.trans (neg_nonpos.mpr (hp.le.trans h₁)))) hp
  · obtain ⟨i, -, hi⟩ := univ.exists_max_image (fun j => |x.val j|) univ_nonempty
    refine ⟨i, ?_⟩
    rcases le_total 0 (x.val i) with hp | hn
    · left
      exact Set.mem_iInter.mpr fun j => (hi j (mem_univ j)).trans_eq (abs_of_nonneg hp)
    · right
      refine Set.mem_iInter.mpr fun j => ?_
      change |-(x.val j)| ≤ -(x.val i)
      rw [abs_neg]
      exact (hi j (mem_univ j)).trans_eq (abs_of_nonpos hn)

/-- Sharpness for genuine covers, with an example on `n + 2` indices. -/
theorem closed_cover_sharp (hcard : n + 2 ≤ h ^ (2 ^ d)) :
    ∃ (C : AntipodalCover n (n + 1)) (O : Orders (n + 1) d),
      (∀ x, ∃ i, x ∈ C.A i) ∧
      ∀ (m : ℕ) (x : Sphere n) (r : Direction d) (f : Fin (m + 1) → Fin (n + 2)),
        Pattern C O x r f → m + 1 ≤ h := by
  obtain ⟨C, hc⟩ := small_cover n
  obtain ⟨O, ho⟩ := exists_short_orders (M := n + 1) hcard
  exact ⟨C, O, hc, fun m _ r f hp => ho r m f hp.step⟩

/-- Sharpness for signed covers, with an example on `n + 1` indices. -/
theorem signed_cover_sharp (hcard : n + 1 ≤ h ^ (2 ^ d)) :
    ∃ (C : AntipodalCover n n) (O : Orders n d),
      ∀ (m : ℕ) (x : Sphere n) (r : Direction d) (f : Fin (m + 1) → Fin (n + 1)),
        Pattern C O x r f → m + 1 ≤ h := by
  obtain ⟨C⟩ := small_signed_cover n
  obtain ⟨O, ho⟩ := exists_short_orders hcard
  exact ⟨C, O, fun m _ r f hp => ho r m f hp.step⟩

/-- An alternating sequence of length strictly greater than `h` can always be
forced with `d+1` orders on a genuine cover exactly in this range. -/
theorem closed_cover_iff (n d h : ℕ) :
    (∀ (M : ℕ) (C : AntipodalCover n M), (∀ x, ∃ i, x ∈ C.A i) →
      ∀ O : Orders M d, ∃ (m : ℕ) (x : Sphere n) (r : Direction d)
        (f : Fin (m + 1) → Fin (M + 1)), Pattern C O x r f ∧ h < m + 1) ↔
      h ^ (2 ^ d) < n + 2 := by
  constructor
  · intro hall
    by_contra! hh
    obtain ⟨C, O, hc, hbound⟩ := closed_cover_sharp hh
    obtain ⟨m, x, r, f, hp, hlt⟩ := hall _ C hc O
    exact hlt.not_ge (hbound m x r f hp)
  · intro hlt _ C hc O
    obtain ⟨m, x, r, f, hp, hl⟩ := closed_cover C hc O
    exact ⟨m, x, r, f, hp, lt_of_not_ge fun hle =>
      hlt.not_ge (hl.trans (Nat.pow_le_pow_left hle _))⟩

/-- The corresponding exact threshold for signed coverage. -/
theorem signed_cover_iff (n d h : ℕ) :
    (∀ (M : ℕ) (C : AntipodalCover n M) (O : Orders M d),
      ∃ (m : ℕ) (x : Sphere n) (r : Direction d) (f : Fin (m + 1) → Fin (M + 1)),
        Pattern C O x r f ∧ h < m + 1) ↔ h ^ (2 ^ d) < n + 1 := by
  constructor
  · intro hall
    by_contra! hh
    obtain ⟨C, O, hbound⟩ := signed_cover_sharp hh
    obtain ⟨m, x, r, f, hp, hlt⟩ := hall _ C O
    exact hlt.not_ge (hbound m x r f hp)
  · intro hlt _ C O
    obtain ⟨m, x, r, f, hp, hl⟩ := signed_cover C O
    exact ⟨m, x, r, f, hp, lt_of_not_ge fun hle =>
      hlt.not_ge (hl.trans (Nat.pow_le_pow_left hle _))⟩

end FanCovering.SeveralOrders
