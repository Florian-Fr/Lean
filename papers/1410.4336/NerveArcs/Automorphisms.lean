module

public import NerveArcs.Models
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The automorphism group of `N(n, k)`

Lemma 7.1 of arXiv:1410.4336: for `1 ≤ k ≤ n - 3` the simplicial automorphisms of the circular
nerve `N(n, k)` form the dihedral group of order `2n`.

* `NerveArcs.dihedralPerm`: the action of `DihedralGroup n` on `Fin n`, the rotation `r i` by
  `x ↦ x + i` and the reflection `sr i` by `x ↦ -x - i`.
* `NerveArcs.dihedralAut`: the same action by simplicial automorphisms of `N(n, k)`.
* `NerveArcs.lemma_7_1_eq`: every simplicial automorphism of `N(n, k)` is `x ↦ c + x` or
  `x ↦ c - x`.
* `NerveArcs.lemma_7_1`: the automorphism group of `N(n, k)` is isomorphic to
  `DihedralGroup n`.

The proof is the paper's: an automorphism `h` permutes the maximal faces `[i, i + k]ₙ`, say
`h [i, i + k]ₙ = [h' i, h' i + k]ₙ`; consecutive arcs differ in one vertex on each side, and two
arcs `[a, a + k]ₙ`, `[b, b + k]ₙ` with this property have `b = a ± 1` when `1 ≤ k ≤ n - 3`. So
`h'` is an injective map of `ℤ/n` moving each step by `±1`, a rotation or a reflection, and it
determines `h`. Membership in an arc is expressed through differences:
`x ∈ [a, a + k]ₙ ↔ (x - a).val ≤ k` (`TopComb.Nerve.Circular.mem_cyclicInterval_iff_val_sub`).
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex
open TopComb.Nerve TopComb.Nerve.Circular
open Fin.NatCast Fin.CommRing

namespace NerveArcs

section Arcs

variable {n k : ℕ} [NeZero n]

theorem val_add_natCast_sub (a : Fin n) {u : ℕ} (hu : u < n) : (a + (u : Fin n) - a).val = u := by
  rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hu]

/-- `x - b` in terms of `x - a` and `b - a`. -/
theorem val_sub_cases (a b x : Fin n) :
    ((x - b).val + (b - a).val = (x - a).val ∧ (b - a).val ≤ (x - a).val) ∨
      ((x - b).val + (b - a).val = (x - a).val + n ∧ (x - a).val < (b - a).val) := by
  have h : x - b = (x - a) - (b - a) := by abel
  rw [h]
  rcases le_or_gt (b - a) (x - a) with hle | hlt
  · have := Fin.coe_sub_iff_le.2 hle
    rw [Fin.le_def] at hle
    left
    omega
  · have := Fin.coe_sub_iff_lt.2 hlt
    rw [Fin.lt_def] at hlt
    right
    omega

/-- The vertices of `[a, a + k]ₙ` outside `[b, b + k]ₙ`, in terms of differences. -/
theorem mem_sdiff_iff (a b x : Fin n) :
    (x ∈ cyclicInterval n a k ∧ x ∉ cyclicInterval n b k) ↔
      (x - a).val ≤ k ∧ (x - a).val < (b - a).val ∧ (b - a).val + k < (x - a).val + n := by
  rw [mem_cyclicInterval_iff_val_sub, mem_cyclicInterval_iff_val_sub]
  rcases val_sub_cases a b x with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

theorem eq_add_val_sub (a b : Fin n) : b = a + (((b - a).val : ℕ) : Fin n) := by
  simp

theorem natCast_pred_eq_neg_one : (((n - 1 : ℕ)) : Fin n) = -1 := by
  refine eq_neg_of_add_eq_zero_left ?_
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [← Nat.cast_add_one, hn, Fin.natCast_self]

/-- Distinct arcs of length `k < n - 1` are distinct sets. -/
theorem exists_mem_sdiff (hk : k + 1 < n) {a b : Fin n} (hab : a ≠ b) :
    ∃ x, x ∈ cyclicInterval n a k ∧ x ∉ cyclicInterval n b k := by
  have hd : (b - a).val ≠ 0 := by
    intro h
    exact hab (by rw [eq_add_val_sub a b, h, Nat.cast_zero, add_zero])
  have hd' := (b - a).isLt
  refine ⟨a + ((k + (b - a).val + 1 - n : ℕ) : Fin n), ?_⟩
  rw [mem_sdiff_iff, val_add_natCast_sub a (by omega)]
  omega

theorem cyclicInterval_injective (hk : k + 1 < n) :
    Function.Injective fun a : Fin n => cyclicInterval n a k := by
  intro a b hab
  by_contra hne
  obtain ⟨x, hxa, hxb⟩ := exists_mem_sdiff hk hne
  exact hxb (by simpa [hab] using hxa)

theorem card_cyclicInterval (hk : k < n) (a : Fin n) : (cyclicInterval n a k).card = k + 1 := by
  rw [cyclicInterval, Finset.card_image_of_injOn, Finset.card_range]
  intro s hs t ht hst
  simp only [Finset.coe_range, Set.mem_Iio] at hs ht
  have h := congrArg Fin.val (add_left_cancel hst)
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h

/-- `[a, a + k]ₙ ∖ [a + 1, a + 1 + k]ₙ = {a}`. -/
theorem mem_sdiff_add_one_iff (hk : k + 1 < n) (a x : Fin n) :
    (x ∈ cyclicInterval n a k ∧ x ∉ cyclicInterval n (a + 1) k) ↔ x = a := by
  have h1 : a + 1 = a + ((1 : ℕ) : Fin n) := by rw [Nat.cast_one]
  rw [mem_sdiff_iff, h1, val_add_natCast_sub a (by omega)]
  constructor
  · intro h
    rw [eq_add_val_sub a x, show (x - a).val = 0 by omega, Nat.cast_zero, add_zero]
  · rintro rfl
    simp only [sub_self, Fin.val_zero]
    omega

/-- `[a, a + k]ₙ ∖ [a - 1, a - 1 + k]ₙ = {a + k}`. -/
theorem mem_sdiff_sub_one_iff (hk : k + 2 ≤ n) (a x : Fin n) :
    (x ∈ cyclicInterval n a k ∧ x ∉ cyclicInterval n (a - 1) k) ↔ x = a + (k : Fin n) := by
  have h1 : a - 1 = a + ((n - 1 : ℕ) : Fin n) := by rw [natCast_pred_eq_neg_one, sub_eq_add_neg]
  rw [mem_sdiff_iff, h1, val_add_natCast_sub a (by omega)]
  constructor
  · intro h
    rw [eq_add_val_sub a x, show (x - a).val = k by omega]
  · rintro rfl
    rw [val_add_natCast_sub a (by omega)]
    omega

/-- If `[a, a + k]ₙ ∖ [b, b + k]ₙ` is a single vertex and `1 ≤ k ≤ n - 3`, then `b = a ± 1`. -/
theorem eq_add_one_or_eq_sub_one (h₁ : 1 ≤ k) (h₂ : k + 3 ≤ n) {a b : Fin n}
    (hex : ∃ x, x ∈ cyclicInterval n a k ∧ x ∉ cyclicInterval n b k)
    (huniq : ∀ x y, (x ∈ cyclicInterval n a k ∧ x ∉ cyclicInterval n b k) →
      (y ∈ cyclicInterval n a k ∧ y ∉ cyclicInterval n b k) → x = y) :
    b = a + 1 ∨ b = a - 1 := by
  obtain ⟨x, hx⟩ := hex
  rw [mem_sdiff_iff] at hx
  have hd := (b - a).isLt
  by_cases hd1 : (b - a).val = 1
  · left
    rw [eq_add_val_sub a b, hd1, Nat.cast_one]
  by_cases hd2 : (b - a).val = n - 1
  · right
    rw [eq_add_val_sub a b, hd2, natCast_pred_eq_neg_one, sub_eq_add_neg]
  exfalso
  set u := k + (b - a).val + 1 - n
  have hxy := huniq (a + (u : Fin n)) (a + ((u + 1 : ℕ) : Fin n))
    (by rw [mem_sdiff_iff, val_add_natCast_sub a (by omega)]; omega)
    (by rw [mem_sdiff_iff, val_add_natCast_sub a (by omega)]; omega)
  have := congrArg (fun y => (y - a).val) hxy
  rw [val_add_natCast_sub a (by omega), val_add_natCast_sub a (by omega)] at this
  omega

/-- An injective self-map of `Fin n` (`n ≥ 3`) moving each step by `±1` is a rotation or a
reflection. -/
theorem eq_add_or_eq_sub_of_step (hn : 3 ≤ n) (f : Fin n → Fin n) (hf : Function.Injective f)
    (hstep : ∀ i, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1) :
    (∀ i, f i = f 0 + i) ∨ (∀ i, f i = f 0 - i) := by
  have h2 : ∀ m : ℕ, ((m + 2 : ℕ) : Fin n) ≠ (m : Fin n) := by
    intro m h
    have h' := congrArg Fin.val h
    rw [Fin.val_natCast, Fin.val_natCast] at h'
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 h'.symm)
    omega
  have key : ∀ e : Fin n, (e = 1 ∨ e = -1) → f 1 = f 0 + e →
      ∀ m : ℕ, f (m : Fin n) = f 0 + (m : Fin n) * e := by
    intro e he h0
    have hsucc : ∀ m : ℕ, f ((m + 1 : ℕ) : Fin n) = f (m : Fin n) + e := by
      intro m
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        have hc : ((m + 1 + 1 : ℕ) : Fin n) = ((m + 1 : ℕ) : Fin n) + 1 := by push_cast; ring
        rw [hc]
        have hne : f (((m + 1 : ℕ) : Fin n) + 1) ≠ f (m : Fin n) := by
          intro h
          exact h2 m (hf (by rw [show m + 2 = m + 1 + 1 by omega, hc, h]))
        rcases he with rfl | rfl <;> rcases hstep ((m + 1 : ℕ) : Fin n) with h | h
        · exact h
        · exact absurd (by rw [h, ih]; ring) hne
        · exact absurd (by rw [h, ih]; ring) hne
        · rw [h, sub_eq_add_neg]
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hsucc, ih]; push_cast; ring
  rcases hstep 0 with h | h
  · left
    intro i
    have := key 1 (Or.inl rfl) (by simpa using h) i.val
    simpa using this
  · right
    intro i
    have := key (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using h) i.val
    simpa [sub_eq_add_neg] using this

end Arcs

section Automorphisms

variable {n k : ℕ} [NeZero n]

/-- The faces of `N(n, k)` are the nonempty subsets of arcs. -/
theorem mem_nervePre_iff {s : Finset (Fin n)} :
    s ∈ nervePre n k ↔ s.Nonempty ∧ ∃ a, s ⊆ cyclicInterval n a k := by
  rw [nervePre_eq, mem_generated]
  simp

/-- An automorphism of `N(n, k)` maps each arc onto an arc (`k < n`). -/
theorem exists_map_cyclicInterval_eq (hk : k < n) (h : SimplicialAut (nervePre n k)) (a : Fin n) :
    ∃ b, (cyclicInterval n a k).map h.toEquiv.toEmbedding = cyclicInterval n b k := by
  have hface : cyclicInterval n a k ∈ nervePre n k :=
    mem_nervePre_iff.2 ⟨⟨a, mem_cyclicInterval_self a k⟩, a, subset_rfl⟩
  rw [← h.map_mem_iff, mem_nervePre_iff] at hface
  obtain ⟨-, b, hb⟩ := hface
  exact ⟨b, Finset.eq_of_subset_of_card_le hb (by
    rw [Finset.card_map, card_cyclicInterval hk, card_cyclicInterval hk])⟩

/-- Lemma 7.1 of arXiv:1410.4336, explicit form: for `1 ≤ k ≤ n - 3` every simplicial
automorphism of `N(n, k)` is a rotation `x ↦ c + x` or a reflection `x ↦ c - x` of `ℤ/n`. -/
theorem lemma_7_1_eq (h₁ : 1 ≤ k) (h₂ : k + 3 ≤ n) (h : SimplicialAut (nervePre n k)) :
    (∃ c : Fin n, ∀ x, h x = c + x) ∨ (∃ c : Fin n, ∀ x, h x = c - x) := by
  have hk : k < n := by omega
  choose f hf using exists_map_cyclicInterval_eq hk h
  have hfinj : Function.Injective f := by
    intro a b hab
    have : (cyclicInterval n a k).map h.toEquiv.toEmbedding =
        (cyclicInterval n b k).map h.toEquiv.toEmbedding := by rw [hf, hf, hab]
    exact cyclicInterval_injective (by omega) (Finset.map_injective _ this)
  -- the vertices of `[f i, f i + k] ∖ [f (i + 1), f (i + 1) + k]` are exactly `h i`
  have hsd : ∀ i y, (y ∈ cyclicInterval n (f i) k ∧ y ∉ cyclicInterval n (f (i + 1)) k) ↔
      y = h i := by
    intro i y
    rw [← hf, ← hf, Finset.mem_map_equiv, Finset.mem_map_equiv,
      mem_sdiff_add_one_iff (by omega)]
    exact Equiv.symm_apply_eq _
  have hstep : ∀ i, f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1 := fun i =>
    eq_add_one_or_eq_sub_one h₁ h₂ ⟨h i, (hsd i _).2 rfl⟩
      fun x y hx hy => ((hsd i x).1 hx).trans ((hsd i y).1 hy).symm
  rcases eq_add_or_eq_sub_of_step (by omega) f hfinj hstep with hrot | hrefl
  · left
    refine ⟨f 0, fun x => ?_⟩
    have h1 : f (x + 1) = f x + 1 := by rw [hrot (x + 1), hrot x]; ring
    have := (hsd x (f x)).1 (by rw [h1]; exact (mem_sdiff_add_one_iff (by omega) _ _).2 rfl)
    rw [← this, hrot]
  · right
    refine ⟨f 0 + (k : Fin n), fun x => ?_⟩
    have h1 : f (x + 1) = f x - 1 := by rw [hrefl (x + 1), hrefl x]; ring
    have := (hsd x (f x + (k : Fin n))).1
      (by rw [h1]; exact (mem_sdiff_sub_one_iff (by omega) _ _).2 rfl)
    rw [← this, hrefl]
    ring

variable (n) in
/-- The permutation of `Fin n` by an element of `DihedralGroup n`. -/
def dihedralFun : DihedralGroup n → Equiv.Perm (Fin n)
  | .r i => Equiv.addRight ((ZMod.finEquiv n).symm i)
  | .sr i => (Equiv.neg (Fin n)).trans (Equiv.addRight (-(ZMod.finEquiv n).symm i))

variable (n) in
/-- The vertex map of `DihedralGroup n` on `Fin n`: the rotation `r i` acts by `x ↦ x + i`, the
reflection `sr i` by `x ↦ -x - i`. -/
def dihedralPerm : DihedralGroup n →* Equiv.Perm (Fin n) where
  toFun := dihedralFun n
  map_one' := by
    rw [DihedralGroup.one_def]
    ext x
    simp [dihedralFun]
  map_mul' g g' := by
    ext x : 1
    cases g <;> cases g' <;>
      simp only [dihedralFun, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, map_add, map_sub, Equiv.Perm.mul_apply,
        Equiv.coe_addRight, Equiv.trans_apply, Equiv.neg_apply]
      <;> abel

theorem dihedralPerm_r (i : ZMod n) (x : Fin n) :
    dihedralPerm n (.r i) x = x + (ZMod.finEquiv n).symm i := rfl

theorem dihedralPerm_sr (i : ZMod n) (x : Fin n) :
    dihedralPerm n (.sr i) x = -x - (ZMod.finEquiv n).symm i := by
  change -x + -_ = _
  rw [sub_eq_add_neg]

/-- Rotations and reflections map arcs into arcs. -/
theorem exists_map_dihedralPerm_subset (g : DihedralGroup n) (a : Fin n) :
    ∃ b, (cyclicInterval n a k).map (dihedralPerm n g).toEmbedding ⊆ cyclicInterval n b k := by
  cases g with
  | r i =>
    refine ⟨a + (ZMod.finEquiv n).symm i, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨t, ht, ?_⟩
    simp only [Equiv.coe_toEmbedding, dihedralPerm_r]
    ring
  | sr i =>
    refine ⟨-a - (k : Fin n) - (ZMod.finEquiv n).symm i, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    have ht' : t ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    refine Finset.mem_image.2 ⟨k - t, Finset.mem_range.2 (by omega), ?_⟩
    simp only [Equiv.coe_toEmbedding, dihedralPerm_sr]
    rw [Nat.cast_sub ht']
    ring

theorem map_dihedralPerm_mem (g : DihedralGroup n) {s : Finset (Fin n)}
    (hs : s ∈ nervePre n k) : s.map (dihedralPerm n g).toEmbedding ∈ nervePre n k := by
  rw [mem_nervePre_iff] at hs ⊢
  obtain ⟨hne, a, ha⟩ := hs
  obtain ⟨b, hb⟩ := exists_map_dihedralPerm_subset (k := k) g a
  exact ⟨hne.map, b, (Finset.map_subset_map.2 ha).trans hb⟩

variable (n k) in
/-- `DihedralGroup n` acting on `N(n, k)` by rotations and reflections. -/
def dihedralAut : DihedralGroup n →* SimplicialAut (nervePre n k) where
  toFun g :=
    { toEquiv := dihedralPerm n g
      map_mem_iff' := fun s => by
        refine ⟨fun hs => ?_, map_dihedralPerm_mem g⟩
        have := map_dihedralPerm_mem g⁻¹ hs
        rwa [Finset.map_map, map_inv, Equiv.Perm.inv_def, ← Equiv.trans_toEmbedding,
          Equiv.self_trans_symm, Equiv.refl_toEmbedding, Finset.map_refl] at this }
  map_one' := by
    refine DFunLike.ext _ _ fun x => ?_
    change dihedralPerm n 1 x = x
    rw [map_one, Equiv.Perm.one_apply]
  map_mul' g g' := by
    refine DFunLike.ext _ _ fun x => ?_
    change dihedralPerm n (g * g') x = dihedralPerm n g (dihedralPerm n g' x)
    rw [map_mul, Equiv.Perm.mul_apply]

theorem dihedralAut_apply (g : DihedralGroup n) (x : Fin n) :
    dihedralAut n k g x = dihedralPerm n g x := rfl

theorem dihedralAut_injective (hn : 3 ≤ n) : Function.Injective (dihedralAut n k) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have happ : ∀ x, dihedralPerm n g x = x := fun x => by
    rw [← dihedralAut_apply (k := k), hg]
    rfl
  cases g with
  | r i =>
    have := happ 0
    rw [dihedralPerm_r, zero_add, ← map_zero (ZMod.finEquiv n).symm] at this
    rw [(ZMod.finEquiv n).symm.injective this]
    rfl
  | sr i =>
    exfalso
    have h0 := happ 0
    have h1 := happ 1
    rw [dihedralPerm_sr] at h0 h1
    have h2 : ((2 : ℕ) : Fin n) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination h0 - h1
    have := congrArg Fin.val h2
    rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem dihedralAut_surjective (h₁ : 1 ≤ k) (h₂ : k + 3 ≤ n) :
    Function.Surjective (dihedralAut n k) := by
  intro h
  rcases lemma_7_1_eq h₁ h₂ h with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨.r (ZMod.finEquiv n c), DFunLike.ext _ _ fun x => ?_⟩
    rw [dihedralAut_apply, dihedralPerm_r, RingEquiv.symm_apply_apply, hc, add_comm]
  · refine ⟨.sr (ZMod.finEquiv n (-c)), DFunLike.ext _ _ fun x => ?_⟩
    rw [dihedralAut_apply, dihedralPerm_sr, RingEquiv.symm_apply_apply, hc]
    ring

/-- Lemma 7.1 of arXiv:1410.4336: for `1 ≤ k ≤ n - 3` the automorphism group of the nerve
complex `N(n, k)` is isomorphic to the dihedral group `D_{2n}` of order `2n`
(`DihedralGroup n`), acting by rotations and reflections (`dihedralAut`). -/
theorem lemma_7_1 (h₁ : 1 ≤ k) (h₂ : k + 3 ≤ n) :
    Nonempty (SimplicialAut (nerveModel n k).toPreAbstractSimplicialComplex ≃*
      DihedralGroup n) :=
  ⟨(MulEquiv.ofBijective (dihedralAut n k)
    ⟨dihedralAut_injective (by omega), dihedralAut_surjective h₁ h₂⟩).symm⟩

end Automorphisms

end NerveArcs
