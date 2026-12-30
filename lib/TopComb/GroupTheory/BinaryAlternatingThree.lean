module

public import TopComb.GroupTheory.BinaryAlternating
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Central extensions of the binary alternating groups by groups of exponent three

Let `π : G → Perm α` be a binary cover of the alternating group of a finite set `α`
(`StarCycle.IsBinaryCover`), and `p : E → G` a central extension with a kernel of exponent three.

Let `u ∈ E` be a lift of a 3-cycle `(a b c)`. The commutator with `u` is a homomorphism from the
inverse image of the centralizer of `(a b c)` to the kernel of `p`. If it is trivial and `α` has at
least five letters, then all 3-cycles have lifts that are compatible with conjugation and
with inverses, and so the extension splits (`IsBinaryCover.exists_section_of_forall_commute`).

* `IsBinaryCover.exists_section_three`: the extension splits if `α` has five or at least eight
  letters;
* `IsBinaryCover.exists_section_of_commute`: if `α` has at least six letters, then the extension
  splits as soon as one lift of `(a b c)` commutes with one lift of a disjoint 3-cycle `(d e f)`.
-/

@[expose] public section

open Equiv Equiv.Perm Subgroup

namespace TopComb.StarCycle

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Every 3-cycle is conjugate to `(d e f)` or its inverse by an even permutation. -/
theorem exists_even_conj {d e f : α} (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) {s : Perm α}
    (hs : s.IsThreeCycle) : ∃ τ ∈ alternatingGroup α,
      s = τ * cycle d e f * τ⁻¹ ∨ s = τ * (cycle d e f)⁻¹ * τ⁻¹ := by
  obtain ⟨τ, hτ⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2
    ((isThreeCycle_cycle hde hdf hef).trans hs.symm))
  rcases Int.units_eq_one_or (sign τ) with h | h
  · exact ⟨τ, mem_alternatingGroup.2 h, Or.inl hτ.symm⟩
  · refine ⟨τ * swap d f, ?_, Or.inr ?_⟩
    · rw [mem_alternatingGroup, map_mul, h, sign_swap hdf, neg_mul_neg, one_mul]
    · have h1 : swap d f * (cycle d e f)⁻¹ * (swap d f)⁻¹ = cycle d e f := by
        rw [inv_cycle, conj_cycle, swap_apply_right, swap_apply_left,
          swap_apply_of_ne_of_ne hde.symm hef]
      calc s = τ * (swap d f * (cycle d e f)⁻¹ * (swap d f)⁻¹) * τ⁻¹ := by rw [h1, hτ]
        _ = _ := by group

/-- An even permutation that commutes with `(a b c)` is a power of `(a b c)` times an even
permutation of the other letters. -/
theorem exists_eq_pow_mul_ofSubtype {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {σ : Perm α} (hσ : σ ∈ alternatingGroup α) (h : σ * cycle a b c = cycle a b c * σ) :
    ∃ (i : ℕ) (τ : alternatingGroup {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}),
      σ = cycle a b c ^ i * ofSubtype (τ : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}) := by
  set g := cycle a b c with hg
  have hga : g a = b := cycle_apply_left hab hac
  have hgb : g b = c := cycle_apply_mid hac hbc
  have hgc : g c = a := cycle_apply_right
  -- the case that `a` is a fixed point
  have key : ∀ σ ∈ alternatingGroup α, σ * g = g * σ → σ a = a →
      ∃ τ : alternatingGroup {x // x ≠ a ∧ x ≠ b ∧ x ≠ c},
        σ = ofSubtype (τ : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}) := by
    intro σ hσ h ha
    have hx : ∀ x, σ (g x) = g (σ x) := fun x => by rw [← Perm.mul_apply, h, Perm.mul_apply]
    have hb : σ b = b := by rw [← hga, hx, ha]
    have hc : σ c = c := by rw [← hgb, hx, hb]
    have h1 : ∀ x, (σ x ≠ a ∧ σ x ≠ b ∧ σ x ≠ c) ↔ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := fun x => by
      rw [← σ.injective.ne_iff (x := x) (y := a), ← σ.injective.ne_iff (x := x) (y := b),
        ← σ.injective.ne_iff (x := x) (y := c), ha, hb, hc]
    have h2 : ofSubtype (σ.subtypePerm h1) = σ := ofSubtype_subtypePerm
      (p := fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c) h1 fun x hx =>
        ⟨fun h => hx (h ▸ ha), fun h => hx (h ▸ hb), fun h => hx (h ▸ hc)⟩
    refine ⟨⟨σ.subtypePerm h1, ?_⟩, h2.symm⟩
    rw [mem_alternatingGroup, ← sign_ofSubtype, h2]
    exact mem_alternatingGroup.1 hσ
  have hgA : g ∈ alternatingGroup α := (isThreeCycle_cycle hab hac hbc).mem_alternatingGroup
  have hcom : Commute σ g := h
  have red : ∀ i : ℕ, (g ^ i)⁻¹ (σ a) = a → ∃ (i : ℕ)
      (τ : alternatingGroup {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}),
      σ = g ^ i * ofSubtype (τ : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}) := by
    intro i hi
    obtain ⟨τ, hτ⟩ := key ((g ^ i)⁻¹ * σ) (mul_mem (inv_mem (pow_mem hgA i)) hσ)
      (((Commute.refl g).pow_left i).inv_left.mul_left hcom).eq hi
    exact ⟨i, τ, by rw [← hτ, mul_inv_cancel_left]⟩
  by_cases h1 : σ a = a
  · exact red 0 (by simpa using h1)
  by_cases h2 : σ a = b
  · exact red 1 (by rw [Perm.inv_eq_iff_eq, pow_one, hga, h2])
  by_cases h3 : σ a = c
  · exact red 2 (by rw [Perm.inv_eq_iff_eq, pow_two, Perm.mul_apply, hga, hgb, h3])
  · have h4 : g (σ a) = σ a := cycle_apply_of_ne h1 h2 h3
    rw [← Perm.mul_apply, ← h, Perm.mul_apply, hga] at h4
    exact absurd (σ.injective h4).symm hab

namespace IsBinaryCover

variable {G E : Type*} [Group G] [Group E] {π : G →* Perm α} {ζ : G} (hπ : IsBinaryCover π ζ)
  {p : E →* G}

include hπ

theorem commute_zeta (u : G) : u * ζ = ζ * u := by
  rcases hπ.ker_eq (u * ζ * u⁻¹) (by rw [map_mul, map_mul, hπ.map_zeta, mul_one, map_inv,
    mul_inv_cancel]) with h | h
  · exact absurd (by rwa [mul_inv_eq_one, mul_eq_left] at h) hπ.zeta_ne_one
  · exact mul_inv_eq_iff_eq_mul.1 h

theorem exists_lift (hp : Function.Surjective p) {σ : Perm α} (hσ : σ ∈ alternatingGroup α) :
    ∃ w, π (p w) = σ := by
  obtain ⟨g, rfl⟩ := hπ.range_eq.symm ▸ hσ
  obtain ⟨w, rfl⟩ := hp g
  exact ⟨w, rfl⟩

/-- The commutator with a lift of order three of a 3-cycle takes values in the kernel of `p`. -/
theorem exists_commutator {u : E} (hu : p u ^ 3 = 1) (hu3 : (π (p u)).IsThreeCycle) {w : E}
    (hw : Commute (π (p w)) (π (p u))) : ∃ k ∈ p.ker, w * u = k * u * w := by
  refine ⟨w * u * w⁻¹ * u⁻¹, ?_, by group⟩
  have h := (hπ.existsUnique_lift hu3).unique (y₁ := p (w * u * w⁻¹)) (y₂ := p u)
    ⟨by rw [map_mul, map_mul, map_mul, map_mul, hw.eq, map_inv, map_inv, mul_inv_cancel_right],
      by rw [map_mul, map_mul, map_inv, conj_pow, hu, mul_one, mul_inv_cancel]⟩ ⟨rfl, hu⟩
  rw [MonoidHom.mem_ker, map_mul, h, map_inv, mul_inv_cancel]

variable (hc : p.ker ≤ center E) (hk : ∀ x ∈ p.ker, x ^ 3 = 1)

include hc hk

/-- The kernel of `E → Perm α` is central. -/
theorem commute_of_map_eq_one {w : E} (hw : π (p w) = 1) (v : E) : Commute w v := by
  have h0 : p w ^ 2 = 1 ∧ ∀ g, p w * g = g * p w := by
    rcases hπ.ker_eq _ hw with h | h
    · exact ⟨by rw [h, one_pow], fun g => by rw [h, one_mul, mul_one]⟩
    · exact ⟨by rw [h, hπ.zeta_sq], fun g => by rw [h, hπ.commute_zeta]⟩
  have hkm : w * v * w⁻¹ * v⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, h0.2, map_inv, map_inv]
    group
  set k := w * v * w⁻¹ * v⁻¹ with hkd
  have hkc := mem_center_iff.1 (hc hkm)
  have h1 : w * v = k * v * w := by rw [hkd]; group
  have h2 : w ^ 2 * v = v * w ^ 2 :=
    (mem_center_iff.1 (hc (MonoidHom.mem_ker.2 (by rw [map_pow, h0.1]))) v).symm
  have h3 : w ^ 2 * v = k ^ 2 * v * w ^ 2 := by
    calc w ^ 2 * v = w * (w * v) := by rw [pow_two, mul_assoc]
      _ = (w * k) * v * w := by rw [h1]; group
      _ = k * (w * v) * w := by rw [hkc w]; group
      _ = k ^ 2 * v * w ^ 2 := by rw [h1, pow_two, pow_two]; group
  have h4 : k ^ 2 = 1 := by
    rw [h2, mul_assoc] at h3
    exact right_eq_mul.1 h3
  have h5 : k = 1 := by
    have := hk k hkm
    rwa [pow_succ, h4, one_mul] at this
  rw [commute_iff_eq, h1, h5, one_mul]

section Centralizer

variable {u : E} (hu : p u ^ 3 = 1) (hu3 : (π (p u)).IsThreeCycle)

include hu hu3

/-- The third power of an element that commutes with `u` up to the kernel commutes with `u`. -/
theorem commute_cube {w : E} (hw : Commute (π (p w)) (π (p u))) : Commute (w ^ 3) u := by
  obtain ⟨k, hkm, h⟩ := hπ.exists_commutator hu hu3 hw
  have hkc := mem_center_iff.1 (hc hkm)
  have h1 : w * u * w⁻¹ = k * u := mul_inv_eq_iff_eq_mul.2 h
  have h2 : ∀ x, w * (k * x) * w⁻¹ = k * (w * x * w⁻¹) := fun x => by
    rw [← mul_assoc, hkc w]
    group
  have h3 : w ^ 3 * u * (w ^ 3)⁻¹ = k ^ 3 * u := by
    calc w ^ 3 * u * (w ^ 3)⁻¹ = w * (w * (w * u * w⁻¹) * w⁻¹) * w⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
      _ = k ^ 3 * u := by
          rw [h1, h2, h1, h2, h2, h1]
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hk k hkm, one_mul] at h3
  exact mul_inv_eq_iff_eq_mul.1 h3

omit hk in
theorem commute_conj {v w : E} (hv : Commute (π (p v)) (π (p u))) (hw : Commute w u) :
    Commute (v * w * v⁻¹) u := by
  obtain ⟨k, hkm, h⟩ := hπ.exists_commutator hu hu3 hv
  have hkc := mem_center_iff.1 (hc hkm)
  have h1 : v * u * v⁻¹ = k * u := mul_inv_eq_iff_eq_mul.2 h
  have h2 : Commute (v * w * v⁻¹) (k * u) := h1 ▸ (Commute.conj_iff v).2 hw
  have h3 := (Commute.inv_right (show Commute (v * w * v⁻¹) k from hkc _)).mul_right h2
  rwa [inv_mul_cancel_left] at h3

/-- If `v` conjugates `w` to its inverse up to the kernel, then `w` commutes with `u`. -/
theorem commute_of_conj_eq_inv {v w : E} (hv : Commute (π (p v)) (π (p u)))
    (hw : Commute (π (p w)) (π (p u))) (hvw : π (p (v * w * v⁻¹)) = (π (p w))⁻¹) :
    Commute w u := by
  obtain ⟨k, hkm, h⟩ := hπ.exists_commutator hu hu3 hv
  obtain ⟨l, hlm, h'⟩ := hπ.exists_commutator hu hu3 hw
  have hkc := mem_center_iff.1 (hc hkm)
  have hlc := mem_center_iff.1 (hc hlm)
  -- the commutator of `v` and `w` commutes with `u`
  have h1 : v * u * v⁻¹ = k * u := mul_inv_eq_iff_eq_mul.2 h
  have h2 : w * u * w⁻¹ = l * u := mul_inv_eq_iff_eq_mul.2 h'
  have hk' : ∀ g x, g * (k * x) * g⁻¹ = k * (g * x * g⁻¹) := fun g x => by
    rw [← mul_assoc, hkc g]
    group
  have hl' : ∀ g x, g * (l * x) * g⁻¹ = l * (g * x * g⁻¹) := fun g x => by
    rw [← mul_assoc, hlc g]
    group
  have h3 : (v * w) * u * (v * w)⁻¹ = (w * v) * u * (w * v)⁻¹ := by
    calc (v * w) * u * (v * w)⁻¹ = v * (w * u * w⁻¹) * v⁻¹ := by group
      _ = w * (v * u * v⁻¹) * w⁻¹ := by rw [h1, h2, hk', hl', h1, h2, ← mul_assoc, hkc l, mul_assoc]
      _ = (w * v) * u * (w * v)⁻¹ := by group
  have h4 : Commute ((w * v)⁻¹ * (v * w)) u := by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    calc (w * v)⁻¹ * (v * w) * u * ((w * v)⁻¹ * (v * w))⁻¹
        = (w * v)⁻¹ * ((v * w) * u * (v * w)⁻¹) * (w * v) := by group
      _ = u := by rw [h3]; group
  -- so does the product of `w` and its conjugate
  have h5 : Commute (v * w * v⁻¹ * w) u := hπ.commute_of_map_eq_one hc hk
    (by rw [map_mul, map_mul, hvw, inv_mul_cancel]) u
  have h6 := commute_conj hπ hc hu hu3 (v := w * v)
    (by rw [map_mul, map_mul]; exact hw.mul_left hv) h4
  have h7 : Commute (w ^ 2) u := by
    have h8 := h6.inv_left.mul_left h5
    convert h8 using 1
    rw [pow_two]
    group
  have h8 := (hπ.commute_cube hc hk hu hu3 hw).mul_left h7.inv_left
  rwa [pow_succ' w 2, mul_inv_cancel_right] at h8

end Centralizer

section Splitting

variable (hp : Function.Surjective p) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

include hp hab hac hbc

/-- If the lifts of the 3-cycles that are disjoint from `(a b c)` commute with a lift `u` of
`(a b c)`, then every lift of a permutation that commutes with `(a b c)` commutes with `u`. -/
theorem commute_of_forall {u : E} (hu : π (p u) = cycle a b c)
    (H : ∀ s : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}, s.IsThreeCycle →
      ∀ w, π (p w) = ofSubtype s → Commute w u)
    {w : E} (hw : Commute (π (p w)) (cycle a b c)) : Commute w u := by
  -- even permutations of the other letters
  have key : ∀ τ : alternatingGroup {x // x ≠ a ∧ x ≠ b ∧ x ≠ c},
      ∀ w, π (p w) = ofSubtype (τ : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}) → Commute w u := by
    intro τ
    have hτ : τ ∈ closure {g : alternatingGroup {x // x ≠ a ∧ x ≠ b ∧ x ≠ c} |
        IsThreeCycle (g : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c})} := by
      rw [alternatingGroup.closure_isThreeCycles_eq_top]
      exact mem_top τ
    induction hτ using closure_induction with
    | mem s hs => exact H s hs
    | one => exact fun w hw => hπ.commute_of_map_eq_one hc hk (by simpa using hw) u
    | mul s t _ _ h1 h2 =>
      intro w hw
      obtain ⟨v, hv⟩ := hπ.exists_lift hp (σ := ofSubtype
        (t : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c})) (by
          rw [mem_alternatingGroup, sign_ofSubtype]
          exact mem_alternatingGroup.1 t.2)
      have h3 := (h1 (w * v⁻¹) (by
        rw [map_mul, map_inv, map_mul, map_inv, hw, hv, Subgroup.coe_mul, map_mul,
          mul_inv_cancel_right])).mul_left (h2 v hv)
      rwa [inv_mul_cancel_right] at h3
    | inv s _ h1 =>
      intro w hw
      have h3 := (h1 w⁻¹ (by
        rw [map_inv, map_inv, hw, Subgroup.coe_inv, map_inv, inv_inv])).inv_left
      rwa [inv_inv] at h3
  obtain ⟨i, τ, h⟩ := exists_eq_pow_mul_ofSubtype hab hac hbc
    (hπ.range_eq ▸ ⟨p w, rfl⟩) hw.eq
  have h1 := key τ ((u ^ i)⁻¹ * w) (by
    rw [map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, hu, h, inv_mul_cancel_left])
  have h2 := ((Commute.refl u).pow_left i).mul_left h1
  rwa [mul_inv_cancel_left] at h2

/-- **An extension of exponent three of a binary alternating group splits** if a lift `u` of a
3-cycle commutes with all lifts of the disjoint 3-cycles. -/
theorem exists_section_of_forall_commute (hα : 5 ≤ Fintype.card α) {u : E}
    (hu : π (p u) = cycle a b c)
    (H : ∀ s : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}, s.IsThreeCycle →
      ∀ w, π (p w) = ofSubtype s → Commute w u) :
    ∃ s : G →* E, p.comp s = MonoidHom.id G := by
  have hg : (cycle a b c).IsThreeCycle := isThreeCycle_cycle hab hac hbc
  have hg3 : cycle a b c ^ 3 = 1 := hg.orderOf ▸ pow_orderOf_eq_one _
  have hconj : ∀ g : Perm α, g.IsThreeCycle → ∃ w : E,
      π (p w) * cycle a b c * (π (p w))⁻¹ = g := fun g h => by
    obtain ⟨τ, hτ⟩ := isConj_iff.1 (alternatingGroup.isThreeCycle_isConj
      (by rwa [Nat.card_eq_fintype_card])
      (σ := ⟨_, hg.mem_alternatingGroup⟩) (τ := ⟨_, h.mem_alternatingGroup⟩) hg h)
    obtain ⟨w, hw⟩ := hπ.exists_lift hp τ.2
    exact ⟨w, by rw [hw]; exact congrArg Subtype.val hτ⟩
  -- a lift that is conjugate to its inverse
  obtain ⟨t, ht⟩ := hconj _ hg.inv
  obtain ⟨v, hv, hv3, hvt⟩ : ∃ v : E, π (p v) = cycle a b c ∧ v ^ 3 = 1 ∧
      t * v * t⁻¹ = v⁻¹ := by
    obtain ⟨u0, hu0, -⟩ := hπ.existsUnique_lift hg
    obtain ⟨v, rfl⟩ := hp u0
    obtain ⟨k, hkm, h⟩ : ∃ k ∈ p.ker, t * v * t⁻¹ = k * v⁻¹ := by
      refine ⟨t * v * t⁻¹ * v, ?_, by group⟩
      have h := (hπ.existsUnique_lift hg.inv).unique (y₁ := p (t * v * t⁻¹)) (y₂ := (p v)⁻¹)
        ⟨by rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hu0.1, ht],
          by rw [map_mul, map_mul, map_inv, conj_pow, hu0.2, mul_one, mul_inv_cancel]⟩
        ⟨by rw [map_inv, hu0.1], by rw [inv_pow, hu0.2, inv_one]⟩
      rw [MonoidHom.mem_ker, map_mul, h, inv_mul_cancel]
    have hkc : ∀ g, Commute k g := fun g => (mem_center_iff.1 (hc hkm) g).symm
    have hk3 := hk k hkm
    have h3m : v ^ 3 ∈ p.ker := by rw [MonoidHom.mem_ker, map_pow, hu0.2]
    have h1 : t * v ^ 3 * t⁻¹ = (v ^ 3)⁻¹ := by
      rw [← conj_pow, h, (hkc _).mul_pow, hk3, one_mul, inv_pow]
    rw [mem_center_iff.1 (hc h3m) t, mul_inv_cancel_right] at h1
    have h2 : v ^ 3 = 1 := by
      have h4 := hk _ h3m
      rwa [pow_succ, pow_two, eq_inv_iff_mul_eq_one.1 h1, one_mul] at h4
    have hpk : p k = 1 := hkm
    refine ⟨k * v, by rw [map_mul, hpk, one_mul, hu0.1], by
      rw [(hkc _).mul_pow, hk3, h2, one_mul], ?_⟩
    calc t * (k * v) * t⁻¹ = k * (t * v * t⁻¹) := by rw [← mul_assoc, ← (hkc t).eq]; group
      _ = k * k * v⁻¹ := by rw [h, mul_assoc]
      _ = k⁻¹ * v⁻¹ := by
        congr 1
        rw [eq_inv_iff_mul_eq_one, ← pow_two, ← pow_succ, hk3]
      _ = (k * v)⁻¹ := by rw [mul_inv_rev, (hkc _).inv_inv.eq]
  -- the lift commutes with all lifts of permutations that commute with the 3-cycle
  have hD : ∀ w, Commute (π (p w)) (cycle a b c) → Commute w v := by
    refine fun w hw => hπ.commute_of_forall hc hk hp hab hac hbc hv (fun s hs w hw => ?_) hw
    have h1 := hπ.commute_of_map_eq_one hc hk (w := u⁻¹ * v)
      (by rw [map_mul, map_mul, map_inv, map_inv, hu, hv, inv_mul_cancel]) w
    have h2 := (H s hs w hw).mul_right h1.symm
    rwa [mul_inv_cancel_left] at h2
  have hD' : ∀ w w', π (p w) * cycle a b c * (π (p w))⁻¹ =
      π (p w') * cycle a b c * (π (p w'))⁻¹ → w * v * w⁻¹ = w' * v * w'⁻¹ := by
    intro w w' h
    have h1 := hD (w'⁻¹ * w) (by
      refine mul_inv_eq_iff_eq_mul.1 ?_
      rw [map_mul, map_mul, map_inv, map_inv]
      calc (π (p w'))⁻¹ * π (p w) * cycle a b c * ((π (p w'))⁻¹ * π (p w))⁻¹
          = (π (p w'))⁻¹ * (π (p w) * cycle a b c * (π (p w))⁻¹) * π (p w') := by group
        _ = _ := by rw [h]; group)
    calc w * v * w⁻¹ = w' * ((w'⁻¹ * w) * v * (w'⁻¹ * w)⁻¹) * w'⁻¹ := by group
      _ = w' * v * w'⁻¹ := by rw [h1.eq, mul_inv_cancel_right]
  classical
  let f : Perm α → E := fun g => if h : g.IsThreeCycle then (hconj g h).choose else 1
  have hf : ∀ g, g.IsThreeCycle → π (p (f g)) * cycle a b c * (π (p (f g)))⁻¹ = g :=
    fun g h => by
      simp only [f, h, dite_true]
      exact (hconj g h).choose_spec
  have hL : IsCycleLift (π.comp p) fun g => f g * v * (f g)⁻¹ := by
    refine ⟨fun g h => ?_, fun g h => ?_, fun g h w => ?_, fun g h => ?_⟩
    · rw [MonoidHom.comp_apply, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hv, hf g h]
    · rw [conj_pow, hv3, mul_one, mul_inv_cancel]
    · have h1 : (π (p w) * g * (π (p w))⁻¹).IsThreeCycle := by
        rw [IsThreeCycle, cycleType_conj]
        exact h
      have h2 := hD' (f (π (p w) * g * (π (p w))⁻¹)) (w * f g) (by
        rw [hf _ h1, map_mul, map_mul]
        calc π (p w) * g * (π (p w))⁻¹
            = π (p w) * (π (p (f g)) * cycle a b c * (π (p (f g)))⁻¹) * (π (p w))⁻¹ := by
              rw [hf g h]
          _ = _ := by group)
      refine h2.trans ?_
      group
    · have h2 := hD' (f g⁻¹) (f g * t) (by
        rw [hf _ h.inv, map_mul, map_mul]
        calc g⁻¹ = (π (p (f g)) * cycle a b c * (π (p (f g)))⁻¹)⁻¹ := by rw [hf g h]
          _ = π (p (f g)) * (cycle a b c)⁻¹ * (π (p (f g)))⁻¹ := by group
          _ = _ := by rw [← ht]; group)
      refine h2.trans ?_
      calc f g * t * v * (f g * t)⁻¹ = f g * (t * v * t⁻¹) * (f g)⁻¹ := by group
        _ = (f g * v * (f g)⁻¹)⁻¹ := by rw [hvt]; group
  exact hπ.exists_section_of_lift (by omega) p hL

omit [Fintype α] hπ hc hk hp hab hac hbc in
/-- A permutation of the other letters commutes with `(a b c)`. -/
theorem commute_ofSubtype (τ : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}) :
    Commute (ofSubtype τ) (cycle a b c) := by
  refine mul_inv_eq_iff_eq_mul.1 ?_
  rw [conj_cycle, ofSubtype_apply_of_not_mem τ (fun h => h.1 rfl),
    ofSubtype_apply_of_not_mem τ (fun h => h.2.1 rfl),
    ofSubtype_apply_of_not_mem τ (fun h => h.2.2 rfl)]

/-- It suffices to consider lifts whose image in `G` has order three. -/
theorem exists_section_of_forall_commute' (hα : 5 ≤ Fintype.card α) {u : E}
    (hu : π (p u) = cycle a b c)
    (H : ∀ u' : E, π (p u') = cycle a b c → p u' ^ 3 = 1 → (∀ w, Commute w u → Commute w u') →
      ∀ s : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}, s.IsThreeCycle →
        ∀ w, π (p w) = ofSubtype s → Commute w u') :
    ∃ s : G →* E, p.comp s = MonoidHom.id G := by
  obtain ⟨u0, hu0, -⟩ := hπ.existsUnique_lift (isThreeCycle_cycle hab hac hbc)
  obtain ⟨v, rfl⟩ := hp u0
  refine hπ.exists_section_of_forall_commute hc hk hp hab hac hbc hα hu0.1
    (H v hu0.1 hu0.2 fun w hw => ?_)
  have h1 := hπ.commute_of_map_eq_one hc hk (w := u⁻¹ * v)
    (by rw [map_mul, map_mul, map_inv, map_inv, hu, hu0.1, inv_mul_cancel]) w
  have h2 := hw.mul_right h1.symm
  rwa [mul_inv_cancel_left] at h2

/-- **The case of at least six letters.** An extension of exponent three of a binary alternating
group splits if a lift of `(a b c)` commutes with a lift of a disjoint 3-cycle `(d e f)`. -/
theorem exists_section_of_commute (hα : 5 ≤ Fintype.card α) {d e f : α} (hde : d ≠ e) (hdf : d ≠ f)
    (hef : e ≠ f) (hd : d ≠ a ∧ d ≠ b ∧ d ≠ c) (he : e ≠ a ∧ e ≠ b ∧ e ≠ c)
    (hf : f ≠ a ∧ f ≠ b ∧ f ≠ c) {u v : E} (hu : π (p u) = cycle a b c)
    (hv : π (p v) = cycle d e f) (huv : Commute v u) :
    ∃ s : G →* E, p.comp s = MonoidHom.id G := by
  have hg : (cycle a b c).IsThreeCycle := isThreeCycle_cycle hab hac hbc
  refine hπ.exists_section_of_forall_commute' hc hk hp hab hac hbc hα hu
    fun u' hu' hu3 huu s hs w hw => ?_
  let d' : {x // x ≠ a ∧ x ≠ b ∧ x ≠ c} := ⟨d, hd⟩
  let e' : {x // x ≠ a ∧ x ≠ b ∧ x ≠ c} := ⟨e, he⟩
  let f' : {x // x ≠ a ∧ x ≠ b ∧ x ≠ c} := ⟨f, hf⟩
  have h0 : ofSubtype (cycle d' e' f') = cycle d e f := by
    rw [cycle, map_mul, ofSubtype_swap_eq, ofSubtype_swap_eq, cycle]
  obtain ⟨τ, hτ, h⟩ := exists_even_conj (d := d') (e := e') (f := f')
    (fun h => hde (congrArg Subtype.val h)) (fun h => hdf (congrArg Subtype.val h))
    (fun h => hef (congrArg Subtype.val h)) hs
  obtain ⟨t, ht⟩ := hπ.exists_lift hp (σ := ofSubtype τ) (by
    rw [mem_alternatingGroup, sign_ofSubtype]
    exact mem_alternatingGroup.1 hτ)
  have key : ∀ x, Commute x u' → π (p (t * x * t⁻¹)) = ofSubtype s → Commute w u' := by
    intro x hx hxs
    have h1 := hπ.commute_conj hc hu3 (hu' ▸ hg) (v := t)
      (by rw [ht, hu']; exact commute_ofSubtype τ) hx
    have h2 := hπ.commute_of_map_eq_one hc hk (w := w * (t * x * t⁻¹)⁻¹)
      (by rw [map_mul, map_mul, map_inv p, map_inv π, hxs, hw, mul_inv_cancel]) u'
    have h3 := h2.mul_left h1
    rwa [inv_mul_cancel_right] at h3
  rcases h with h | h
  · refine key v (huu v huv) ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, ht, hv, h, map_mul, map_mul, h0,
      map_inv]
  · refine key v⁻¹ (huu v huv).inv_left ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv, ht, hv, h, map_mul,
      map_mul, map_inv, map_inv, h0]

end Splitting

/-- **An extension of exponent three of a binary alternating group splits** if the number of letters
is five or at least eight. -/
theorem exists_section_three (hα : Fintype.card α = 5 ∨ 8 ≤ Fintype.card α)
    (hp : Function.Surjective p) : ∃ s : G →* E, p.comp s = MonoidHom.id G := by
  have hα5 : 5 ≤ Fintype.card α := by omega
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := α) (by omega)
  obtain ⟨c, -, hca, hcb, -⟩ := exists_two_letters (by omega) a b
  have hg : (cycle a b c).IsThreeCycle := isThreeCycle_cycle hab hca.symm hcb.symm
  have hcard : Fintype.card {x // x ≠ a ∧ x ≠ b ∧ x ≠ c} = Fintype.card α - 3 := by
    have h1 : (Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c) = ({a, b, c} : Finset α)ᶜ := by
      ext x
      simp
    rw [Fintype.card_subtype, h1, Finset.card_compl, Finset.card_eq_three.2
      ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩]
  obtain ⟨u, hu⟩ := hπ.exists_lift hp hg.mem_alternatingGroup
  refine hπ.exists_section_of_forall_commute' hc hk hp hab hca.symm hcb.symm hα5 hu
    fun u' hu' hu3 _ s hs w hw => ?_
  rcases hα with hα | hα
  · have h1 := Finset.card_le_univ s.support
    rw [hs.card_support, hcard, hα] at h1
    omega
  · obtain ⟨t, ht⟩ := isConj_iff.1 (alternatingGroup.isThreeCycle_isConj
      (by rw [Nat.card_eq_fintype_card, hcard]; omega)
      (σ := ⟨_, hs.mem_alternatingGroup⟩) (τ := ⟨_, hs.inv.mem_alternatingGroup⟩) hs hs.inv)
    have ht : (t : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c}) * s * (t : Perm _)⁻¹ = s⁻¹ :=
      congrArg Subtype.val ht
    obtain ⟨v, hv⟩ := hπ.exists_lift hp (σ := ofSubtype
      (t : Perm {x // x ≠ a ∧ x ≠ b ∧ x ≠ c})) (by
      rw [mem_alternatingGroup, sign_ofSubtype]
      exact mem_alternatingGroup.1 t.2)
    refine hπ.commute_of_conj_eq_inv hc hk hu3 (hu' ▸ hg) (v := v)
      (by rw [hv, hu']; exact commute_ofSubtype _) (by rw [hw, hu']; exact commute_ofSubtype _) ?_
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hv, hw, ← map_inv ofSubtype s, ← ht,
      map_mul, map_mul, map_inv]

end IsBinaryCover

end TopComb.StarCycle
