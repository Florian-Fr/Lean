module

public import TopComb.KneserRamsey.Induced

/-!
# Interlacing edges

The coloring of Proposition 19 of arXiv:2510.25734 uses the order on the ground set.
An edge joining two separated sets is blue. Exchanging one point on each side produces
a red edge on the same ground set.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.KneserRamsey

variable {n r : ℕ}

/-- Every point of the first set precedes every point of the second. -/
def Before (x y : Finset (Fin n)) : Prop := ∀ i ∈ x, ∀ j ∈ y, i < j

/-- Red for interlacing edges and blue for separated edges. -/
def interlacing (x y : Finset (Fin n)) : Bool := decide (¬ (Before x y ∨ Before y x))

theorem interlacing_comm (x y : Finset (Fin n)) : interlacing x y = interlacing y x := by
  simp [interlacing, or_comm]

/-- Two consecutive blocks of `r` points in a sufficiently large ground set. -/
theorem exists_before {S : Finset (Fin n)} (hS : 2 * r ≤ S.card) :
    ∃ x ⊆ S, x.card = r ∧ ∃ y ⊆ S, y.card = r ∧ Before x y := by
  let e := S.orderEmbOfFin rfl
  let a : Fin r ↪ Fin S.card :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val S.card) h)⟩
  let b : Fin r ↪ Fin S.card :=
    ⟨fun i => ⟨r + i.val, by omega⟩, fun _ _ h => Fin.ext (Nat.add_left_cancel
      (congrArg Fin.val h))⟩
  let block (f : Fin r ↪ Fin S.card) := univ.map (f.trans e.toEmbedding)
  have hsub (f) : block f ⊆ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem S rfl _
  have hc (f) : (block f).card = r := by unfold block; rw [card_map, card_fin]
  refine ⟨block a, hsub _, hc _, block b, hsub _, hc _, ?_⟩
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := mem_map.mp hx
  obtain ⟨j, -, rfl⟩ := mem_map.mp hy
  exact e.strictMono (show a i < b j from Fin.mk_lt_mk.mpr (by omega))

/-- Exchanging one point in each of two separated blocks gives a pair in the other color. -/
theorem not_inducedMono_interlacing (hr : 2 ≤ r) {S : Finset (Fin n)}
    (hS : 2 * r ≤ S.card) (i : Bool) : ¬ InducedMono r interlacing S i := by
  intro h
  obtain ⟨x, hx, hxr, y, hy, hyr, hxy⟩ := exists_before hS
  have hd : Disjoint x y :=
    disjoint_left.mpr fun _ hx' hy' => lt_irrefl _ (hxy _ hx' _ hy')
  have hi := h x hx hxr y hy hyr hd
  have hfalse : i = false := by rw [← hi]; simp [interlacing, hxy]
  obtain ⟨a, ha, a', ha', haa'⟩ := one_lt_card.mp (show 1 < x.card by omega)
  obtain ⟨b, hb, b', hb', hbb'⟩ := one_lt_card.mp (show 1 < y.card by omega)
  let f := (Equiv.swap a b).toEmbedding
  have hsub {z : Finset (Fin n)} (hz : z ⊆ S) : z.map f ⊆ S := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ht
    change Equiv.swap a b u ∈ S
    by_cases h₁ : u = a
    · rw [h₁, Equiv.swap_apply_left]
      exact hy hb
    by_cases h₂ : u = b
    · rw [h₂, Equiv.swap_apply_right]
      exact hx ha
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    exact hz hu
  have hred := h _ (hsub hx) ((card_map _).trans hxr) _ (hsub hy)
    ((card_map _).trans hyr) ((disjoint_map f).mpr hd)
  have h₁ : ¬ Before (x.map f) (y.map f) := by
    intro hh
    have hh' := hh _ (mem_map_of_mem f ha) _ (mem_map_of_mem f hb)
    simp only [f, Equiv.toEmbedding_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hh'
    exact (hxy _ ha _ hb).asymm hh'
  have h₂ : ¬ Before (y.map f) (x.map f) := by
    intro hh
    have hh' := hh _ (mem_map_of_mem f hb') _ (mem_map_of_mem f ha')
    have he : f a' = a' := Equiv.swap_apply_of_ne_of_ne haa'.symm (hxy _ ha' _ hb).ne
    have he' : f b' = b' := Equiv.swap_apply_of_ne_of_ne (hxy _ ha _ hb').ne' hbb'.symm
    rw [he, he'] at hh'
    exact (hxy _ ha' _ hb').asymm hh'
  simp [hfalse, interlacing, h₁, h₂] at hred

/-- Proposition 19 of arXiv:2510.25734. One coloring simultaneously avoids
monochromatic induced Kneser graphs on all ground sets of size at least `2r`. -/
theorem exists_no_inducedMono (n : ℕ) (hr : 2 ≤ r) :
    ∃ c : Finset (Fin n) → Finset (Fin n) → Bool, (∀ x y, c x y = c y x) ∧
      ∀ S, 2 * r ≤ S.card → ∀ i, ¬ InducedMono r c S i :=
  ⟨interlacing, interlacing_comm, fun _ hS => not_inducedMono_interlacing hr hS⟩

end TopComb.KneserRamsey
