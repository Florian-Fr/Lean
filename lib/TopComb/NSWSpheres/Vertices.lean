module

public import TopComb.NSWSpheres.Encoding

/-!
# The exact number of vertices

Every slab has an interior cell and hence contributes its apex. All
original path labels occur, even when the top corner is truncated.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres
open Tile

variable {d n : ℕ} {z k : ℤ} {c : Cell d → Prop}

theorem total_witness (d n : ℕ) (u : ℕ) (hu : u ≤ d*n) :
    ∃ x : Cell d, Box n x ∧ total x = d + (u : ℤ) := by
  induction u with
  | zero =>
    exact ⟨fun _ => 0, by intro i; simp, by simp [total]⟩
  | succ u ih =>
    obtain ⟨x, hx, he⟩ := ih (by omega)
    have hi : ∃ i, x i < n := by
      by_contra! hn
      have : x = fun _ => (n : ℤ) := funext fun i => (hx i).2.antisymm (hn i)
      rw [this] at he
      simp [total] at he
      omega
    obtain ⟨i, hi⟩ := hi
    exact ⟨shift x i false, hx.up hi, by simp [total_shift, he, add_assoc]⟩

theorem band_inside (hd : 2 ≤ d) (hb : Band d n k) (c : Cell d → Prop) :
    ∃ x, Active n c k x := by
  by_cases hk : k = 0
  · subst k
    refine ⟨fun _ => 0, active_inside hb (by intro i; simp) ?_ ?_⟩ <;>
      simp [total, stop, start]; omega
  have hs : (d : ℤ) < start d k := by
    have := hb.1
    have hk1 : 1 ≤ k := by omega
    unfold start
    nlinarith
  have hu := hb.2
  let u := (start d k + 1 - d).toNat
  have he : (u : ℤ) = start d k + 1 - d := by unfold u; omega
  have hle : u ≤ d*n := by
    have hh : (u : ℤ) ≤ d*(n : ℤ) := by linarith
    exact_mod_cast hh
  obtain ⟨x, hx, htot⟩ := total_witness d n u hle
  exact ⟨x, active_inside hb hx (by omega) (by unfold stop; omega)⟩

theorem ap_iff (hd : 2 ≤ d) (hn : 0 < n) :
    {ap k} ∈ sphere n c ↔ k = -1 ∨ Band d n k := by
  constructor
  · intro h
    obtain ⟨_, T, ht, hs⟩ := generated_iff.mp h
    have hmem := singleton_subset_iff.mp hs
    rcases ht with h|⟨x, i, b, rfl, _⟩
    · exact .inr (h.ap_mem hmem).band
    exact .inl (Sum.inl.inj ((mem_insert.mp hmem).resolve_right ap_not_ridge))
  rintro (rfl|hb)
  · exact apex_present (by omega) hd c
  obtain ⟨x, hx⟩ := band_inside hd hb c
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨y, _, hy⟩ := Tile.entrance hx i
  obtain ⟨_, hw⟩ := hy
  exact generated_iff.mpr ⟨singleton_nonempty _, _, .inl hw,
    singleton_subset_iff.mpr (mem_insert_self _ _)⟩

theorem path_iff (hd : 2 ≤ d) (hn : 0 < n) (i : Fin d) :
    {pt i z} ∈ sphere n c ↔ 0 ≤ z ∧ z ≤ n + 1 := by
  constructor
  · intro hv
    simpa [pt, support] using support_contains hv
  rintro ⟨hl, hu⟩
  let a := min z (n : ℤ)
  let x := Function.update (fun _ : Fin d => (0 : ℤ)) i a
  have hx : Box n x := by
    intro j
    by_cases he : j = i
    · subst j; simp [x, a, hl]
    simp [x, he]
  have hs : total x = d + a := by
    unfold total
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ he; simp [x, he]
    simp
  have ht : total x < d * ((n : ℤ) + 1) := by
    have : a ≤ (n : ℤ) := min_le_right _ _
    nlinarith
  exact paths_present hd (hx.block ht) c _ (by rw [mem_cube]; simp [x, a]; omega)

/-- Ceiling of the number of slab widths. -/
def bands (d n : ℕ) := (d * (n + 1) + d + 1) / (d+2)

/-- The vertex labels in §2.2. -/
def vertices (d n : ℕ) : Finset (V d) :=
  (Icc (-1) (↑(bands d n) - 1 : ℤ)).disjSum
    (univ ×ˢ Icc 0 ((n : ℤ) + 1))

theorem vertex_iff (hd : 2 ≤ d) (hn : 0 < n) (v : V d) :
    {v} ∈ sphere n c ↔ v ∈ vertices d n := by
  rcases v with k|⟨i, z⟩
  · change {ap k} ∈ _ ↔ _
    rw [ap_iff hd hn]
    simp [vertices, Band, start]
    by_cases hk : k < 0
    · omega
    have he : (k : ℤ) < bands d n ↔ k * (d+2 : ℤ) < d * (n + 1 : ℤ) := by
      have h : k.toNat < bands d n ↔ k.toNat * (d+2) < d * (n+1) := by
        rw [bands, Nat.lt_div_iff_mul_lt (by omega)]
        omega
      have hi : (k.toNat:ℤ) < bands d n ↔ (k.toNat:ℤ) * (d+2 : ℤ) < d * (n + 1 : ℤ) := by
        exact_mod_cast h
      rwa [Int.toNat_of_nonneg (not_lt.mp hk)] at hi
    omega
  change {pt i z} ∈ _ ↔ _
  rw [path_iff hd hn]
  simp [vertices]

/-- The vertex count stated before §2.2, with path length `n+1`. -/
theorem vertices_card (d n : ℕ) :
    (vertices d n).card = d * (n+2) + bands d n + 1 := by
  simp only [vertices, card_disjSum, card_product, card_univ, Fintype.card_fin, Int.card_Icc]
  rw [show ((bands d n : ℤ) - 1 + 1 - -1).toNat = bands d n + 1 by omega]
  simp
  rw [show ((n : ℤ) + 1 + 1).toNat = n + 2 by omega]
  omega

end TopComb.NSWSpheres
