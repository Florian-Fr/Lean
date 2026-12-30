module

public import TopComb.NSWSpheres.Lines

/-!
# Two-coordinate incidences

A ridge with one apex and two singleton paths has four possible incident
facets, one for each edge of a grid square. Exactly two of these edges
cross the region if any does.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres
open Tile

variable {d : ℕ} {x y z : Cell d} {i j r : Fin d} {n k l : ℤ} {a b t : Bool}
    {c : Cell d → Prop} {F G R : Finset (V d)}

/-- Face over two singletons, with the other path edges unchanged. -/
def node (x : Cell d) (i : Fin d) (b : Bool) (j : Fin d) (a : Bool) (k : ℤ) :=
  (side x i b k).face.erase (endpt x j a)

theorem node_symm (x : Cell d) (i j : Fin d) (a b : Bool) (k : ℤ) :
    node x i b j a k = node x j a i b k := by
  rw [node, node, erase_endpt, erase_endpt, ridge, ridge, erase_right_comm]

theorem node_shift (x : Cell d) (a b : Bool) (h : i ≠ j) (k : ℤ) :
    node (shift x j a) i b j (!a) k = node x i b j a k := by
  rw [node_symm, node_symm x, node, node, erase_endpt, erase_endpt, ridge_shift,
    endpt_ne_shift _ _ _ h]

theorem node_side (hr : node x i b j a k ⊆ (side y i t k).face) (h : i ≠ j)
    (he : y j = x j) : (side y i t k).face = (side x i b k).face := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [Tile.card, Tile.card])
  have he' : endpt x j a = endpt y j a := by rw [endpt, endpt, he]
  intro u hu
  by_cases hit : u = endpt x j a
  · rw [hit, he']; exact endpoint_mem_side h.symm
  exact hr (mem_erase.mpr ⟨hit, hu⟩)

theorem node_cases (hr : node x i b j a k ⊆ (side y i t k).face) (h : i ≠ j) :
    (side y i t k).face = (side x i b k).face ∨
      (side y i t k).face = (side (shift x j a) i b k).face := by
  have hm : endpt x j (!a) ∈ (side y i t k).face :=
    hr (mem_erase.mpr ⟨by simp [endpt_inj], endpoint_mem_side h.symm⟩)
  have hc : endpt x j (!a) ∈ cube y :=
    ridge_sub _ _ _ ((mem_insert.mp hm).resolve_left (by simp [endpt, pt, ap]))
  rcases shared_position hc with e|e
  · exact .inl (node_side hr h e)
  exact .inr (node_side (by rwa [node_shift _ _ _ h]) h e)

theorem node_iff (h : i ≠ j) :
    Incident n c (node x i b j a k) F ↔ Panel n c F ∧
      (F = (side x i b k).face ∨ F = (side (shift x j a) i b k).face ∨
        F = (side x j a k).face ∨ F = (side (shift x i b) j a k).face) := by
  constructor
  · intro ht
    refine ⟨ht.1, ?_⟩
    obtain ⟨y, r, t, _, rfl⟩ := incident_ap (k := k)
      (by rw [node, erase_endpt]; exact mem_insert_self _ _) ht
    by_cases hi : r = i
    · subst r
      exact (node_cases ht.2 h).imp_right Or.inl
    by_cases hj : r = j
    · subst r
      exact .inr (.inr (node_cases (by rw [← node_symm]; exact ht.2) h.symm))
    have hr (u : Bool) : endpt x r u ∈ (side y r t k).face :=
      ht.2 (mem_erase.mpr ⟨by simp [endpt_inj, hj], endpoint_mem_side hi⟩)
    exact ((pair_in_side (hr false) (hr true)).2 rfl).elim
  rintro ⟨hp, rfl|rfl|rfl|rfl⟩ <;> refine ⟨hp, ?_⟩
  · exact erase_subset _ _
  · rw [← node_shift _ _ _ h]; exact erase_subset _ _
  · rw [node_symm]; exact erase_subset _ _
  · rw [node_symm, ← node_shift _ _ _ h.symm]; exact erase_subset _ _

theorem side_ne_other (h : i ≠ j) :
    (side x i b k).face ≠ (side y j a k).face := by
  intro he
  have hp (u : Bool) : endpt x j u ∈ (side y j a k).face := by
    rw [← he]; exact endpoint_mem_side h.symm
  exact (pair_in_side (hp false) (hp true)).2 rfl

theorem side_ne_shift (h : i ≠ j) :
    (side x i b k).face ≠ (side (shift x j a) i b k).face := by
  intro he
  have hp (u : Bool) : endpt x j u ∈ (side (shift x j a) i b k).face := by
    rw [← he]; exact endpoint_mem_side h.symm
  have := (pair_in_side (hp false) (hp true)).1
  cases a <;> simp at this

theorem no_checker (h : i ≠ j) (hx : Region n c k x)
    (hz : Region n c k (shift (shift x i b) j a)) :
    Region n c k (shift x i b) ∨ Region n c k (shift x j a) := by
  have hb : Box n (shift x i b) := by
    intro u
    by_cases he : u = j
    · subst u; rw [shift_ne _ _ h.symm]; exact hx.box j
    rw [← shift_ne (shift x i b) a he]
    exact hz.box u
  have ha : Box n (shift x j a) := by
    rw [commute x b a h] at hz
    intro u
    by_cases he : u = i
    · subst u; rw [shift_ne _ _ h]; exact hx.box i
    rw [← shift_ne (shift x j a) b he]
    exact hz.box u
  have ht := total_shift x i b
  have hu := total_shift x j a
  have hv := total_shift (shift x i b) j a
  have h₁ := hx.box.le
  have h₂ := hz.box.le
  by_cases hk : k = -1
  · simp only [Region, ite_eq_left hk]
    by_cases he : total (shift x i b) < d * (n + 1 : ℤ)
    · exact .inl (hb.block he)
    right
    apply ha.block
    cases b <;> cases a <;> simp at ht hu hv <;> omega
  simp only [Region, ite_eq_right hk] at hx hz ⊢
  have := hx.lo
  have hh := hx.hi
  have h' := hz.lo
  have hh' := hz.hi
  unfold stop at hh hh'
  by_cases he : start d k < total (shift x i b) ∧ total (shift x i b) < stop d k
  · exact .inl (active_inside hx.band hb he.1 he.2)
  right
  unfold stop at he
  have hd : 2 ≤ d := by omega
  have hp : start d k < total (shift x j a) ∧ total (shift x j a) < stop d k := by
    unfold stop
    cases b <;> cases a <;> simp at ht hu hv <;> omega
  exact active_inside hx.band ha hp.1 hp.2

end TopComb.NSWSpheres
