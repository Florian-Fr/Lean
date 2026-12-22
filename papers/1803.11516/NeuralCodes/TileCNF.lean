module

public import NeuralCodes.Tiling

/-!
# Local three-literal constraints for a square tiling

A cell has a bit for each tile and one extra bit for each boundary between successive
positions in a list of all tiles, including the two outer boundaries. The boundary bits
start true and end false. A drop from true to false forces selection of an allowed tile.
The clauses on neighboring cells forbid incompatible pairs of selected tiles. It is then
enough to choose any one allowed selected tile at each cell.
-/

@[expose] public section

noncomputable section

namespace NeuralCodes.Cook

open Classical

/-- The local variables at a cell are tile selections and boundary bits. -/
abbrev Tag (T : Type) [Fintype T] := T ⊕ Fin (Fintype.card T + 1)

variable {V T : Type}

def triple (a b c : V × Bool) : Clause V :=
  fun k => if k = 0 then a else if k = 1 then b else c

private theorem holds_triple (x : V → Bool) (a b c : V × Bool) :
    Holds x (triple a b c) ↔ x a.1 = a.2 ∨ x b.1 = b.2 ∨ x c.1 = c.2 := by
  constructor
  · rintro ⟨k, hk⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact .inl hk
    · exact .inr (.inl hk)
    · exact .inr (.inr hk)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

variable [Fintype T]

/-- A successive pair of boundary bits can drop only at an allowed selected tile. -/
def dropClause (ok : T → Prop) (i : Fin (Fintype.card T)) : Clause (Tag T) :=
  let t := (Fintype.equivFin T).symm i
  triple (.inr i.castSucc, false) (.inr i.succ, true)
    (if ok t then (.inl t, true) else (.inr i.succ, true))

/-- Site constraints translated into clauses, including the initial and terminal bits. -/
def siteCNF (R : System T) (a b c d : Bool) (bit : Option Bool) :
    List (Clause (Tag T)) :=
  (fun _ => (.inr 0, true)) :: (fun _ => (.inr (Fin.last _), false)) ::
    Finset.univ.toList.map (dropClause (R.site a b c d bit))

/-- A clause forbidding a joint choice on adjacent sites. The Boolean in the tag
distinguishes the two endpoints. -/
def forbidPair (t : T × T) : Clause (Bool × Tag T) :=
  triple ((false, .inl t.1), false) ((true, .inl t.2), false) ((true, .inl t.2), false)

/-- Clauses for all incompatible pairs. -/
def pairCNF (r : T → T → Prop) : List (Clause (Bool × Tag T)) :=
  ((Finset.univ : Finset (T × T)).filter (fun t => ¬r t.1 t.2)).toList.map forbidPair

private theorem holds_drop (x : Tag T → Bool) (ok : T → Prop) (i : Fin (Fintype.card T)) :
    Holds x (dropClause ok i) ↔
      (x (.inr i.castSucc) = true → x (.inr i.succ) = false →
        ok ((Fintype.equivFin T).symm i) ∧ x (.inl ((Fintype.equivFin T).symm i)) = true) := by
  simp only [dropClause, holds_triple]
  split <;> cases h : x (.inr i.castSucc) <;> cases h' : x (.inr i.succ) <;> simp_all

private theorem holds_site (x : Tag T → Bool) (R : System T) (a b c d : Bool)
    (bit : Option Bool) :
    (∀ C ∈ siteCNF R a b c d bit, Holds x C) ↔
    x (.inr 0) = true ∧ x (.inr (Fin.last _)) = false ∧
      ∀ i : Fin (Fintype.card T), x (.inr i.castSucc) = true → x (.inr i.succ) = false →
        R.site a b c d bit ((Fintype.equivFin T).symm i) ∧
          x (.inl ((Fintype.equivFin T).symm i)) = true := by
  have hu (v : Tag T × Bool) : Holds x (fun _ => v) ↔ x v.1 = v.2 :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  simp [siteCNF, holds_drop, hu]

/-- A satisfying assignment selects an allowed tile at every cell. -/
theorem tile_of_site {R : System T} {a b c d : Bool} {bit : Option Bool} {x : Tag T → Bool}
    (h : ∀ C ∈ siteCNF R a b c d bit, Holds x C) :
    ∃ t, R.site a b c d bit t ∧ x (.inl t) = true := by
  obtain ⟨h₀, h₁, hd⟩ := (holds_site x R a b c d bit).mp h
  by_contra hn
  have hall (i : Fin (Fintype.card T + 1)) : x (.inr i) = true := by
    induction i using Fin.induction with
    | zero => exact h₀
    | succ i hi =>
      cases hs : x (.inr i.succ) with
      | false => exact (hn ⟨_, hd i hi hs⟩).elim
      | true => rfl
  exact Bool.noConfusion (h₁.symm.trans (hall _))

/-- Select one tile and put the unique drop at its index. -/
def chooseTile (t : T) : Tag T → Bool
  | .inl u => decide (u = t)
  | .inr i => decide (i.val ≤ (Fintype.equivFin T t).val)

theorem site_of_tile {R : System T} {a b c d : Bool} {bit : Option Bool} {t : T}
    (ht : R.site a b c d bit t) :
    ∀ C ∈ siteCNF R a b c d bit, Holds (chooseTile t) C := by
  apply (holds_site _ _ _ _ _ _ _).mpr
  refine ⟨by simp [chooseTile], ?_, ?_⟩
  · simp [chooseTile]
  intro i hi hs
  simp [chooseTile] at hi hs
  have he : i = Fintype.equivFin T t := Fin.ext (by omega)
  simpa [chooseTile, he] using ht

theorem holds_pair (x y : Tag T → Bool) (r : T → T → Prop) :
    (∀ C ∈ pairCNF r, Holds (fun p => if p.1 then y p.2 else x p.2) C) ↔
      ∀ t u, x (.inl t) = true → y (.inl u) = true → r t u := by
  constructor
  · intro h t u ht hu
    by_contra hn
    have hc := h (forbidPair (t, u)) (List.mem_map.mpr ⟨(t, u), by simp [hn], rfl⟩)
    simp [forbidPair, holds_triple, ht, hu] at hc
  · intro h C hc
    obtain ⟨⟨t, u⟩, hn, rfl⟩ := List.mem_map.mp hc
    simp at hn
    simp [forbidPair, holds_triple]
    cases ht : x (.inl t) <;> cases hu : y (.inl u) <;> simp
    exact hn (h _ _ ht hu)

private theorem chosen_pair {r : T → T → Prop} {t u : T} (h : r t u) :
    ∀ C ∈ pairCNF r, Holds
      (fun p => if p.1 then chooseTile u p.2 else chooseTile t p.2) C := by
  apply (holds_pair _ _ _).mpr
  simpa [chooseTile] using h

/-- A tiling exists exactly when the local templates have a common satisfying assignment. -/
theorem tiles_iff_cnf (R : System T) (w : List Bool) (h : ℕ) :
    Tiles R w h ↔ ∃ x : Fin (h + 1) → Fin (h + 1) → Tag T → Bool,
      (∀ i j, ∀ C ∈ siteCNF R (decide (i.val = 0)) (decide (i.val = h)) (decide (j.val = 0))
        (decide (j.val = h)) w[j.val]?, Holds (x i j) C) ∧
      (∀ i (j : Fin h), ∀ C ∈ pairCNF R.horiz,
        Holds (fun p => if p.1 then x i j.succ p.2 else x i j.castSucc p.2) C) ∧
      (∀ (i : Fin h) j, ∀ C ∈ pairCNF R.vert,
        Holds (fun p => if p.1 then x i.succ j p.2 else x i.castSucc j p.2) C) := by
  constructor
  · rintro ⟨c, hs, hh, hv⟩
    exact ⟨fun i j => chooseTile (c i j), fun i j => site_of_tile (hs i j),
      fun i j => chosen_pair (hh i j), fun i j => chosen_pair (hv i j)⟩
  · rintro ⟨x, hs, hh, hv⟩
    choose c hc hx using fun i j => tile_of_site (hs i j)
    exact ⟨c, hc, fun i j => (holds_pair _ _ _).mp (hh i j) _ _ (hx _ _) (hx _ _),
      fun i j => (holds_pair _ _ _).mp (hv i j) _ _ (hx _ _) (hx _ _)⟩

end NeuralCodes.Cook
