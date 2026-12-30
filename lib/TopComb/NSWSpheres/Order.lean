module

public import TopComb.NSWSpheres.Potential
public import TopComb.NSWSpheres.Tiles
public import Mathlib.Order.PiLex

/-!
# Sweeping the paths

Read edge numbers from the first coordinate until reaching a singleton.
At each axis the first edge comes first, followed by the first outside wall.
Between successive edges come the exiting and entering walls, in this order.
The last outside wall comes last.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

/-- Order along one coordinate, with the edges at multiples of four. -/
def place (u : ℤ) (b : Bool) := if b then (if u = 0 then 1 else 4*u - 1) else 4*u + 2

/-- At an outside wall, use the potential. At inner walls, take larger sums first. -/
def cost (n : ℤ) (x : Cell d) (i : Fin d) (b : Bool) (k : ℤ) :=
  if (if b then x i = 0 else x i = n) then potential k x else -total x

/-- Lexicographic key for an arbitrary number of paths. -/
abbrev Key (d : ℕ) := Lex (Lex (Fin d → ℤ) × ℤ)

namespace Tile

/-- No singleton among the axes strictly before `i`. -/
def Ready (F : Tile d) (i : Fin d) : Prop := match F.tag with
  | none => True
  | some (j, _, _) => i ≤ j

/-- The priority in case of a common initial segment. -/
def code (F : Tile d) (i : Fin d) : ℤ := match F.tag with
  | none => 4 * F.x i
  | some (j, b, _) => if i < j then 4 * F.x i else if i = j then place (F.x i) b else 0

/-- Secondary priority of the tile. -/
def priority (n : ℤ) (F : Tile d) : ℤ := match F.tag with
  | none => 0
  | some (i, b, k) => cost n F.x i b k

/-- Priority used in the shelling. -/
def key (n : ℤ) (F : Tile d) : Key d := toLex (toLex F.code, priority n F)

@[simp] theorem plain_ready : (plain x).Ready i := trivial

@[simp] theorem side_ready : (side x j b k).Ready i ↔ i ≤ j := Iff.rfl

@[simp] theorem plain_code : (plain x).code i = 4 * x i := rfl

@[simp] theorem side_code :
    (side x j b k).code i = if i < j then 4 * x i else if i = j then place (x i) b else 0 := rfl

theorem code_here : (side x i b k).code i = place (x i) b := by simp

theorem Ready.pre (h : F.Ready i) (hji : j < i) : F.code j = 4 * F.x j := by
  rcases F with ⟨x, _ | ⟨u, b, k⟩⟩
  · exact plain_code
  have := hji.trans_le (side_ready.mp h)
  exact (side_code (b := b) (k := k) (x := x) (i := j) (j := u)).trans (ite_eq_left this)

theorem earlier (hg : G.Ready i) (hf : F.Ready i)
    (he : ∀ j < i, G.x j = F.x j) (hc : G.code i < F.code i) :
    G.key n < F.key n := by
  apply Prod.Lex.lt_iff.mpr
  refine Or.inl (show toLex G.code < toLex F.code from ?_)
  exact ⟨i, fun j hj => by
    change G.code j = F.code j
    rw [hg.pre hj, hf.pre hj, he _ hj], hc⟩

theorem side_earlier (he : ∀ j ≤ i, y j = x j)
    (hc : cost n y i b l < cost n x i b k) :
    (side y i b l).key n < (side x i b k).key n := by
  apply Prod.Lex.lt_iff.mpr
  refine Or.inr ⟨congrArg toLex (show (side y i b l).code = (side x i b k).code from ?_), hc⟩
  funext j
  by_cases hj : j ≤ i
  · simp only [side_code, he j hj]
  simp [ne_of_gt (not_le.mp hj), not_lt_of_ge (not_le.mp hj).le]

theorem Ready.cases (h : F.Ready i) :
    F.code i = 4 * F.x i ∨ ∃ b k, F = side F.x i b k := by
  rcases F with ⟨x, _ | ⟨u, b, k⟩⟩
  · exact .inl plain_code
  rcases (side_ready.mp h).eq_or_lt with he | he
  · subst u; exact .inr ⟨b, k, rfl⟩
  exact .inl ((side_code (b := b) (k := k) (x := x) (i := i) (j := u)).trans (ite_eq_left he))

theorem Ready.code_bounds (h : F.Ready i) :
    4 * F.x i - 1 ≤ F.code i ∧ F.code i ≤ 4 * F.x i + 2 := by
  rcases h.cases with he | ⟨b, k, he⟩
  · omega
  have hh : F.code i = place (F.x i) b := (congrArg (fun F => code F i) he).trans code_here
  rw [hh]; unfold place; split_ifs <;> omega

/-- The first place where the two sweeps separate. -/
structure Meet (n : ℤ) (G F : Tile d) (i : Fin d) : Prop where
  /-- The earlier tile reaches this coordinate. -/
  early : G.Ready i
  /-- The current tile reaches this coordinate. -/
  late : F.Ready i
  /-- Coincidence of the preceding edges. -/
  prefixEq : ∀ j < i, G.x j = F.x j
  /-- The local code cannot increase. -/
  le : G.code i ≤ F.code i
  /-- Order of the two keys. -/
  first : G.key n ≤ F.key n
  /-- Tie breaking within an edge is unnecessary. -/
  diff : G.code i < F.code i ∨ ∃ x b k, F = side x i b k

theorem meet_of_ne (he : G ≠ F) (hl : G.key n ≤ F.key n) : ∃ i, Meet n G F i := by
  classical
  let W (T : Tile d) (u : Fin d) := ∃ x b k, T = side x u b k
  let P (u : Fin d) := G.x u ≠ F.x u ∨ W F u ∨ W G u
  have hex : (univ.filter P).Nonempty := by
    by_contra h
    have hn (i) : ¬ P i := fun hi => h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have eq : G.x = F.x := funext fun i => Classical.byContradiction fun e => hn i (.inl e)
    rcases F with ⟨x, _ | ⟨a, b, k⟩⟩
    · rcases G with ⟨y, _ | ⟨i, u, l⟩⟩
      · exact he (congrArg plain eq)
      exact hn i (.inr (.inr ⟨_, _, _, rfl⟩))
    exact hn a (.inr (.inl ⟨_, _, _, rfl⟩))
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ id hex
  have hm (j) (hj : j < i) : ¬ P j := fun e =>
    (hmin _ (mem_filter.mpr ⟨mem_univ _, e⟩)).not_gt hj
  have hp : ∀ j < i, G.x j = F.x j := fun j hj =>
    Classical.byContradiction fun h => hm j hj (.inl h)
  have hF : F.Ready i := by
    rcases F with ⟨x, _ | ⟨j, b, k⟩⟩
    · exact trivial
    exact side_ready.mpr (le_of_not_gt fun h => hm j h (.inr (.inl ⟨_, _, _, rfl⟩)))
  have hG : G.Ready i := by
    rcases G with ⟨x, _ | ⟨j, b, k⟩⟩
    · exact trivial
    exact side_ready.mpr (le_of_not_gt fun h => hm j h (.inr (.inr ⟨_, _, _, rfl⟩)))
  have hc := le_of_not_gt fun h => hl.not_gt
    (earlier hF hG (fun j hj => (hp j hj).symm) h)
  refine ⟨i, hG, hF, hp, hc, hl, ?_⟩
  rcases hc.lt_or_eq with lt | eq
  · exact .inl lt
  right
  rcases hF.cases with hf | ⟨b, k, hf⟩
  · rw [hf] at eq
    rcases hG.cases with hg | ⟨b, k, hg⟩
    · rcases (mem_filter.mp hi).2 with hn | hw | ⟨y, b, k, rfl⟩
      · exact (hn (by omega)).elim
      · exact hw
      rw [code_here, side_x] at hg
      unfold place at hg; split_ifs at hg <;> omega
    have hgc : G.code i = place (G.x i) b :=
      (congrArg (fun t => code t i) hg).trans code_here
    unfold place at hgc; split_ifs at hgc <;> omega
  exact ⟨_, b, k, hf⟩

end Tile
end TopComb.NSWSpheres
