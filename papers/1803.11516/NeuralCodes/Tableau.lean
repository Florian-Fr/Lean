module

public import NeuralCodes.Tiling
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Computation histories as square tilings

Each row describes one configuration of a nondeterministic synchronous machine. Each
column records one depth on every stack. Horizontal constraints propagate the finite
control, choice and top symbols and identify adjacent stack cells. Vertical constraints
then check the update of each cell separately.

A computation of length `h` uses only the depths from zero through `h` of the initial
stacks. More precisely, at time `t`, agreement through depth `h - t` suffices. This permits
arbitrarily long inputs and puts no condition on the last column's right neighbor.
-/

@[expose] public section

namespace NeuralCodes.Cook

/-- A finite-stack machine with a choice of transition at each step. The alphabet is
`A`, the stacks are indexed by `K`, the states by `S` and the choices by `D`. -/
structure NMachine (A K S D : Type) where
  input : K
  symbol : Bool → A
  start : S
  accept : S → Prop
  step : S → D → (K → Option A) → S × (K → Stack.Op A)

variable {A K S D : Type}

/-- Read the stack tops in parallel and perform one operation per stack. -/
def NMachine.tick (M : NMachine A K S D) (d : D) (c : S × (K → List A)) :
    S × (K → List A) :=
  let u := M.step c.1 d (fun k => (c.2 k).head?)
  (u.1, fun k => (u.2 k).act (c.2 k))

/-- The configuration after a specified number of choices. Initially only the input
stack can be nonempty. -/
def NMachine.run [DecidableEq K] (M : NMachine A K S D) (w : List Bool) (d : ℕ → D) :
    ℕ → S × (K → List A)
  | 0 => (M.start, Stack.single M.input (w.map M.symbol))
  | t + 1 => M.tick (d t) (M.run w d t)

/-- Acceptance after exactly `h` steps for some sequence of choices. -/
def NMachine.Accepts [DecidableEq K] (M : NMachine A K S D) (w : List Bool) (h : ℕ) : Prop :=
  ∃ d : ℕ → D, M.accept (M.run w d h).1

/-- A tile records control information and three consecutive depths. At depth zero
there is no preceding depth, denoted by `left = none`. -/
structure TableauTile (A K S D : Type) where
  state : S
  choice : D
  top : K → Option A
  left : Option (K → Option A)
  cell : K → Option A
  right : K → Option A

instance [Fintype A] [Fintype K] [DecidableEq K] [Fintype S] [Fintype D] :
    Fintype (TableauTile A K S D) :=
  let C := K → Option A
  Fintype.ofEquiv (S × D × C × Option C × C × C)
    ⟨fun ⟨s, d, t, l, u, r⟩ => ⟨s, d, t, l, u, r⟩,
     fun ⟨s, d, t, l, u, r⟩ => ⟨s, d, t, l, u, r⟩, fun _ => rfl, fun _ => rfl⟩

/-- The cell read from a stack after one update. -/
def TableauTile.read (a : TableauTile A K S D) (k : K) : Stack.Op A → Option A
  | .stay => a.cell k
  | .pop => a.right k
  | .push x =>
    match a.left with
    | none => some x
    | some l => l k

/-- Local constraints for the history of a machine. In the initial row, the input bit
at depth `j` is read from the site data. The final row must have an accepting state. -/
def tableau [DecidableEq K] (M : NMachine A K S D) : System (TableauTile A K S D) where
  site first last head _ b a :=
    (first = true → a.state = M.start ∧
      ∀ k, a.cell k = if k = M.input then b.map M.symbol else none) ∧
    (last = true → M.accept a.state) ∧
    (head = true → a.left = none ∧ a.top = a.cell)
  horiz a b :=
    b.state = a.state ∧ b.choice = a.choice ∧ b.top = a.top ∧
    b.left = some a.cell ∧ a.right = b.cell
  vert a b :=
    let u := M.step a.state a.choice a.top
    b.state = u.1 ∧ ∀ k, b.cell k = a.read k (u.2 k)

private def atDepth (c : S × (K → List A)) (d : D) (j : ℕ) : TableauTile A K S D where
  state := c.1
  choice := d
  top := fun k => (c.2 k).head?
  left := match j with
    | 0 => none
    | i + 1 => some (fun k => (c.2 k)[i]?)
  cell := fun k => (c.2 k)[j]?
  right := fun k => (c.2 k)[j+1]?

private theorem read_atDepth (c : S × (K → List A)) (d : D) (j : ℕ)
    (k : K) (op : Stack.Op A) : (atDepth c d j).read k op = (op.act (c.2 k))[j]? := by
  cases op with
  | stay => rfl
  | pop => exact List.getElem?_tail.symm
  | push x => cases j <;> rfl

variable [DecidableEq K] (M : NMachine A K S D) (w : List Bool) (h : ℕ)

private theorem init_cell (d : ℕ → D) (j : ℕ) (k : K) :
    ((M.run w d 0).2 k)[j]? =
      if k = M.input then w[j]?.map M.symbol else none := by
  by_cases hk : k = M.input <;> simp [NMachine.run, Stack.single, hk]

/-- A run fills a square by reading three depths of the stacks at each step. -/
theorem tiles_of_accepts (ha : M.Accepts w h) : Tiles (tableau M) w h := by
  obtain ⟨d, hd⟩ := ha
  refine ⟨fun i j => atDepth (M.run w d i.val) (d i.val) j.val, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨fun hi => ?_, fun hi => ?_, fun hj => ?_⟩
    · dsimp only
      rw [of_decide_eq_true hi]
      exact ⟨rfl, init_cell M w d j.val⟩
    · dsimp only
      rw [of_decide_eq_true hi]
      exact hd
    · dsimp only
      rw [of_decide_eq_true hj]
      exact ⟨rfl, funext fun _ => List.head?_eq_getElem?⟩
  · exact fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact fun i j => ⟨rfl, fun k =>
    (read_atDepth (M.run w d i.val) (d i.val) j.val k _).symm⟩

omit [DecidableEq K] in
private theorem tile_ext {a b : TableauTile A K S D} (hs : a.state = b.state)
    (hd : a.choice = b.choice) (ht : a.top = b.top) (hl : a.left = b.left)
    (hc : a.cell = b.cell) (hr : a.right = b.right) : a = b := by
  cases a
  cases b
  rw [TableauTile.mk.injEq]
  exact ⟨hs, hd, ht, hl, hc, hr⟩

private theorem exact_tile (r : Fin (h + 1) → TableauTile A K S D) (c : S × (K → List A))
    (d : D) (s : (r 0).state = c.1) (hd : (r 0).choice = d)
    (h0 : (r 0).left = none ∧ (r 0).top = (r 0).cell)
    (hh : ∀ i : Fin h, (tableau M).horiz (r i.castSucc) (r i.succ))
    (j : Fin (h + 1)) (hj : j.val < h)
    (hc : ∀ i : Fin (h + 1), i.val ≤ j.val + 1 → (r i).cell = fun k => (c.2 k)[i.val]?) :
    r j = atDepth c d j.val := by
  have hall (i : Fin (h + 1)) :
      (r i).state = c.1 ∧ (r i).choice = d ∧ (r i).top = fun k => (c.2 k).head? := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨s, hd, h0.2.trans ((hc 0 (by simp)).trans ?_)⟩
      exact funext fun _ => List.head?_eq_getElem?.symm
    | succ i ih =>
      obtain ⟨hs, hd', ht, -, -⟩ := hh i
      exact ⟨hs.trans ih.1, hd'.trans ih.2.1, ht.trans ih.2.2⟩
  obtain ⟨hs, hd', ht⟩ := hall j
  refine tile_ext hs hd' ht ?_ (hc j (by omega)) ?_
  · cases j using Fin.cases with
    | zero => exact h0.1
    | succ j =>
      exact (hh j).2.2.2.1.trans (congrArg some (hc j.castSucc (by simp; omega)))
  · let i : Fin h := ⟨j.val, hj⟩
    exact (hh i).2.2.2.2.trans (hc i.succ le_rfl)

/-- In a tiling, read one choice per row. At time `t` only the symbols at depths
`j` with `t + j ≤ h` are needed to recover the run and check acceptance. -/
theorem accepts_of_tiles (ha : Tiles (tableau M) w h) : M.Accepts w h := by
  obtain ⟨c, site, hor, vert⟩ := ha
  let d : ℕ → D := fun t => (c ⟨min t h, Nat.lt_succ_of_le (min_le_right _ _)⟩ 0).choice
  have hd (i : Fin (h + 1)) : (c i 0).choice = d i.val := by
    simp only [d, min_eq_left (Nat.le_of_lt_succ i.isLt), Fin.eta]
  have agree (i : Fin (h + 1)) :
      (c i 0).state = (M.run w d i.val).1 ∧
      ∀ j : Fin (h + 1), i.val + j.val ≤ h →
        (c i j).cell = fun k => ((M.run w d i.val).2 k)[j.val]? := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨((site 0 0).1 rfl).1, fun j _ => funext fun k => ?_⟩
      exact (((site 0 j).1 rfl).2 k).trans (init_cell M w d j.val k).symm
    | succ i ih =>
      have ht (j : Fin (h + 1)) (hj : i.val + j.val < h) :
          c i.castSucc j = atDepth (M.run w d i.val) (d i.val) j.val := by
        refine exact_tile M h (c i.castSucc) _ _ ih.1 (hd i.castSucc)
          ((site i.castSucc 0).2.2 rfl) (hor i.castSucc) j (by omega) ?_
        exact fun k hk => ih.2 k (by simp only [Fin.val_castSucc]; omega)
      constructor
      · have he := (vert i 0).1
        rw [ht 0 (by simp)] at he
        exact he
      · intro j hj
        funext k
        have he := (vert i j).2 k
        rw [ht j (by rw [Fin.val_succ] at hj; omega), read_atDepth] at he
        exact he
  refine ⟨d, ?_⟩
  have hl := (site (Fin.last h) 0).2.1 (by simp)
  rw [(agree (Fin.last h)).1] at hl
  exact hl

/-- A square with `h+1` rows and columns tiles exactly when a length-`h`
computation accepts the input. -/
theorem tableau_iff : Tiles (tableau M) w h ↔ M.Accepts w h :=
  ⟨accepts_of_tiles M w h, tiles_of_accepts M w h⟩

end NeuralCodes.Cook
