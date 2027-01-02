import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
# Seven-point stressed supports: the finite search (definitions)

Combinatorial half of Proposition `prop:seven`. Triangles of `Fin 7` are encoded by `7`-bit
codes (`dec c` is the vertex set of the code `c`), and sets of triangles by masks over codes
(bit `c` of `I` is set if the triangle with code `c` belongs to `I`).

The search `search` enumerates the closed pseudomanifolds of triangles on `Fin 7` with vertex
degrees at most five, starting from a partial state `(I, X)` (`I`: triangles known to be
present, `X`: triangles known to be absent). It branches on the completions of an edge that lies
in exactly one triangle of `I`, and at a node without such an edge it tests the current set
(`leafOK`: if every vertex has a triangle that avoids it and whose three neighbours avoid it,
then the set is the octahedron stacked on one face, with the labels of the manuscript's
Table `tab:stackedoct`) and then branches on one further triangle.

`starSearch` completes the star of the vertex `0` from the triangle `{0,1,2}` and then relabels
(`canonOK`) so that the link of `0` becomes the cycle `1, 2, …, D`; `rootOK` relabels any
triangle to `{0,1,2}`. The soundness of all three is proved in `RipsSevenSound`, and the
kernel runs are in `RipsSevenCheck`.
-/

namespace SphericalRips.SevenComb

open Finset

/-! ## Codes and tables -/

/-- The vertex set of a `7`-bit code. -/
def dec (c : ℕ) : Finset (Fin 7) := univ.filter (fun v => c.testBit v)

theorem mem_dec {c : ℕ} {v : Fin 7} : v ∈ dec c ↔ c.testBit v = true := by simp [dec]

/-- The code of the triangle `{a, b, c}`. -/
def tc (a b c : ℕ) : ℕ := 2 ^ a ||| 2 ^ b ||| 2 ^ c

/-- The triangle obtained from the triangle `c` by replacing its vertex `j` by `x`. -/
def nb (c j x : ℕ) : ℕ := c ^^^ 2 ^ j ||| 2 ^ x

def verts : List ℕ := [0, 1, 2, 3, 4, 5, 6]

/-- The `35` triangles of `Fin 7`. -/
def allTris : List ℕ :=
  [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73,
   74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112]
def edgeTab : List (ℕ × ℕ × List ℕ) :=
  [(0, 1, [7, 11, 19, 35, 67]), (0, 2, [7, 13, 21, 37, 69]), (0, 3, [11, 13, 25, 41, 73]),
   (0, 4, [19, 21, 25, 49, 81]), (0, 5, [35, 37, 41, 49, 97]), (0, 6, [67, 69, 73, 81, 97]),
   (1, 2, [7, 14, 22, 38, 70]), (1, 3, [11, 14, 26, 42, 74]), (1, 4, [19, 22, 26, 50, 82]),
   (1, 5, [35, 38, 42, 50, 98]), (1, 6, [67, 70, 74, 82, 98]), (2, 3, [13, 14, 28, 44, 76]),
   (2, 4, [21, 22, 28, 52, 84]), (2, 5, [37, 38, 44, 52, 100]), (2, 6, [69, 70, 76, 84, 100]),
   (3, 4, [25, 26, 28, 56, 88]), (3, 5, [41, 42, 44, 56, 104]), (3, 6, [73, 74, 76, 88, 104]),
   (4, 5, [49, 50, 52, 56, 112]), (4, 6, [81, 82, 84, 88, 112]), (5, 6, [97, 98, 100, 104, 112])]
def vertTab : List (ℕ × List ℕ) :=
  [(0, [7, 11, 13, 19, 21, 25, 35, 37, 41, 49, 67, 69, 73, 81, 97]),
   (1, [7, 11, 14, 19, 22, 26, 35, 38, 42, 50, 67, 70, 74, 82, 98]),
   (2, [7, 13, 14, 21, 22, 28, 37, 38, 44, 52, 69, 70, 76, 84, 100]),
   (3, [11, 13, 14, 25, 26, 28, 41, 42, 44, 56, 73, 74, 76, 88, 104]),
   (4, [19, 21, 22, 25, 26, 28, 49, 50, 52, 56, 81, 82, 84, 88, 112]),
   (5, [35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 97, 98, 100, 104, 112]),
   (6, [67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112])]

/-! ## Masks -/

/-- Set the bits `g j` for the `j ∈ l` with `p j`. -/
def orFold (p : ℕ → Bool) (g : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | j :: l, a => orFold p g l (if p j then a ||| 2 ^ g j else a)

def addBits (X : ℕ) (l : List ℕ) : ℕ := orFold (fun _ => true) id l X

def cnt (I : ℕ) (l : List ℕ) : ℕ := l.countP (fun c => I.testBit c)

/-- Some edge lies in three triangles of `I`, or some vertex in six. -/
def bad (I : ℕ) : Bool :=
  edgeTab.any (fun e => 3 ≤ cnt I e.2.2) || vertTab.any (fun e => 6 ≤ cnt I e.2)

/-- Exclude the triangles through edges that already lie in two triangles of `I`. -/
def closeX (I X : ℕ) : ℕ :=
  edgeTab.foldl (fun acc e =>
    if cnt I e.2.2 = 2 then addBits acc (e.2.2.filter (fun c => !I.testBit c)) else acc) X

/-! ## The test at a node -/

def nbrs (c x : ℕ) : List ℕ := (verts.filter (fun j => c.testBit j)).map (fun j => nb c j x)

/-- The triangle `c` of `I` avoids `x`, and so do its three neighbours. -/
def inA (I x c : ℕ) : Bool :=
  I.testBit c && !c.testBit x && (nbrs c x).all (fun d => !I.testBit d)

def hasA (I x : ℕ) : Bool := allTris.any (inA I x)

def adj (I x y : ℕ) : Bool := allTris.any (fun c => I.testBit c && c.testBit x && c.testBit y)

def deg (I x : ℕ) : ℕ := allTris.countP (fun c => I.testBit c && c.testBit x)

/-- Labels `z, u₁, u₂, u₃, v₁, v₂, v₃` (as in `StackIdx`). -/
structure Lab where
  z : ℕ
  u : Fin 3 → ℕ
  v : Fin 3 → ℕ

def Lab.f (L : Lab) : Fin 3 ⊕ (Fin 3 ⊕ Unit) → ℕ := Sum.elim L.u (Sum.elim L.v fun _ => L.z)

/-- Candidate labels: `z` of degree three, `vᵢ` its neighbours, `uᵢ` not adjacent to `vᵢ`. -/
def lab (I : ℕ) : Lab :=
  let z := (verts.find? (fun x => deg I x == 3)).getD 0
  let vs := verts.filter (fun y => y != z && adj I z y)
  let us := verts.filter (fun y => y != z && !adj I z y)
  ⟨z, fun i => (us.find? (fun u => !adj I (vs.getD i 0) u)).getD 0, fun i => vs.getD i 0⟩

/-- The tight pairs of the stack forced at `x` by a triangle `c` avoiding `x`
(Table `tab:stackedoct`). -/
def GoodAt (L : Lab) (x c : ℕ) : Prop :=
  (∀ i k : Fin 3, i ≠ k → x = L.u i → c.testBit (L.u k) = false) ∧
    (∀ i k : Fin 3, i ≠ k → x = L.v i → c.testBit (L.u k) = false ∧ c.testBit L.z = false)

instance (L : Lab) (x c : ℕ) : Decidable (GoodAt L x c) := by unfold GoodAt; infer_instance

def labOK (I : ℕ) (L : Lab) : Bool :=
  decide (∀ p q, L.f p = L.f q → p = q) && decide (∀ p, L.f p < 7) &&
    verts.all (fun x => allTris.all (fun c => !inA I x c || decide (GoodAt L x c)))

def leafOK (I : ℕ) : Bool := !(verts.all (hasA I)) || labOK I (lab I)

/-! ## The searches -/

def rest (I X : ℕ) : List ℕ := allTris.filter (fun c => !I.testBit c && !X.testBit c)

/-- Branch on the first present triangle of a list, excluding the earlier ones. -/
def leafBr (F : ℕ → ℕ → Bool) (I : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | X, c :: cs => F (I ||| 2 ^ c) X && leafBr F I (X ||| 2 ^ c) cs

/-- One node: prune, or branch on the completions of a selected open edge, or call `leaf`. -/
def step (sel : ℕ × ℕ × List ℕ → Bool) (leaf : ℕ → ℕ → Bool) (F : ℕ → ℕ → Bool)
    (I X : ℕ) : Bool :=
  bad I || match edgeTab.find? (fun e => cnt I e.2.2 == 1 && sel e) with
    | some e =>
      (e.2.2.filter (fun c => !I.testBit c && !X.testBit c)).all (fun c =>
        F (I ||| 2 ^ c) (addBits X ((e.2.2.filter (fun d => !I.testBit d)).erase c)))
    | none => leaf I X

def search : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, I, X =>
    step (fun _ => true) (fun I X => leafOK I && leafBr (search f) I X (rest I X)) (search f) I X

/-! ## Relabelling -/

/-- The image of the code `c` under the relabelling `j ↦ s[j]`. -/
def permCode (s : List ℕ) (c : ℕ) : ℕ := orFold (fun j => c.testBit j) (fun j => s.getD j 0) verts 0

def permMask (s : List ℕ) (M : ℕ) : ℕ := orFold (fun c => M.testBit c) (permCode s) allTris 0

def validPerm (s : List ℕ) : Bool := s.length == 7 && s.all (· < 7) && s.Nodup

/-- The stars of `0` with link `1, 2, …, D`, and the other triangles through `0` meeting it. -/
def star (D : ℕ) : ℕ := match D with
  | 3 => 10368 | 4 => 34087040 | _ => 562984346722432

def starX (D : ℕ) : ℕ := match D with
  | 3 => 10182602731058530615296 | 4 => 2428034242523266799372288
  | _ => 158458753062770635469574637568

/-- The next vertex after `cur` on the link of `0`. -/
def nextL (I prev cur : ℕ) : ℕ :=
  (verts.find? (fun k =>
    k != 0 && k != prev && k != cur && I.testBit (1 ||| 2 ^ cur ||| 2 ^ k))).getD 0

def walk (I : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, prev, cur => if cur == 1 then [] else cur :: walk I f cur (nextL I prev cur)

def relab (ws : List ℕ) : List ℕ :=
  let others := verts.filter (fun j => j != 0 && !ws.contains j)
  verts.map (fun j => if j == 0 then 0 else
    match ws.idxOf? j with
    | some i => i + 1
    | none => ws.length + 1 + others.idxOf j)

/-- Relabel so that the link of `0` becomes `1, 2, …, D`, and compare with `star D`. -/
def canonOK (I X : ℕ) : Bool :=
  let s := relab (1 :: walk I 6 1 2)
  validPerm s && [3, 4, 5].any (fun D =>
    permMask s I == star D && (starX D &&& permMask s (closeX I X)) == starX D)

def starSearch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, I, X => step (fun e => e.1 == 0) canonOK (starSearch f) I X

/-- A relabelling taking the triangle `c` to `{0, 1, 2}`. -/
def triRel (c : ℕ) : List ℕ :=
  let ins := verts.filter (fun j => c.testBit j)
  let outs := verts.filter (fun j => !c.testBit j)
  verts.map (fun j => if c.testBit j then ins.idxOf j else 3 + outs.idxOf j)

def rootOK : Bool :=
  allTris.all (fun c => validPerm (triRel c) && permMask (triRel c) (2 ^ c) == 2 ^ 7)

/-! ## Facts about the tables (kernel computations) -/

theorem allTris_lt : ∀ c ∈ allTris, c < 2 ^ 7 := by decide

theorem edgeTab_spec : ∀ e ∈ edgeTab, e.1 < 7 ∧ e.2.1 < 7 ∧ e.1 ≠ e.2.1 ∧ e.2.2.Nodup ∧
    (∀ c ∈ e.2.2, c ∈ allTris ∧ c.testBit e.1 = true ∧ c.testBit e.2.1 = true) ∧
    ∀ c ∈ allTris, c.testBit e.1 = true → c.testBit e.2.1 = true → c ∈ e.2.2 := by
  decide +kernel

theorem vertTab_spec : ∀ e ∈ vertTab, e.1 < 7 ∧ e.2.Nodup ∧
    ∀ c ∈ e.2, c ∈ allTris ∧ c.testBit e.1 = true := by
  decide +kernel

theorem tc_mem : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → tc a b c ∈ allTris := by
  decide +kernel

theorem nb_mem : ∀ c ∈ allTris, ∀ j x : Fin 7, c.testBit j = true → c.testBit x = false →
    nb c j x ∈ allTris := by
  decide +kernel

theorem allTris_card : ∀ c ∈ allTris, (dec c).card = 3 := by decide +kernel

theorem verts_mem : ∀ v : Fin 7, (v : ℕ) ∈ verts := by decide

end SphericalRips.SevenComb
