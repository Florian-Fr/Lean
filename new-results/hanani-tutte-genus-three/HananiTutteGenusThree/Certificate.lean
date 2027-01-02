import Std

/-!
# Finite certificates for the gadget of the genus-three counterexample

This file proves the exact cycle-space and rotation calculations in the proofs of Lemmas 5 and 6
of the manuscript. It is a finite/combinatorial certificate only. It does not assert the geometric
parity-realization lemma or the absolute graph embedding/drawing theorem.
-/
set_option maxRecDepth 1500
set_option maxHeartbeats 1000000

namespace HananiTutteGenusThree.Certificate

def get (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0
def inBits (mask i : Nat) : Bool := mask.testBit i

def checkAll (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p
theorem checkAll_sound {n : Nat} {p : Nat → Bool} (h : checkAll n p = true)
    {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

def cotree : List Nat := [1, 3, 5, 6, 7, 9, 10, 11]
def tree : List Nat := [0, 2, 4, 8]
def cycleMasks : List Nat := [3, 12, 48, 85, 149, 768, 1285, 2309]

/-- Edges a_i, b_i, c_i, d_i are 4*i, ..., 4*i+3. U_i=i, P=3, Q=4. -/
def eStart (e : Nat) : Nat := e / 4
def eEnd (e : Nat) : Nat := if e % 4 < 2 then 3 else 4

def incident (v e : Nat) : Bool := (v == eStart e) || (v == eEnd e)
def cycleAt (x v : Nat) : Bool :=
  (List.range 12).foldl (fun a e => a.xor (inBits x e && incident v e)) false

def isCycle (x : Nat) : Bool := checkAll 5 (fun v => !(cycleAt x v))
def fromCoefficients (c : Nat) : Nat :=
  (List.range 8).foldl
    (fun a j => if inBits c j then a.xor (get cycleMasks j) else a) 0
def toCoefficients (x : Nat) : Nat :=
  (List.range 8).foldl
    (fun a j => if inBits x (get cotree j) then a + 2 ^ j else a) 0

theorem cycleMasks_checked : checkAll 8 (fun j => isCycle (get cycleMasks j)) = true := by decide
theorem cotreeCoordinates_checked :
    checkAll 8 (fun i => checkAll 8 (fun j =>
      inBits (get cycleMasks i) (get cotree j) == (i == j))) = true := by decide

/-- The only mod-2 cycle supported on the four tree edges is zero. -/
def treeMask (c : Nat) : Nat :=
  (List.range 4).foldl (fun a j => if inBits c j then a + 2^(get tree j) else a) 0
theorem treeKernel_checked :
    checkAll 16 (fun c => !(isCycle (treeMask c)) || (c == 0)) = true := by decide

def chordOrder : List Nat := [18,20,22,3,11,19,2,13,21,7,15,23,6,10,12,14]
/-- Contract all tree edges, joining the vertex orders immediately after opposite darts. -/
def joinAt (rot : List (List Nat)) (e : Nat) : List (List Nat) :=
  let a := rot.find? (fun r => r.contains (2*e)) |>.getD []
  let b := rot.find? (fun r => r.contains (2*e+1)) |>.getD []
  let p := a.idxOf (2*e)
  let q := b.idxOf (2*e+1)
  let merged := a.drop (p+1) ++ a.take p ++ b.drop (q+1) ++ b.take q
  merged :: (rot.filter (fun r => !(r.contains (2*e) || r.contains (2*e+1))))

def R : List (List Nat) :=
  [[0,2,4,6],[8,10,12,14],[16,18,20,22],[1,9,17,3,11,19],[5,13,21,7,15,23]]

theorem contractedTree_checked : tree.foldl joinAt R = [chordOrder] := by decide

def between (a b x : Nat) : Bool := decide (min a b < x ∧ x < max a b)
def interlaces (e f : Nat) : Bool :=
  let a := chordOrder.idxOf (2*e)
  let b := chordOrder.idxOf (2*e+1)
  let c := chordOrder.idxOf (2*f)
  let d := chordOrder.idxOf (2*f+1)
  (between a b c).xor (between a b d)

def iRows : List Nat := [36,144,249,212,142,197,172,126]
def cRows : List Nat := [218,217,8,23,11,64,163,67]
def bRows : List Nat := [254,73,241,195,133,133,15,61]
def entry (rows : List Nat) (i j : Nat) : Bool := inBits (get rows i) j

def pairWedge (e f i j : Nat) : Bool :=
  ((inBits (get cycleMasks i) e) && (inBits (get cycleMasks j) f)).xor
    ((inBits (get cycleMasks j) e) && (inBits (get cycleMasks i) f))
def crossingForm (i j : Nat) : Bool :=
  (List.range 3).foldl (fun a k => a.xor (pairWedge (4*k) (4*k+2) i j)) false

def wedge (x y i j : Nat) : Bool :=
  ((inBits x i) && (inBits y j)).xor ((inBits x j) && (inBits y i))

theorem ribbonIntersection_checked : checkAll 8 (fun i => checkAll 8 (fun j =>
    entry iRows i j == interlaces (get cotree i) (get cotree j))) = true := by decide

theorem crossingIntersection_checked : checkAll 8 (fun i => checkAll 8 (fun j =>
    entry cRows i j == crossingForm i j)) = true := by decide
theorem sumIntersection_checked : checkAll 8 (fun i => checkAll 8 (fun j =>
    entry bRows i j == (entry iRows i j).xor (entry cRows i j))) = true := by decide

/-- B=p∧q+r∧s, with four explicit row masks. -/
theorem rankFourFactor_checked : checkAll 8 (fun i => checkAll 8 (fun j =>
    entry bRows i j == (wedge 254 73 i j).xor (wedge 184 116 i j))) = true := by decide
theorem rankFourFactor (i j : Nat) (hi : i < 8) (hj : j < 8) :
    entry bRows i j = (wedge 254 73 i j).xor (wedge 184 116 i j) := by
  have ha := checkAll_sound rankFourFactor_checked hi
  have hb := checkAll_sound ha hj
  simpa using hb

def freeOrders : List (List Nat) :=
  [[0,2,4,6],[0,2,6,4],[0,4,2,6],[0,4,6,2],[0,6,2,4],[0,6,4,2]]

def freeRow (i k : Nat) : List Nat :=
  (freeOrders[k]?.getD []).map (fun d => d + 8*i)
def freeRows (a b c : Nat) : List (List Nat) := [freeRow 0 a, freeRow 1 b, freeRow 2 c]

def relativeRot (a b c : Nat) : List (List Nat) :=
  freeRows a b c ++ [[1,9,17,3,11,19],[5,13,21,7,15,23]]
def splitRot (a b c : Nat) : List (List Nat) :=
  freeRows a b c ++ [[24,1,9,17],[25,3,11,19],[26,5,13,21],[27,7,15,23]]
def anchorRot (a b c : Nat) : List (List Nat) :=
  freeRows a b c ++ [[1,9,17,3,11,19,24,28],[5,13,21,7,15,23,26,30],[25,27],[29,31]]

def revDart (d : Nat) : Nat := if d % 2 == 0 then d+1 else d-1
def faceNext (rot : List (List Nat)) (d : Nat) : Nat :=
  let r := rot.find? (fun row => row.contains (revDart d)) |>.getD []
  get r ((r.idxOf (revDart d)+1) % r.length)

def walkFace (next : Nat → Nat) (d : Nat) (seen : List Nat) : Nat → List Nat
  | 0 => seen
  | n+1 => if seen.contains d then seen else walkFace next (next d) (d::seen) n

def faceCount (rot : List (List Nat)) (nDarts : Nat) : Nat :=
  let next := faceNext rot
  ((List.range nDarts).foldl (fun (s : List Nat × Nat) d =>
    if s.1.contains d then s else (walkFace next d s.1 nDarts, s.2+1)) ([],0)).2

def faceTest (a b c : Nat) : Bool :=
  let f := faceCount (relativeRot a b c) 24
  (f == 1 || f == 3) && (f == faceCount (splitRot a b c) 28) &&
    (f == faceCount (anchorRot a b c) 32)

theorem faceTest_0_0 : checkAll 6 (fun c => faceTest 0 0 c) = true := by decide
theorem faceTest_0_1 : checkAll 6 (fun c => faceTest 0 1 c) = true := by decide
theorem faceTest_0_2 : checkAll 6 (fun c => faceTest 0 2 c) = true := by decide
theorem faceTest_0_3 : checkAll 6 (fun c => faceTest 0 3 c) = true := by decide
theorem faceTest_0_4 : checkAll 6 (fun c => faceTest 0 4 c) = true := by decide
theorem faceTest_0_5 : checkAll 6 (fun c => faceTest 0 5 c) = true := by decide
theorem faceTest_1_0 : checkAll 6 (fun c => faceTest 1 0 c) = true := by decide
theorem faceTest_1_1 : checkAll 6 (fun c => faceTest 1 1 c) = true := by decide
theorem faceTest_1_2 : checkAll 6 (fun c => faceTest 1 2 c) = true := by decide
theorem faceTest_1_3 : checkAll 6 (fun c => faceTest 1 3 c) = true := by decide
theorem faceTest_1_4 : checkAll 6 (fun c => faceTest 1 4 c) = true := by decide
theorem faceTest_1_5 : checkAll 6 (fun c => faceTest 1 5 c) = true := by decide
theorem faceTest_2_0 : checkAll 6 (fun c => faceTest 2 0 c) = true := by decide
theorem faceTest_2_1 : checkAll 6 (fun c => faceTest 2 1 c) = true := by decide
theorem faceTest_2_2 : checkAll 6 (fun c => faceTest 2 2 c) = true := by decide
theorem faceTest_2_3 : checkAll 6 (fun c => faceTest 2 3 c) = true := by decide
theorem faceTest_2_4 : checkAll 6 (fun c => faceTest 2 4 c) = true := by decide
theorem faceTest_2_5 : checkAll 6 (fun c => faceTest 2 5 c) = true := by decide
theorem faceTest_3_0 : checkAll 6 (fun c => faceTest 3 0 c) = true := by decide
theorem faceTest_3_1 : checkAll 6 (fun c => faceTest 3 1 c) = true := by decide
theorem faceTest_3_2 : checkAll 6 (fun c => faceTest 3 2 c) = true := by decide
theorem faceTest_3_3 : checkAll 6 (fun c => faceTest 3 3 c) = true := by decide
theorem faceTest_3_4 : checkAll 6 (fun c => faceTest 3 4 c) = true := by decide
theorem faceTest_3_5 : checkAll 6 (fun c => faceTest 3 5 c) = true := by decide
theorem faceTest_4_0 : checkAll 6 (fun c => faceTest 4 0 c) = true := by decide
theorem faceTest_4_1 : checkAll 6 (fun c => faceTest 4 1 c) = true := by decide
theorem faceTest_4_2 : checkAll 6 (fun c => faceTest 4 2 c) = true := by decide
theorem faceTest_4_3 : checkAll 6 (fun c => faceTest 4 3 c) = true := by decide
theorem faceTest_4_4 : checkAll 6 (fun c => faceTest 4 4 c) = true := by decide
theorem faceTest_4_5 : checkAll 6 (fun c => faceTest 4 5 c) = true := by decide
theorem faceTest_5_0 : checkAll 6 (fun c => faceTest 5 0 c) = true := by decide
theorem faceTest_5_1 : checkAll 6 (fun c => faceTest 5 1 c) = true := by decide
theorem faceTest_5_2 : checkAll 6 (fun c => faceTest 5 2 c) = true := by decide
theorem faceTest_5_3 : checkAll 6 (fun c => faceTest 5 3 c) = true := by decide
theorem faceTest_5_4 : checkAll 6 (fun c => faceTest 5 4 c) = true := by decide
theorem faceTest_5_5 : checkAll 6 (fun c => faceTest 5 5 c) = true := by decide

theorem faceTest_sound (a b c : Nat) (ha : a < 6) (hb : b < 6) (hc : c < 6) :
    faceTest a b c = true := by
  have hA : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have hB : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAll_sound faceTest_0_0 hc
    · exact checkAll_sound faceTest_0_1 hc
    · exact checkAll_sound faceTest_0_2 hc
    · exact checkAll_sound faceTest_0_3 hc
    · exact checkAll_sound faceTest_0_4 hc
    · exact checkAll_sound faceTest_0_5 hc
  · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAll_sound faceTest_1_0 hc
    · exact checkAll_sound faceTest_1_1 hc
    · exact checkAll_sound faceTest_1_2 hc
    · exact checkAll_sound faceTest_1_3 hc
    · exact checkAll_sound faceTest_1_4 hc
    · exact checkAll_sound faceTest_1_5 hc
  · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAll_sound faceTest_2_0 hc
    · exact checkAll_sound faceTest_2_1 hc
    · exact checkAll_sound faceTest_2_2 hc
    · exact checkAll_sound faceTest_2_3 hc
    · exact checkAll_sound faceTest_2_4 hc
    · exact checkAll_sound faceTest_2_5 hc
  · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAll_sound faceTest_3_0 hc
    · exact checkAll_sound faceTest_3_1 hc
    · exact checkAll_sound faceTest_3_2 hc
    · exact checkAll_sound faceTest_3_3 hc
    · exact checkAll_sound faceTest_3_4 hc
    · exact checkAll_sound faceTest_3_5 hc
  · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAll_sound faceTest_4_0 hc
    · exact checkAll_sound faceTest_4_1 hc
    · exact checkAll_sound faceTest_4_2 hc
    · exact checkAll_sound faceTest_4_3 hc
    · exact checkAll_sound faceTest_4_4 hc
    · exact checkAll_sound faceTest_4_5 hc
  · rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkAll_sound faceTest_5_0 hc
    · exact checkAll_sound faceTest_5_1 hc
    · exact checkAll_sound faceTest_5_2 hc
    · exact checkAll_sound faceTest_5_3 hc
    · exact checkAll_sound faceTest_5_4 hc
    · exact checkAll_sound faceTest_5_5 hc

#print axioms cycleMasks_checked
#print axioms treeKernel_checked
#print axioms rankFourFactor
#print axioms faceTest_sound

end HananiTutteGenusThree.Certificate
