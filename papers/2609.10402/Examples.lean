import TopologicalFLM.FacetBetti
import TopologicalFLM.CompleteFaceTable
import TopologicalFLM.FaceWordCost
import TopologicalFLM.FacetAlgorithms
import TopologicalFLM.AlgorithmTheorem
import TopologicalFLM.SheetElimination
import TopologicalFLM.RealProjectivePowers
import TopologicalFLM.GrassmannTopPower
import TopologicalFLM.FlagTopPower

open TopologicalFLM.Algorithms
open TopologicalFLM.Algorithms.Sheets

/- Runtime examples with tiny oracles. The exhaustive solver here is for
this four-edge example only. The complexity theorem uses elimination. -/
/-- Exhaustive enumeration of binary assignments for testing purposes. -/
def brute (es : Finset (Equation ℕ)) : Bool :=
  let keys := es.biUnion (fun e => e.1.toFinset)
  decide (∃ u ∈ keys.powerset, ∀ e ∈ es, (e.1.map fun v => decide (v ∈ u)).foldl xor false = e.2)

def flip4 (i : ℕ) := (i+2)%4
def cycle4 : Facets ℕ := [[0,1],[1,2],[2,3],[3,0]]
#guard (expand cycle4 0).card == 8
#guard (expand ([[0,1,2,3],[1,2,3]] : Facets ℕ) 0).card == 10
#guard key flip4 {0,1} != key flip4 {1,2}
#guard key flip4 {0,1} == key flip4 {2,3}
#guard compute flip4 brute cycle4 16 == 1
#guard compute flip4 brute [[0],[2]] 16 == 0

/-- The one-dimensional graded pieces of F₂[t]/t⁴ with deg(t)=1. -/
def toy : Ops Bool Bool where
  one := true
  atoms d := if d ≤ 3 then [true] else []
  times a b x y := decide (a+b ≤ 3) && x && y
  thin _ s := if s.contains true then [true] else []
  solve _ _ x _ := x

def testGrid := toy.answer 1 4
#guard Ops.lengthOut testGrid == 3
#guard (get testGrid 1 2).length == 1
#guard (get testGrid 1 4).isEmpty
#guard List.ofFn (toy.entry testGrid 1 2 true true) == [true]
#guard List.ofFn (toy.entry testGrid 2 2 true true) == []


namespace BinaryTests
open TopologicalFLM.Algorithms.TapeMachine

#guard pack [true,false] [true] == [true,true,true,false,false,true]
#guard split [true,true,true,false,false,true] == ([true,false],[true])
#guard size (([⟨[true,false]⟩] : List Label),3) == 14
#guard (words [[1,2]] 0).length == 9
#guard (faces (words [[1,2,3],[2,4,4],[]] 0)).card == 8
#guard faces (words [[1,2,3],[2,4,4],[]] 1) == expand [[1,2,3],[2,4,4],[]] 1

def slices : Prog := .each (.pair .right (.lit []))
def records : List Label := [⟨[true,false]⟩,⟨[]⟩,⟨[true]⟩]
#guard (run slices (enc (0,records))).out == enc records
#guard (run (.loop .tail) (pack (enc 2) [true,true,false])).out == [false]
#guard (run (.loop .tail) (pack (enc 9) [])).out == []

/-- Compare the scan-level answer with the actual interpreted bit
program, including the measured count and malformed input tapes. -/
def simTest (p : Prog) (x : Tape) : Bool :=
  match Stack.exec 500 (Stack.compile p 0) [x] with
  | none => false
  | some (ys,n) => ys == [(run p x).out] && decide (n ≤ 8*(run p x).time)
def strings : ℕ → List Tape
  | 0 => [[]]
  | k+1 => [] :: (strings k).flatMap (fun a => [false::a,true::a])
def programs : List Prog := [.copy,.lit [false,true],.left,.right,.cat,.zeros,.minus,.half,.tail,.firstBit,
  .seq .tail .half,.pair .right .left,.branch .firstBit .copy (.lit []),.loop .tail,.each .right,slices]
#guard (strings 5).length * programs.length == 1008
#guard programs.all fun p => (strings 5).all (simTest p)
#guard simTest slices (enc (6,records))
#guard Stack.exec 20 (.read .skip (.push true) (.push false) : Stack.Cmd 1 1) [[true]] == some ([[false]],2)
#guard (Stack.exec 20 (.free : Stack.Cmd 1 0) [[true]]).isNone
def repeated : Facets ℕ := [[],[2,1,1],[1],[1,2],[2],[2,1],[]]
#guard (normalize repeated).length == 3
#guard faces (normalize repeated) == faces repeated
#guard (normalize (words [[1,2,3],[2,3,4]] 0)).length == 9
#guard (normalize (words [[1,2,3],[2,3,4]] 1)).length == 11
#guard (normalize ([[],[],[]] : Facets ℕ)).isEmpty
end BinaryTests

namespace EliminationTests
open TopologicalFLM.Algorithms.BinaryElimination (testList run)

#guard testList ([] : List (List Nat × Bool))
#guard !testList [(([] : List Nat), true)]
#guard testList [([1,1], false), ([1,2], true)]
#guard !testList [([1,1], true)]
#guard !testList [([0,1], true), ([1,2], true), ([0,2], true)]
#guard testList [([0,1], true), ([1,2], true), ([0,2], false)]
#guard compute flip4 gaussian cycle4 16 == 1
#guard compute flip4 gaussian [[0],[2]] 16 == 0

end EliminationTests

namespace SheetHeightTests

def flip6 (i : ℕ) := (i + 3) % 6

/-- The boundary of the octahedron, with its opposite vertices paired. -/
def octahedron : Facets ℕ :=
  [[0,1,2],[0,1,5],[0,4,2],[0,4,5],[3,1,2],[3,1,5],[3,4,2],[3,4,5]]

#guard compute flip6 gaussian octahedron 16 == 2
#guard compute flip6 gaussian [[0,1,2],[3,4,5]] 16 == 0

end SheetHeightTests


namespace ExactHeightTests
open TopologicalFLM.Algorithms.TapeMachine
open TopologicalFLM.Algorithms.TapeMachine.BinaryMatrix

/-- Pick one vertex of each antipodal pair to form a cross-polytope facet. -/
def crossFacets (n : ℕ) := (List.range n).foldr
  (fun i fs => fs.flatMap (fun w => [i::w,(i+n)::w])) ([[]] : Facets ℕ)

#guard compute (fun i => (i+4)%8) gaussian (crossFacets 4) 16 == 3
#guard solve 0 [([],false),([],false)]
#guard !solve 0 [([],true)]
#guard solve 3 [([false,true,true],true),([true,true,false],true),([true,false,true],false)]
#guard !solve 3 [([false,true,true],true),([true,true,false],true),([true,false,true],true)]
#guard consistent [([1,1,4],true),([4],true)]
#guard !consistent [([1,1,4],true),([4],false)]

def vlabel (n : ℕ) : Label := ⟨List.replicate n false⟩
def action4 : Action := ([3,0,2,1,2] : List ℕ).map (fun i => (vlabel i,vlabel (flip4 i)))
def circleFaces : Facets ℕ := [[3,0],[1],[2,1],[0],[2],[3],[0,1],[3,2]]

#guard FaceWords.ordinary (action4,labeled vlabel circleFaces) == 1
#guard FaceWords.ordinary (action4,labeled vlabel [[0],[2],[0,1],[3],[1],[3,2]]) == 0

def action6 : Action := (List.range 6).reverse.map (fun i => (vlabel i,vlabel (SheetHeightTests.flip6 i)))
def octahedronFaces : Facets ℕ := normalize (SheetHeightTests.octahedron.flatMap List.sublists)

#guard FaceWords.ordinary (action6,labeled vlabel octahedronFaces) == 2

end ExactHeightTests


namespace FiniteFieldFaceTests
open TopologicalFLM.Algorithms.TapeMachine
open TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

#guard kernel (F := ZMod 5) 3 [[1,2,0],[0,1,3]] == [[0,0,0],[0,0,0],[1,2,1]]
#guard coords (F := ZMod 5) 2 [[2,0],[1,3]] [4,1] == [1,2]
#guard !member (F := ZMod 5) 2 [[2,0]] [0,1]
#guard member (F := ZMod 5) 0 [] []
#guard !(member (F := ZMod 3) 2 [] [0,1])
#guard (select (F := ZMod 5) 2 [[1,0]] [[3,0],[1,2],[1,4]]).length == 1

def faceList (facets : List (List ℕ)) := ((facets.flatMap List.sublists).filter (fun w => !w.isEmpty)).dedup
def circle := faceList [[0,1],[1,2],[0,2]]
def disk := faceList [[0,1,2]]
/-- The seven-vertex torus with two cyclic orbits of triangular facets. -/
def torus : List (List ℕ) := faceList ((List.range 7).flatMap fun i =>
  [[i,(i+1)%7,(i+3)%7].mergeSort,[i,(i+2)%7,(i+3)%7].mergeSort])

#guard (List.range 3).map (rank (ZMod 3) circle) == [1,1,0]
#guard (List.range 3).map (rank (ZMod 3) disk) == [1,0,0]
#guard (List.range 3).map (rank (ZMod 3) torus) == [1,2,1]
#guard productTable (ZMod 3) torus 1 1 == [[[0],[1]],[[2],[0]]]
#guard productTable (ZMod 3) circle 0 1 == [[[1]]]
#guard unitCoords (ZMod 3) (faceList [[0],[1]]) == [1,1]
#guard rank (ZMod 3) ([] : Facets ℕ) 0 == 0
#guard decodeFaces (encodeFaces [[⟨[true,false]⟩,⟨[]⟩],[],[⟨[true]⟩]]) == [[⟨[true,false]⟩,⟨[]⟩],[],[⟨[true]⟩]]

#guard (allTables (ZMod 3) (labeled ExactHeightTests.vlabel circle)).2.1.map List.length == [1,1]
#guard (allTables (ZMod 3) (labeled ExactHeightTests.vlabel disk)).1 == 2

/-- Facets of the six-vertex triangulation of the real projective plane. -/
def projectivePlane := faceList
  [[0,1,2],[0,1,3],[0,2,4],[0,3,5],[0,4,5],[1,2,5],[1,3,4],[1,4,5],[2,3,4],[2,3,5]]

#guard bettiNumbers (ZMod 2) [] == [0]
#guard bettiNumbers (ZMod 3) (labeled ExactHeightTests.vlabel (circle ++ [[3],[1,0],[]])) == [2,1]
#guard bettiNumbers (ZMod 3) (labeled ExactHeightTests.vlabel (faceList [[0,1,2],[2,1,3],[0,1,3]])) == [1,0,0]
#guard bettiNumbers (ZMod 2) (labeled ExactHeightTests.vlabel projectivePlane) == [1,1,1]
#guard bettiNumbers (ZMod 3) (labeled ExactHeightTests.vlabel projectivePlane) == [1,0,0]
#guard entry 0 (bettiNumbers (ZMod 2) (labeled ExactHeightTests.vlabel circle)) 4 == 0
#guard facetBetti (ZMod 3) 0 (ringInput ExactHeightTests.vlabel ([[0,1],[2,3]] : Facets ℕ)) == [2]

/-- Two triangles without their interiors and a tetrahedron boundary share just vertex zero. -/
def wedge := faceList [[0,1],[0,2],[1,2],[0,3],[0,4],[3,4],[0,5,6],[0,5,7],[0,6,7],[5,6,7]]

def printedProducts (F : Type) [Field F] [DecidableEq F] (s : Facets ℕ) (a b : ℕ) :=
  let result := allTables F (labeled ExactHeightTests.vlabel s)
  entry [] (entry [] result.2.2 a) b

#guard printedProducts (ZMod 2) projectivePlane 1 1 == [[[1]]]
#guard printedProducts (ZMod 3) projectivePlane 1 1 == []
#guard bettiNumbers (ZMod 3) (labeled ExactHeightTests.vlabel wedge) == [1,2,1]
#guard printedProducts (ZMod 3) wedge 1 1 == [[[0],[0]],[[0],[0]]]
#guard printedProducts (ZMod 2) torus 1 1 == [[[0],[1]],[[1],[0]]]
#guard printedProducts (ZMod 3) torus 1 1 == [[[0],[1]],[[2],[0]]]

end FiniteFieldFaceTests

section

open TopologicalFLM.Geometry

example : realProjectiveGenerator 0 = 0 := by
  simpa [posPower] using not_ne_iff.mp (mt (real_projective_power_ne_zero_iff 0 0).1 (by decide))

example : posPower (realProjectiveGenerator 3) 2 ≠ 0 :=
  (real_projective_power_ne_zero_iff 3 2).2 (by decide)

example : posPower (realProjectiveGenerator 3) 3 = 0 :=
  not_ne_iff.mp (mt (real_projective_power_ne_zero_iff 3 3).1 (by decide))

example : Borel.first 2 2 ^ 4 ≠ 0 := Borel.first_pow_ne_zero 2 2

example : ∃ c : Fin 4 → ℚ, (FlagBorel.proj 4 (∑ i, c i • MvPolynomial.X i)) ^ 6 ≠ 0 :=
  FlagBorel.exists_linear_top_power 4

end
