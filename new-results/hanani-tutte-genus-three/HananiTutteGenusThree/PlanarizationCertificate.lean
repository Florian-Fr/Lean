import HananiTutteGenusThree.PlanarizationData

/-!
Finite certificate of the planarized independently-even drawing of H.
The checked rotation system has genus two, and its crossing vertices alternate
two different edge colors. The original color paths are simple with the exact
prescribed endpoint rotations. No geometric realization theorem is asserted
in this module.
-/
namespace HananiTutteGenusThree.Planarization

set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

def ag {α : Type} [Inhabited α] (a : Chunked α) (i : Nat) : α := a.get i
def ng (a : Chunked Nat) (i : Nat) : Nat := ag a i
def row (a : Chunked (List Nat)) (i : Nat) : List Nat := ag a i
def lg (a : List Nat) (i : Nat) : Nat := a[i]?.getD 0
def vCount : Nat := 306
def eCount : Nat := 614
def dartCount : Nat := 1228
def fCount : Nat := 306

def tail (d : Nat) : Nat :=
  let uv := ag edges (d/2)
  if d%2 == 0 then uv.1 else uv.2
def rev (d : Nat) : Nat := if d%2 == 0 then d+1 else d-1
def head (d : Nat) : Nat := tail (rev d)
def color (d : Nat) : Nat := ng colors (d/2)
def nextDart (d : Nat) : Nat :=
  let r := row rotations (tail d)
  let k := r.idxOf d
  lg r ((k+1)%r.length)
def faceNext (d : Nat) : Nat := nextDart (rev d)

def checkRange (start len : Nat) (p : Nat → Bool) : Bool :=
  (List.range len).all (fun k => p (start+k))
theorem checkRange_sound {start len : Nat} {p : Nat → Bool}
    (h : checkRange start len p = true) {i : Nat}
    (hl : start ≤ i) (hu : i < start+len) : p i = true := by
  have h' : i-start < len := by omega
  have h'' := List.all_eq_true.mp h (i-start) (List.mem_range.mpr h')
  have he : start + (i-start) = i := by omega
  simpa [he] using h''

def edgeCheck (e : Nat) : Bool :=
  let uv := ag edges e
  let k := ng colors e
  let p := row paths k
  let j := ng pathPos e
  decide (uv.1 < vCount ∧ uv.2 < vCount ∧ uv.1 ≠ uv.2 ∧ k < 12 ∧ j < p.length) &&
    (lg p j / 2 == e)

def rotationCheck (v : Nat) : Bool :=
  let r := row rotations v
  (r.length == if v < 5 then (row originalRotations v).length else 4) &&
    decide r.Nodup &&
    r.all (fun d => decide (d < dartCount) && (tail d == v))

def dartCheck (d : Nat) : Bool :=
  let r := row rotations (tail d)
  let f := ng faceOf d
  let p := ng facePos d
  let w := row faces f
  r.contains d && decide (f < fCount ∧ p < w.length) && (lg w p == d)

def faceCheck (f : Nat) : Bool :=
  let w := row faces f
  decide (0 < w.length) &&
    (List.range w.length).all (fun j =>
      let d := lg w j
      decide (d < dartCount) && (ng faceOf d == f) && (ng facePos d == j) &&
        (faceNext d == lg w ((j+1)%w.length)))

def pathCheck (e : Nat) : Bool :=
  let p := row paths e
  let uv := ag originalEdges e
  let verts := (tail (lg p 0)) :: (p.map head)
  decide (0 < p.length) && (tail (lg p 0) == uv.1) && (head (lg p (p.length-1)) == uv.2) &&
    decide verts.Nodup &&
    (List.range p.length).all (fun j =>
      let d := lg p j
      decide (d < dartCount) && (color d == e) && (ng pathPos (d/2) == j) &&
       (if j+1 < p.length then
         let q := lg p (j+1)
         (head d == tail q) && decide (5 ≤ head d) &&
           (nextDart (nextDart (rev d)) == q)
       else true))

def connectedCheck (v : Nat) : Bool :=
  if v == 0 then ng distanceToRoot v == 0
  else
    let d := ng parentDart v
    decide (d < dartCount) && (tail d == v) &&
      decide (ng distanceToRoot (head d) < ng distanceToRoot v)

def pairIndex (a b : Nat) : Nat := min a b * 12 + max a b
def actualPair (v : Nat) : Nat :=
  let r := row rotations v
  pairIndex (color (lg r 0)) (color (lg r 1))

def crossingCheck (v : Nat) : Bool :=
  let r := row rotations v
  if v < 5 then
    let mapped := r.map (fun d =>
      let e := color d
      2*e+(if (ag originalEdges e).1 == v then 0 else 1))
    mapped == row originalRotations v
  else
    let a := color (lg r 0)
    let b := color (lg r 1)
    let k := ng pairOf v
    let j := ng groupPos v
    let group := row crossingGroups k
    (r.length == 4) && (a == color (lg r 2)) && (b == color (lg r 3)) && !(a == b) &&
      (k == actualPair v) && decide (k < 144 ∧ j < group.length) && (lg group j == v)

def groupCheck (k : Nat) : Bool :=
  let group := row crossingGroups k
  decide group.Nodup && ((group.length % 2 == 1) == ([2,54,106].contains k)) &&
    (List.range group.length).all (fun j =>
      let v := lg group j
      decide (5 ≤ v ∧ v < vCount) &&
      (ng pairOf v == k) && (ng groupPos v == j) && (actualPair v == k))

theorem exactDataCounts :
    edges.size = eCount ∧ colors.size = eCount ∧ rotations.size = vCount ∧
    faces.size = fCount ∧ paths.size = 12 ∧ crossingGroups.size = 144 ∧
    (Int.ofNat vCount - Int.ofNat eCount + Int.ofNat fCount = -2) := by decide


-- The following bounded checks use only kernel reduction, in chunks.
theorem edgeChunk0 : checkRange 0 32 edgeCheck = true := by decide
theorem edgeChunk1 : checkRange 32 32 edgeCheck = true := by decide
theorem edgeChunk2 : checkRange 64 32 edgeCheck = true := by decide
theorem edgeChunk3 : checkRange 96 32 edgeCheck = true := by decide
theorem edgeChunk4 : checkRange 128 32 edgeCheck = true := by decide
theorem edgeChunk5 : checkRange 160 32 edgeCheck = true := by decide
theorem edgeChunk6 : checkRange 192 32 edgeCheck = true := by decide
theorem edgeChunk7 : checkRange 224 32 edgeCheck = true := by decide
theorem edgeChunk8 : checkRange 256 32 edgeCheck = true := by decide
theorem edgeChunk9 : checkRange 288 32 edgeCheck = true := by decide
theorem edgeChunk10 : checkRange 320 32 edgeCheck = true := by decide
theorem edgeChunk11 : checkRange 352 32 edgeCheck = true := by decide
theorem edgeChunk12 : checkRange 384 32 edgeCheck = true := by decide
theorem edgeChunk13 : checkRange 416 32 edgeCheck = true := by decide
theorem edgeChunk14 : checkRange 448 32 edgeCheck = true := by decide
theorem edgeChunk15 : checkRange 480 32 edgeCheck = true := by decide
theorem edgeChunk16 : checkRange 512 32 edgeCheck = true := by decide
theorem edgeChunk17 : checkRange 544 32 edgeCheck = true := by decide
theorem edgeChunk18 : checkRange 576 32 edgeCheck = true := by decide
theorem edgeChunk19 : checkRange 608 6 edgeCheck = true := by decide

theorem edgeCheck_valid (i : Nat) (hi : i < 614) : edgeCheck i = true := by
  by_cases h0 : i < 320
  ·
    by_cases h1 : i < 160
    ·
      by_cases h2 : i < 64
      ·
        by_cases h3 : i < 32
        ·
          exact checkRange_sound edgeChunk0 (by omega) (by omega)
        ·
          exact checkRange_sound edgeChunk1 (by omega) (by omega)
      ·
        by_cases h4 : i < 96
        ·
          exact checkRange_sound edgeChunk2 (by omega) (by omega)
        ·
          by_cases h5 : i < 128
          ·
            exact checkRange_sound edgeChunk3 (by omega) (by omega)
          ·
            exact checkRange_sound edgeChunk4 (by omega) (by omega)
    ·
      by_cases h6 : i < 224
      ·
        by_cases h7 : i < 192
        ·
          exact checkRange_sound edgeChunk5 (by omega) (by omega)
        ·
          exact checkRange_sound edgeChunk6 (by omega) (by omega)
      ·
        by_cases h8 : i < 256
        ·
          exact checkRange_sound edgeChunk7 (by omega) (by omega)
        ·
          by_cases h9 : i < 288
          ·
            exact checkRange_sound edgeChunk8 (by omega) (by omega)
          ·
            exact checkRange_sound edgeChunk9 (by omega) (by omega)
  ·
    by_cases h10 : i < 480
    ·
      by_cases h11 : i < 384
      ·
        by_cases h12 : i < 352
        ·
          exact checkRange_sound edgeChunk10 (by omega) (by omega)
        ·
          exact checkRange_sound edgeChunk11 (by omega) (by omega)
      ·
        by_cases h13 : i < 416
        ·
          exact checkRange_sound edgeChunk12 (by omega) (by omega)
        ·
          by_cases h14 : i < 448
          ·
            exact checkRange_sound edgeChunk13 (by omega) (by omega)
          ·
            exact checkRange_sound edgeChunk14 (by omega) (by omega)
    ·
      by_cases h15 : i < 544
      ·
        by_cases h16 : i < 512
        ·
          exact checkRange_sound edgeChunk15 (by omega) (by omega)
        ·
          exact checkRange_sound edgeChunk16 (by omega) (by omega)
      ·
        by_cases h17 : i < 576
        ·
          exact checkRange_sound edgeChunk17 (by omega) (by omega)
        ·
          by_cases h18 : i < 608
          ·
            exact checkRange_sound edgeChunk18 (by omega) (by omega)
          ·
            exact checkRange_sound edgeChunk19 (by omega) (by omega)

theorem rotationChunk0 : checkRange 0 24 rotationCheck = true := by decide
theorem rotationChunk1 : checkRange 24 24 rotationCheck = true := by decide
theorem rotationChunk2 : checkRange 48 24 rotationCheck = true := by decide
theorem rotationChunk3 : checkRange 72 24 rotationCheck = true := by decide
theorem rotationChunk4 : checkRange 96 24 rotationCheck = true := by decide
theorem rotationChunk5 : checkRange 120 24 rotationCheck = true := by decide
theorem rotationChunk6 : checkRange 144 24 rotationCheck = true := by decide
theorem rotationChunk7 : checkRange 168 24 rotationCheck = true := by decide
theorem rotationChunk8 : checkRange 192 24 rotationCheck = true := by decide
theorem rotationChunk9 : checkRange 216 24 rotationCheck = true := by decide
theorem rotationChunk10 : checkRange 240 24 rotationCheck = true := by decide
theorem rotationChunk11 : checkRange 264 24 rotationCheck = true := by decide
theorem rotationChunk12 : checkRange 288 18 rotationCheck = true := by decide

theorem rotationCheck_valid (i : Nat) (hi : i < 306) : rotationCheck i = true := by
  by_cases h0 : i < 144
  ·
    by_cases h1 : i < 72
    ·
      by_cases h2 : i < 24
      ·
        exact checkRange_sound rotationChunk0 (by omega) (by omega)
      ·
        by_cases h3 : i < 48
        ·
          exact checkRange_sound rotationChunk1 (by omega) (by omega)
        ·
          exact checkRange_sound rotationChunk2 (by omega) (by omega)
    ·
      by_cases h4 : i < 96
      ·
        exact checkRange_sound rotationChunk3 (by omega) (by omega)
      ·
        by_cases h5 : i < 120
        ·
          exact checkRange_sound rotationChunk4 (by omega) (by omega)
        ·
          exact checkRange_sound rotationChunk5 (by omega) (by omega)
  ·
    by_cases h6 : i < 216
    ·
      by_cases h7 : i < 168
      ·
        exact checkRange_sound rotationChunk6 (by omega) (by omega)
      ·
        by_cases h8 : i < 192
        ·
          exact checkRange_sound rotationChunk7 (by omega) (by omega)
        ·
          exact checkRange_sound rotationChunk8 (by omega) (by omega)
    ·
      by_cases h9 : i < 264
      ·
        by_cases h10 : i < 240
        ·
          exact checkRange_sound rotationChunk9 (by omega) (by omega)
        ·
          exact checkRange_sound rotationChunk10 (by omega) (by omega)
      ·
        by_cases h11 : i < 288
        ·
          exact checkRange_sound rotationChunk11 (by omega) (by omega)
        ·
          exact checkRange_sound rotationChunk12 (by omega) (by omega)

theorem dartChunk0 : checkRange 0 32 dartCheck = true := by decide
theorem dartChunk1 : checkRange 32 32 dartCheck = true := by decide
theorem dartChunk2 : checkRange 64 32 dartCheck = true := by decide
theorem dartChunk3 : checkRange 96 32 dartCheck = true := by decide
theorem dartChunk4 : checkRange 128 32 dartCheck = true := by decide
theorem dartChunk5 : checkRange 160 32 dartCheck = true := by decide
theorem dartChunk6 : checkRange 192 32 dartCheck = true := by decide
theorem dartChunk7 : checkRange 224 32 dartCheck = true := by decide
theorem dartChunk8 : checkRange 256 32 dartCheck = true := by decide
theorem dartChunk9 : checkRange 288 32 dartCheck = true := by decide
theorem dartChunk10 : checkRange 320 32 dartCheck = true := by decide
theorem dartChunk11 : checkRange 352 32 dartCheck = true := by decide
theorem dartChunk12 : checkRange 384 32 dartCheck = true := by decide
theorem dartChunk13 : checkRange 416 32 dartCheck = true := by decide
theorem dartChunk14 : checkRange 448 32 dartCheck = true := by decide
theorem dartChunk15 : checkRange 480 32 dartCheck = true := by decide
theorem dartChunk16 : checkRange 512 32 dartCheck = true := by decide
theorem dartChunk17 : checkRange 544 32 dartCheck = true := by decide
theorem dartChunk18 : checkRange 576 32 dartCheck = true := by decide
theorem dartChunk19 : checkRange 608 32 dartCheck = true := by decide
theorem dartChunk20 : checkRange 640 32 dartCheck = true := by decide
theorem dartChunk21 : checkRange 672 32 dartCheck = true := by decide
theorem dartChunk22 : checkRange 704 32 dartCheck = true := by decide
theorem dartChunk23 : checkRange 736 32 dartCheck = true := by decide
theorem dartChunk24 : checkRange 768 32 dartCheck = true := by decide
theorem dartChunk25 : checkRange 800 32 dartCheck = true := by decide
theorem dartChunk26 : checkRange 832 32 dartCheck = true := by decide
theorem dartChunk27 : checkRange 864 32 dartCheck = true := by decide
theorem dartChunk28 : checkRange 896 32 dartCheck = true := by decide
theorem dartChunk29 : checkRange 928 32 dartCheck = true := by decide
theorem dartChunk30 : checkRange 960 32 dartCheck = true := by decide
theorem dartChunk31 : checkRange 992 32 dartCheck = true := by decide
theorem dartChunk32 : checkRange 1024 32 dartCheck = true := by decide
theorem dartChunk33 : checkRange 1056 32 dartCheck = true := by decide
theorem dartChunk34 : checkRange 1088 32 dartCheck = true := by decide
theorem dartChunk35 : checkRange 1120 32 dartCheck = true := by decide
theorem dartChunk36 : checkRange 1152 32 dartCheck = true := by decide
theorem dartChunk37 : checkRange 1184 32 dartCheck = true := by decide
theorem dartChunk38 : checkRange 1216 12 dartCheck = true := by decide

theorem dartCheck_valid (i : Nat) (hi : i < 1228) : dartCheck i = true := by
  by_cases h0 : i < 608
  ·
    by_cases h1 : i < 288
    ·
      by_cases h2 : i < 128
      ·
        by_cases h3 : i < 64
        ·
          by_cases h4 : i < 32
          ·
            exact checkRange_sound dartChunk0 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk1 (by omega) (by omega)
        ·
          by_cases h5 : i < 96
          ·
            exact checkRange_sound dartChunk2 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk3 (by omega) (by omega)
      ·
        by_cases h6 : i < 192
        ·
          by_cases h7 : i < 160
          ·
            exact checkRange_sound dartChunk4 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk5 (by omega) (by omega)
        ·
          by_cases h8 : i < 224
          ·
            exact checkRange_sound dartChunk6 (by omega) (by omega)
          ·
            by_cases h9 : i < 256
            ·
              exact checkRange_sound dartChunk7 (by omega) (by omega)
            ·
              exact checkRange_sound dartChunk8 (by omega) (by omega)
    ·
      by_cases h10 : i < 448
      ·
        by_cases h11 : i < 352
        ·
          by_cases h12 : i < 320
          ·
            exact checkRange_sound dartChunk9 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk10 (by omega) (by omega)
        ·
          by_cases h13 : i < 384
          ·
            exact checkRange_sound dartChunk11 (by omega) (by omega)
          ·
            by_cases h14 : i < 416
            ·
              exact checkRange_sound dartChunk12 (by omega) (by omega)
            ·
              exact checkRange_sound dartChunk13 (by omega) (by omega)
      ·
        by_cases h15 : i < 512
        ·
          by_cases h16 : i < 480
          ·
            exact checkRange_sound dartChunk14 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk15 (by omega) (by omega)
        ·
          by_cases h17 : i < 544
          ·
            exact checkRange_sound dartChunk16 (by omega) (by omega)
          ·
            by_cases h18 : i < 576
            ·
              exact checkRange_sound dartChunk17 (by omega) (by omega)
            ·
              exact checkRange_sound dartChunk18 (by omega) (by omega)
  ·
    by_cases h19 : i < 928
    ·
      by_cases h20 : i < 768
      ·
        by_cases h21 : i < 672
        ·
          by_cases h22 : i < 640
          ·
            exact checkRange_sound dartChunk19 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk20 (by omega) (by omega)
        ·
          by_cases h23 : i < 704
          ·
            exact checkRange_sound dartChunk21 (by omega) (by omega)
          ·
            by_cases h24 : i < 736
            ·
              exact checkRange_sound dartChunk22 (by omega) (by omega)
            ·
              exact checkRange_sound dartChunk23 (by omega) (by omega)
      ·
        by_cases h25 : i < 832
        ·
          by_cases h26 : i < 800
          ·
            exact checkRange_sound dartChunk24 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk25 (by omega) (by omega)
        ·
          by_cases h27 : i < 864
          ·
            exact checkRange_sound dartChunk26 (by omega) (by omega)
          ·
            by_cases h28 : i < 896
            ·
              exact checkRange_sound dartChunk27 (by omega) (by omega)
            ·
              exact checkRange_sound dartChunk28 (by omega) (by omega)
    ·
      by_cases h29 : i < 1088
      ·
        by_cases h30 : i < 992
        ·
          by_cases h31 : i < 960
          ·
            exact checkRange_sound dartChunk29 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk30 (by omega) (by omega)
        ·
          by_cases h32 : i < 1024
          ·
            exact checkRange_sound dartChunk31 (by omega) (by omega)
          ·
            by_cases h33 : i < 1056
            ·
              exact checkRange_sound dartChunk32 (by omega) (by omega)
            ·
              exact checkRange_sound dartChunk33 (by omega) (by omega)
      ·
        by_cases h34 : i < 1152
        ·
          by_cases h35 : i < 1120
          ·
            exact checkRange_sound dartChunk34 (by omega) (by omega)
          ·
            exact checkRange_sound dartChunk35 (by omega) (by omega)
        ·
          by_cases h36 : i < 1184
          ·
            exact checkRange_sound dartChunk36 (by omega) (by omega)
          ·
            by_cases h37 : i < 1216
            ·
              exact checkRange_sound dartChunk37 (by omega) (by omega)
            ·
              exact checkRange_sound dartChunk38 (by omega) (by omega)

theorem faceChunk0 : checkRange 0 16 faceCheck = true := by decide
theorem faceChunk1 : checkRange 16 16 faceCheck = true := by decide
theorem faceChunk2 : checkRange 32 16 faceCheck = true := by decide
theorem faceChunk3 : checkRange 48 16 faceCheck = true := by decide
theorem faceChunk4 : checkRange 64 16 faceCheck = true := by decide
theorem faceChunk5 : checkRange 80 16 faceCheck = true := by decide
theorem faceChunk6 : checkRange 96 16 faceCheck = true := by decide
theorem faceChunk7 : checkRange 112 16 faceCheck = true := by decide
theorem faceChunk8 : checkRange 128 16 faceCheck = true := by decide
theorem faceChunk9 : checkRange 144 16 faceCheck = true := by decide
theorem faceChunk10 : checkRange 160 16 faceCheck = true := by decide
theorem faceChunk11 : checkRange 176 16 faceCheck = true := by decide
theorem faceChunk12 : checkRange 192 16 faceCheck = true := by decide
theorem faceChunk13 : checkRange 208 16 faceCheck = true := by decide
theorem faceChunk14 : checkRange 224 16 faceCheck = true := by decide
theorem faceChunk15 : checkRange 240 16 faceCheck = true := by decide
theorem faceChunk16 : checkRange 256 16 faceCheck = true := by decide
theorem faceChunk17 : checkRange 272 16 faceCheck = true := by decide
theorem faceChunk18 : checkRange 288 16 faceCheck = true := by decide
theorem faceChunk19 : checkRange 304 2 faceCheck = true := by decide

theorem faceCheck_valid (i : Nat) (hi : i < 306) : faceCheck i = true := by
  by_cases h0 : i < 160
  ·
    by_cases h1 : i < 80
    ·
      by_cases h2 : i < 32
      ·
        by_cases h3 : i < 16
        ·
          exact checkRange_sound faceChunk0 (by omega) (by omega)
        ·
          exact checkRange_sound faceChunk1 (by omega) (by omega)
      ·
        by_cases h4 : i < 48
        ·
          exact checkRange_sound faceChunk2 (by omega) (by omega)
        ·
          by_cases h5 : i < 64
          ·
            exact checkRange_sound faceChunk3 (by omega) (by omega)
          ·
            exact checkRange_sound faceChunk4 (by omega) (by omega)
    ·
      by_cases h6 : i < 112
      ·
        by_cases h7 : i < 96
        ·
          exact checkRange_sound faceChunk5 (by omega) (by omega)
        ·
          exact checkRange_sound faceChunk6 (by omega) (by omega)
      ·
        by_cases h8 : i < 128
        ·
          exact checkRange_sound faceChunk7 (by omega) (by omega)
        ·
          by_cases h9 : i < 144
          ·
            exact checkRange_sound faceChunk8 (by omega) (by omega)
          ·
            exact checkRange_sound faceChunk9 (by omega) (by omega)
  ·
    by_cases h10 : i < 240
    ·
      by_cases h11 : i < 192
      ·
        by_cases h12 : i < 176
        ·
          exact checkRange_sound faceChunk10 (by omega) (by omega)
        ·
          exact checkRange_sound faceChunk11 (by omega) (by omega)
      ·
        by_cases h13 : i < 208
        ·
          exact checkRange_sound faceChunk12 (by omega) (by omega)
        ·
          by_cases h14 : i < 224
          ·
            exact checkRange_sound faceChunk13 (by omega) (by omega)
          ·
            exact checkRange_sound faceChunk14 (by omega) (by omega)
    ·
      by_cases h15 : i < 272
      ·
        by_cases h16 : i < 256
        ·
          exact checkRange_sound faceChunk15 (by omega) (by omega)
        ·
          exact checkRange_sound faceChunk16 (by omega) (by omega)
      ·
        by_cases h17 : i < 288
        ·
          exact checkRange_sound faceChunk17 (by omega) (by omega)
        ·
          by_cases h18 : i < 304
          ·
            exact checkRange_sound faceChunk18 (by omega) (by omega)
          ·
            exact checkRange_sound faceChunk19 (by omega) (by omega)

theorem pathChunk0 : checkRange 0 1 pathCheck = true := by decide
theorem pathChunk1 : checkRange 1 1 pathCheck = true := by decide
theorem pathChunk2 : checkRange 2 1 pathCheck = true := by decide
theorem pathChunk3 : checkRange 3 1 pathCheck = true := by decide
theorem pathChunk4 : checkRange 4 1 pathCheck = true := by decide
theorem pathChunk5 : checkRange 5 1 pathCheck = true := by decide
theorem pathChunk6 : checkRange 6 1 pathCheck = true := by decide
theorem pathChunk7 : checkRange 7 1 pathCheck = true := by decide
theorem pathChunk8 : checkRange 8 1 pathCheck = true := by decide
theorem pathChunk9 : checkRange 9 1 pathCheck = true := by decide
theorem pathChunk10 : checkRange 10 1 pathCheck = true := by decide
theorem pathChunk11 : checkRange 11 1 pathCheck = true := by decide

theorem pathCheck_valid (i : Nat) (hi : i < 12) : pathCheck i = true := by
  by_cases h0 : i < 6
  ·
    by_cases h1 : i < 3
    ·
      by_cases h2 : i < 1
      ·
        exact checkRange_sound pathChunk0 (by omega) (by omega)
      ·
        by_cases h3 : i < 2
        ·
          exact checkRange_sound pathChunk1 (by omega) (by omega)
        ·
          exact checkRange_sound pathChunk2 (by omega) (by omega)
    ·
      by_cases h4 : i < 4
      ·
        exact checkRange_sound pathChunk3 (by omega) (by omega)
      ·
        by_cases h5 : i < 5
        ·
          exact checkRange_sound pathChunk4 (by omega) (by omega)
        ·
          exact checkRange_sound pathChunk5 (by omega) (by omega)
  ·
    by_cases h6 : i < 9
    ·
      by_cases h7 : i < 7
      ·
        exact checkRange_sound pathChunk6 (by omega) (by omega)
      ·
        by_cases h8 : i < 8
        ·
          exact checkRange_sound pathChunk7 (by omega) (by omega)
        ·
          exact checkRange_sound pathChunk8 (by omega) (by omega)
    ·
      by_cases h9 : i < 10
      ·
        exact checkRange_sound pathChunk9 (by omega) (by omega)
      ·
        by_cases h10 : i < 11
        ·
          exact checkRange_sound pathChunk10 (by omega) (by omega)
        ·
          exact checkRange_sound pathChunk11 (by omega) (by omega)

theorem connectedChunk0 : checkRange 0 32 connectedCheck = true := by decide
theorem connectedChunk1 : checkRange 32 32 connectedCheck = true := by decide
theorem connectedChunk2 : checkRange 64 32 connectedCheck = true := by decide
theorem connectedChunk3 : checkRange 96 32 connectedCheck = true := by decide
theorem connectedChunk4 : checkRange 128 32 connectedCheck = true := by decide
theorem connectedChunk5 : checkRange 160 32 connectedCheck = true := by decide
theorem connectedChunk6 : checkRange 192 32 connectedCheck = true := by decide
theorem connectedChunk7 : checkRange 224 32 connectedCheck = true := by decide
theorem connectedChunk8 : checkRange 256 32 connectedCheck = true := by decide
theorem connectedChunk9 : checkRange 288 18 connectedCheck = true := by decide

theorem connectedCheck_valid (i : Nat) (hi : i < 306) : connectedCheck i = true := by
  by_cases h0 : i < 160
  ·
    by_cases h1 : i < 64
    ·
      by_cases h2 : i < 32
      ·
        exact checkRange_sound connectedChunk0 (by omega) (by omega)
      ·
        exact checkRange_sound connectedChunk1 (by omega) (by omega)
    ·
      by_cases h3 : i < 96
      ·
        exact checkRange_sound connectedChunk2 (by omega) (by omega)
      ·
        by_cases h4 : i < 128
        ·
          exact checkRange_sound connectedChunk3 (by omega) (by omega)
        ·
          exact checkRange_sound connectedChunk4 (by omega) (by omega)
  ·
    by_cases h5 : i < 224
    ·
      by_cases h6 : i < 192
      ·
        exact checkRange_sound connectedChunk5 (by omega) (by omega)
      ·
        exact checkRange_sound connectedChunk6 (by omega) (by omega)
    ·
      by_cases h7 : i < 256
      ·
        exact checkRange_sound connectedChunk7 (by omega) (by omega)
      ·
        by_cases h8 : i < 288
        ·
          exact checkRange_sound connectedChunk8 (by omega) (by omega)
        ·
          exact checkRange_sound connectedChunk9 (by omega) (by omega)

theorem crossingChunk0 : checkRange 0 24 crossingCheck = true := by decide
theorem crossingChunk1 : checkRange 24 24 crossingCheck = true := by decide
theorem crossingChunk2 : checkRange 48 24 crossingCheck = true := by decide
theorem crossingChunk3 : checkRange 72 24 crossingCheck = true := by decide
theorem crossingChunk4 : checkRange 96 24 crossingCheck = true := by decide
theorem crossingChunk5 : checkRange 120 24 crossingCheck = true := by decide
theorem crossingChunk6 : checkRange 144 24 crossingCheck = true := by decide
theorem crossingChunk7 : checkRange 168 24 crossingCheck = true := by decide
theorem crossingChunk8 : checkRange 192 24 crossingCheck = true := by decide
theorem crossingChunk9 : checkRange 216 24 crossingCheck = true := by decide
theorem crossingChunk10 : checkRange 240 24 crossingCheck = true := by decide
theorem crossingChunk11 : checkRange 264 24 crossingCheck = true := by decide
theorem crossingChunk12 : checkRange 288 18 crossingCheck = true := by decide

theorem crossingCheck_valid (i : Nat) (hi : i < 306) : crossingCheck i = true := by
  by_cases h0 : i < 144
  ·
    by_cases h1 : i < 72
    ·
      by_cases h2 : i < 24
      ·
        exact checkRange_sound crossingChunk0 (by omega) (by omega)
      ·
        by_cases h3 : i < 48
        ·
          exact checkRange_sound crossingChunk1 (by omega) (by omega)
        ·
          exact checkRange_sound crossingChunk2 (by omega) (by omega)
    ·
      by_cases h4 : i < 96
      ·
        exact checkRange_sound crossingChunk3 (by omega) (by omega)
      ·
        by_cases h5 : i < 120
        ·
          exact checkRange_sound crossingChunk4 (by omega) (by omega)
        ·
          exact checkRange_sound crossingChunk5 (by omega) (by omega)
  ·
    by_cases h6 : i < 216
    ·
      by_cases h7 : i < 168
      ·
        exact checkRange_sound crossingChunk6 (by omega) (by omega)
      ·
        by_cases h8 : i < 192
        ·
          exact checkRange_sound crossingChunk7 (by omega) (by omega)
        ·
          exact checkRange_sound crossingChunk8 (by omega) (by omega)
    ·
      by_cases h9 : i < 264
      ·
        by_cases h10 : i < 240
        ·
          exact checkRange_sound crossingChunk9 (by omega) (by omega)
        ·
          exact checkRange_sound crossingChunk10 (by omega) (by omega)
      ·
        by_cases h11 : i < 288
        ·
          exact checkRange_sound crossingChunk11 (by omega) (by omega)
        ·
          exact checkRange_sound crossingChunk12 (by omega) (by omega)

theorem groupChunk0 : checkRange 0 16 groupCheck = true := by decide
theorem groupChunk1 : checkRange 16 16 groupCheck = true := by decide
theorem groupChunk2 : checkRange 32 16 groupCheck = true := by decide
theorem groupChunk3 : checkRange 48 16 groupCheck = true := by decide
theorem groupChunk4 : checkRange 64 16 groupCheck = true := by decide
theorem groupChunk5 : checkRange 80 16 groupCheck = true := by decide
theorem groupChunk6 : checkRange 96 16 groupCheck = true := by decide
theorem groupChunk7 : checkRange 112 16 groupCheck = true := by decide
theorem groupChunk8 : checkRange 128 16 groupCheck = true := by decide

theorem groupCheck_valid (i : Nat) (hi : i < 144) : groupCheck i = true := by
  by_cases h0 : i < 64
  ·
    by_cases h1 : i < 32
    ·
      by_cases h2 : i < 16
      ·
        exact checkRange_sound groupChunk0 (by omega) (by omega)
      ·
        exact checkRange_sound groupChunk1 (by omega) (by omega)
    ·
      by_cases h3 : i < 48
      ·
        exact checkRange_sound groupChunk2 (by omega) (by omega)
      ·
        exact checkRange_sound groupChunk3 (by omega) (by omega)
  ·
    by_cases h4 : i < 96
    ·
      by_cases h5 : i < 80
      ·
        exact checkRange_sound groupChunk4 (by omega) (by omega)
      ·
        exact checkRange_sound groupChunk5 (by omega) (by omega)
    ·
      by_cases h6 : i < 112
      ·
        exact checkRange_sound groupChunk6 (by omega) (by omega)
      ·
        by_cases h7 : i < 128
        ·
          exact checkRange_sound groupChunk7 (by omega) (by omega)
        ·
          exact checkRange_sound groupChunk8 (by omega) (by omega)


/-- All finite combinatorial checks of this drawing hold, with exact Euler
characteristic -2 and all the prescribed parity groups. -/
theorem explicitDrawingCertificate :
    (∀ i : Nat, i < 614 → edgeCheck i = true) ∧
    (∀ i : Nat, i < 306 → rotationCheck i = true) ∧
    (∀ i : Nat, i < 1228 → dartCheck i = true) ∧
    (∀ i : Nat, i < 306 → faceCheck i = true) ∧
    (∀ i : Nat, i < 12 → pathCheck i = true) ∧
    (∀ i : Nat, i < 306 → connectedCheck i = true) ∧
    (∀ i : Nat, i < 306 → crossingCheck i = true) ∧
    (∀ i : Nat, i < 144 → groupCheck i = true) ∧
    (Int.ofNat vCount - Int.ofNat eCount + Int.ofNat fCount = -2) := by
  exact ⟨edgeCheck_valid, rotationCheck_valid, dartCheck_valid, faceCheck_valid,
    pathCheck_valid, connectedCheck_valid, crossingCheck_valid, groupCheck_valid,
    exactDataCounts.2.2.2.2.2.2⟩

#print axioms explicitDrawingCertificate

end HananiTutteGenusThree.Planarization
