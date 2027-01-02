import HananiTutteGenusThree.PlanarizationCertificate

namespace HananiTutteGenusThree.Planarization

set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

def rotPos (d : Nat) : Nat := (row rotations (tail d)).idxOf d

def prevDart (d : Nat) : Nat :=
  let r := row rotations (tail d)
  lg r ((rotPos d + r.length - 1) % r.length)

/-- Exact finite permutation and inverse-coordinate relations needed to identify the data
with the general ribbon triangulation. -/
def DartProps (d : Nat) : Prop :=
  tail d < 306 ∧ rev d < 1228 ∧ nextDart d < 1228 ∧ prevDart d < 1228 ∧
  nextDart (prevDart d) = d ∧ prevDart (nextDart d) = d ∧ rev (rev d) = d ∧
  tail (nextDart d) = tail d ∧ tail (rev d) ≠ tail d ∧
  ng faceOf d < 306 ∧ ng faceOf (faceNext d) = ng faceOf d ∧
  rotPos d < (row rotations (tail d)).length ∧ lg (row rotations (tail d)) (rotPos d) = d ∧
  ng facePos d < (row faces (ng faceOf d)).length ∧
  lg (row faces (ng faceOf d)) (ng facePos d) = d

instance (d : Nat) : Decidable (DartProps d) := by unfold DartProps; infer_instance

def dartPropsCheck (d : Nat) : Bool := decide (DartProps d)

def VertexRowProps (v i : Nat) : Prop :=
  let r := row rotations v
  let d := lg r i
  d < 1228 ∧ tail d = v ∧ rotPos d = i ∧ nextDart d = lg r ((i+1)%r.length)
instance (v i : Nat) : Decidable (VertexRowProps v i) := by unfold VertexRowProps; infer_instance

def FaceRowProps (f i : Nat) : Prop :=
  let r := row faces f
  let d := lg r i
  d < 1228 ∧ ng faceOf d = f ∧ ng facePos d = i ∧ faceNext d = lg r ((i+1)%r.length)
instance (f i : Nat) : Decidable (FaceRowProps f i) := by unfold FaceRowProps; infer_instance

def vertexRowCheck (v : Nat) : Bool :=
  let n := (row rotations v).length
  decide (2 ≤ n) && checkRange 0 n (fun i => decide (VertexRowProps v i))

def faceRowCheck (f : Nat) : Bool :=
  let n := (row faces f).length
  decide (2 ≤ n) && checkRange 0 n (fun i => decide (FaceRowProps f i))

def ParentProps (v : Nat) : Prop :=
  let d := ng parentDart v
  v=0 ∨ (d < 1228 ∧ tail d = v ∧ ng distanceToRoot (head d) < ng distanceToRoot v)
instance (v : Nat) : Decidable (ParentProps v) := by unfold ParentProps; infer_instance

def parentPropsCheck (v : Nat) : Bool := decide (ParentProps v)

theorem dartPropsChunk0 : checkRange 0 16 dartPropsCheck = true := by decide
theorem dartPropsChunk1 : checkRange 16 16 dartPropsCheck = true := by decide
theorem dartPropsChunk2 : checkRange 32 16 dartPropsCheck = true := by decide
theorem dartPropsChunk3 : checkRange 48 16 dartPropsCheck = true := by decide
theorem dartPropsChunk4 : checkRange 64 16 dartPropsCheck = true := by decide
theorem dartPropsChunk5 : checkRange 80 16 dartPropsCheck = true := by decide
theorem dartPropsChunk6 : checkRange 96 16 dartPropsCheck = true := by decide
theorem dartPropsChunk7 : checkRange 112 16 dartPropsCheck = true := by decide
theorem dartPropsChunk8 : checkRange 128 16 dartPropsCheck = true := by decide
theorem dartPropsChunk9 : checkRange 144 16 dartPropsCheck = true := by decide
theorem dartPropsChunk10 : checkRange 160 16 dartPropsCheck = true := by decide
theorem dartPropsChunk11 : checkRange 176 16 dartPropsCheck = true := by decide
theorem dartPropsChunk12 : checkRange 192 16 dartPropsCheck = true := by decide
theorem dartPropsChunk13 : checkRange 208 16 dartPropsCheck = true := by decide
theorem dartPropsChunk14 : checkRange 224 16 dartPropsCheck = true := by decide
theorem dartPropsChunk15 : checkRange 240 16 dartPropsCheck = true := by decide
theorem dartPropsChunk16 : checkRange 256 16 dartPropsCheck = true := by decide
theorem dartPropsChunk17 : checkRange 272 16 dartPropsCheck = true := by decide
theorem dartPropsChunk18 : checkRange 288 16 dartPropsCheck = true := by decide
theorem dartPropsChunk19 : checkRange 304 16 dartPropsCheck = true := by decide
theorem dartPropsChunk20 : checkRange 320 16 dartPropsCheck = true := by decide
theorem dartPropsChunk21 : checkRange 336 16 dartPropsCheck = true := by decide
theorem dartPropsChunk22 : checkRange 352 16 dartPropsCheck = true := by decide
theorem dartPropsChunk23 : checkRange 368 16 dartPropsCheck = true := by decide
theorem dartPropsChunk24 : checkRange 384 16 dartPropsCheck = true := by decide
theorem dartPropsChunk25 : checkRange 400 16 dartPropsCheck = true := by decide
theorem dartPropsChunk26 : checkRange 416 16 dartPropsCheck = true := by decide
theorem dartPropsChunk27 : checkRange 432 16 dartPropsCheck = true := by decide
theorem dartPropsChunk28 : checkRange 448 16 dartPropsCheck = true := by decide
theorem dartPropsChunk29 : checkRange 464 16 dartPropsCheck = true := by decide
theorem dartPropsChunk30 : checkRange 480 16 dartPropsCheck = true := by decide
theorem dartPropsChunk31 : checkRange 496 16 dartPropsCheck = true := by decide
theorem dartPropsChunk32 : checkRange 512 16 dartPropsCheck = true := by decide
theorem dartPropsChunk33 : checkRange 528 16 dartPropsCheck = true := by decide
theorem dartPropsChunk34 : checkRange 544 16 dartPropsCheck = true := by decide
theorem dartPropsChunk35 : checkRange 560 16 dartPropsCheck = true := by decide
theorem dartPropsChunk36 : checkRange 576 16 dartPropsCheck = true := by decide
theorem dartPropsChunk37 : checkRange 592 16 dartPropsCheck = true := by decide
theorem dartPropsChunk38 : checkRange 608 16 dartPropsCheck = true := by decide
theorem dartPropsChunk39 : checkRange 624 16 dartPropsCheck = true := by decide
theorem dartPropsChunk40 : checkRange 640 16 dartPropsCheck = true := by decide
theorem dartPropsChunk41 : checkRange 656 16 dartPropsCheck = true := by decide
theorem dartPropsChunk42 : checkRange 672 16 dartPropsCheck = true := by decide
theorem dartPropsChunk43 : checkRange 688 16 dartPropsCheck = true := by decide
theorem dartPropsChunk44 : checkRange 704 16 dartPropsCheck = true := by decide
theorem dartPropsChunk45 : checkRange 720 16 dartPropsCheck = true := by decide
theorem dartPropsChunk46 : checkRange 736 16 dartPropsCheck = true := by decide
theorem dartPropsChunk47 : checkRange 752 16 dartPropsCheck = true := by decide
theorem dartPropsChunk48 : checkRange 768 16 dartPropsCheck = true := by decide
theorem dartPropsChunk49 : checkRange 784 16 dartPropsCheck = true := by decide
theorem dartPropsChunk50 : checkRange 800 16 dartPropsCheck = true := by decide
theorem dartPropsChunk51 : checkRange 816 16 dartPropsCheck = true := by decide
theorem dartPropsChunk52 : checkRange 832 16 dartPropsCheck = true := by decide
theorem dartPropsChunk53 : checkRange 848 16 dartPropsCheck = true := by decide
theorem dartPropsChunk54 : checkRange 864 16 dartPropsCheck = true := by decide
theorem dartPropsChunk55 : checkRange 880 16 dartPropsCheck = true := by decide
theorem dartPropsChunk56 : checkRange 896 16 dartPropsCheck = true := by decide
theorem dartPropsChunk57 : checkRange 912 16 dartPropsCheck = true := by decide
theorem dartPropsChunk58 : checkRange 928 16 dartPropsCheck = true := by decide
theorem dartPropsChunk59 : checkRange 944 16 dartPropsCheck = true := by decide
theorem dartPropsChunk60 : checkRange 960 16 dartPropsCheck = true := by decide
theorem dartPropsChunk61 : checkRange 976 16 dartPropsCheck = true := by decide
theorem dartPropsChunk62 : checkRange 992 16 dartPropsCheck = true := by decide
theorem dartPropsChunk63 : checkRange 1008 16 dartPropsCheck = true := by decide
theorem dartPropsChunk64 : checkRange 1024 16 dartPropsCheck = true := by decide
theorem dartPropsChunk65 : checkRange 1040 16 dartPropsCheck = true := by decide
theorem dartPropsChunk66 : checkRange 1056 16 dartPropsCheck = true := by decide
theorem dartPropsChunk67 : checkRange 1072 16 dartPropsCheck = true := by decide
theorem dartPropsChunk68 : checkRange 1088 16 dartPropsCheck = true := by decide
theorem dartPropsChunk69 : checkRange 1104 16 dartPropsCheck = true := by decide
theorem dartPropsChunk70 : checkRange 1120 16 dartPropsCheck = true := by decide
theorem dartPropsChunk71 : checkRange 1136 16 dartPropsCheck = true := by decide
theorem dartPropsChunk72 : checkRange 1152 16 dartPropsCheck = true := by decide
theorem dartPropsChunk73 : checkRange 1168 16 dartPropsCheck = true := by decide
theorem dartPropsChunk74 : checkRange 1184 16 dartPropsCheck = true := by decide
theorem dartPropsChunk75 : checkRange 1200 16 dartPropsCheck = true := by decide
theorem dartPropsChunk76 : checkRange 1216 12 dartPropsCheck = true := by decide

theorem dartProps_valid (i : Nat) (hi : i < 1228) : dartPropsCheck i = true := by
  by_cases h0 : i < 608
  ·
      by_cases h1 : i < 304
      ·
          by_cases h2 : i < 144
          ·
              by_cases h3 : i < 64
              ·
                  by_cases h4 : i < 32
                  ·
                      by_cases h5 : i < 16
                      ·
                          exact checkRange_sound dartPropsChunk0 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk1 (by omega) (by omega)
                  ·
                      by_cases h6 : i < 48
                      ·
                          exact checkRange_sound dartPropsChunk2 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk3 (by omega) (by omega)
              ·
                  by_cases h7 : i < 96
                  ·
                      by_cases h8 : i < 80
                      ·
                          exact checkRange_sound dartPropsChunk4 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk5 (by omega) (by omega)
                  ·
                      by_cases h9 : i < 112
                      ·
                          exact checkRange_sound dartPropsChunk6 (by omega) (by omega)
                      ·
                          by_cases h10 : i < 128
                          ·
                              exact checkRange_sound dartPropsChunk7 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk8 (by omega) (by omega)
          ·
              by_cases h11 : i < 224
              ·
                  by_cases h12 : i < 176
                  ·
                      by_cases h13 : i < 160
                      ·
                          exact checkRange_sound dartPropsChunk9 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk10 (by omega) (by omega)
                  ·
                      by_cases h14 : i < 192
                      ·
                          exact checkRange_sound dartPropsChunk11 (by omega) (by omega)
                      ·
                          by_cases h15 : i < 208
                          ·
                              exact checkRange_sound dartPropsChunk12 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk13 (by omega) (by omega)
              ·
                  by_cases h16 : i < 256
                  ·
                      by_cases h17 : i < 240
                      ·
                          exact checkRange_sound dartPropsChunk14 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk15 (by omega) (by omega)
                  ·
                      by_cases h18 : i < 272
                      ·
                          exact checkRange_sound dartPropsChunk16 (by omega) (by omega)
                      ·
                          by_cases h19 : i < 288
                          ·
                              exact checkRange_sound dartPropsChunk17 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk18 (by omega) (by omega)
      ·
          by_cases h20 : i < 448
          ·
              by_cases h21 : i < 368
              ·
                  by_cases h22 : i < 336
                  ·
                      by_cases h23 : i < 320
                      ·
                          exact checkRange_sound dartPropsChunk19 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk20 (by omega) (by omega)
                  ·
                      by_cases h24 : i < 352
                      ·
                          exact checkRange_sound dartPropsChunk21 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk22 (by omega) (by omega)
              ·
                  by_cases h25 : i < 400
                  ·
                      by_cases h26 : i < 384
                      ·
                          exact checkRange_sound dartPropsChunk23 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk24 (by omega) (by omega)
                  ·
                      by_cases h27 : i < 416
                      ·
                          exact checkRange_sound dartPropsChunk25 (by omega) (by omega)
                      ·
                          by_cases h28 : i < 432
                          ·
                              exact checkRange_sound dartPropsChunk26 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk27 (by omega) (by omega)
          ·
              by_cases h29 : i < 528
              ·
                  by_cases h30 : i < 480
                  ·
                      by_cases h31 : i < 464
                      ·
                          exact checkRange_sound dartPropsChunk28 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk29 (by omega) (by omega)
                  ·
                      by_cases h32 : i < 496
                      ·
                          exact checkRange_sound dartPropsChunk30 (by omega) (by omega)
                      ·
                          by_cases h33 : i < 512
                          ·
                              exact checkRange_sound dartPropsChunk31 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk32 (by omega) (by omega)
              ·
                  by_cases h34 : i < 560
                  ·
                      by_cases h35 : i < 544
                      ·
                          exact checkRange_sound dartPropsChunk33 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk34 (by omega) (by omega)
                  ·
                      by_cases h36 : i < 576
                      ·
                          exact checkRange_sound dartPropsChunk35 (by omega) (by omega)
                      ·
                          by_cases h37 : i < 592
                          ·
                              exact checkRange_sound dartPropsChunk36 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk37 (by omega) (by omega)
  ·
      by_cases h38 : i < 912
      ·
          by_cases h39 : i < 752
          ·
              by_cases h40 : i < 672
              ·
                  by_cases h41 : i < 640
                  ·
                      by_cases h42 : i < 624
                      ·
                          exact checkRange_sound dartPropsChunk38 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk39 (by omega) (by omega)
                  ·
                      by_cases h43 : i < 656
                      ·
                          exact checkRange_sound dartPropsChunk40 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk41 (by omega) (by omega)
              ·
                  by_cases h44 : i < 704
                  ·
                      by_cases h45 : i < 688
                      ·
                          exact checkRange_sound dartPropsChunk42 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk43 (by omega) (by omega)
                  ·
                      by_cases h46 : i < 720
                      ·
                          exact checkRange_sound dartPropsChunk44 (by omega) (by omega)
                      ·
                          by_cases h47 : i < 736
                          ·
                              exact checkRange_sound dartPropsChunk45 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk46 (by omega) (by omega)
          ·
              by_cases h48 : i < 832
              ·
                  by_cases h49 : i < 784
                  ·
                      by_cases h50 : i < 768
                      ·
                          exact checkRange_sound dartPropsChunk47 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk48 (by omega) (by omega)
                  ·
                      by_cases h51 : i < 800
                      ·
                          exact checkRange_sound dartPropsChunk49 (by omega) (by omega)
                      ·
                          by_cases h52 : i < 816
                          ·
                              exact checkRange_sound dartPropsChunk50 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk51 (by omega) (by omega)
              ·
                  by_cases h53 : i < 864
                  ·
                      by_cases h54 : i < 848
                      ·
                          exact checkRange_sound dartPropsChunk52 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk53 (by omega) (by omega)
                  ·
                      by_cases h55 : i < 880
                      ·
                          exact checkRange_sound dartPropsChunk54 (by omega) (by omega)
                      ·
                          by_cases h56 : i < 896
                          ·
                              exact checkRange_sound dartPropsChunk55 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk56 (by omega) (by omega)
      ·
          by_cases h57 : i < 1072
          ·
              by_cases h58 : i < 992
              ·
                  by_cases h59 : i < 944
                  ·
                      by_cases h60 : i < 928
                      ·
                          exact checkRange_sound dartPropsChunk57 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk58 (by omega) (by omega)
                  ·
                      by_cases h61 : i < 960
                      ·
                          exact checkRange_sound dartPropsChunk59 (by omega) (by omega)
                      ·
                          by_cases h62 : i < 976
                          ·
                              exact checkRange_sound dartPropsChunk60 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk61 (by omega) (by omega)
              ·
                  by_cases h63 : i < 1024
                  ·
                      by_cases h64 : i < 1008
                      ·
                          exact checkRange_sound dartPropsChunk62 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk63 (by omega) (by omega)
                  ·
                      by_cases h65 : i < 1040
                      ·
                          exact checkRange_sound dartPropsChunk64 (by omega) (by omega)
                      ·
                          by_cases h66 : i < 1056
                          ·
                              exact checkRange_sound dartPropsChunk65 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk66 (by omega) (by omega)
          ·
              by_cases h67 : i < 1152
              ·
                  by_cases h68 : i < 1104
                  ·
                      by_cases h69 : i < 1088
                      ·
                          exact checkRange_sound dartPropsChunk67 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk68 (by omega) (by omega)
                  ·
                      by_cases h70 : i < 1120
                      ·
                          exact checkRange_sound dartPropsChunk69 (by omega) (by omega)
                      ·
                          by_cases h71 : i < 1136
                          ·
                              exact checkRange_sound dartPropsChunk70 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk71 (by omega) (by omega)
              ·
                  by_cases h72 : i < 1184
                  ·
                      by_cases h73 : i < 1168
                      ·
                          exact checkRange_sound dartPropsChunk72 (by omega) (by omega)
                      ·
                          exact checkRange_sound dartPropsChunk73 (by omega) (by omega)
                  ·
                      by_cases h74 : i < 1200
                      ·
                          exact checkRange_sound dartPropsChunk74 (by omega) (by omega)
                      ·
                          by_cases h75 : i < 1216
                          ·
                              exact checkRange_sound dartPropsChunk75 (by omega) (by omega)
                          ·
                              exact checkRange_sound dartPropsChunk76 (by omega) (by omega)

theorem vertexRowChunk0 : checkRange 0 16 vertexRowCheck = true := by decide
theorem vertexRowChunk1 : checkRange 16 16 vertexRowCheck = true := by decide
theorem vertexRowChunk2 : checkRange 32 16 vertexRowCheck = true := by decide
theorem vertexRowChunk3 : checkRange 48 16 vertexRowCheck = true := by decide
theorem vertexRowChunk4 : checkRange 64 16 vertexRowCheck = true := by decide
theorem vertexRowChunk5 : checkRange 80 16 vertexRowCheck = true := by decide
theorem vertexRowChunk6 : checkRange 96 16 vertexRowCheck = true := by decide
theorem vertexRowChunk7 : checkRange 112 16 vertexRowCheck = true := by decide
theorem vertexRowChunk8 : checkRange 128 16 vertexRowCheck = true := by decide
theorem vertexRowChunk9 : checkRange 144 16 vertexRowCheck = true := by decide
theorem vertexRowChunk10 : checkRange 160 16 vertexRowCheck = true := by decide
theorem vertexRowChunk11 : checkRange 176 16 vertexRowCheck = true := by decide
theorem vertexRowChunk12 : checkRange 192 16 vertexRowCheck = true := by decide
theorem vertexRowChunk13 : checkRange 208 16 vertexRowCheck = true := by decide
theorem vertexRowChunk14 : checkRange 224 16 vertexRowCheck = true := by decide
theorem vertexRowChunk15 : checkRange 240 16 vertexRowCheck = true := by decide
theorem vertexRowChunk16 : checkRange 256 16 vertexRowCheck = true := by decide
theorem vertexRowChunk17 : checkRange 272 16 vertexRowCheck = true := by decide
theorem vertexRowChunk18 : checkRange 288 16 vertexRowCheck = true := by decide
theorem vertexRowChunk19 : checkRange 304 2 vertexRowCheck = true := by decide

theorem vertexRow_valid (i : Nat) (hi : i < 306) : vertexRowCheck i = true := by
  by_cases h0 : i < 160
  ·
      by_cases h1 : i < 80
      ·
          by_cases h2 : i < 32
          ·
              by_cases h3 : i < 16
              ·
                  exact checkRange_sound vertexRowChunk0 (by omega) (by omega)
              ·
                  exact checkRange_sound vertexRowChunk1 (by omega) (by omega)
          ·
              by_cases h4 : i < 48
              ·
                  exact checkRange_sound vertexRowChunk2 (by omega) (by omega)
              ·
                  by_cases h5 : i < 64
                  ·
                      exact checkRange_sound vertexRowChunk3 (by omega) (by omega)
                  ·
                      exact checkRange_sound vertexRowChunk4 (by omega) (by omega)
      ·
          by_cases h6 : i < 112
          ·
              by_cases h7 : i < 96
              ·
                  exact checkRange_sound vertexRowChunk5 (by omega) (by omega)
              ·
                  exact checkRange_sound vertexRowChunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 128
              ·
                  exact checkRange_sound vertexRowChunk7 (by omega) (by omega)
              ·
                  by_cases h9 : i < 144
                  ·
                      exact checkRange_sound vertexRowChunk8 (by omega) (by omega)
                  ·
                      exact checkRange_sound vertexRowChunk9 (by omega) (by omega)
  ·
      by_cases h10 : i < 240
      ·
          by_cases h11 : i < 192
          ·
              by_cases h12 : i < 176
              ·
                  exact checkRange_sound vertexRowChunk10 (by omega) (by omega)
              ·
                  exact checkRange_sound vertexRowChunk11 (by omega) (by omega)
          ·
              by_cases h13 : i < 208
              ·
                  exact checkRange_sound vertexRowChunk12 (by omega) (by omega)
              ·
                  by_cases h14 : i < 224
                  ·
                      exact checkRange_sound vertexRowChunk13 (by omega) (by omega)
                  ·
                      exact checkRange_sound vertexRowChunk14 (by omega) (by omega)
      ·
          by_cases h15 : i < 272
          ·
              by_cases h16 : i < 256
              ·
                  exact checkRange_sound vertexRowChunk15 (by omega) (by omega)
              ·
                  exact checkRange_sound vertexRowChunk16 (by omega) (by omega)
          ·
              by_cases h17 : i < 288
              ·
                  exact checkRange_sound vertexRowChunk17 (by omega) (by omega)
              ·
                  by_cases h18 : i < 304
                  ·
                      exact checkRange_sound vertexRowChunk18 (by omega) (by omega)
                  ·
                      exact checkRange_sound vertexRowChunk19 (by omega) (by omega)

theorem faceRowChunk0 : checkRange 0 16 faceRowCheck = true := by decide
theorem faceRowChunk1 : checkRange 16 16 faceRowCheck = true := by decide
theorem faceRowChunk2 : checkRange 32 16 faceRowCheck = true := by decide
theorem faceRowChunk3 : checkRange 48 16 faceRowCheck = true := by decide
theorem faceRowChunk4 : checkRange 64 16 faceRowCheck = true := by decide
theorem faceRowChunk5 : checkRange 80 16 faceRowCheck = true := by decide
theorem faceRowChunk6 : checkRange 96 16 faceRowCheck = true := by decide
theorem faceRowChunk7 : checkRange 112 16 faceRowCheck = true := by decide
theorem faceRowChunk8 : checkRange 128 16 faceRowCheck = true := by decide
theorem faceRowChunk9 : checkRange 144 16 faceRowCheck = true := by decide
theorem faceRowChunk10 : checkRange 160 16 faceRowCheck = true := by decide
theorem faceRowChunk11 : checkRange 176 16 faceRowCheck = true := by decide
theorem faceRowChunk12 : checkRange 192 16 faceRowCheck = true := by decide
theorem faceRowChunk13 : checkRange 208 16 faceRowCheck = true := by decide
theorem faceRowChunk14 : checkRange 224 16 faceRowCheck = true := by decide
theorem faceRowChunk15 : checkRange 240 16 faceRowCheck = true := by decide
theorem faceRowChunk16 : checkRange 256 16 faceRowCheck = true := by decide
theorem faceRowChunk17 : checkRange 272 16 faceRowCheck = true := by decide
theorem faceRowChunk18 : checkRange 288 16 faceRowCheck = true := by decide
theorem faceRowChunk19 : checkRange 304 2 faceRowCheck = true := by decide

theorem faceRow_valid (i : Nat) (hi : i < 306) : faceRowCheck i = true := by
  by_cases h0 : i < 160
  ·
      by_cases h1 : i < 80
      ·
          by_cases h2 : i < 32
          ·
              by_cases h3 : i < 16
              ·
                  exact checkRange_sound faceRowChunk0 (by omega) (by omega)
              ·
                  exact checkRange_sound faceRowChunk1 (by omega) (by omega)
          ·
              by_cases h4 : i < 48
              ·
                  exact checkRange_sound faceRowChunk2 (by omega) (by omega)
              ·
                  by_cases h5 : i < 64
                  ·
                      exact checkRange_sound faceRowChunk3 (by omega) (by omega)
                  ·
                      exact checkRange_sound faceRowChunk4 (by omega) (by omega)
      ·
          by_cases h6 : i < 112
          ·
              by_cases h7 : i < 96
              ·
                  exact checkRange_sound faceRowChunk5 (by omega) (by omega)
              ·
                  exact checkRange_sound faceRowChunk6 (by omega) (by omega)
          ·
              by_cases h8 : i < 128
              ·
                  exact checkRange_sound faceRowChunk7 (by omega) (by omega)
              ·
                  by_cases h9 : i < 144
                  ·
                      exact checkRange_sound faceRowChunk8 (by omega) (by omega)
                  ·
                      exact checkRange_sound faceRowChunk9 (by omega) (by omega)
  ·
      by_cases h10 : i < 240
      ·
          by_cases h11 : i < 192
          ·
              by_cases h12 : i < 176
              ·
                  exact checkRange_sound faceRowChunk10 (by omega) (by omega)
              ·
                  exact checkRange_sound faceRowChunk11 (by omega) (by omega)
          ·
              by_cases h13 : i < 208
              ·
                  exact checkRange_sound faceRowChunk12 (by omega) (by omega)
              ·
                  by_cases h14 : i < 224
                  ·
                      exact checkRange_sound faceRowChunk13 (by omega) (by omega)
                  ·
                      exact checkRange_sound faceRowChunk14 (by omega) (by omega)
      ·
          by_cases h15 : i < 272
          ·
              by_cases h16 : i < 256
              ·
                  exact checkRange_sound faceRowChunk15 (by omega) (by omega)
              ·
                  exact checkRange_sound faceRowChunk16 (by omega) (by omega)
          ·
              by_cases h17 : i < 288
              ·
                  exact checkRange_sound faceRowChunk17 (by omega) (by omega)
              ·
                  by_cases h18 : i < 304
                  ·
                      exact checkRange_sound faceRowChunk18 (by omega) (by omega)
                  ·
                      exact checkRange_sound faceRowChunk19 (by omega) (by omega)

theorem parentPropsChunk0 : checkRange 0 32 parentPropsCheck = true := by decide
theorem parentPropsChunk1 : checkRange 32 32 parentPropsCheck = true := by decide
theorem parentPropsChunk2 : checkRange 64 32 parentPropsCheck = true := by decide
theorem parentPropsChunk3 : checkRange 96 32 parentPropsCheck = true := by decide
theorem parentPropsChunk4 : checkRange 128 32 parentPropsCheck = true := by decide
theorem parentPropsChunk5 : checkRange 160 32 parentPropsCheck = true := by decide
theorem parentPropsChunk6 : checkRange 192 32 parentPropsCheck = true := by decide
theorem parentPropsChunk7 : checkRange 224 32 parentPropsCheck = true := by decide
theorem parentPropsChunk8 : checkRange 256 32 parentPropsCheck = true := by decide
theorem parentPropsChunk9 : checkRange 288 18 parentPropsCheck = true := by decide

theorem parentProps_valid (i : Nat) (hi : i < 306) : parentPropsCheck i = true := by
  by_cases h0 : i < 160
  ·
      by_cases h1 : i < 64
      ·
          by_cases h2 : i < 32
          ·
              exact checkRange_sound parentPropsChunk0 (by omega) (by omega)
          ·
              exact checkRange_sound parentPropsChunk1 (by omega) (by omega)
      ·
          by_cases h3 : i < 96
          ·
              exact checkRange_sound parentPropsChunk2 (by omega) (by omega)
          ·
              by_cases h4 : i < 128
              ·
                  exact checkRange_sound parentPropsChunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound parentPropsChunk4 (by omega) (by omega)
  ·
      by_cases h5 : i < 224
      ·
          by_cases h6 : i < 192
          ·
              exact checkRange_sound parentPropsChunk5 (by omega) (by omega)
          ·
              exact checkRange_sound parentPropsChunk6 (by omega) (by omega)
      ·
          by_cases h7 : i < 256
          ·
              exact checkRange_sound parentPropsChunk7 (by omega) (by omega)
          ·
              by_cases h8 : i < 288
              ·
                  exact checkRange_sound parentPropsChunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound parentPropsChunk9 (by omega) (by omega)


theorem dartProps (d : Nat) (hd : d < 1228) : DartProps d :=
  of_decide_eq_true (dartProps_valid d hd)

theorem vertexRowProps (v : Nat) (hv : v < 306) :
    2 ≤ (row rotations v).length ∧
      ∀ i : Nat, i < (row rotations v).length → VertexRowProps v i := by
  have h := vertexRow_valid v hv
  simp only [vertexRowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun i hi =>
    of_decide_eq_true (checkRange_sound h.2 (by omega) (by omega))⟩

theorem faceRowProps (f : Nat) (hf : f < 306) :
    2 ≤ (row faces f).length ∧
      ∀ i : Nat, i < (row faces f).length → FaceRowProps f i := by
  have h := faceRow_valid f hf
  simp only [faceRowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun i hi =>
    of_decide_eq_true (checkRange_sound h.2 (by omega) (by omega))⟩

theorem parentProps (v : Nat) (hv : v < 306) : ParentProps v :=
  of_decide_eq_true (parentProps_valid v hv)

#print axioms dartProps
#print axioms vertexRowProps
#print axioms faceRowProps
#print axioms parentProps

end HananiTutteGenusThree.Planarization
