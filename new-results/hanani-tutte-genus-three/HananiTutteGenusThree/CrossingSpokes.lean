import HananiTutteGenusThree.ColorPathChecks

namespace HananiTutteGenusThree.Planarization

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def incidentColor (v c : Nat) : Bool := (row rotations v).any (fun d => color d==c)

/-- At a crossing, the path reaches the vertex along one left port and leaves at the
opposite left port in the original four-dart rotation. -/
def SpokeProps (c v : Nat) : Prop :=
  let r := row rotations v
  let j := (row expandedNodes c).idxOf v
  let k := r.idxOf (node c (j-1)-1226)
  (5≤v ∧ incidentColor v c=true) →
    0<j ∧ j+1<(row expandedNodes c).length ∧ node c j=v ∧ k<4 ∧
    node c (j-1)=1226+lg r k ∧ node c (j+1)=1226+lg r ((k+2)%4)
instance (c v : Nat) : Decidable (SpokeProps c v) := by unfold SpokeProps; infer_instance

/-- The two colors alternate in the four cyclic darts, and are different. -/
def CrossingLocalProps (v : Nat) : Prop :=
  let r := row rotations v
  5≤v → r.length=4 ∧ color (lg r 0)=color (lg r 2) ∧
    color (lg r 1)=color (lg r 3) ∧ color (lg r 0)≠color (lg r 1) ∧
    (row crossingGroups (pairIndex (color (lg r 0)) (color (lg r 1)))).contains v=true
instance (v : Nat) : Decidable (CrossingLocalProps v) := by unfold CrossingLocalProps; infer_instance

def LocalColorProps (c v : Nat) : Prop :=
  let r := row rotations v
  5≤v → (incidentColor v c=true ↔ c=color (lg r 0) ∨ c=color (lg r 1))
instance (c v : Nat) : Decidable (LocalColorProps c v) := by unfold LocalColorProps; infer_instance

theorem localCrossChunk0 : checkRange 0 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk1 : checkRange 32 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk2 : checkRange 64 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk3 : checkRange 96 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk4 : checkRange 128 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk5 : checkRange 160 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk6 : checkRange 192 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk7 : checkRange 224 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk8 : checkRange 256 32 (fun v => decide (CrossingLocalProps v))=true := by decide
theorem localCrossChunk9 : checkRange 288 18 (fun v => decide (CrossingLocalProps v))=true := by decide

theorem localCross_valid (i : Nat) (hi : i<306) : ((fun v => decide (CrossingLocalProps v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localCrossChunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localCrossChunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localCrossChunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localCrossChunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localCrossChunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localCrossChunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localCrossChunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localCrossChunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localCrossChunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localCrossChunk9 (by omega) (by omega)

theorem spoke0Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 0 v))=true := by decide
theorem spoke0Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 0 v))=true := by decide

theorem spoke0_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 0 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke0Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke0Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke0Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke0Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke0Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke0Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke0Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke0Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke0Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke0Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke0Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke0Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke0Chunk12 (by omega) (by omega)

theorem localColor0Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 0 v))=true := by decide
theorem localColor0Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 0 v))=true := by decide

theorem localColor0_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 0 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor0Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor0Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor0Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor0Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor0Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor0Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor0Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor0Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor0Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor0Chunk9 (by omega) (by omega)

theorem spoke1Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 1 v))=true := by decide
theorem spoke1Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 1 v))=true := by decide

theorem spoke1_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 1 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke1Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke1Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke1Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke1Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke1Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke1Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke1Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke1Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke1Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke1Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke1Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke1Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke1Chunk12 (by omega) (by omega)

theorem localColor1Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 1 v))=true := by decide
theorem localColor1Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 1 v))=true := by decide

theorem localColor1_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 1 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor1Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor1Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor1Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor1Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor1Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor1Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor1Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor1Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor1Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor1Chunk9 (by omega) (by omega)

theorem spoke2Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 2 v))=true := by decide
theorem spoke2Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 2 v))=true := by decide

theorem spoke2_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 2 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke2Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke2Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke2Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke2Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke2Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke2Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke2Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke2Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke2Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke2Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke2Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke2Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke2Chunk12 (by omega) (by omega)

theorem localColor2Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 2 v))=true := by decide
theorem localColor2Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 2 v))=true := by decide

theorem localColor2_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 2 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor2Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor2Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor2Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor2Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor2Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor2Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor2Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor2Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor2Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor2Chunk9 (by omega) (by omega)

theorem spoke3Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 3 v))=true := by decide
theorem spoke3Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 3 v))=true := by decide

theorem spoke3_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 3 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke3Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke3Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke3Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke3Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke3Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke3Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke3Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke3Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke3Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke3Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke3Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke3Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke3Chunk12 (by omega) (by omega)

theorem localColor3Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 3 v))=true := by decide
theorem localColor3Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 3 v))=true := by decide

theorem localColor3_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 3 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor3Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor3Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor3Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor3Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor3Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor3Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor3Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor3Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor3Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor3Chunk9 (by omega) (by omega)

theorem spoke4Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 4 v))=true := by decide
theorem spoke4Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 4 v))=true := by decide

theorem spoke4_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 4 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke4Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke4Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke4Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke4Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke4Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke4Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke4Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke4Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke4Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke4Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke4Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke4Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke4Chunk12 (by omega) (by omega)

theorem localColor4Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 4 v))=true := by decide
theorem localColor4Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 4 v))=true := by decide

theorem localColor4_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 4 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor4Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor4Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor4Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor4Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor4Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor4Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor4Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor4Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor4Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor4Chunk9 (by omega) (by omega)

theorem spoke5Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 5 v))=true := by decide
theorem spoke5Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 5 v))=true := by decide

theorem spoke5_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 5 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke5Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke5Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke5Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke5Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke5Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke5Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke5Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke5Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke5Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke5Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke5Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke5Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke5Chunk12 (by omega) (by omega)

theorem localColor5Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 5 v))=true := by decide
theorem localColor5Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 5 v))=true := by decide

theorem localColor5_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 5 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor5Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor5Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor5Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor5Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor5Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor5Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor5Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor5Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor5Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor5Chunk9 (by omega) (by omega)

theorem spoke6Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 6 v))=true := by decide
theorem spoke6Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 6 v))=true := by decide

theorem spoke6_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 6 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke6Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke6Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke6Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke6Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke6Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke6Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke6Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke6Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke6Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke6Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke6Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke6Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke6Chunk12 (by omega) (by omega)

theorem localColor6Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 6 v))=true := by decide
theorem localColor6Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 6 v))=true := by decide

theorem localColor6_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 6 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor6Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor6Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor6Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor6Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor6Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor6Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor6Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor6Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor6Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor6Chunk9 (by omega) (by omega)

theorem spoke7Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 7 v))=true := by decide
theorem spoke7Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 7 v))=true := by decide

theorem spoke7_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 7 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke7Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke7Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke7Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke7Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke7Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke7Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke7Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke7Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke7Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke7Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke7Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke7Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke7Chunk12 (by omega) (by omega)

theorem localColor7Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 7 v))=true := by decide
theorem localColor7Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 7 v))=true := by decide

theorem localColor7_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 7 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor7Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor7Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor7Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor7Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor7Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor7Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor7Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor7Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor7Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor7Chunk9 (by omega) (by omega)

theorem spoke8Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 8 v))=true := by decide
theorem spoke8Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 8 v))=true := by decide

theorem spoke8_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 8 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke8Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke8Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke8Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke8Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke8Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke8Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke8Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke8Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke8Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke8Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke8Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke8Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke8Chunk12 (by omega) (by omega)

theorem localColor8Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 8 v))=true := by decide
theorem localColor8Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 8 v))=true := by decide

theorem localColor8_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 8 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor8Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor8Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor8Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor8Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor8Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor8Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor8Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor8Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor8Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor8Chunk9 (by omega) (by omega)

theorem spoke9Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 9 v))=true := by decide
theorem spoke9Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 9 v))=true := by decide

theorem spoke9_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 9 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke9Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke9Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke9Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke9Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke9Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke9Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke9Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke9Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke9Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke9Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke9Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke9Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke9Chunk12 (by omega) (by omega)

theorem localColor9Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 9 v))=true := by decide
theorem localColor9Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 9 v))=true := by decide

theorem localColor9_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 9 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor9Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor9Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor9Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor9Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor9Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor9Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor9Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor9Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor9Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor9Chunk9 (by omega) (by omega)

theorem spoke10Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 10 v))=true := by decide
theorem spoke10Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 10 v))=true := by decide

theorem spoke10_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 10 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke10Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke10Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke10Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke10Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke10Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke10Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke10Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke10Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke10Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke10Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke10Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke10Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke10Chunk12 (by omega) (by omega)

theorem localColor10Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 10 v))=true := by decide
theorem localColor10Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 10 v))=true := by decide

theorem localColor10_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 10 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor10Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor10Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor10Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor10Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor10Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor10Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor10Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor10Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor10Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor10Chunk9 (by omega) (by omega)

theorem spoke11Chunk0 : checkRange 0 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk1 : checkRange 24 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk2 : checkRange 48 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk3 : checkRange 72 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk4 : checkRange 96 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk5 : checkRange 120 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk6 : checkRange 144 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk7 : checkRange 168 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk8 : checkRange 192 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk9 : checkRange 216 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk10 : checkRange 240 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk11 : checkRange 264 24 (fun v => decide (SpokeProps 11 v))=true := by decide
theorem spoke11Chunk12 : checkRange 288 18 (fun v => decide (SpokeProps 11 v))=true := by decide

theorem spoke11_valid (i : Nat) (hi : i<306) : ((fun v => decide (SpokeProps 11 v))) i=true := by
  by_cases h0 : i<144
  ·
      by_cases h1 : i<72
      ·
          by_cases h2 : i<24
          ·
              exact checkRange_sound spoke11Chunk0 (by omega) (by omega)
          ·
              by_cases h3 : i<48
              ·
                  exact checkRange_sound spoke11Chunk1 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke11Chunk2 (by omega) (by omega)
      ·
          by_cases h4 : i<96
          ·
              exact checkRange_sound spoke11Chunk3 (by omega) (by omega)
          ·
              by_cases h5 : i<120
              ·
                  exact checkRange_sound spoke11Chunk4 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke11Chunk5 (by omega) (by omega)
  ·
      by_cases h6 : i<216
      ·
          by_cases h7 : i<168
          ·
              exact checkRange_sound spoke11Chunk6 (by omega) (by omega)
          ·
              by_cases h8 : i<192
              ·
                  exact checkRange_sound spoke11Chunk7 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke11Chunk8 (by omega) (by omega)
      ·
          by_cases h9 : i<264
          ·
              by_cases h10 : i<240
              ·
                  exact checkRange_sound spoke11Chunk9 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke11Chunk10 (by omega) (by omega)
          ·
              by_cases h11 : i<288
              ·
                  exact checkRange_sound spoke11Chunk11 (by omega) (by omega)
              ·
                  exact checkRange_sound spoke11Chunk12 (by omega) (by omega)

theorem localColor11Chunk0 : checkRange 0 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk1 : checkRange 32 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk2 : checkRange 64 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk3 : checkRange 96 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk4 : checkRange 128 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk5 : checkRange 160 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk6 : checkRange 192 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk7 : checkRange 224 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk8 : checkRange 256 32 (fun v => decide (LocalColorProps 11 v))=true := by decide
theorem localColor11Chunk9 : checkRange 288 18 (fun v => decide (LocalColorProps 11 v))=true := by decide

theorem localColor11_valid (i : Nat) (hi : i<306) : ((fun v => decide (LocalColorProps 11 v))) i=true := by
  by_cases h0 : i<160
  ·
      by_cases h1 : i<64
      ·
          by_cases h2 : i<32
          ·
              exact checkRange_sound localColor11Chunk0 (by omega) (by omega)
          ·
              exact checkRange_sound localColor11Chunk1 (by omega) (by omega)
      ·
          by_cases h3 : i<96
          ·
              exact checkRange_sound localColor11Chunk2 (by omega) (by omega)
          ·
              by_cases h4 : i<128
              ·
                  exact checkRange_sound localColor11Chunk3 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor11Chunk4 (by omega) (by omega)
  ·
      by_cases h5 : i<224
      ·
          by_cases h6 : i<192
          ·
              exact checkRange_sound localColor11Chunk5 (by omega) (by omega)
          ·
              exact checkRange_sound localColor11Chunk6 (by omega) (by omega)
      ·
          by_cases h7 : i<256
          ·
              exact checkRange_sound localColor11Chunk7 (by omega) (by omega)
          ·
              by_cases h8 : i<288
              ·
                  exact checkRange_sound localColor11Chunk8 (by omega) (by omega)
              ·
                  exact checkRange_sound localColor11Chunk9 (by omega) (by omega)

theorem spokeProps (c v : Nat) (hc:c<12) (hv:v<306) : SpokeProps c v := by
  by_cases h0 : c=0
  · subst c
    exact of_decide_eq_true (spoke0_valid v hv)
  ·
    by_cases h1 : c=1
    · subst c
      exact of_decide_eq_true (spoke1_valid v hv)
    ·
      by_cases h2 : c=2
      · subst c
        exact of_decide_eq_true (spoke2_valid v hv)
      ·
        by_cases h3 : c=3
        · subst c
          exact of_decide_eq_true (spoke3_valid v hv)
        ·
          by_cases h4 : c=4
          · subst c
            exact of_decide_eq_true (spoke4_valid v hv)
          ·
            by_cases h5 : c=5
            · subst c
              exact of_decide_eq_true (spoke5_valid v hv)
            ·
              by_cases h6 : c=6
              · subst c
                exact of_decide_eq_true (spoke6_valid v hv)
              ·
                by_cases h7 : c=7
                · subst c
                  exact of_decide_eq_true (spoke7_valid v hv)
                ·
                  by_cases h8 : c=8
                  · subst c
                    exact of_decide_eq_true (spoke8_valid v hv)
                  ·
                    by_cases h9 : c=9
                    · subst c
                      exact of_decide_eq_true (spoke9_valid v hv)
                    ·
                      by_cases h10 : c=10
                      · subst c
                        exact of_decide_eq_true (spoke10_valid v hv)
                      ·
                        have hlast:c=11 := by omega
                        subst c
                        exact of_decide_eq_true (spoke11_valid v hv)

theorem localColorProps (c v : Nat) (hc:c<12) (hv:v<306) : LocalColorProps c v := by
  by_cases h0 : c=0
  · subst c
    exact of_decide_eq_true (localColor0_valid v hv)
  ·
    by_cases h1 : c=1
    · subst c
      exact of_decide_eq_true (localColor1_valid v hv)
    ·
      by_cases h2 : c=2
      · subst c
        exact of_decide_eq_true (localColor2_valid v hv)
      ·
        by_cases h3 : c=3
        · subst c
          exact of_decide_eq_true (localColor3_valid v hv)
        ·
          by_cases h4 : c=4
          · subst c
            exact of_decide_eq_true (localColor4_valid v hv)
          ·
            by_cases h5 : c=5
            · subst c
              exact of_decide_eq_true (localColor5_valid v hv)
            ·
              by_cases h6 : c=6
              · subst c
                exact of_decide_eq_true (localColor6_valid v hv)
              ·
                by_cases h7 : c=7
                · subst c
                  exact of_decide_eq_true (localColor7_valid v hv)
                ·
                  by_cases h8 : c=8
                  · subst c
                    exact of_decide_eq_true (localColor8_valid v hv)
                  ·
                    by_cases h9 : c=9
                    · subst c
                      exact of_decide_eq_true (localColor9_valid v hv)
                    ·
                      by_cases h10 : c=10
                      · subst c
                        exact of_decide_eq_true (localColor10_valid v hv)
                      ·
                        have hlast:c=11 := by omega
                        subst c
                        exact of_decide_eq_true (localColor11_valid v hv)


theorem crossingLocalProps (v : Nat) (hv:v<306) : CrossingLocalProps v :=
  of_decide_eq_true (localCross_valid v hv)

#print axioms spokeProps
#print axioms crossingLocalProps
#print axioms localColorProps

end HananiTutteGenusThree.Planarization
