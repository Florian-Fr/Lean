module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Cblock6144 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6144 128 :=
  checkRange_sound clauseCheck_sound (s:=6144) (n:=128) (by rfl)
theorem Cblock6272 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6272 128 :=
  checkRange_sound clauseCheck_sound (s:=6272) (n:=128) (by rfl)
theorem Crange6144_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6144 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6144) (n:=128) (m:=128) Cblock6144 Cblock6272
theorem Cblock6400 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6400 128 :=
  checkRange_sound clauseCheck_sound (s:=6400) (n:=128) (by rfl)
theorem Cblock6528 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6528 128 :=
  checkRange_sound clauseCheck_sound (s:=6528) (n:=128) (by rfl)
theorem Crange6400_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6400 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6400) (n:=128) (m:=128) Cblock6400 Cblock6528
theorem Crange6144_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6144 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6144) (n:=256) (m:=256) Crange6144_256 Crange6400_256
theorem Cblock6656 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6656 128 :=
  checkRange_sound clauseCheck_sound (s:=6656) (n:=128) (by rfl)
theorem Cblock6784 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6784 128 :=
  checkRange_sound clauseCheck_sound (s:=6784) (n:=128) (by rfl)
theorem Crange6656_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6656 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6656) (n:=128) (m:=128) Cblock6656 Cblock6784
theorem Cblock6912 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6912 128 :=
  checkRange_sound clauseCheck_sound (s:=6912) (n:=128) (by rfl)
theorem Cblock7040 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7040 128 :=
  checkRange_sound clauseCheck_sound (s:=7040) (n:=128) (by rfl)
theorem Crange6912_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6912 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6912) (n:=128) (m:=128) Cblock6912 Cblock7040
theorem Crange6656_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6656 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6656) (n:=256) (m:=256) Crange6656_256 Crange6912_256
theorem Crange6144_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6144 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6144) (n:=512) (m:=512) Crange6144_512 Crange6656_512
theorem Cblock7168 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7168 128 :=
  checkRange_sound clauseCheck_sound (s:=7168) (n:=128) (by rfl)
theorem Cblock7296 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7296 128 :=
  checkRange_sound clauseCheck_sound (s:=7296) (n:=128) (by rfl)
theorem Crange7168_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7168 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=7168) (n:=128) (m:=128) Cblock7168 Cblock7296
theorem Cblock7424 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7424 128 :=
  checkRange_sound clauseCheck_sound (s:=7424) (n:=128) (by rfl)
theorem Cblock7552 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7552 128 :=
  checkRange_sound clauseCheck_sound (s:=7552) (n:=128) (by rfl)
theorem Crange7424_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7424 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=7424) (n:=128) (m:=128) Cblock7424 Cblock7552
theorem Crange7168_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7168 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=7168) (n:=256) (m:=256) Crange7168_256 Crange7424_256
theorem Cblock7680 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7680 128 :=
  checkRange_sound clauseCheck_sound (s:=7680) (n:=128) (by rfl)
theorem Cblock7808 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7808 128 :=
  checkRange_sound clauseCheck_sound (s:=7808) (n:=128) (by rfl)
theorem Crange7680_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7680 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=7680) (n:=128) (m:=128) Cblock7680 Cblock7808
theorem Cblock7936 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7936 128 :=
  checkRange_sound clauseCheck_sound (s:=7936) (n:=128) (by rfl)
theorem Cblock8064 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8064 128 :=
  checkRange_sound clauseCheck_sound (s:=8064) (n:=128) (by rfl)
theorem Crange7936_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7936 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=7936) (n:=128) (m:=128) Cblock7936 Cblock8064
theorem Crange7680_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7680 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=7680) (n:=256) (m:=256) Crange7680_256 Crange7936_256
theorem Crange7168_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 7168 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=7168) (n:=512) (m:=512) Crange7168_512 Crange7680_512
theorem Crange6144_2048 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6144 2048 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=6144) (n:=1024) (m:=1024) Crange6144_1024 Crange7168_1024
theorem BDDC06144_ok : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 6144 2048 := Crange6144_2048
end TopComb.Evasive.FourFifths.BDDSemantics
