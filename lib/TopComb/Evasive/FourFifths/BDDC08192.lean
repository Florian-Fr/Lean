module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Cblock8192 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 128 :=
  checkRange_sound clauseCheck_sound (s:=8192) (n:=128) (by rfl)
theorem Cblock8320 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8320 128 :=
  checkRange_sound clauseCheck_sound (s:=8320) (n:=128) (by rfl)
theorem Crange8192_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8192) (n:=128) (m:=128) Cblock8192 Cblock8320
theorem Cblock8448 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8448 128 :=
  checkRange_sound clauseCheck_sound (s:=8448) (n:=128) (by rfl)
theorem Cblock8576 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8576 128 :=
  checkRange_sound clauseCheck_sound (s:=8576) (n:=128) (by rfl)
theorem Crange8448_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8448 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8448) (n:=128) (m:=128) Cblock8448 Cblock8576
theorem Crange8192_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8192) (n:=256) (m:=256) Crange8192_256 Crange8448_256
theorem Cblock8704 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8704 128 :=
  checkRange_sound clauseCheck_sound (s:=8704) (n:=128) (by rfl)
theorem Cblock8832 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8832 128 :=
  checkRange_sound clauseCheck_sound (s:=8832) (n:=128) (by rfl)
theorem Crange8704_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8704 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8704) (n:=128) (m:=128) Cblock8704 Cblock8832
theorem Cblock8960 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8960 128 :=
  checkRange_sound clauseCheck_sound (s:=8960) (n:=128) (by rfl)
theorem Cblock9088 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9088 128 :=
  checkRange_sound clauseCheck_sound (s:=9088) (n:=128) (by rfl)
theorem Crange8960_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8960 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8960) (n:=128) (m:=128) Cblock8960 Cblock9088
theorem Crange8704_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8704 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8704) (n:=256) (m:=256) Crange8704_256 Crange8960_256
theorem Crange8192_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8192) (n:=512) (m:=512) Crange8192_512 Crange8704_512
theorem Cblock9216 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9216 128 :=
  checkRange_sound clauseCheck_sound (s:=9216) (n:=128) (by rfl)
theorem Cblock9344 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9344 128 :=
  checkRange_sound clauseCheck_sound (s:=9344) (n:=128) (by rfl)
theorem Crange9216_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9216 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=9216) (n:=128) (m:=128) Cblock9216 Cblock9344
theorem Cblock9472 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9472 128 :=
  checkRange_sound clauseCheck_sound (s:=9472) (n:=128) (by rfl)
theorem Cblock9600 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9600 128 :=
  checkRange_sound clauseCheck_sound (s:=9600) (n:=128) (by rfl)
theorem Crange9472_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9472 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=9472) (n:=128) (m:=128) Cblock9472 Cblock9600
theorem Crange9216_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9216 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=9216) (n:=256) (m:=256) Crange9216_256 Crange9472_256
theorem Cblock9728 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9728 128 :=
  checkRange_sound clauseCheck_sound (s:=9728) (n:=128) (by rfl)
theorem Cblock9856 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9856 128 :=
  checkRange_sound clauseCheck_sound (s:=9856) (n:=128) (by rfl)
theorem Crange9728_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9728 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=9728) (n:=128) (m:=128) Cblock9728 Cblock9856
theorem Cblock9984 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9984 128 :=
  checkRange_sound clauseCheck_sound (s:=9984) (n:=128) (by rfl)
theorem Cblock10112 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 10112 128 :=
  checkRange_sound clauseCheck_sound (s:=10112) (n:=128) (by rfl)
theorem Crange9984_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9984 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=9984) (n:=128) (m:=128) Cblock9984 Cblock10112
theorem Crange9728_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9728 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=9728) (n:=256) (m:=256) Crange9728_256 Crange9984_256
theorem Crange9216_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 9216 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=9216) (n:=512) (m:=512) Crange9216_512 Crange9728_512
theorem Crange8192_2048 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 2048 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8192) (n:=1024) (m:=1024) Crange8192_1024 Crange9216_1024
theorem BDDC08192_ok : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 2048 := Crange8192_2048
end TopComb.Evasive.FourFifths.BDDSemantics
