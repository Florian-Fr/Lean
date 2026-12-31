module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Cblock18432 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 128 :=
  checkRange_sound clauseCheck_sound (s:=18432) (n:=128) (by rfl)
theorem Cblock18560 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18560 128 :=
  checkRange_sound clauseCheck_sound (s:=18560) (n:=128) (by rfl)
theorem Crange18432_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18432) (n:=128) (m:=128) Cblock18432 Cblock18560
theorem Cblock18688 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18688 128 :=
  checkRange_sound clauseCheck_sound (s:=18688) (n:=128) (by rfl)
theorem Cblock18816 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18816 128 :=
  checkRange_sound clauseCheck_sound (s:=18816) (n:=128) (by rfl)
theorem Crange18688_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18688 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18688) (n:=128) (m:=128) Cblock18688 Cblock18816
theorem Crange18432_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18432) (n:=256) (m:=256) Crange18432_256 Crange18688_256
theorem Cblock18944 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18944 128 :=
  checkRange_sound clauseCheck_sound (s:=18944) (n:=128) (by rfl)
theorem Cblock19072 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19072 128 :=
  checkRange_sound clauseCheck_sound (s:=19072) (n:=128) (by rfl)
theorem Crange18944_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18944 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18944) (n:=128) (m:=128) Cblock18944 Cblock19072
theorem Cblock19200 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19200 128 :=
  checkRange_sound clauseCheck_sound (s:=19200) (n:=128) (by rfl)
theorem Cblock19328 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19328 128 :=
  checkRange_sound clauseCheck_sound (s:=19328) (n:=128) (by rfl)
theorem Crange19200_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19200 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=19200) (n:=128) (m:=128) Cblock19200 Cblock19328
theorem Crange18944_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18944 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18944) (n:=256) (m:=256) Crange18944_256 Crange19200_256
theorem Crange18432_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18432) (n:=512) (m:=512) Crange18432_512 Crange18944_512
theorem Cblock19456 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19456 128 :=
  checkRange_sound clauseCheck_sound (s:=19456) (n:=128) (by rfl)
theorem Cblock19584 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19584 128 :=
  checkRange_sound clauseCheck_sound (s:=19584) (n:=128) (by rfl)
theorem Crange19456_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19456 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=19456) (n:=128) (m:=128) Cblock19456 Cblock19584
theorem Cblock19712 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19712 128 :=
  checkRange_sound clauseCheck_sound (s:=19712) (n:=128) (by rfl)
theorem Cblock19840 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19840 128 :=
  checkRange_sound clauseCheck_sound (s:=19840) (n:=128) (by rfl)
theorem Crange19712_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19712 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=19712) (n:=128) (m:=128) Cblock19712 Cblock19840
theorem Crange19456_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19456 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=19456) (n:=256) (m:=256) Crange19456_256 Crange19712_256
theorem Cblock19968 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19968 128 :=
  checkRange_sound clauseCheck_sound (s:=19968) (n:=128) (by rfl)
theorem Cblock20096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 20096 128 :=
  checkRange_sound clauseCheck_sound (s:=20096) (n:=128) (by rfl)
theorem Crange19968_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19968 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=19968) (n:=128) (m:=128) Cblock19968 Cblock20096
theorem Cblock20224 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 20224 128 :=
  checkRange_sound clauseCheck_sound (s:=20224) (n:=128) (by rfl)
theorem Cblock20352 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 20352 128 :=
  checkRange_sound clauseCheck_sound (s:=20352) (n:=128) (by rfl)
theorem Crange20224_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 20224 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=20224) (n:=128) (m:=128) Cblock20224 Cblock20352
theorem Crange19968_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19968 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=19968) (n:=256) (m:=256) Crange19968_256 Crange20224_256
theorem Crange19456_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 19456 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=19456) (n:=512) (m:=512) Crange19456_512 Crange19968_512
theorem Crange18432_2048 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 2048 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18432) (n:=1024) (m:=1024) Crange18432_1024 Crange19456_1024
theorem BDDC18432_ok : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 2048 := Crange18432_2048
end TopComb.Evasive.FourFifths.BDDSemantics
