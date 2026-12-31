module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Cblock30720 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30720 128 :=
  checkRange_sound clauseCheck_sound (s:=30720) (n:=128) (by rfl)
theorem Cblock30848 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30848 128 :=
  checkRange_sound clauseCheck_sound (s:=30848) (n:=128) (by rfl)
theorem Crange30720_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30720 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=30720) (n:=128) (m:=128) Cblock30720 Cblock30848
theorem Cblock30976 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30976 128 :=
  checkRange_sound clauseCheck_sound (s:=30976) (n:=128) (by rfl)
theorem Cblock31104 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31104 128 :=
  checkRange_sound clauseCheck_sound (s:=31104) (n:=128) (by rfl)
theorem Crange30976_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30976 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=30976) (n:=128) (m:=128) Cblock30976 Cblock31104
theorem Crange30720_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30720 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=30720) (n:=256) (m:=256) Crange30720_256 Crange30976_256
theorem Cblock31232 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31232 128 :=
  checkRange_sound clauseCheck_sound (s:=31232) (n:=128) (by rfl)
theorem Cblock31360 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31360 128 :=
  checkRange_sound clauseCheck_sound (s:=31360) (n:=128) (by rfl)
theorem Crange31232_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31232 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=31232) (n:=128) (m:=128) Cblock31232 Cblock31360
theorem Cblock31488 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31488 128 :=
  checkRange_sound clauseCheck_sound (s:=31488) (n:=128) (by rfl)
theorem Cblock31616 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31616 128 :=
  checkRange_sound clauseCheck_sound (s:=31616) (n:=128) (by rfl)
theorem Crange31488_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31488 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=31488) (n:=128) (m:=128) Cblock31488 Cblock31616
theorem Crange31232_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31232 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=31232) (n:=256) (m:=256) Crange31232_256 Crange31488_256
theorem Crange30720_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30720 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=30720) (n:=512) (m:=512) Crange30720_512 Crange31232_512
theorem Cblock31744 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31744 128 :=
  checkRange_sound clauseCheck_sound (s:=31744) (n:=128) (by rfl)
theorem Cblock31872 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31872 128 :=
  checkRange_sound clauseCheck_sound (s:=31872) (n:=128) (by rfl)
theorem Crange31744_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31744 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=31744) (n:=128) (m:=128) Cblock31744 Cblock31872
theorem Cblock32000 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32000 128 :=
  checkRange_sound clauseCheck_sound (s:=32000) (n:=128) (by rfl)
theorem Cblock32128 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32128 128 :=
  checkRange_sound clauseCheck_sound (s:=32128) (n:=128) (by rfl)
theorem Crange32000_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32000 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=32000) (n:=128) (m:=128) Cblock32000 Cblock32128
theorem Crange31744_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31744 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=31744) (n:=256) (m:=256) Crange31744_256 Crange32000_256
theorem Cblock32256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32256 128 :=
  checkRange_sound clauseCheck_sound (s:=32256) (n:=128) (by rfl)
theorem Cblock32384 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32384 128 :=
  checkRange_sound clauseCheck_sound (s:=32384) (n:=128) (by rfl)
theorem Crange32256_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32256 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=32256) (n:=128) (m:=128) Cblock32256 Cblock32384
theorem Cblock32512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32512 128 :=
  checkRange_sound clauseCheck_sound (s:=32512) (n:=128) (by rfl)
theorem Cblock32640 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32640 128 :=
  checkRange_sound clauseCheck_sound (s:=32640) (n:=128) (by rfl)
theorem Crange32512_256 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32512 256 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=32512) (n:=128) (m:=128) Cblock32512 Cblock32640
theorem Crange32256_512 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32256 512 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=32256) (n:=256) (m:=256) Crange32256_256 Crange32512_256
theorem Crange31744_1024 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 31744 1024 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=31744) (n:=512) (m:=512) Crange31744_512 Crange32256_512
theorem Crange30720_2048 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30720 2048 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=30720) (n:=1024) (m:=1024) Crange30720_1024 Crange31744_1024
theorem BDDC30720_ok : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 30720 2048 := Crange30720_2048
end TopComb.Evasive.FourFifths.BDDSemantics
