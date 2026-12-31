module

public import TopComb.Evasive.FourFifths.BDDN00000
public import TopComb.Evasive.FourFifths.BDDN02048
public import TopComb.Evasive.FourFifths.BDDN04096
public import TopComb.Evasive.FourFifths.BDDN06144
public import TopComb.Evasive.FourFifths.BDDN08192
public import TopComb.Evasive.FourFifths.BDDC00000
public import TopComb.Evasive.FourFifths.BDDC02048
public import TopComb.Evasive.FourFifths.BDDC04096
public import TopComb.Evasive.FourFifths.BDDC06144
public import TopComb.Evasive.FourFifths.BDDC08192
public import TopComb.Evasive.FourFifths.BDDC10240
public import TopComb.Evasive.FourFifths.BDDC12288
public import TopComb.Evasive.FourFifths.BDDC14336
public import TopComb.Evasive.FourFifths.BDDC16384
public import TopComb.Evasive.FourFifths.BDDC18432
public import TopComb.Evasive.FourFifths.BDDC20480
public import TopComb.Evasive.FourFifths.BDDC22528
public import TopComb.Evasive.FourFifths.BDDC24576
public import TopComb.Evasive.FourFifths.BDDC26624
public import TopComb.Evasive.FourFifths.BDDC28672
public import TopComb.Evasive.FourFifths.BDDC30720
public import TopComb.Evasive.FourFifths.BDDC32768
public import TopComb.Evasive.FourFifths.BDDC34816
public import TopComb.Evasive.FourFifths.BDDC36864

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Ntotal0_4096 : AllRange (fun i => nodeOK eqData nodeAt i) 0 4096 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=0) (n:=2048) (m:=2048) BDDN00000_ok BDDN02048_ok
theorem Ntotal6144_2652 : AllRange (fun i => nodeOK eqData nodeAt i) 6144 2652 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6144) (n:=2048) (m:=604) BDDN06144_ok BDDN08192_ok
theorem Ntotal4096_4700 : AllRange (fun i => nodeOK eqData nodeAt i) 4096 4700 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4096) (n:=2048) (m:=2652) BDDN04096_ok Ntotal6144_2652
theorem Ntotal0_8796 : AllRange (fun i => nodeOK eqData nodeAt i) 0 8796 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=0) (n:=4096) (m:=4700) Ntotal0_4096 Ntotal4096_4700
theorem allN : AllRange (fun i => nodeOK eqData nodeAt i) 0 8796 := Ntotal0_8796
theorem Ctotal0_4096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 0 4096 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=0) (n:=2048) (m:=2048) BDDC00000_ok BDDC02048_ok
theorem Ctotal4096_4096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 4096 4096 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=4096) (n:=2048) (m:=2048) BDDC04096_ok BDDC06144_ok
theorem Ctotal0_8192 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 0 8192 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=0) (n:=4096) (m:=4096) Ctotal0_4096 Ctotal4096_4096
theorem Ctotal8192_4096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 4096 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8192) (n:=2048) (m:=2048) BDDC08192_ok BDDC10240_ok
theorem Ctotal14336_4096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 14336 4096 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=14336) (n:=2048) (m:=2048) BDDC14336_ok BDDC16384_ok
theorem Ctotal12288_6144 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 12288 6144 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=12288) (n:=2048) (m:=4096) BDDC12288_ok Ctotal14336_4096
theorem Ctotal8192_10240 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 8192 10240 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=8192) (n:=4096) (m:=6144) Ctotal8192_4096 Ctotal12288_6144
theorem Ctotal0_18432 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 0 18432 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=0) (n:=8192) (m:=10240) Ctotal0_8192 Ctotal8192_10240
theorem Ctotal18432_4096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 4096 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18432) (n:=2048) (m:=2048) BDDC18432_ok BDDC20480_ok
theorem Ctotal24576_4096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 24576 4096 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=24576) (n:=2048) (m:=2048) BDDC24576_ok BDDC26624_ok
theorem Ctotal22528_6144 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 22528 6144 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=22528) (n:=2048) (m:=4096) BDDC22528_ok Ctotal24576_4096
theorem Ctotal18432_10240 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 10240 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18432) (n:=4096) (m:=6144) Ctotal18432_4096 Ctotal22528_6144
theorem Ctotal28672_4096 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 28672 4096 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=28672) (n:=2048) (m:=2048) BDDC28672_ok BDDC30720_ok
theorem Ctotal34816_3232 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 34816 3232 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=34816) (n:=2048) (m:=1184) BDDC34816_ok BDDC36864_ok
theorem Ctotal32768_5280 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 32768 5280 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=32768) (n:=2048) (m:=3232) BDDC32768_ok Ctotal34816_3232
theorem Ctotal28672_9376 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 28672 9376 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=28672) (n:=4096) (m:=5280) Ctotal28672_4096 Ctotal32768_5280
theorem Ctotal18432_19616 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 18432 19616 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=18432) (n:=10240) (m:=9376) Ctotal18432_10240 Ctotal28672_9376
theorem Ctotal0_38048 : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 0 38048 :=
  allRange_join (p:=(fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i))) (s:=0) (n:=18432) (m:=19616) Ctotal0_18432 Ctotal18432_19616
theorem allC : AllRange (fun i => originClause 3754 8796 22 prefixAt eqData nodeAt rootAt originAt i = some (TopComb.Evasive.FourFifths.Certificate.fastDb i)) 0 38048 := Ctotal0_38048
end TopComb.Evasive.FourFifths.BDDSemantics
