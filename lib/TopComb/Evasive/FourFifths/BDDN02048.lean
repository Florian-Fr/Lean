module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Nblock2048 : AllRange (fun i => nodeOK eqData nodeAt i) 2048 128 :=
  checkRange_sound nodeCheck_sound (s:=2048) (n:=128) (by rfl)
theorem Nblock2176 : AllRange (fun i => nodeOK eqData nodeAt i) 2176 128 :=
  checkRange_sound nodeCheck_sound (s:=2176) (n:=128) (by rfl)
theorem Nrange2048_256 : AllRange (fun i => nodeOK eqData nodeAt i) 2048 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2048) (n:=128) (m:=128) Nblock2048 Nblock2176
theorem Nblock2304 : AllRange (fun i => nodeOK eqData nodeAt i) 2304 128 :=
  checkRange_sound nodeCheck_sound (s:=2304) (n:=128) (by rfl)
theorem Nblock2432 : AllRange (fun i => nodeOK eqData nodeAt i) 2432 128 :=
  checkRange_sound nodeCheck_sound (s:=2432) (n:=128) (by rfl)
theorem Nrange2304_256 : AllRange (fun i => nodeOK eqData nodeAt i) 2304 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2304) (n:=128) (m:=128) Nblock2304 Nblock2432
theorem Nrange2048_512 : AllRange (fun i => nodeOK eqData nodeAt i) 2048 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2048) (n:=256) (m:=256) Nrange2048_256 Nrange2304_256
theorem Nblock2560 : AllRange (fun i => nodeOK eqData nodeAt i) 2560 128 :=
  checkRange_sound nodeCheck_sound (s:=2560) (n:=128) (by rfl)
theorem Nblock2688 : AllRange (fun i => nodeOK eqData nodeAt i) 2688 128 :=
  checkRange_sound nodeCheck_sound (s:=2688) (n:=128) (by rfl)
theorem Nrange2560_256 : AllRange (fun i => nodeOK eqData nodeAt i) 2560 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2560) (n:=128) (m:=128) Nblock2560 Nblock2688
theorem Nblock2816 : AllRange (fun i => nodeOK eqData nodeAt i) 2816 128 :=
  checkRange_sound nodeCheck_sound (s:=2816) (n:=128) (by rfl)
theorem Nblock2944 : AllRange (fun i => nodeOK eqData nodeAt i) 2944 128 :=
  checkRange_sound nodeCheck_sound (s:=2944) (n:=128) (by rfl)
theorem Nrange2816_256 : AllRange (fun i => nodeOK eqData nodeAt i) 2816 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2816) (n:=128) (m:=128) Nblock2816 Nblock2944
theorem Nrange2560_512 : AllRange (fun i => nodeOK eqData nodeAt i) 2560 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2560) (n:=256) (m:=256) Nrange2560_256 Nrange2816_256
theorem Nrange2048_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 2048 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2048) (n:=512) (m:=512) Nrange2048_512 Nrange2560_512
theorem Nblock3072 : AllRange (fun i => nodeOK eqData nodeAt i) 3072 128 :=
  checkRange_sound nodeCheck_sound (s:=3072) (n:=128) (by rfl)
theorem Nblock3200 : AllRange (fun i => nodeOK eqData nodeAt i) 3200 128 :=
  checkRange_sound nodeCheck_sound (s:=3200) (n:=128) (by rfl)
theorem Nrange3072_256 : AllRange (fun i => nodeOK eqData nodeAt i) 3072 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=3072) (n:=128) (m:=128) Nblock3072 Nblock3200
theorem Nblock3328 : AllRange (fun i => nodeOK eqData nodeAt i) 3328 128 :=
  checkRange_sound nodeCheck_sound (s:=3328) (n:=128) (by rfl)
theorem Nblock3456 : AllRange (fun i => nodeOK eqData nodeAt i) 3456 128 :=
  checkRange_sound nodeCheck_sound (s:=3456) (n:=128) (by rfl)
theorem Nrange3328_256 : AllRange (fun i => nodeOK eqData nodeAt i) 3328 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=3328) (n:=128) (m:=128) Nblock3328 Nblock3456
theorem Nrange3072_512 : AllRange (fun i => nodeOK eqData nodeAt i) 3072 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=3072) (n:=256) (m:=256) Nrange3072_256 Nrange3328_256
theorem Nblock3584 : AllRange (fun i => nodeOK eqData nodeAt i) 3584 128 :=
  checkRange_sound nodeCheck_sound (s:=3584) (n:=128) (by rfl)
theorem Nblock3712 : AllRange (fun i => nodeOK eqData nodeAt i) 3712 128 :=
  checkRange_sound nodeCheck_sound (s:=3712) (n:=128) (by rfl)
theorem Nrange3584_256 : AllRange (fun i => nodeOK eqData nodeAt i) 3584 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=3584) (n:=128) (m:=128) Nblock3584 Nblock3712
theorem Nblock3840 : AllRange (fun i => nodeOK eqData nodeAt i) 3840 128 :=
  checkRange_sound nodeCheck_sound (s:=3840) (n:=128) (by rfl)
theorem Nblock3968 : AllRange (fun i => nodeOK eqData nodeAt i) 3968 128 :=
  checkRange_sound nodeCheck_sound (s:=3968) (n:=128) (by rfl)
theorem Nrange3840_256 : AllRange (fun i => nodeOK eqData nodeAt i) 3840 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=3840) (n:=128) (m:=128) Nblock3840 Nblock3968
theorem Nrange3584_512 : AllRange (fun i => nodeOK eqData nodeAt i) 3584 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=3584) (n:=256) (m:=256) Nrange3584_256 Nrange3840_256
theorem Nrange3072_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 3072 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=3072) (n:=512) (m:=512) Nrange3072_512 Nrange3584_512
theorem Nrange2048_2048 : AllRange (fun i => nodeOK eqData nodeAt i) 2048 2048 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=2048) (n:=1024) (m:=1024) Nrange2048_1024 Nrange3072_1024
theorem BDDN02048_ok : AllRange (fun i => nodeOK eqData nodeAt i) 2048 2048 := Nrange2048_2048
end TopComb.Evasive.FourFifths.BDDSemantics
