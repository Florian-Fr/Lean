module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Nblock4096 : AllRange (fun i => nodeOK eqData nodeAt i) 4096 128 :=
  checkRange_sound nodeCheck_sound (s:=4096) (n:=128) (by rfl)
theorem Nblock4224 : AllRange (fun i => nodeOK eqData nodeAt i) 4224 128 :=
  checkRange_sound nodeCheck_sound (s:=4224) (n:=128) (by rfl)
theorem Nrange4096_256 : AllRange (fun i => nodeOK eqData nodeAt i) 4096 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4096) (n:=128) (m:=128) Nblock4096 Nblock4224
theorem Nblock4352 : AllRange (fun i => nodeOK eqData nodeAt i) 4352 128 :=
  checkRange_sound nodeCheck_sound (s:=4352) (n:=128) (by rfl)
theorem Nblock4480 : AllRange (fun i => nodeOK eqData nodeAt i) 4480 128 :=
  checkRange_sound nodeCheck_sound (s:=4480) (n:=128) (by rfl)
theorem Nrange4352_256 : AllRange (fun i => nodeOK eqData nodeAt i) 4352 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4352) (n:=128) (m:=128) Nblock4352 Nblock4480
theorem Nrange4096_512 : AllRange (fun i => nodeOK eqData nodeAt i) 4096 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4096) (n:=256) (m:=256) Nrange4096_256 Nrange4352_256
theorem Nblock4608 : AllRange (fun i => nodeOK eqData nodeAt i) 4608 128 :=
  checkRange_sound nodeCheck_sound (s:=4608) (n:=128) (by rfl)
theorem Nblock4736 : AllRange (fun i => nodeOK eqData nodeAt i) 4736 128 :=
  checkRange_sound nodeCheck_sound (s:=4736) (n:=128) (by rfl)
theorem Nrange4608_256 : AllRange (fun i => nodeOK eqData nodeAt i) 4608 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4608) (n:=128) (m:=128) Nblock4608 Nblock4736
theorem Nblock4864 : AllRange (fun i => nodeOK eqData nodeAt i) 4864 128 :=
  checkRange_sound nodeCheck_sound (s:=4864) (n:=128) (by rfl)
theorem Nblock4992 : AllRange (fun i => nodeOK eqData nodeAt i) 4992 128 :=
  checkRange_sound nodeCheck_sound (s:=4992) (n:=128) (by rfl)
theorem Nrange4864_256 : AllRange (fun i => nodeOK eqData nodeAt i) 4864 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4864) (n:=128) (m:=128) Nblock4864 Nblock4992
theorem Nrange4608_512 : AllRange (fun i => nodeOK eqData nodeAt i) 4608 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4608) (n:=256) (m:=256) Nrange4608_256 Nrange4864_256
theorem Nrange4096_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 4096 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4096) (n:=512) (m:=512) Nrange4096_512 Nrange4608_512
theorem Nblock5120 : AllRange (fun i => nodeOK eqData nodeAt i) 5120 128 :=
  checkRange_sound nodeCheck_sound (s:=5120) (n:=128) (by rfl)
theorem Nblock5248 : AllRange (fun i => nodeOK eqData nodeAt i) 5248 128 :=
  checkRange_sound nodeCheck_sound (s:=5248) (n:=128) (by rfl)
theorem Nrange5120_256 : AllRange (fun i => nodeOK eqData nodeAt i) 5120 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=5120) (n:=128) (m:=128) Nblock5120 Nblock5248
theorem Nblock5376 : AllRange (fun i => nodeOK eqData nodeAt i) 5376 128 :=
  checkRange_sound nodeCheck_sound (s:=5376) (n:=128) (by rfl)
theorem Nblock5504 : AllRange (fun i => nodeOK eqData nodeAt i) 5504 128 :=
  checkRange_sound nodeCheck_sound (s:=5504) (n:=128) (by rfl)
theorem Nrange5376_256 : AllRange (fun i => nodeOK eqData nodeAt i) 5376 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=5376) (n:=128) (m:=128) Nblock5376 Nblock5504
theorem Nrange5120_512 : AllRange (fun i => nodeOK eqData nodeAt i) 5120 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=5120) (n:=256) (m:=256) Nrange5120_256 Nrange5376_256
theorem Nblock5632 : AllRange (fun i => nodeOK eqData nodeAt i) 5632 128 :=
  checkRange_sound nodeCheck_sound (s:=5632) (n:=128) (by rfl)
theorem Nblock5760 : AllRange (fun i => nodeOK eqData nodeAt i) 5760 128 :=
  checkRange_sound nodeCheck_sound (s:=5760) (n:=128) (by rfl)
theorem Nrange5632_256 : AllRange (fun i => nodeOK eqData nodeAt i) 5632 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=5632) (n:=128) (m:=128) Nblock5632 Nblock5760
theorem Nblock5888 : AllRange (fun i => nodeOK eqData nodeAt i) 5888 128 :=
  checkRange_sound nodeCheck_sound (s:=5888) (n:=128) (by rfl)
theorem Nblock6016 : AllRange (fun i => nodeOK eqData nodeAt i) 6016 128 :=
  checkRange_sound nodeCheck_sound (s:=6016) (n:=128) (by rfl)
theorem Nrange5888_256 : AllRange (fun i => nodeOK eqData nodeAt i) 5888 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=5888) (n:=128) (m:=128) Nblock5888 Nblock6016
theorem Nrange5632_512 : AllRange (fun i => nodeOK eqData nodeAt i) 5632 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=5632) (n:=256) (m:=256) Nrange5632_256 Nrange5888_256
theorem Nrange5120_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 5120 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=5120) (n:=512) (m:=512) Nrange5120_512 Nrange5632_512
theorem Nrange4096_2048 : AllRange (fun i => nodeOK eqData nodeAt i) 4096 2048 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=4096) (n:=1024) (m:=1024) Nrange4096_1024 Nrange5120_1024
theorem BDDN04096_ok : AllRange (fun i => nodeOK eqData nodeAt i) 4096 2048 := Nrange4096_2048
end TopComb.Evasive.FourFifths.BDDSemantics
