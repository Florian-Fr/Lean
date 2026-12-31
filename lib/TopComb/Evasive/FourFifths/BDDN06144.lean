module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Nblock6144 : AllRange (fun i => nodeOK eqData nodeAt i) 6144 128 :=
  checkRange_sound nodeCheck_sound (s:=6144) (n:=128) (by rfl)
theorem Nblock6272 : AllRange (fun i => nodeOK eqData nodeAt i) 6272 128 :=
  checkRange_sound nodeCheck_sound (s:=6272) (n:=128) (by rfl)
theorem Nrange6144_256 : AllRange (fun i => nodeOK eqData nodeAt i) 6144 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6144) (n:=128) (m:=128) Nblock6144 Nblock6272
theorem Nblock6400 : AllRange (fun i => nodeOK eqData nodeAt i) 6400 128 :=
  checkRange_sound nodeCheck_sound (s:=6400) (n:=128) (by rfl)
theorem Nblock6528 : AllRange (fun i => nodeOK eqData nodeAt i) 6528 128 :=
  checkRange_sound nodeCheck_sound (s:=6528) (n:=128) (by rfl)
theorem Nrange6400_256 : AllRange (fun i => nodeOK eqData nodeAt i) 6400 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6400) (n:=128) (m:=128) Nblock6400 Nblock6528
theorem Nrange6144_512 : AllRange (fun i => nodeOK eqData nodeAt i) 6144 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6144) (n:=256) (m:=256) Nrange6144_256 Nrange6400_256
theorem Nblock6656 : AllRange (fun i => nodeOK eqData nodeAt i) 6656 128 :=
  checkRange_sound nodeCheck_sound (s:=6656) (n:=128) (by rfl)
theorem Nblock6784 : AllRange (fun i => nodeOK eqData nodeAt i) 6784 128 :=
  checkRange_sound nodeCheck_sound (s:=6784) (n:=128) (by rfl)
theorem Nrange6656_256 : AllRange (fun i => nodeOK eqData nodeAt i) 6656 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6656) (n:=128) (m:=128) Nblock6656 Nblock6784
theorem Nblock6912 : AllRange (fun i => nodeOK eqData nodeAt i) 6912 128 :=
  checkRange_sound nodeCheck_sound (s:=6912) (n:=128) (by rfl)
theorem Nblock7040 : AllRange (fun i => nodeOK eqData nodeAt i) 7040 128 :=
  checkRange_sound nodeCheck_sound (s:=7040) (n:=128) (by rfl)
theorem Nrange6912_256 : AllRange (fun i => nodeOK eqData nodeAt i) 6912 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6912) (n:=128) (m:=128) Nblock6912 Nblock7040
theorem Nrange6656_512 : AllRange (fun i => nodeOK eqData nodeAt i) 6656 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6656) (n:=256) (m:=256) Nrange6656_256 Nrange6912_256
theorem Nrange6144_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 6144 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6144) (n:=512) (m:=512) Nrange6144_512 Nrange6656_512
theorem Nblock7168 : AllRange (fun i => nodeOK eqData nodeAt i) 7168 128 :=
  checkRange_sound nodeCheck_sound (s:=7168) (n:=128) (by rfl)
theorem Nblock7296 : AllRange (fun i => nodeOK eqData nodeAt i) 7296 128 :=
  checkRange_sound nodeCheck_sound (s:=7296) (n:=128) (by rfl)
theorem Nrange7168_256 : AllRange (fun i => nodeOK eqData nodeAt i) 7168 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=7168) (n:=128) (m:=128) Nblock7168 Nblock7296
theorem Nblock7424 : AllRange (fun i => nodeOK eqData nodeAt i) 7424 128 :=
  checkRange_sound nodeCheck_sound (s:=7424) (n:=128) (by rfl)
theorem Nblock7552 : AllRange (fun i => nodeOK eqData nodeAt i) 7552 128 :=
  checkRange_sound nodeCheck_sound (s:=7552) (n:=128) (by rfl)
theorem Nrange7424_256 : AllRange (fun i => nodeOK eqData nodeAt i) 7424 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=7424) (n:=128) (m:=128) Nblock7424 Nblock7552
theorem Nrange7168_512 : AllRange (fun i => nodeOK eqData nodeAt i) 7168 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=7168) (n:=256) (m:=256) Nrange7168_256 Nrange7424_256
theorem Nblock7680 : AllRange (fun i => nodeOK eqData nodeAt i) 7680 128 :=
  checkRange_sound nodeCheck_sound (s:=7680) (n:=128) (by rfl)
theorem Nblock7808 : AllRange (fun i => nodeOK eqData nodeAt i) 7808 128 :=
  checkRange_sound nodeCheck_sound (s:=7808) (n:=128) (by rfl)
theorem Nrange7680_256 : AllRange (fun i => nodeOK eqData nodeAt i) 7680 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=7680) (n:=128) (m:=128) Nblock7680 Nblock7808
theorem Nblock7936 : AllRange (fun i => nodeOK eqData nodeAt i) 7936 128 :=
  checkRange_sound nodeCheck_sound (s:=7936) (n:=128) (by rfl)
theorem Nblock8064 : AllRange (fun i => nodeOK eqData nodeAt i) 8064 128 :=
  checkRange_sound nodeCheck_sound (s:=8064) (n:=128) (by rfl)
theorem Nrange7936_256 : AllRange (fun i => nodeOK eqData nodeAt i) 7936 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=7936) (n:=128) (m:=128) Nblock7936 Nblock8064
theorem Nrange7680_512 : AllRange (fun i => nodeOK eqData nodeAt i) 7680 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=7680) (n:=256) (m:=256) Nrange7680_256 Nrange7936_256
theorem Nrange7168_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 7168 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=7168) (n:=512) (m:=512) Nrange7168_512 Nrange7680_512
theorem Nrange6144_2048 : AllRange (fun i => nodeOK eqData nodeAt i) 6144 2048 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=6144) (n:=1024) (m:=1024) Nrange6144_1024 Nrange7168_1024
theorem BDDN06144_ok : AllRange (fun i => nodeOK eqData nodeAt i) 6144 2048 := Nrange6144_2048
end TopComb.Evasive.FourFifths.BDDSemantics
