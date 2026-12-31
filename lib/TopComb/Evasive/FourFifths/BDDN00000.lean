module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Nblock0 : AllRange (fun i => nodeOK eqData nodeAt i) 0 128 :=
  checkRange_sound nodeCheck_sound (s:=0) (n:=128) (by rfl)
theorem Nblock128 : AllRange (fun i => nodeOK eqData nodeAt i) 128 128 :=
  checkRange_sound nodeCheck_sound (s:=128) (n:=128) (by rfl)
theorem Nrange0_256 : AllRange (fun i => nodeOK eqData nodeAt i) 0 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=0) (n:=128) (m:=128) Nblock0 Nblock128
theorem Nblock256 : AllRange (fun i => nodeOK eqData nodeAt i) 256 128 :=
  checkRange_sound nodeCheck_sound (s:=256) (n:=128) (by rfl)
theorem Nblock384 : AllRange (fun i => nodeOK eqData nodeAt i) 384 128 :=
  checkRange_sound nodeCheck_sound (s:=384) (n:=128) (by rfl)
theorem Nrange256_256 : AllRange (fun i => nodeOK eqData nodeAt i) 256 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=256) (n:=128) (m:=128) Nblock256 Nblock384
theorem Nrange0_512 : AllRange (fun i => nodeOK eqData nodeAt i) 0 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=0) (n:=256) (m:=256) Nrange0_256 Nrange256_256
theorem Nblock512 : AllRange (fun i => nodeOK eqData nodeAt i) 512 128 :=
  checkRange_sound nodeCheck_sound (s:=512) (n:=128) (by rfl)
theorem Nblock640 : AllRange (fun i => nodeOK eqData nodeAt i) 640 128 :=
  checkRange_sound nodeCheck_sound (s:=640) (n:=128) (by rfl)
theorem Nrange512_256 : AllRange (fun i => nodeOK eqData nodeAt i) 512 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=512) (n:=128) (m:=128) Nblock512 Nblock640
theorem Nblock768 : AllRange (fun i => nodeOK eqData nodeAt i) 768 128 :=
  checkRange_sound nodeCheck_sound (s:=768) (n:=128) (by rfl)
theorem Nblock896 : AllRange (fun i => nodeOK eqData nodeAt i) 896 128 :=
  checkRange_sound nodeCheck_sound (s:=896) (n:=128) (by rfl)
theorem Nrange768_256 : AllRange (fun i => nodeOK eqData nodeAt i) 768 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=768) (n:=128) (m:=128) Nblock768 Nblock896
theorem Nrange512_512 : AllRange (fun i => nodeOK eqData nodeAt i) 512 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=512) (n:=256) (m:=256) Nrange512_256 Nrange768_256
theorem Nrange0_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 0 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=0) (n:=512) (m:=512) Nrange0_512 Nrange512_512
theorem Nblock1024 : AllRange (fun i => nodeOK eqData nodeAt i) 1024 128 :=
  checkRange_sound nodeCheck_sound (s:=1024) (n:=128) (by rfl)
theorem Nblock1152 : AllRange (fun i => nodeOK eqData nodeAt i) 1152 128 :=
  checkRange_sound nodeCheck_sound (s:=1152) (n:=128) (by rfl)
theorem Nrange1024_256 : AllRange (fun i => nodeOK eqData nodeAt i) 1024 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=1024) (n:=128) (m:=128) Nblock1024 Nblock1152
theorem Nblock1280 : AllRange (fun i => nodeOK eqData nodeAt i) 1280 128 :=
  checkRange_sound nodeCheck_sound (s:=1280) (n:=128) (by rfl)
theorem Nblock1408 : AllRange (fun i => nodeOK eqData nodeAt i) 1408 128 :=
  checkRange_sound nodeCheck_sound (s:=1408) (n:=128) (by rfl)
theorem Nrange1280_256 : AllRange (fun i => nodeOK eqData nodeAt i) 1280 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=1280) (n:=128) (m:=128) Nblock1280 Nblock1408
theorem Nrange1024_512 : AllRange (fun i => nodeOK eqData nodeAt i) 1024 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=1024) (n:=256) (m:=256) Nrange1024_256 Nrange1280_256
theorem Nblock1536 : AllRange (fun i => nodeOK eqData nodeAt i) 1536 128 :=
  checkRange_sound nodeCheck_sound (s:=1536) (n:=128) (by rfl)
theorem Nblock1664 : AllRange (fun i => nodeOK eqData nodeAt i) 1664 128 :=
  checkRange_sound nodeCheck_sound (s:=1664) (n:=128) (by rfl)
theorem Nrange1536_256 : AllRange (fun i => nodeOK eqData nodeAt i) 1536 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=1536) (n:=128) (m:=128) Nblock1536 Nblock1664
theorem Nblock1792 : AllRange (fun i => nodeOK eqData nodeAt i) 1792 128 :=
  checkRange_sound nodeCheck_sound (s:=1792) (n:=128) (by rfl)
theorem Nblock1920 : AllRange (fun i => nodeOK eqData nodeAt i) 1920 128 :=
  checkRange_sound nodeCheck_sound (s:=1920) (n:=128) (by rfl)
theorem Nrange1792_256 : AllRange (fun i => nodeOK eqData nodeAt i) 1792 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=1792) (n:=128) (m:=128) Nblock1792 Nblock1920
theorem Nrange1536_512 : AllRange (fun i => nodeOK eqData nodeAt i) 1536 512 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=1536) (n:=256) (m:=256) Nrange1536_256 Nrange1792_256
theorem Nrange1024_1024 : AllRange (fun i => nodeOK eqData nodeAt i) 1024 1024 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=1024) (n:=512) (m:=512) Nrange1024_512 Nrange1536_512
theorem Nrange0_2048 : AllRange (fun i => nodeOK eqData nodeAt i) 0 2048 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=0) (n:=1024) (m:=1024) Nrange0_1024 Nrange1024_1024
theorem BDDN00000_ok : AllRange (fun i => nodeOK eqData nodeAt i) 0 2048 := Nrange0_2048
end TopComb.Evasive.FourFifths.BDDSemantics
