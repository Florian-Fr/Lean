module

public import TopComb.Evasive.FourFifths.BDDCheckCore

@[expose] public section

namespace TopComb.Evasive.FourFifths.BDDSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem Nblock8192 : AllRange (fun i => nodeOK eqData nodeAt i) 8192 128 :=
  checkRange_sound nodeCheck_sound (s:=8192) (n:=128) (by rfl)
theorem Nblock8320 : AllRange (fun i => nodeOK eqData nodeAt i) 8320 128 :=
  checkRange_sound nodeCheck_sound (s:=8320) (n:=128) (by rfl)
theorem Nrange8192_256 : AllRange (fun i => nodeOK eqData nodeAt i) 8192 256 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=8192) (n:=128) (m:=128) Nblock8192 Nblock8320
theorem Nblock8448 : AllRange (fun i => nodeOK eqData nodeAt i) 8448 128 :=
  checkRange_sound nodeCheck_sound (s:=8448) (n:=128) (by rfl)
theorem Nblock8576 : AllRange (fun i => nodeOK eqData nodeAt i) 8576 128 :=
  checkRange_sound nodeCheck_sound (s:=8576) (n:=128) (by rfl)
theorem Nblock8704 : AllRange (fun i => nodeOK eqData nodeAt i) 8704 92 :=
  checkRange_sound nodeCheck_sound (s:=8704) (n:=92) (by rfl)
theorem Nrange8576_220 : AllRange (fun i => nodeOK eqData nodeAt i) 8576 220 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=8576) (n:=128) (m:=92) Nblock8576 Nblock8704
theorem Nrange8448_348 : AllRange (fun i => nodeOK eqData nodeAt i) 8448 348 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=8448) (n:=128) (m:=220) Nblock8448 Nrange8576_220
theorem Nrange8192_604 : AllRange (fun i => nodeOK eqData nodeAt i) 8192 604 :=
  allRange_join (p:=(fun i => nodeOK eqData nodeAt i)) (s:=8192) (n:=256) (m:=348) Nrange8192_256 Nrange8448_348
theorem BDDN08192_ok : AllRange (fun i => nodeOK eqData nodeAt i) 8192 604 := Nrange8192_604
end TopComb.Evasive.FourFifths.BDDSemantics
