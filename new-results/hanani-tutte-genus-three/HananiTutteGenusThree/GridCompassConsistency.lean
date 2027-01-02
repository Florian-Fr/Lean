import HananiTutteGenusThree.GridOrientEdge

set_option linter.unusedVariables false

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- The four oriented incident darts of a grid interior vertex. -/
structure Compass (p : NatCoord) where
  e : Dart
  n : Dart
  w : Dart
  s : Dart
  te : tail e=.inl (toGrid p)
  tn : tail n=.inl (toGrid p)
  tw : tail w=.inl (toGrid p)
  ts : tail s=.inl (toGrid p)
  he : head e=.inl (toGrid (east p))
  hn : head n=.inl (toGrid (north p))
  hw : head w=.inl (toGrid (west p))
  hs : head s=.inl (toGrid (south p))

namespace Compass

variable {p : NatCoord}

def Pos (C : Compass p) (σ : Equiv.Perm Dart) : Prop :=
    σ C.e=C.n ∧ σ C.n=C.w ∧ σ C.w=C.s ∧ σ C.s=C.e

def Neg (C : Compass p) (σ : Equiv.Perm Dart) : Prop :=
    σ C.e=C.s ∧ σ C.s=C.w ∧ σ C.w=C.n ∧ σ C.n=C.e

theorem ne_of_bounds (C : Compass p) (h:111≤p.1 ∧ p.1≤889 ∧ 111≤p.2 ∧ p.2≤889) :
    C.e≠C.n ∧ C.n≠C.w ∧ C.w≠C.s ∧ C.s≠C.e ∧ C.e≠C.w ∧ C.n≠C.s := by
  have hge := toGrid_exact (east p) (by simp [east]; omega) (by simp [east]; omega)
  have hgn := toGrid_exact (north p) (by simp [north]; omega) (by simp [north]; omega)
  have hgw := toGrid_exact (west p) (by simp [west]; omega) (by simp [west]; omega)
  have hgs := toGrid_exact (south p) (by simp [south]; omega) (by simp [south]; omega)
  simp only [east,north,west,south] at hge hgn hgw hgs
  repeat' apply And.intro
  all_goals
    intro he
    have hh := congrArg head he
    simp only [C.he,C.hn,C.hw,C.hs,Sum.inl.injEq,east,north,west,south] at hh
    have hx := congrArg (fun z : Coord => z.1.val) hh
    have hy := congrArg (fun z : Coord => z.2.val) hh
    omega

theorem agree (C C' : Compass p) :
    C.e=C'.e ∧ C.n=C'.n ∧ C.w=C'.w ∧ C.s=C'.s :=
  ⟨dart_endpoints_injective (Prod.ext (C.te.trans C'.te.symm) (C.he.trans C'.he.symm)),
   dart_endpoints_injective (Prod.ext (C.tn.trans C'.tn.symm) (C.hn.trans C'.hn.symm)),
   dart_endpoints_injective (Prod.ext (C.tw.trans C'.tw.symm) (C.hw.trans C'.hw.symm)),
   dart_endpoints_injective (Prod.ext (C.ts.trans C'.ts.symm) (C.hs.trans C'.hs.symm))⟩

theorem from_pos (C : Compass p) (σ : Equiv.Perm Dart)
    (h:C.Pos σ ∨ C.Neg σ) (hwn:C.w≠C.n) (hws:C.w≠C.s) (hns:C.n≠C.s) :
    (σ C.e=C.n ↔ C.Pos σ) ∧ (σ C.n=C.w ↔ C.Pos σ) ∧
    (σ C.w=C.s ↔ C.Pos σ) := by
  rcases h with h|h
  · exact ⟨⟨fun _=>h,fun h=>h.1⟩,⟨fun _=>h,fun h=>h.2.1⟩,⟨fun _=>h,fun h=>h.2.2.1⟩⟩
  have hew : C.e≠C.w := by
    intro hh
    exact hns ((h.1.symm.trans (congrArg σ hh)).trans h.2.2.1).symm
  have h1 : σ C.e≠C.n := fun he => hns (he.symm.trans h.1)
  have h2 : σ C.n≠C.w := fun he => hew (h.2.2.2.symm.trans he)
  have h3 : σ C.w≠C.s := fun he => hns (h.2.2.1.symm.trans he)
  exact ⟨⟨fun H=>False.elim (h1 H),fun H=>H.1⟩,
    ⟨fun H=>False.elim (h2 H),fun H=>H.2.1⟩,⟨fun H=>False.elim (h3 H),fun H=>H.2.2.1⟩⟩

end Compass

namespace GridRotation
variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)

noncomputable def compass (b : Block) (hgood:∀ u, blockCell b u∈R.goodCells) (i j : Fin 8) :
    Compass (interiorCoord b i j) := by
  classical
  exact Classical.choice (show Nonempty (Compass (interiorCoord b i j)) from by
    obtain ⟨e,n,w,s,ht,he,hn,hw,hs,_⟩ := R.block_compass b hgood i j
    exact ⟨⟨e,n,w,s,ht e (by simp),ht n (by simp),ht w (by simp),ht s (by simp),he,hn,hw,hs⟩⟩)

theorem compass_order (b : Block) (hgood:∀ u, blockCell b u∈R.goodCells) (i j : Fin 8)
    (C : Compass (interiorCoord b i j)) :
    C.Pos R.ribbon.next ∨ C.Neg R.ribbon.next := by
  obtain ⟨e,n,w,s,ht,he,hn,hw,hs,hord⟩ := R.block_compass b hgood i j
  let C' : Compass (interiorCoord b i j) :=
    ⟨e,n,w,s,ht _ (by simp),ht _ (by simp),ht _ (by simp),ht _ (by simp),he,hn,hw,hs⟩
  obtain ⟨he',hn',hw',hs'⟩ := C.agree C'
  change C.e=e at he'; change C.n=n at hn'
  change C.w=w at hw'; change C.s=s at hs'
  simpa only [Compass.Pos,Compass.Neg,he',hn',hw',hs'] using hord

/-- Consistent orientation of two horizontally adjacent interior grid vertices. -/
theorem horizontal_compass_consistent (b : Block) (hgood:∀ u, blockCell b u∈R.goodCells)
    (i i' j : Fin 8) (hi:i.val+1=i'.val)
    (C : Compass (interiorCoord b i j)) (C' : Compass (interiorCoord b i' j)) :
    C.Pos R.ribbon.next ↔ C'.Pos R.ribbon.next := by
  have h1 := interior_bounds b i j
  have h2 := interior_bounds b i' j
  have hC := C.ne_of_bounds h1
  have hC' := C'.ne_of_bounds h2
  have ho := R.compass_order b hgood i j C
  have ho' := R.compass_order b hgood i' j C'
  let c := blockCell b (offset1 i,offset1 j)
  obtain ⟨f,_,hf⟩ := Finset.mem_image.1 (hgood (offset1 i,offset1 j))
  have he := R.faceCell_spec f
  rw [hf] at he
  obtain ⟨q1,q2,q3,_,_,_,_,_,_,_,_,_⟩ := quadrants b i j
  obtain ⟨_,_,_,q4,q5,q6,_,_,_,_,_,_⟩ := quadrants b i' j
  have hc : blockCell b (offset0 i',offset1 j)=c := by congr 1; exact Prod.ext (Fin.ext hi.symm) rfl
  rw [hc] at q4 q5 q6
  have hr : rev C.e=C'.w := by
    apply dart_endpoints_injective
    apply Prod.ext
    · change head C.e=tail C'.w
      rw [C.he,C'.tw,←q2,←q4]
    · change head (rev C.e)=head C'.w
      rw [head_rev,C.te,C'.hw,←q1,←q5]
  have hp := R.shortFace_corner_direction f c he false false C.e C.n
    (C.te.trans (congrArg Sum.inl q1.symm)) (C.tn.trans (congrArg Sum.inl q1.symm))
    (C.he.trans (congrArg Sum.inl q2.symm)) (C.hn.trans (congrArg Sum.inl q3.symm))
  have hq := R.shortFace_corner_direction f c he true false C'.w C'.n
    (C'.tw.trans (congrArg Sum.inl q4.symm)) (C'.tn.trans (congrArg Sum.inl q4.symm))
    (C'.hw.trans (congrArg Sum.inl q5.symm)) (C'.hn.trans (congrArg Sum.inl q6.symm))
  have hed := R.facial_edge_orientation f C.e C.n C'.w C'.n hr (C'.tw.trans C'.tn.symm)
    (C.te.trans C.tn.symm) hp hq hC.1 hC'.2.1.symm
  rcases ho with ho|ho <;> rcases ho' with ho'|ho'
  · exact ⟨fun _=>ho',fun _=>ho⟩
  · rcases hed with hed|hed
    · exact False.elim (hC'.2.2.2.2.1 (ho'.2.2.2.symm.trans hed.2))
    · exact False.elim (hC.2.2.2.2.1 (hed.1.symm.trans ho.2.1))
  · rcases hed with hed|hed
    · exact False.elim (hC.2.2.2.2.2 (hed.1.symm.trans ho.1))
    · exact False.elim (hC'.2.2.2.2.2 (hed.2.symm.trans ho'.2.2.1))
  · constructor
    · intro hp
      exact False.elim (hC.2.2.2.2.2 (hp.1.symm.trans ho.1))
    · intro hp
      exact False.elim (hC'.2.2.2.2.2 (hp.1.symm.trans ho'.1))

/-- Consistent orientation of two vertically adjacent interior grid vertices. -/
theorem vertical_compass_consistent (b : Block) (hgood:∀ u, blockCell b u∈R.goodCells)
    (i j j' : Fin 8) (hj:j.val+1=j'.val)
    (C : Compass (interiorCoord b i j)) (C' : Compass (interiorCoord b i j')) :
    C.Pos R.ribbon.next ↔ C'.Pos R.ribbon.next := by
  have hC := C.ne_of_bounds (interior_bounds b i j)
  have hC' := C'.ne_of_bounds (interior_bounds b i j')
  have ho := R.compass_order b hgood i j C
  have ho' := R.compass_order b hgood i j' C'
  let c := blockCell b (offset1 i,offset1 j)
  obtain ⟨f,_,hf⟩ := Finset.mem_image.1 (hgood (offset1 i,offset1 j))
  have he := R.faceCell_spec f
  rw [hf] at he
  obtain ⟨q1,q2,q3,_,_,_,_,_,_,_,_,_⟩ := quadrants b i j
  obtain ⟨_,_,_,_,_,_,_,_,_,q4,q5,q6⟩ := quadrants b i j'
  have hc : blockCell b (offset1 i,offset0 j')=c := by congr 1; exact Prod.ext rfl (Fin.ext hj.symm)
  rw [hc] at q4 q5 q6
  have hr : rev C.n=C'.s := by
    apply dart_endpoints_injective
    apply Prod.ext
    · change head C.n=tail C'.s
      rw [C.hn,C'.ts,←q3,←q4]
    · change head (rev C.n)=head C'.s
      rw [head_rev,C.tn,C'.hs,←q1,←q6]
  have hp := R.shortFace_corner_direction f c he false false C.e C.n
    (C.te.trans (congrArg Sum.inl q1.symm)) (C.tn.trans (congrArg Sum.inl q1.symm))
    (C.he.trans (congrArg Sum.inl q2.symm)) (C.hn.trans (congrArg Sum.inl q3.symm))
  have hq := R.shortFace_corner_direction f c he false true C'.e C'.s
    (C'.te.trans (congrArg Sum.inl q4.symm)) (C'.ts.trans (congrArg Sum.inl q4.symm))
    (C'.he.trans (congrArg Sum.inl q5.symm)) (C'.hs.trans (congrArg Sum.inl q6.symm))
  have hed := R.facial_edge_orientation f C.n C.e C'.s C'.e hr (C'.ts.trans C'.te.symm)
    (C.tn.trans C.te.symm) hp.symm hq.symm hC.1.symm hC'.2.2.2.1
  rcases ho with ho|ho <;> rcases ho' with ho'|ho'
  · exact ⟨fun _=>ho',fun _=>ho⟩
  · rcases hed with hed|hed
    · exact False.elim (hC.2.2.2.2.1 (hed.1.symm.trans ho.2.1))
    · exact False.elim (hC'.2.2.2.2.1 (hed.2.symm.trans ho'.2.1))
  · rcases hed with hed|hed
    · exact False.elim (hC'.2.2.2.2.2 (ho'.1.symm.trans hed.2))
    · exact False.elim (hC.2.2.2.2.2 (hed.1.symm.trans ho.1))
  · constructor
    · intro hp
      exact False.elim (hC.2.2.2.2.2 (hp.1.symm.trans ho.1))
    · intro hp
      exact False.elim (hC'.2.2.2.2.2 (hp.1.symm.trans ho'.1))

end GridRotation
#print axioms GridRotation.horizontal_compass_consistent
#print axioms GridRotation.vertical_compass_consistent
end HananiTutteGenusThree.Grid
