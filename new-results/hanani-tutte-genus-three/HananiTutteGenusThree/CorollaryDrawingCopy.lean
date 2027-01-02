import HananiTutteGenusThree.CorollaryDrawingRibbon
import HananiTutteGenusThree.UpperArcPL

/-!
# Walks, arcs and transversal crossings in one copy of a bridged rotation system

Copy `j` of `R` sits inside the bridged rotation system `bridged R n a` of
`CorollaryDrawingRibbon`: its darts, vertices and edges are copied, reversal and vertex maps
commute with copying, and the rotation is copied at every dart other than `a` and
`b = rev (next a)`. Hence

* a dart walk of `R` has a copy in `bridged R n a` with copied vertices (`copyWalk`);
* a vertex of degree four of `R` other than the two attachment vertices has a copy of degree
  four with the copied rotation (`Deg4.copy`), so two copied walks using alternating ports there
  cross transversally (`copy_transversal`), by the vertex-star chart of `UpperStarChart`;
* arcs along copied walks in different copies are disjoint, and arcs along copied walks in the
  same copy meet exactly in the copies of the common walk vertices (`copyArc_inter`).
-/

namespace HananiTutteGenusThree.CorollaryDrawing

open Equiv HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper
open TopComb.Nerve Set

set_option linter.unusedSectionVars false

variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype D] [Fintype V] [Fintype E] [Fintype F] (R : RibbonData D V E F) (n : Nat) (a : D)

local notation "B" => bridged R n a

/-! ## Copied walks -/

/-- The copy in copy `j` of a dart walk of `R`. -/
def copyWalk (j : Fin (n+1)) (w : DartWalk R) : DartWalk (bridged R n a) where
  r := w.r
  r_pos := w.r_pos
  ds i := .inl (j,w.ds i)
  chain i hi := by
    change bvertex R n a (brevF R n (.inl (j,w.ds i))) = bvertex R n a (.inl (j,w.ds (i+1)))
    simp [bvertex,brevF,w.chain i hi]

@[simp] theorem copyWalk_r (j : Fin (n+1)) (w : DartWalk R) : (copyWalk R n a j w).r = w.r := rfl

@[simp] theorem copyWalk_ds (j : Fin (n+1)) (w : DartWalk R) (i : Nat) :
    (copyWalk R n a j w).ds i = .inl (j,w.ds i) := rfl

theorem copyWalk_vtx (j : Fin (n+1)) (w : DartWalk R) (i : Nat) :
    (copyWalk R n a j w).vtx i = (j,w.vtx i) := by
  unfold DartWalk.vtx
  by_cases h : i < w.r
  · rw [ite_eq_left (by exact h),ite_eq_left h]; rfl
  · rw [ite_eq_right (by exact h),ite_eq_right h]; rfl

theorem copyWalk_simple (j : Fin (n+1)) {w : DartWalk R} (hs : w.Simple) :
    (copyWalk R n a j w).Simple := by
  intro i i' hi hi' h
  rw [copyWalk_vtx,copyWalk_vtx] at h
  exact hs i i' hi hi' (Prod.mk.inj h).2

theorem copyWalk_edge (j : Fin (n+1)) (w : DartWalk R) (i : Nat) :
    (B).edge ((copyWalk R n a j w).ds i) = .inl (j,R.edge (w.ds i)) := rfl

theorem copyWalk_rev (j : Fin (n+1)) (w : DartWalk R) (i : Nat) :
    (B).rev ((copyWalk R n a j w).ds i) = .inl (j,R.rev (w.ds i)) := rfl

/-- The vertex set of a copied walk. -/
theorem copyWalk_verts (j : Fin (n+1)) (w : DartWalk R) :
    {x | ∃ i ≤ (copyWalk R n a j w).r, (copyWalk R n a j w).vtx i = x} =
      (fun v => ((j,v) : BV V n)) '' {v | ∃ i ≤ w.r, w.vtx i = v} := by
  ext x
  simp only [mem_ofPred_eq,mem_image,copyWalk_r,copyWalk_vtx]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨v,⟨i,hi,rfl⟩,rfl⟩; exact ⟨i,hi,rfl⟩

/-! ## Arcs along copied walks -/

/-- The PL arc along a copied simple walk. -/
noncomputable def copyArc (j : Fin (n+1)) (w : DartWalk R) (hs : w.Simple) :
    WalkArcPL (bridged R n a) (copyWalk R n a j w) :=
  walkArcPL (bridged R n a) (copyWalk R n a j w) (copyWalk_simple R n a j hs)

/-- Two arcs along copied simple walks, in copies `j` and `j'`, whose walks use no common edge
if `j = j'`, meet exactly in the copies of the common walk vertices (none if `j ≠ j'`). -/
theorem copyArc_inter (j j' : Fin (n+1)) {w w' : DartWalk R} (hs : w.Simple) (hs' : w'.Simple)
    (hdisj : j = j' → ∀ i i', i<w.r → i'<w'.r → R.edge (w.ds i) ≠ R.edge (w'.ds i')) :
    range (copyArc R n a j w hs).g ∩ range (copyArc R n a j' w' hs').g =
      vertexSite (B) '' {x | (∃ i ≤ w.r, ((j,w.vtx i) : BV V n) = x) ∧
        ∃ i ≤ w'.r, ((j',w'.vtx i) : BV V n) = x} := by
  rw [(copyArc R n a j w hs).toWalkArc.inter_eq (copyArc R n a j' w' hs').toWalkArc ?_]
  · simp only [copyWalk_r,copyWalk_vtx]
  · intro i i' hi hi'
    rw [copyWalk_edge,copyWalk_edge]
    intro h
    simp only [Sum.inl.injEq,Prod.mk.injEq] at h
    exact hdisj h.1 i i' hi hi' h.2

theorem copyArc_inter_same (j : Fin (n+1)) {w w' : DartWalk R} (hs : w.Simple)
    (hs' : w'.Simple)
    (hdisj : ∀ i i', i<w.r → i'<w'.r → R.edge (w.ds i) ≠ R.edge (w'.ds i')) :
    range (copyArc R n a j w hs).g ∩ range (copyArc R n a j w' hs').g =
      vertexSite (B) '' ((fun v => ((j,v) : BV V n)) ''
        ({v | ∃ i ≤ w.r, w.vtx i = v} ∩ {v | ∃ i ≤ w'.r, w'.vtx i = v})) := by
  rw [copyArc_inter R n a j j hs hs' (fun _ => hdisj)]
  congr 1
  ext x
  simp only [mem_ofPred_eq,mem_image,mem_inter_iff]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,⟨i',hi',h⟩⟩
    exact ⟨_,⟨⟨i,hi,rfl⟩,⟨i',hi',(Prod.mk.inj h).2⟩⟩,rfl⟩
  · rintro ⟨v,⟨⟨i,hi,rfl⟩,⟨i',hi',h⟩⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,⟨i',hi',by rw [h]⟩⟩

theorem copyArc_inter_ne {j j' : Fin (n+1)} (hjj : j ≠ j') {w w' : DartWalk R}
    (hs : w.Simple) (hs' : w'.Simple) :
    range (copyArc R n a j w hs).g ∩ range (copyArc R n a j' w' hs').g = ∅ := by
  rw [copyArc_inter R n a j j' hs hs' (fun h => (hjj h).elim)]
  rw [image_eq_empty]
  ext x
  simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
  rintro ⟨i,-,rfl⟩ ⟨i',-,h⟩
  exact hjj (Prod.mk.inj h).1.symm

/-- A vertex centre of the bridged surface lies on a copied arc exactly when it is a copied
walk vertex. -/
theorem copyArc_mem_vertexSite (j : Fin (n+1)) {w : DartWalk R} (hs : w.Simple) (x : BV V n) :
    vertexSite (B) x ∈ range (copyArc R n a j w hs).g ↔ ∃ i ≤ w.r, ((j,w.vtx i) : BV V n) = x := by
  rw [(copyArc R n a j w hs).toWalkArc.mem_range_vertexSite]
  simp only [copyWalk_r,copyWalk_vtx]

/-! ## Vertices of degree four and transversal crossings -/

/-- A vertex of degree four of `R` other than the attachment vertices stays a vertex of degree
four in every copy. -/
def deg4Copy {x₀ : V} (S : Deg4 R x₀) (j : Fin (n+1)) (ha : x₀ ≠ R.vertex a)
    (hb : x₀ ≠ R.vertex (bdart R a)) : Deg4 (bridged R n a) (j,x₀) where
  d i := .inl (j,S.d i)
  inj i i' h := S.inj (Prod.mk.inj (Sum.inl.inj h)).2
  next i := by
    change bnext R n a (.inl (j,S.d i)) = .inl (j,S.d (i+1))
    rw [bnext_inl R n a j (fun h => ha (by rw [← S.vert i,h]))
      (fun h => hb (by rw [← S.vert i,h])),S.next]
  vert i := by
    change ((j,R.vertex (S.d i)) : BV V n) = (j,x₀)
    rw [S.vert]
  all y hy := by
    change bvertex R n a y = (j,x₀) at hy
    rcases y with ⟨j',d⟩|⟨j',_|_⟩
    · simp only [bvertex,Prod.mk.injEq] at hy
      obtain ⟨rfl,hd⟩ := hy
      obtain ⟨i,rfl⟩ := S.all d hd
      exact ⟨i,rfl⟩
    · simp only [bvertex,Prod.mk.injEq] at hy
      exact (ha hy.2.symm).elim
    · simp only [bvertex,Prod.mk.injEq] at hy
      exact (hb hy.2.symm).elim

local notation "PtR" => RibbonData.Point D V E F
local notation "PtB" => RibbonData.Point (BD D n) (BV V n) (BE E n) (BF R n a)

/-- Copying port points. -/
def liftL (j : Fin (n+1)) : PtR → PtB
  | .l d => .l (.inl (j,d))
  | _ => .vertex (j,R.vertex a)

theorem liftL_pair (j : Fin (n+1)) {x y x' y' : D}
    (h : ({.l x,.l y} : Finset PtR) = {.l x',.l y'}) :
    ({.l (.inl (j,x)),.l (.inl (j,y))} : Finset PtB) = {.l (.inl (j,x')),.l (.inl (j,y'))} := by
  classical
  have h' := congrArg (Finset.image (liftL R n a j)) h
  simpa [Finset.image_insert,Finset.image_singleton,liftL] using h'

/-- **Transversal crossings in a copy.** If two simple walks of `R` pass through a vertex of
degree four (not an attachment vertex) using alternating ports, the arcs along their copies in
copy `j` cross transversally at the copied vertex centre. -/
theorem copy_transversal {x₀ : V} (S : Deg4 R x₀) (j : Fin (n+1)) (ha : x₀ ≠ R.vertex a)
    (hb : x₀ ≠ R.vertex (bdart R a)) {w w' : DartWalk R} (hs : w.Simple) (hs' : w'.Simple)
    {i i' : Nat} (hi0 : 0 < i) (hir : i < w.r) (hi0' : 0 < i') (hir' : i' < w'.r)
    (hx : w.vtx i = x₀) (hx' : w'.vtx i' = x₀)
    (h02 : ({.l (R.rev (w.ds (i-1))),.l (w.ds i)} : Finset PtR) = {S.lP 0,S.lP 2})
    (h13 : ({.l (R.rev (w'.ds (i'-1))),.l (w'.ds i')} : Finset PtR) = {S.lP 1,S.lP 3}) :
    TransversalAt (range (copyArc R n a j w hs).g) (range (copyArc R n a j w' hs').g)
      (vertexSite (B) (j,x₀)) := by
  refine transversal_at_deg4 (deg4Copy R n a S j ha hb) (copyArc R n a j w hs)
    (copyArc R n a j w' hs') (copyWalk_simple R n a j hs) (copyWalk_simple R n a j hs')
    hi0 hir hi0' hir' (by rw [copyWalk_vtx,hx]) (by rw [copyWalk_vtx,hx']) ?_ ?_
  · exact liftL_pair R n a j h02
  · exact liftL_pair R n a j h13

end HananiTutteGenusThree.CorollaryDrawing
