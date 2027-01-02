import HananiTutteGenusThree.UpperFaces
import HananiTutteGenusThree.GridCounts
import Mathlib.Data.Fintype.Quotient

/-!
# The glued rotation system as an actual surface

The glued rotation of `UpperGrid` is packaged as a `RibbonData` whose faces are the cycles of
the face permutation. The face labels of `UpperFaces` show that there are at least as many face
cycles as labels: `999 982` grid squares, the outer face and the `nf` inner faces. Hence the
Euler characteristic of the capped ribbon surface is at least `k + nf - m`, and TopComb's
classification identifies it with an orientable normal-form surface of genus `g` with
`2 - 2g ≥ k + nf - m`.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Equiv Equiv.Perm
open TopComb.TriangulatedSurfaces

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {m k nf : Nat} (I : InnerData m k nf)

/-- The face permutation `d ↦ next (rev d)`. -/
def ufaceperm : Perm (UDart m) := (urev).trans (unext I)

@[simp] theorem ufaceperm_apply (d : UDart m) : ufaceperm I d = unext I (urev d) := rfl

/-- The faces: cycles of the face permutation. -/
def UCyc : Type := Quotient (SameCycle.setoid (ufaceperm I))

def ucyc (d : UDart m) : UCyc I := Quotient.mk (SameCycle.setoid (ufaceperm I)) d

noncomputable instance : DecidableEq (UCyc I) := Classical.decEq _
instance : Finite (UCyc I) := inferInstanceAs (Finite (Quotient (SameCycle.setoid (ufaceperm I))))
noncomputable instance : Fintype (UCyc I) := Fintype.ofFinite _

theorem ucyc_perm (d : UDart m) : ucyc I (ufaceperm I d) = ucyc I d :=
  Quotient.sound (show (ufaceperm I).SameCycle (ufaceperm I d) d from
    (sameCycle_apply_right.2 (SameCycle.refl _ d)).symm)

theorem ufaceperm_ne (d : UDart m) : ufaceperm I d ≠ d := by
  intro h
  have h1 := uvertex_next I (urev d)
  rw [← ufaceperm_apply,h] at h1
  exact uvertex_rev_ne I d h1.symm

noncomputable def faceCycle (f : UCyc I) : CycleCoordinates (urev.trans (unext I)) (ucyc I) f :=
  let f' : Quotient (SameCycle.setoid (ufaceperm I)) := f
  cycleCoordinatesOfSameCycle (ufaceperm I) (ucyc I) f (Quotient.out f') (Quotient.out_eq f')
    (ufaceperm_ne I _) (ucyc_perm I) (fun d hd => by
      change ucyc I d = f' at hd
      rw [← Quotient.out_eq f'] at hd
      exact (Quotient.exact hd).symm)

/-- The glued rotation system. -/
noncomputable def gluedRibbon : RibbonData (UDart m) (UVertex k) (UEdge m) (UCyc I) where
  next := unext I
  rev := urev
  vertex := uvertex I
  edge := Prod.fst
  face := ucyc I
  rev_rev d := by simp
  vertex_next := uvertex_next I
  vertex_rev_ne := uvertex_rev_ne I
  edge_fibre d a := by
    obtain ⟨e,b⟩ := d
    obtain ⟨e',b'⟩ := a
    cases b <;> cases b' <;> simp
  edge_surj e := ⟨(e,false),rfl⟩
  face_next_rev d := ucyc_perm I d
  vertex_cycle := vertexCycle I
  face_cycle := faceCycle I

/-! ## Counting -/

def holeCellEquiv : {c : Cell // HoleCell c} ≃ Fin 2 × Fin 9 where
  toFun c := (if c.val.1.val=100 then 0 else 1, ⟨c.val.2.val-479,by have := c.prop.2.2; omega⟩)
  invFun p := ⟨(⟨if p.1=0 then 100 else 899,by split_ifs <;> omega⟩,⟨479+p.2.val,by omega⟩),
    by unfold HoleCell; split_ifs <;> simp <;> omega⟩
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · rcases c.prop.1 with h|h
      · simp [h,Fin.ext_iff]
      · simp [h,Fin.ext_iff]
    · apply Fin.ext
      have h := c.prop.2.1
      simp
      omega
  right_inv p := by
    apply Prod.ext
    · rcases p with ⟨i,j⟩
      fin_cases i <;> rfl
    · apply Fin.ext
      simp

theorem card_cells : Fintype.card {c : Cell // ¬ HoleCell c} = 999982 := by
  rw [Fintype.card_subtype_compl,Fintype.card_congr holeCellEquiv]
  simp

theorem card_uface : Fintype.card (UFace nf) = 999983 + nf := by
  simp only [Fintype.card_sum,card_cells,Fintype.card_unit,Fintype.card_fin]
  omega

theorem card_hedge : Fintype.card HEdge = 1000984 := by
  rw [← Nat.card_eq_fintype_card]; exact ncard_horizontal

theorem card_uvertex : Fintype.card (UVertex k) = 1002001 + k := by
  simp [Fintype.card_sum,Fintype.card_prod]

theorem card_uedge : Fintype.card (UEdge m) = 2001984 + m := by
  simp only [Fintype.card_sum,card_hedge,Fintype.card_prod,Fintype.card_fin]
  omega

theorem card_udart : Fintype.card (UDart m) = 2*(2001984 + m) := by
  rw [Fintype.card_prod,card_uedge,Fintype.card_bool]; ring

/-- Every face label is attained. -/
theorem uface_surjective : Function.Surjective (uface I) := by
  rintro (⟨c,hc⟩|⟨⟩|f)
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := c
    refine ⟨(.inr (.inl (⟨x,by omega⟩,⟨y,hy⟩)),false),?_⟩
    change cellLabel I x (quadCell (⟨x,by omega⟩,⟨y,by omega⟩) 0) = _
    rw [quadCell0,dite_eq_left ⟨hx,hy⟩]
    simp [cellLabel,hc]
  · refine ⟨(.inl ⟨(0,0),by decide⟩,false),?_⟩
    rfl
  · obtain ⟨b,hb,-⟩ := I.face_reach f
    exact ⟨innerDart b,by rw [uface_inner,hb]⟩

theorem card_ucyc_ge : 999983 + nf ≤ Fintype.card (UCyc I) := by
  rw [← card_uface]
  have key : ∀ n : Nat, ∀ d, uface I (((ufaceperm I)^n) d) = uface I d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro d; rw [pow_succ',mul_apply,ufaceperm_apply,uface_next_rev,ih]
  let g : UCyc I → UFace nf :=
    Quotient.lift (s := SameCycle.setoid (ufaceperm I)) (uface I) (fun a b h => by
    obtain ⟨i,hi⟩ := (h : (ufaceperm I).SameCycle a b)
    rw [← hi]
    rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
    · rw [zpow_natCast,key]
    · rw [zpow_neg,zpow_natCast]
      have h2 := key n (((ufaceperm I)^n)⁻¹ a)
      rw [show ((ufaceperm I)^n) (((ufaceperm I)^n)⁻¹ a) = a by simp] at h2
      exact h2)
  apply Fintype.card_le_of_surjective g
  intro z
  obtain ⟨d,hd⟩ := uface_surjective I z
  exact ⟨ucyc I d,hd⟩

theorem euler_ge : (k:Int) + nf - m ≤ (gluedRibbon I).surface.eulerChar := by
  rw [(gluedRibbon I).eulerChar_ribbon,card_uvertex,card_uedge,card_udart]
  have h := card_ucyc_ge I
  change 999983 + nf ≤ Fintype.card (UCyc I) at h
  push_cast
  omega

/-! ## Connectedness -/

def UAdj (a b : UVertex k) : Prop := ∃ d, uvertex I d = a ∧ uvertex I (urev d) = b

theorem uadj_symm {a b : UVertex k} (h : UAdj I a b) : UAdj I b a := by
  obtain ⟨d,h1,h2⟩ := h
  exact ⟨urev d,h2,by simpa using h1⟩

theorem south_adj (x y : Nat) (hx : x<1001) (hy : y<1000) :
    UAdj I (.inl (⟨x,hx⟩,⟨y+1,by omega⟩)) (.inl (⟨x,hx⟩,⟨y,by omega⟩)) := by
  refine ⟨(.inr (.inl (⟨x,hx⟩,⟨y,hy⟩)),true),rfl,rfl⟩

theorem west_adj (x : Nat) (hx : x<1000) :
    UAdj I (.inl (⟨x+1,by omega⟩,⟨0,by omega⟩)) (.inl (⟨x,by omega⟩,⟨0,by omega⟩)) := by
  have hr : ¬ rem x 0 := by unfold rem; omega
  refine ⟨(.inl ⟨(⟨x,hx⟩,⟨0,by omega⟩),hr⟩,true),rfl,rfl⟩

def origin : Coord := (⟨0,by omega⟩,⟨0,by omega⟩)

theorem grid_reach (p : Coord) : Relation.ReflTransGen (UAdj I) (.inl p) (.inl origin) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  have hcol : ∀ y (hy : y<1001), Relation.ReflTransGen (UAdj I)
      (.inl (⟨x,hx⟩,⟨y,hy⟩)) (.inl (⟨x,hx⟩,⟨0,by omega⟩)) := by
    intro y
    induction y with
    | zero => intro _; exact .refl
    | succ y ih =>
      intro hy
      exact .head (south_adj I x y hx (by omega)) (ih (by omega))
  have hrow : ∀ x (hx : x<1001), Relation.ReflTransGen (UAdj I)
      (.inl (⟨x,hx⟩,⟨0,by omega⟩)) (.inl origin) := by
    intro x
    induction x with
    | zero => intro _; exact .refl
    | succ x ih =>
      intro hx
      exact .head (west_adj I x (by omega)) (ih (by omega))
  exact (hcol y hy).trans (hrow x hx)

theorem inner_reach (v : Fin k) : Relation.ReflTransGen (UAdj I) (.inr v) (.inl origin) := by
  obtain ⟨depth,hd⟩ := I.connect
  have key : ∀ n, ∀ v : Fin k, depth v = n →
      Relation.ReflTransGen (UAdj I) (.inr v) (.inl origin) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      obtain ⟨c,hc,hlt⟩ := hd v
      have hstep : UAdj I (.inr v) (uvertex I (innerDart (c.1,!c.2))) :=
        ⟨innerDart c,by rw [uvertex_inner,hc],rfl⟩
      refine .head hstep ?_
      rw [uvertex_inner]
      rcases ht : I.itail (c.1,!c.2) with w|s
      · exact ih (depth w) (hv ▸ hlt w ht) w rfl
      · exact grid_reach I (port s)
  exact key _ v rfl

theorem all_reach (x : UVertex k) : Relation.ReflTransGen (UAdj I) x (.inl origin) := by
  rcases x with p|v
  · exact grid_reach I p
  · exact inner_reach I v

theorem glued_connected (x y : UVertex k) :
    Relation.ReflTransGen (fun a b => ∃ d, (gluedRibbon I).vertex d=a ∧
      (gluedRibbon I).vertex ((gluedRibbon I).rev d)=b) x y := by
  have hs : Std.Symm (UAdj I) := ⟨fun _ _ h => uadj_symm I h⟩
  exact (all_reach I x).trans (Std.Symm.symm _ _ (all_reach I y))

/-- **The glued rotation system realizes an actual closed orientable surface** of genus `g`
with `2 - 2g ≥ k + nf - m`, and the subdivided glued graph is a closed subspace of it. -/
theorem glued_surface : ∃ g : Nat, (k:Int) + nf - m ≤ 2 - 2*(g:Int) ∧
    (gluedRibbon I).surface.eulerChar = 2 - 2*(g:Int) ∧
    Nonempty (TopComb.Nerve.Poly (gluedRibbon I).surface ≃ₜ
      WordSpace (SurfaceType.orientable g).word) ∧
    Topology.IsClosedEmbedding (gluedRibbon I).graphInclusion := by
  have hsurf := (gluedRibbon I).isTriangulatedSurface
  have hconn := (gluedRibbon I).connected_of_ribbon_connected (glued_connected I)
  obtain ⟨r,hr⟩ := hsurf.even_eulerChar hconn (gluedRibbon I).isOrientable
  have hle := hsurf.eulerChar_le_two hconn
  have hge := euler_ge I
  have hg : ((1-r).toNat : Int) = 1 - r := Int.toNat_of_nonneg (by omega)
  have he : (gluedRibbon I).surface.eulerChar = 2 - 2*(((1-r).toNat : Nat) : Int) := by
    rw [hg]; omega
  refine ⟨(1-r).toNat,by omega,he,?_,(gluedRibbon I).graphInclusion_closedEmbedding⟩
  exact (gluedRibbon I).nonempty_homeomorph_orientable_surface (glued_connected I) _ he

end HananiTutteGenusThree.Upper
