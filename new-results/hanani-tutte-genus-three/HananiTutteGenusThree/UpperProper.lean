import HananiTutteGenusThree.UpperCrossing
import HananiTutteGenusThree.UpperMain

/-!
# A proper independently-even drawing of `K` in genus three

In the glued gadget surface, two distinct edges of `K` meet only at common ends and at crossing
vertices of the planarization. At a crossing vertex the two colour paths use alternating ports
of the rotation (finite certificate, `UpperCrossing`), so the vertex-star chart of
`UpperStarChart` sends the two arcs to the two coordinate axes: the crossing is transversal. No
third edge passes through a crossing. Hence the drawing is proper in the sense of the
manuscript, and it is independently even: the number of crossings of two independent edges is
the number of their common points, which is even.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Set
open HananiTutteGenusThree.Planarization
open TopComb.Nerve TopComb.TriangulatedSurfaces

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local notation "GG" => gluedRibbon gadgetData
local notation "Pt" => RibbonData.Point (UDart 614) (UVertex 304) (UEdge 614) (UCyc gadgetData)

theorem pair02 (c : Nat) (h5 : 5 ≤ c) (h : c < 306) (a b : Nat)
    (hp : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) :
    ({.l (innerDart (decodeNat (lg (row rotations c) a))),
      .l (innerDart (decodeNat (lg (row rotations c) b)))} : Finset Pt) =
      {(crossDeg4 c h5 h).lP 0,(crossDeg4 c h5 h).lP 2} := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [Finset.pair_comm]; rfl

theorem pair13 (c : Nat) (h5 : 5 ≤ c) (h : c < 306) (a b : Nat)
    (hp : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) :
    ({.l (innerDart (decodeNat (lg (row rotations c) a))),
      .l (innerDart (decodeNat (lg (row rotations c) b)))} : Finset Pt) =
      {(crossDeg4 c h5 h).lP 1,(crossDeg4 c h5 h).lP 3} := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [Finset.pair_comm]; rfl

theorem pair13_rot (c : Nat) (h5 : 5 ≤ c) (h : c < 306) (a b : Nat)
    (hp : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) :
    ({.l (innerDart (decodeNat (lg (row rotations c) a))),
      .l (innerDart (decodeNat (lg (row rotations c) b)))} : Finset Pt) =
      {(crossDeg4 c h5 h).rot.lP 0,(crossDeg4 c h5 h).rot.lP 2} := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [Finset.pair_comm]; rfl

theorem pair02_rot (c : Nat) (h5 : 5 ≤ c) (h : c < 306) (a b : Nat)
    (hp : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) :
    ({.l (innerDart (decodeNat (lg (row rotations c) a))),
      .l (innerDart (decodeNat (lg (row rotations c) b)))} : Finset Pt) =
      {(crossDeg4 c h5 h).rot.lP 1,(crossDeg4 c h5 h).rot.lP 3} := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Finset.pair_comm]; rfl
  · rfl

theorem innerV_cross_inj {c c' : Nat} (h5 : 5 ≤ c) (h : c < 306) (h5' : 5 ≤ c') (h' : c' < 306)
    (he : innerV c = innerV c') : c = c' :=
  innerV_inj ⟨h,by omega⟩ ⟨h',by omega⟩ he

/-- **Alternating ports (combinatorial transversality).** Two different colour paths through
the same crossing vertex use ports at positions of opposite parity in its rotation; each path
uses two opposite ports. -/
theorem alternating_ports (s t : Fin 12) (hst : s ≠ t) {i j : Nat} (hi0 : 0 < i)
    (hir : i < pathLen s) (hj0 : 0 < j) (hjr : j < pathLen t)
    (hv : (gadgetWalk s).vtx i = (gadgetWalk t).vtx j) :
    ∃ c, ∃ (h5 : 5 ≤ c) (h : c < 306), (gadgetWalk s).vtx i = .inr (innerV c) ∧
      ((({.l ((GG).rev ((gadgetWalk s).ds (i-1))),.l ((gadgetWalk s).ds i)} : Finset Pt) =
          {(crossDeg4 c h5 h).lP 0,(crossDeg4 c h5 h).lP 2} ∧
        ({.l ((GG).rev ((gadgetWalk t).ds (j-1))),.l ((gadgetWalk t).ds j)} : Finset Pt) =
          {(crossDeg4 c h5 h).lP 1,(crossDeg4 c h5 h).lP 3}) ∨
       (({.l ((GG).rev ((gadgetWalk s).ds (i-1))),.l ((gadgetWalk s).ds i)} : Finset Pt) =
          {(crossDeg4 c h5 h).rot.lP 0,(crossDeg4 c h5 h).rot.lP 2} ∧
        ({.l ((GG).rev ((gadgetWalk t).ds (j-1))),.l ((gadgetWalk t).ds j)} : Finset Pt) =
          {(crossDeg4 c h5 h).rot.lP 1,(crossDeg4 c h5 h).rot.lP 3})) := by
  obtain ⟨h5,h306,hvs,a,b,ha,hb,hab,hca,hcb,hra,hdb⟩ := walk_spokes s hi0 hir
  obtain ⟨h5',h306',hvt,a',b',ha',hb',hab',hca',hcb',hra',hdb'⟩ := walk_spokes t hj0 hjr
  rw [hvs,hvt] at hv
  simp only [Sum.inr.injEq] at hv
  have hcc := innerV_cross_inj h5 h306 h5' h306' hv
  set c := Planarization.tail (lg (row paths s.val) i)
  rw [← hcc] at hca' hcb' hra' hdb'
  refine ⟨c,h5,h306,hvs,?_⟩
  rw [hra,hdb,hra',hdb']
  have hp := same_color_opposite c h5 h306 a b ha hb hab (hca.trans hcb.symm)
  have hp' := same_color_opposite c h5 h306 a' b' ha' hb' hab' (hca'.trans hcb'.symm)
  have hne : color (lg (row rotations c) a) ≠ color (lg (row rotations c) a') := by
    rw [hca,hca']; intro h; exact hst (Fin.ext h)
  have hpar := other_color_odd c h5 h306 a a' ha ha' hne
  rcases hp with hp|hp|hp|hp <;> rcases hp' with hp'|hp'|hp'|hp' <;>
    first
    | omega
    | exact .inl ⟨pair02 c h5 h306 a b (by omega),pair13 c h5 h306 a' b' (by omega)⟩
    | exact .inr ⟨pair13_rot c h5 h306 a b (by omega),pair02_rot c h5 h306 a' b' (by omega)⟩

/-- Two different colour arcs cross transversally at each crossing vertex they share. -/
theorem cross_transversal (s t : Fin 12) (hst : s ≠ t) {i j : Nat} (hi0 : 0 < i)
    (hir : i < pathLen s) (hj0 : 0 < j) (hjr : j < pathLen t)
    (hv : (gadgetWalk s).vtx i = (gadgetWalk t).vtx j) :
    TransversalAt (range (kArcPL gadgetData gadgetWalks (.inr (.inr s))).g)
      (range (kArcPL gadgetData gadgetWalks (.inr (.inr t))).g)
      (vertexSite GG ((gadgetWalk s).vtx i)) := by
  obtain ⟨c,h5,h306,hx,hsp|hsp⟩ := alternating_ports s t hst hi0 hir hj0 hjr hv
  · rw [hx]
    exact transversal_at_deg4 (crossDeg4 c h5 h306) _ _ (gadgetWalks.simple s)
      (gadgetWalks.simple t) hi0 hir hj0 hjr hx (hv.symm.trans hx) hsp.1 hsp.2
  · rw [hx]
    exact transversal_at_deg4 (crossDeg4 c h5 h306).rot _ _ (gadgetWalks.simple s)
      (gadgetWalks.simple t) hi0 hir hj0 hjr hx (hv.symm.trans hx) hsp.1 hsp.2

/-- A crossing vertex lies only on colour paths whose colour occurs in its rotation. -/
theorem cross_in_walk (g : KEdge) (c : Nat) (h5 : 5 ≤ c) (h : c < 306)
    (hg : (.inr (innerV c) : UVertex 304) ∈ walkVerts gadgetData gadgetWalks g) :
    ∃ u : Fin 12, g = .inr (.inr u) ∧ ∃ a, a < 4 ∧ color (lg (row rotations c) a) = u.val := by
  obtain ⟨i,hi,hvi⟩ := hg
  have h3 : 3 ≤ (innerV c).val := by unfold innerV; simp only; split_ifs <;> omega
  rcases g with g|g|u
  · exfalso
    change i ≤ 1 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [kWalk_start] at hvi; simp [uK,ends] at hvi
    · have := kWalk_finish gadgetData gadgetWalks (.inl g)
      change (kWalk gadgetData gadgetWalks (.inl g)).vtx 1 = _ at this
      rw [this] at hvi; simp [uK,ends] at hvi
  · exfalso
    change i ≤ 1 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [kWalk_start] at hvi; simp [uK,ends] at hvi
    · have := kWalk_finish gadgetData gadgetWalks (.inr (.inl g))
      change (kWalk gadgetData gadgetWalks (.inr (.inl g))).vtx 1 = _ at this
      rw [this] at hvi; simp [uK,ends] at hvi
  · refine ⟨u,rfl,?_⟩
    change i ≤ pathLen u at hi
    change (gadgetWalk u).vtx i = _ at hvi
    by_cases hi0 : i = 0
    · subst hi0
      have hs0 := gadgetWalks.start u
      change (gadgetWalk u).vtx 0 = _ at hs0
      rw [hs0] at hvi
      simp only [uK,Sum.inr.injEq] at hvi
      have := congrArg Fin.val hvi
      simp only at this
      have : (centerOf u).val < 3 := (centerOf u).isLt
      omega
    by_cases hir : i = pathLen u
    · subst hir
      rw [gadgetWalk_last] at hvi; simp at hvi
    obtain ⟨h5',h306',hvs,a,b,ha,hb,hab,hca,-⟩ := walk_spokes u (i := i) (by omega) (by omega)
    rw [hvs] at hvi
    simp only [Sum.inr.injEq] at hvi
    have hcc := innerV_cross_inj h5' h306' h5 h hvi
    rw [hcc] at hca
    exact ⟨a,ha,hca⟩

/-- Interior vertices of walks of edges of `K` which are not vertices of `K`. -/
theorem star_interior (e : KEdge) (a : UVertex 304)
    (ha : a ∈ walkVerts gadgetData gadgetWalks e) (hK : ∀ v, a ≠ uK (by omega) v) :
    ∃ s : Fin 12, e = .inr (.inr s) ∧ ∃ i, 0 < i ∧ i < pathLen s ∧ (gadgetWalk s).vtx i = a := by
  obtain ⟨i,hi,hvi⟩ := ha
  rcases e with g|g|s
  · exfalso
    change i ≤ 1 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [kWalk_start] at hvi; exact hK _ hvi.symm
    · have := kWalk_finish gadgetData gadgetWalks (.inl g)
      change (kWalk gadgetData gadgetWalks (.inl g)).vtx 1 = _ at this
      rw [this] at hvi; exact hK _ hvi.symm
  · exfalso
    change i ≤ 1 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [kWalk_start] at hvi; exact hK _ hvi.symm
    · have := kWalk_finish gadgetData gadgetWalks (.inr (.inl g))
      change (kWalk gadgetData gadgetWalks (.inr (.inl g))).vtx 1 = _ at this
      rw [this] at hvi; exact hK _ hvi.symm
  · refine ⟨s,rfl,i,?_,?_,hvi⟩
    · by_contra h0
      have : i = 0 := by omega
      subst this
      rw [kWalk_start] at hvi; exact hK _ hvi.symm
    · change i ≤ pathLen s at hi
      by_contra hr
      have : i = pathLen s := by omega
      subst this
      have := kWalk_finish gadgetData gadgetWalks (.inr (.inr s))
      change (kWalk gadgetData gadgetWalks (.inr (.inr s))).vtx (pathLen s) = _ at this
      rw [this] at hvi; exact hK _ hvi.symm

/-- **The glued drawing of `K` is proper.** -/
theorem gadgetDrawingPL_isProper : (gluedDrawingPL gadgetData gadgetWalks).IsProper := by
  intro e f hef
  rw [gluedDrawingPL_inter _ _ e f hef]
  refine ⟨toFinite _,?_⟩
  rintro _ ⟨a,⟨hae,haf⟩,rfl⟩
  by_cases hK : ∃ v, a = uK (by omega : 3 ≤ 304) v
  · obtain ⟨v,rfl⟩ := hK
    obtain ⟨i,hi,hvi⟩ := hae
    obtain ⟨j,hj,hvj⟩ := haf
    exact .inl ⟨v,kWalk_vertex _ _ e v i hi hvi,kWalk_vertex _ _ f v j hj hvj,rfl⟩
  push Not at hK
  obtain ⟨s,rfl,i,hi0,hir,hvi⟩ := star_interior e a hae hK
  obtain ⟨t,rfl,j,hj0,hjr,hvj⟩ := star_interior f a haf hK
  have hst : s ≠ t := fun h => hef (by rw [h])
  refine .inr ⟨?_,?_⟩
  · rw [gluedDrawingPL_range,gluedDrawingPL_range,← hvi]
    exact cross_transversal s t hst hi0 hir hj0 hjr (hvi.trans hvj.symm)
  · intro g hg
    rw [gluedDrawingPL_range] at hg
    have hgv := ((kArcPL gadgetData gadgetWalks g).toWalkArc.mem_range_vertexSite a).1 hg
    obtain ⟨h5,h306,hvs,as,bs,has,-,-,hcas,-⟩ := walk_spokes s hi0 hir
    obtain ⟨h5',h306',hvt,at',-,hat,-,-,hcat,-⟩ := walk_spokes t hj0 hjr
    set c := Planarization.tail (lg (row paths s.val) i)
    have hcc : c = Planarization.tail (lg (row paths t.val) j) := by
      rw [hvi] at hvs; rw [hvj,hvs] at hvt
      simp only [Sum.inr.injEq] at hvt
      exact innerV_cross_inj h5 h306 h5' h306' hvt
    rw [← hcc] at hcat
    rw [← hvi,hvs] at hgv
    obtain ⟨u,rfl,au,hau,hcau⟩ := cross_in_walk g c h5 h306 hgv
    have h1 := color_at_cross c h5 h306 as has
    have h2 := color_at_cross c h5 h306 at' hat
    have h3 := color_at_cross c h5 h306 au hau
    have hne := (crossProps c h5 h306).2.2.2.2.2
    rw [hcas] at h1
    rw [hcat] at h2
    rw [hcau] at h3
    have hstv : s.val ≠ t.val := fun h => hst (Fin.ext h)
    have key : u.val = s.val ∨ u.val = t.val := by omega
    rcases key with k|k
    · exact .inl (by rw [Fin.ext k])
    · exact .inr (by rw [Fin.ext k])

/-- The glued drawing along PL arcs is independently even. -/
theorem gadgetDrawingPL_independentlyEven :
    (gluedDrawingPL gadgetData gadgetWalks).IndependentlyEven := by
  intro e f hef
  rw [gluedDrawingPL_inter _ _ e f (kIndependent_ne hef)]
  refine ⟨toFinite _,?_⟩
  rw [ncard_image_of_injective _ (vertexSite_injective _)]
  by_cases hg : ∀ s : Fin 12, e ≠ .inr (.inr s)
  · rw [walkVerts_indep_grid _ _ e f hef hg]; simp
  by_cases hg' : ∀ s : Fin 12, f ≠ .inr (.inr s)
  · rw [inter_comm,walkVerts_indep_grid _ _ f e (kIndependent_symm hef) hg']; simp
  simp only [not_forall,not_not] at hg hg'
  obtain ⟨s,rfl⟩ := hg
  obtain ⟨t,rfl⟩ := hg'
  have hst : s≠t := fun h => kIndependent_ne hef (by rw [h])
  have hc : s.val/4≠t.val/4 := by
    intro h
    apply hef.1
    change Sum.inr (centerOf s) = Sum.inr (centerOf t)
    simp [centerOf,h]
  rw [star_common s t hst,InjOn.ncard_image,ncard_coe_finset]
  · exact pathParity s t hc
  · intro x hx y hy h
    simp only [Finset.coe_inter,List.coe_toFinset,mem_inter_iff,mem_ofPred_eq] at hx hy
    simp only [Sum.inr.injEq] at h
    exact innerV_inj (tailList_ok s hx.1) (tailList_ok s hy.1) h

/-- **`K` has a proper independently-even drawing on the closed orientable surface of genus
three**: vertices are distinct points, edges are closed embedded arcs avoiding all other
vertices, any two distinct edges meet in finitely many points, each a common end or a
transversal crossing of exactly these two edges, and two edges without a common end cross an
even number of times. -/
theorem K_proper_independentlyEven_genus_three :
    ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word),
      Dr.IsProper ∧ Dr.IndependentlyEven := by
  obtain ⟨φ⟩ := gadgetSurface_genus_three
  exact ⟨(gluedDrawingPL gadgetData gadgetWalks).map φ,
    KDrawing.map_isProper _ φ gadgetDrawingPL_isProper,
    KDrawing.map_independentlyEven _ φ gadgetDrawingPL_independentlyEven⟩

end HananiTutteGenusThree.Upper
