import HananiTutteGenusThree.CorollaryDrawingGeneric
import HananiTutteGenusThree.UpperProper

/-!
# Drawings of `K_k`: the upper half of Corollary 2

`K_k` is the disjoint union of `k` copies of `K` (`CorollaryDefs`). We take `k` copies of the
glued rotation system of `UpperGenusThree` (the genus-three surface of the proper
independently-even drawing of `K`) and join them in a cycle by `k` bridges attached at the grid
corner `(0,0)` and at its neighbour `(0,1)` (`CorollaryDrawingRibbon`). The bridged rotation
system realizes the closed orientable surface of genus `3k`. The star walks of the gadget,
copied into every copy, draw `K_k` on it (`CorollaryDrawingGeneric`); the bridges are not edges
of `K_k`. The drawing is proper and independently even: arcs of different copies are disjoint,
and within one copy the common points and crossings are those of the drawing of `K`.

With the star rotation system `kRotation` (genus four) in place of the gadget the same
construction embeds `K_k` in the closed orientable surface of genus `4k`.

* `KUnion_proper_independentlyEven`: for `k ≥ 1`, `K_k` has a proper independently-even drawing
  on the closed orientable surface of genus `3k`.
* `KUnion_embedding`: for `k ≥ 1`, `K_k` embeds in the closed orientable surface of genus `4k`.
-/

namespace HananiTutteGenusThree.CorollaryDrawing

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper
open HananiTutteGenusThree.Planarization HananiTutteGenusThree.Corollary
open TopComb.Nerve TopComb.TriangulatedSurfaces Set

set_option linter.unusedSectionVars false

/-! ## Walk systems from star walks -/

section Star

variable {m k nf : Nat} (I : InnerData m k nf) {hk : 3 ≤ k} (SW : StarWalks I hk)

/-- The walk system of `K` in a glued rotation system given by star walks. -/
def starKWalks : KWalks (gluedRibbon I) where
  site := uK hk
  site_injective := uK_injective hk
  walk := kWalk I SW
  simple := kWalk_simple I SW
  start := kWalk_start I SW
  finish := kWalk_finish I SW
  avoid := kWalk_vertex I SW
  edges := kWalk_edges I SW

theorem starKWalks_verts (e : KEdge) : (starKWalks I SW).verts e = walkVerts I SW e := rfl

/-- The attachment dart: the grid edge from `(0,0)` to `(1,0)`. -/
def attach (m : Nat) : UDart m := (.inl ⟨(0,0),by decide⟩,false)

theorem vertex_attach : (gluedRibbon I).vertex (attach m) = .inl origin := rfl

theorem vertex_bdart_attach :
    (gluedRibbon I).vertex (bdart (gluedRibbon I) (attach m)) =
      .inl (⟨0,by omega⟩,⟨1,by omega⟩) := rfl

end Star

/-! ## The gadget: combinatorial properness and evenness -/

local notation "GG" => gluedRibbon gadgetData
local notation "WG" => starKWalks gadgetData gadgetWalks

/-- No third walk passes through a crossing vertex shared by the walks of colours `s ≠ t`. -/
theorem gadget_third (s t : Fin 12) (hst : s ≠ t) {i j : Nat} (hi0 : 0 < i)
    (hir : i < pathLen s) (hj0 : 0 < j) (hjr : j < pathLen t)
    (hvij : (gadgetWalk s).vtx i = (gadgetWalk t).vtx j) (g : KEdge)
    (hg : (gadgetWalk s).vtx i ∈ walkVerts gadgetData gadgetWalks g) :
    g = .inr (.inr s) ∨ g = .inr (.inr t) := by
  obtain ⟨h5,h306,hvs,as,bs,has,-,-,hcas,-⟩ := walk_spokes s hi0 hir
  obtain ⟨h5',h306',hvt,at',-,hat,-,-,hcat,-⟩ := walk_spokes t hj0 hjr
  set c := Planarization.tail (lg (row paths s.val) i)
  have hcc : c = Planarization.tail (lg (row paths t.val) j) := by
    rw [hvij,hvt] at hvs
    simp only [Sum.inr.injEq] at hvs
    exact innerV_cross_inj h5 h306 h5' h306' hvs.symm
  rw [← hcc] at hcat
  rw [hvs] at hg
  obtain ⟨u,rfl,au,hau,hcau⟩ := cross_in_walk g c h5 h306 hg
  have h1 := color_at_cross c h5 h306 as has
  have h2 := color_at_cross c h5 h306 at' hat
  have h3 := color_at_cross c h5 h306 au hau
  have hne := (crossProps c h5 h306).2.2.2.2.2
  rw [hcas] at h1
  rw [hcat] at h2
  rw [hcau] at h3
  have hstv : s.val ≠ t.val := fun h => hst (Fin.ext h)
  have key : u.val = s.val ∨ u.val = t.val := by omega
  rcases key with h|h
  · exact .inl (by rw [Fin.ext h])
  · exact .inr (by rw [Fin.ext h])

/-- **Combinatorial properness of the gadget walk system.** -/
theorem gadget_combProper : (WG).CombProper (attach 614) := by
  intro e f hef x hxe hxf
  by_cases hK : ∃ v, x = uK (by omega : 3 ≤ 304) v
  · obtain ⟨v,rfl⟩ := hK
    obtain ⟨i,hi,hvi⟩ := hxe
    obtain ⟨j,hj,hvj⟩ := hxf
    exact .inl ⟨v,kWalk_vertex _ _ e v i hi hvi,kWalk_vertex _ _ f v j hj hvj,rfl⟩
  push Not at hK
  obtain ⟨s,rfl,i,hi0,hir,hvi⟩ := star_interior e x hxe hK
  obtain ⟨t,rfl,j,hj0,hjr,hvj⟩ := star_interior f x hxf hK
  have hst : s ≠ t := fun h => hef (by rw [h])
  obtain ⟨c,h5,h306,hx,hsp⟩ := alternating_ports s t hst hi0 hir hj0 hjr (hvi.trans hvj.symm)
  have hxc : x = .inr (innerV c) := hvi.symm.trans hx
  have ha : x ≠ (GG).vertex (attach 614) := by rw [hxc,vertex_attach]; simp
  have hb : x ≠ (GG).vertex (bdart (GG) (attach 614)) := by
    rw [hxc,vertex_bdart_attach]; simp
  refine .inr ⟨ha,hb,?_,?_⟩
  · subst hxc
    rcases hsp with hsp|hsp
    · exact ⟨crossDeg4 c h5 h306,i,j,hi0,hir,hj0,hjr,hvi,hvj,hsp.1,hsp.2⟩
    · exact ⟨(crossDeg4 c h5 h306).rot,i,j,hi0,hir,hj0,hjr,hvi,hvj,hsp.1,hsp.2⟩
  · intro g hg
    rw [← hvi] at hg
    exact gadget_third s t hst hi0 hir hj0 hjr (hvi.trans hvj.symm) g hg

/-- Evenness of the gadget walk system: the walks of independent edges have an even number of
common vertices. -/
theorem gadget_even (e f : KEdge) (hef : KIndependent e f) :
    ((WG).verts e ∩ (WG).verts f).ncard % 2 = 0 := by
  have h := (gadgetDrawingPL_independentlyEven e f hef).2
  rw [gluedDrawingPL_inter _ _ e f (kIndependent_ne hef),
    ncard_image_of_injective _ (vertexSite_injective _)] at h
  exact h

/-! ## The star rotation system: embedding -/

local notation "WS" => starKWalks starData starWalks

theorem star_verts_inter (e f : KEdge) (hef : e ≠ f) :
    (WS).verts e ∩ (WS).verts f =
      (WS).site '' {v | (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2)} := by
  have h := starDrawing_isEmbedding e f hef
  rw [gluedDrawing_inter _ _ e f hef] at h
  change _ = vertexSite _ ∘ uK three_le '' _ at h
  rw [image_comp] at h
  exact image_injective.2 (vertexSite_injective _) h

/-! ## Main theorems -/

/-- The bridged gadget surface is the orientable surface of genus `3(n+1)`. -/
theorem gadgetBridged_surface (n : Nat) :
    Nonempty (Poly (bridged (GG) n (attach 614)).surface ≃ₜ
      WordSpace (SurfaceType.orientable (3*(n+1))).word) := by
  rw [mul_comm]
  refine bridged_homeomorph (GG) n (attach 614) (glued_connected gadgetData) 3 ?_
  rw [euler_eq]
  norm_num

/-- The bridged star surface is the orientable surface of genus `4(n+1)`. -/
theorem starBridged_surface (n : Nat) :
    Nonempty (Poly (bridged (gluedRibbon starData) n (attach 12)).surface ≃ₜ
      WordSpace (SurfaceType.orientable (4*(n+1))).word) := by
  rw [mul_comm]
  refine bridged_homeomorph (gluedRibbon starData) n (attach 12) (glued_connected starData) 4 ?_
  rw [euler_eq]
  norm_num

/-- **Corollary 2, upper half.** For every `k ≥ 1`, the disjoint union `K_k` of `k` copies of
`K` has a proper independently-even drawing on the closed orientable surface of genus `3k`:
vertices are distinct points, edges closed embedded arcs avoiding all other vertices, two
distinct edges meet in finitely many points, each a common end or a transversal crossing of
exactly these two edges, and independent edges meet an even number of times. Hence the
`ℤ₂`-genus of `K_k` is at most `3k`. -/
theorem KUnion_proper_independentlyEven (k : Nat) (hk : 1 ≤ k) :
    ∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (3*k)).word),
      Dr.IsProper ∧ Dr.IndependentlyEven := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  obtain ⟨φ⟩ := gadgetBridged_surface n
  let Dr := copyDrawing (WG) n (attach 614)
  exact ⟨Dr.map φ,KkDrawing.map_isProper _ φ (copyDrawing_isProper _ n _ gadget_combProper),
    KkDrawing.map_independentlyEven _ φ (copyDrawing_independentlyEven _ n _ gadget_even)⟩

/-- For every `k ≥ 1`, `K_k` embeds in the closed orientable surface of genus `4k`: distinct
edges meet exactly at their common ends. -/
theorem KUnion_embedding (k : Nat) (hk : 1 ≤ k) :
    ∃ Dr : KkDrawing k (WordSpace (SurfaceType.orientable (4*k)).word), Dr.IsEmbedding := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  obtain ⟨φ⟩ := starBridged_surface n
  exact ⟨(copyDrawing (WS) n (attach 12)).map φ,
    KkDrawing.map_isEmbedding _ φ (copyDrawing_isEmbedding _ n _ star_verts_inter)⟩

end HananiTutteGenusThree.CorollaryDrawing
