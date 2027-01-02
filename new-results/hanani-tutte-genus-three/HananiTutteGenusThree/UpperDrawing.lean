import HananiTutteGenusThree.UpperRibbon
import HananiTutteGenusThree.UpperArcs
import Mathlib.Topology.UnitInterval

/-!
# Drawings of `K` from walks in the glued surface

A drawing of the explicit graph `K` in a space `X` consists of distinct points for the vertices
and closed embedded arcs (parametrized by the unit interval) between the endpoints of each edge,
meeting no other vertex point. It is *independently even* if two edges without common endpoint
meet in a finite set of even cardinality, and it is an *embedding* if two distinct edges meet
exactly in their common endpoints.

Here such drawings are produced in the actual glued ribbon surface: grid edges are drawn along
their own darts and the twelve star edges along given walks of inner darts, and the
intersection sets are computed from `UpperArcs`.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Set
open TopComb.Nerve

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Two edges of `K` are independent if they have no common endpoint. -/
def KIndependent (e f : KEdge) : Prop :=
  (ends e).1≠(ends f).1 ∧ (ends e).1≠(ends f).2 ∧ (ends e).2≠(ends f).1 ∧ (ends e).2≠(ends f).2

/-- A drawing of `K` in a topological space. -/
structure KDrawing (X : Type) [TopologicalSpace X] where
  site : KVertex → X
  site_injective : Function.Injective site
  arc : KEdge → C(unitInterval,X)
  arc_embedding : ∀ e, Topology.IsClosedEmbedding (arc e)
  arc_zero : ∀ e, arc e 0 = site (ends e).1
  arc_one : ∀ e, arc e 1 = site (ends e).2
  arc_vertex : ∀ e v t, arc e t = site v → v = (ends e).1 ∨ v = (ends e).2

namespace KDrawing

variable {X : Type} [TopologicalSpace X] (Dr : KDrawing X)

/-- Every two independent edges meet in a finite set of even cardinality.

Caveat: this counts common points and does not require them to be transversal crossings; on its
own it is satisfiable by every graph in every genus (add a tangential touch near one crossing of
each odd pair). It expresses the independently-even property of the manuscript only together
with `KDrawing.IsProper` (module `UpperTransversal`), as in
`K_proper_independentlyEven_genus_three`. -/
def IndependentlyEven : Prop :=
  ∀ e f, KIndependent e f →
    (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
      (range (Dr.arc e) ∩ range (Dr.arc f)).ncard % 2 = 0

/-- Two distinct edges meet exactly at their common endpoints. -/
def IsEmbedding : Prop :=
  ∀ e f, e≠f → range (Dr.arc e) ∩ range (Dr.arc f) =
    Dr.site '' {v | (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2)}

/-- Transport of a drawing along a homeomorphism. -/
def map {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y) : KDrawing Y where
  site v := φ (Dr.site v)
  site_injective := φ.injective.comp Dr.site_injective
  arc e := (φ : C(X,Y)).comp (Dr.arc e)
  arc_embedding e := φ.isClosedEmbedding.comp (Dr.arc_embedding e)
  arc_zero e := by simp [Dr.arc_zero]
  arc_one e := by simp [Dr.arc_one]
  arc_vertex e v t h := Dr.arc_vertex e v t (φ.injective (by simpa using h))

theorem map_range {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y) (e : KEdge) :
    range ((Dr.map φ).arc e) = φ '' range (Dr.arc e) := by
  change range (φ ∘ Dr.arc e) = _
  rw [range_comp]

theorem map_inter {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y) (e f : KEdge) :
    range ((Dr.map φ).arc e) ∩ range ((Dr.map φ).arc f) =
      φ '' (range (Dr.arc e) ∩ range (Dr.arc f)) := by
  rw [map_range,map_range,image_inter φ.injective]

theorem map_independentlyEven {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (h : Dr.IndependentlyEven) : (Dr.map φ).IndependentlyEven := by
  intro e f hef
  rw [map_inter]
  obtain ⟨h1,h2⟩ := h e f hef
  exact ⟨h1.image _,by rw [ncard_image_of_injective _ φ.injective]; exact h2⟩

theorem map_isEmbedding {Y : Type} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (h : Dr.IsEmbedding) : (Dr.map φ).IsEmbedding := by
  intro e f hef
  rw [map_inter,h e f hef,image_image]
  rfl

end KDrawing

/-! ## Drawings along walks in the glued surface -/

variable {m k nf : Nat} (I : InnerData m k nf)

local notation "GR" => gluedRibbon I

/-- The vertices of `K` among the glued vertices: grid points and the three star centres. -/
def uK (hk : 3≤k) : KVertex → UVertex k
  | .inl p => .inl p
  | .inr i => .inr ⟨i.val,by omega⟩

theorem uK_injective (hk : 3≤k) : Function.Injective (uK (k:=k) hk) := by
  rintro (p|i) (q|j) h <;> simp [uK,Fin.ext_iff] at h ⊢
  · exact h
  · omega

/-- The walk consisting of one dart. -/
def singleWalk (d : UDart m) : DartWalk GR where
  r := 1
  r_pos := by omega
  ds _ := d
  chain i hi := by omega

theorem singleWalk_vtx0 (d : UDart m) : (singleWalk I d).vtx 0 = uvertex I d := by
  simp [DartWalk.vtx,singleWalk,gluedRibbon]

theorem singleWalk_vtx1 (d : UDart m) : (singleWalk I d).vtx 1 = uvertex I (urev d) := by
  simp [DartWalk.vtx,singleWalk,gluedRibbon]

theorem singleWalk_vtx (d : UDart m) (i : Nat) (hi : i≤1) :
    (singleWalk I d).vtx i = uvertex I d ∨ (singleWalk I d).vtx i = uvertex I (urev d) := by
  change i ≤ 1 at hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact .inl (singleWalk_vtx0 I d)
  · exact .inr (singleWalk_vtx1 I d)

theorem singleWalk_simple (d : UDart m) : (singleWalk I d).Simple := by
  intro i j hi hj h
  change i ≤ 1 at hi
  change j ≤ 1 at hj
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rfl
  · rw [singleWalk_vtx0,singleWalk_vtx1] at h; exact ((uvertex_rev_ne I d) h.symm).elim
  · rw [singleWalk_vtx0,singleWalk_vtx1] at h; exact ((uvertex_rev_ne I d) h).elim
  · rfl

/-- Walks for the twelve star edges, from the star centre to the port through inner darts, with
the star centres and ports met only at the ends, and pairwise edge-disjoint. -/
structure StarWalks (hk : 3≤k) where
  walk : Fin 12 → DartWalk GR
  simple : ∀ s, (walk s).Simple
  start : ∀ s, (walk s).vtx 0 = uK hk (.inr (centerOf s))
  finish : ∀ s, (walk s).vtx (walk s).r = .inl (port s)
  inner : ∀ (s : Fin 12) (i : Nat), 0 < i → i < (walk s).r →
    ∃ w : Fin k, 3 ≤ w.val ∧ (walk s).vtx i = .inr w
  inner_edges : ∀ s i, i<(walk s).r → ∃ e, ((walk s).ds i).1 = .inr (.inr e)
  disjoint : ∀ s t i j, s≠t → i<(walk s).r → j<(walk t).r →
    ((walk s).ds i).1 ≠ ((walk t).ds j).1

variable {hk : 3≤k} (SW : StarWalks I hk)

/-- The walk drawing an edge of `K`. -/
def kWalk : KEdge → DartWalk GR
  | .inl h => singleWalk I (.inl h,false)
  | .inr (.inl v) => singleWalk I (.inr (.inl v),false)
  | .inr (.inr s) => SW.walk s

theorem kWalk_simple (e : KEdge) : (kWalk I SW e).Simple := by
  rcases e with h|v|s
  · exact singleWalk_simple I _
  · exact singleWalk_simple I _
  · exact SW.simple s

theorem kWalk_start (e : KEdge) : (kWalk I SW e).vtx 0 = uK hk (ends e).1 := by
  rcases e with h|v|s
  · rw [kWalk,singleWalk_vtx0]; rfl
  · rw [kWalk,singleWalk_vtx0]; rfl
  · exact SW.start s

theorem kWalk_finish (e : KEdge) : (kWalk I SW e).vtx (kWalk I SW e).r = uK hk (ends e).2 := by
  rcases e with h|v|s
  · change (singleWalk I _).vtx 1 = _; rw [singleWalk_vtx1]; rfl
  · change (singleWalk I _).vtx 1 = _; rw [singleWalk_vtx1]; rfl
  · exact SW.finish s

/-- The only vertices of `K` on the walk of an edge are its endpoints. -/
theorem kWalk_vertex (e : KEdge) (v : KVertex) (i : Nat) (hi : i≤(kWalk I SW e).r)
    (h : (kWalk I SW e).vtx i = uK hk v) : v=(ends e).1 ∨ v=(ends e).2 := by
  have hinj := uK_injective (k:=k) hk
  by_cases h0 : i=0
  · subst h0; rw [kWalk_start] at h; exact .inl (hinj h).symm
  by_cases hr : i=(kWalk I SW e).r
  · subst hr; rw [kWalk_finish] at h; exact .inr (hinj h).symm
  rcases e with g|g|s
  · exfalso; have h1 : (kWalk I SW (.inl g)).r = 1 := rfl; omega
  · exfalso; have h1 : (kWalk I SW (.inr (.inl g))).r = 1 := rfl; omega
  · have h1 : (kWalk I SW (.inr (.inr s))).r = (SW.walk s).r := rfl
    obtain ⟨w,hw,hv⟩ := SW.inner s i (by omega) (by omega)
    change (SW.walk s).vtx i = _ at h
    rw [hv] at h
    rcases v with p|j
    · simp [uK] at h
    · simp only [uK,Sum.inr.injEq] at h
      subst h
      change 3 ≤ j.val at hw
      omega

theorem kWalk_edges (e f : KEdge) (hef : e≠f) : ∀ i j, i<(kWalk I SW e).r → j<(kWalk I SW f).r →
    (GR).edge ((kWalk I SW e).ds i) ≠ (GR).edge ((kWalk I SW f).ds j) := by
  intro i j hi hj
  change ((kWalk I SW e).ds i).1 ≠ ((kWalk I SW f).ds j).1
  rcases e with g|g|s <;> rcases f with g'|g'|t
  · simp only [kWalk,singleWalk]; intro h; exact hef (by simpa using h)
  · simp [kWalk,singleWalk]
  · obtain ⟨e',he⟩ := SW.inner_edges t j hj
    simp only [kWalk,singleWalk] at he ⊢; rw [he]; simp
  · simp [kWalk,singleWalk]
  · simp only [kWalk,singleWalk]; intro h; exact hef (by simpa using h)
  · obtain ⟨e',he⟩ := SW.inner_edges t j hj
    simp only [kWalk,singleWalk] at he ⊢; rw [he]; simp
  · obtain ⟨e',he⟩ := SW.inner_edges s i hi
    simp only [kWalk,singleWalk] at he ⊢; rw [he]; simp
  · obtain ⟨e',he⟩ := SW.inner_edges s i hi
    simp only [kWalk,singleWalk] at he ⊢; rw [he]; simp
  · exact SW.disjoint s t i j (fun h => hef (by rw [h])) hi hj

noncomputable def kArc (e : KEdge) : WalkArc GR (kWalk I SW e) :=
  walkArc GR (kWalk I SW e) (kWalk_simple I SW e)

theorem kWalk_r_pos (e : KEdge) : (0:ℝ) < ((4*(kWalk I SW e).r : Nat) : ℝ) := by
  have := (kWalk I SW e).r_pos
  exact_mod_cast (show 0<4*(kWalk I SW e).r by omega)

/-- The reparametrization of the unit interval onto the arc's parameter interval. -/
noncomputable def reparam (e : KEdge) :
    unitInterval ≃ₜ Icc (0:ℝ) ((4*(kWalk I SW e).r:Nat):ℝ) :=
  (iccHomeoI (0:ℝ) _ (kWalk_r_pos I SW e)).symm

theorem reparam_zero (e : KEdge) : reparam I SW e 0 = WalkArc.param 0 (by omega) := by
  apply Subtype.ext; simp [reparam,WalkArc.param]

theorem reparam_one (e : KEdge) :
    reparam I SW e 1 = WalkArc.param (4*(kWalk I SW e).r) le_rfl := by
  apply Subtype.ext; simp [reparam,WalkArc.param]

/-- The drawing of `K` in the glued surface. -/
noncomputable def gluedDrawing : KDrawing (Poly (GR).surface) where
  site v := vertexSite GR (uK hk v)
  site_injective := (vertexSite_injective GR).comp (uK_injective hk)
  arc e := (kArc I SW e).g.comp (reparam I SW e : C(unitInterval,_))
  arc_embedding e := (kArc I SW e).emb.comp (reparam I SW e).isClosedEmbedding
  arc_zero e := by
    change (kArc I SW e).g (reparam I SW e 0) = _
    rw [reparam_zero]
    have h := (kArc I SW e).at_vertex 0 (by omega)
    simp only [Nat.mul_zero] at h
    rw [h,kWalk_start]
  arc_one e := by
    change (kArc I SW e).g (reparam I SW e 1) = _
    rw [reparam_one,(kArc I SW e).at_vertex _ le_rfl,kWalk_finish]
  arc_vertex e v t h := by
    have hm : vertexSite GR (uK hk v) ∈ range (kArc I SW e).g :=
      ⟨reparam I SW e t,h⟩
    obtain ⟨i,hi,hv⟩ := ((kArc I SW e).mem_range_vertexSite _).1 hm
    exact kWalk_vertex I SW e v i hi hv

theorem gluedDrawing_range (e : KEdge) :
    range ((gluedDrawing I SW).arc e) = range (kArc I SW e).g := by
  change range ((kArc I SW e).g ∘ reparam I SW e) = _
  rw [range_comp,(reparam I SW e).surjective.range_eq,image_univ]

/-- The vertex set of the walk of an edge. -/
def walkVerts (e : KEdge) : Set (UVertex k) :=
  {a | ∃ i ≤ (kWalk I SW e).r, (kWalk I SW e).vtx i = a}

theorem gluedDrawing_inter (e f : KEdge) (hef : e≠f) :
    range ((gluedDrawing I SW).arc e) ∩ range ((gluedDrawing I SW).arc f) =
      vertexSite GR '' (walkVerts I SW e ∩ walkVerts I SW f) := by
  rw [gluedDrawing_range,gluedDrawing_range]
  exact (kArc I SW e).inter_eq (kArc I SW f) (kWalk_edges I SW e f hef)

theorem walkVerts_single (d : UDart m) (a : UVertex k) :
    (∃ i ≤ (singleWalk I d).r, (singleWalk I d).vtx i = a) ↔
      a = uvertex I d ∨ a = uvertex I (urev d) := by
  constructor
  · rintro ⟨i,hi,rfl⟩; exact singleWalk_vtx I d i hi
  · rintro (rfl|rfl)
    · exact ⟨0,by simp [singleWalk],singleWalk_vtx0 I d⟩
    · exact ⟨1,le_rfl,singleWalk_vtx1 I d⟩

/-- Star walks meet grid points only at their port. -/
theorem star_grid_vertex (s : Fin 12) (p : Coord) (i : Nat) (hi : i≤(SW.walk s).r)
    (h : (SW.walk s).vtx i = .inl p) : p = port s := by
  by_cases h0 : i=0
  · subst h0; rw [SW.start] at h; simp [uK] at h
  by_cases hr : i=(SW.walk s).r
  · subst hr; rw [SW.finish] at h; simpa using h.symm
  obtain ⟨w,-,hw⟩ := SW.inner s i (by omega) (by omega)
  rw [hw] at h; simp at h

/-- The common vertices of two walks of independent edges, at least one of them a grid edge,
are empty. -/
theorem walkVerts_indep_grid (e f : KEdge) (hef : KIndependent e f)
    (hg : ∀ s : Fin 12, e ≠ .inr (.inr s)) : walkVerts I SW e ∩ walkVerts I SW f = ∅ := by
  obtain ⟨h1,h2,h3,h4⟩ := hef
  have hinj := uK_injective (k:=k) hk
  ext a
  simp only [mem_inter_iff,mem_empty_iff_false,iff_false,not_and]
  intro ha hb
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨j,hj,hj'⟩ := hb
  -- the vertex `a` of `e` is an endpoint of `e`
  have hend : ∀ x : UVertex k, (∃ i ≤ (kWalk I SW e).r, (kWalk I SW e).vtx i = x) →
      x = uK hk (ends e).1 ∨ x = uK hk (ends e).2 := by
    rintro x ⟨i,hi,rfl⟩
    have hr : (kWalk I SW e).r = 1 := by
      rcases e with g|g|s
      · rfl
      · rfl
      · exact (hg s rfl).elim
    rcases (show i = 0 ∨ i = (kWalk I SW e).r by omega) with rfl|h
    · exact .inl (kWalk_start I SW e)
    · rw [h]; exact .inr (kWalk_finish I SW e)
  rcases hend _ ⟨i,hi,rfl⟩ with ha|ha <;> rw [ha] at hj' <;>
    rcases kWalk_vertex I SW f _ j hj hj' with hb|hb
  · exact h1 hb
  · exact h2 hb
  · exact h3 hb
  · exact h4 hb

end HananiTutteGenusThree.Upper
