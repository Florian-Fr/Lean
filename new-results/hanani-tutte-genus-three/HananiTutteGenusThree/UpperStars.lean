import HananiTutteGenusThree.UpperDrawing
import HananiTutteGenusThree.GridFacesGeom

/-!
# An explicit rotation system of `K` of genus at most four

The relative graph `H` with the rotations `R(Uᵢ) = (aᵢ,bᵢ,cᵢ,dᵢ)`, `R(P)`, `R(Q)` has three
faces. Gluing it into the annular grid gives an explicit rotation system of the graph `K`
itself (the dart, edge and vertex types are literally those of `K`). Its capped ribbon surface
is an actual closed orientable surface of genus `g ≤ 4`, and `K` is embedded in it: there is a
drawing of `K` on the genus-`g` normal-form surface in which distinct edges meet only at common
endpoints.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Set
open TopComb.Nerve TopComb.TriangulatedSurfaces

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def starTail (c : IDart 12) : Fin 3 ⊕ Fin 12 := if c.2 then .inr c.1 else .inl (centerOf c.1)
def starNextE (e : Fin 12) : Fin 12 := ⟨4*(e.val/4) + (e.val%4+1)%4,by omega⟩
def starPrevE (e : Fin 12) : Fin 12 := ⟨4*(e.val/4) + (e.val%4+3)%4,by omega⟩
def starNext (c : IDart 12) : IDart 12 := if c.2 then c else (starNextE c.1,false)
def starPrev (c : IDart 12) : IDart 12 := if c.2 then c else (starPrevE c.1,false)
def starTerm (s : Fin 12) : IDart 12 := (s,true)
/-- The three faces of `H` with the rotations `R`. -/
def starFace (c : IDart 12) : Fin 3 :=
  if c.2 then ![1,2,1,0,0,1,2,1,1,0,1,2] c.1 else ![0,1,2,1,1,0,1,2,2,1,0,1] c.1
def starFaceBase (f : Fin 3) : IDart 12 := ![(0,false),(0,true),(1,true)] f
def starVBase (v : Fin 3) : IDart 12 := (⟨4*v.val,by omega⟩,false)

theorem starFace_reach' : ∀ c : IDart 12, ∃ i < 12,
    (innerFaceNext starTail starNext starTerm)^[i] (starFaceBase (starFace c)) = c := by
  decide

theorem starVertex_reach' : ∀ c : IDart 12, ∀ v : Fin 3, starTail c = .inl v →
    ∃ i < 4, starNext^[i] (starVBase v) = c := by
  decide

/-- The relative graph `H` with its genus-three rotation, as inner data. -/
def starData : InnerData 12 3 3 where
  itail := starTail
  inext := starNext
  iprev := starPrev
  term := starTerm
  iface := starFace
  term_tail := by decide
  tail_term := by decide
  rev_tail := by decide
  next_tail := by decide
  prev_tail := by decide
  next_prev := by decide
  prev_next := by decide
  next_ne := by decide
  vertex_reach v := ⟨starVBase v,by revert v; decide,fun c hc => by
    obtain ⟨i,-,hi⟩ := starVertex_reach' c v hc; exact ⟨i,hi⟩⟩
  face_step := by decide
  face_reach f := ⟨starFaceBase f,by revert f; decide,fun c hc => by
    obtain ⟨i,-,hi⟩ := starFace_reach' c; rw [hc] at hi; exact ⟨i,hi⟩⟩
  connect := ⟨fun _ => 0,fun v => ⟨starVBase v,by revert v; decide,
    fun w hw => by decide +revert⟩⟩

/-- **An explicit rotation system of `K`**, with the actual darts, tails and reversal of `K`. -/
noncomputable def kRotation : GridRotation (UCyc starData) where
  ribbon := gluedRibbon starData
  vertex_eq d := by rcases d with ⟨(e|e|e),b⟩ <;> cases b <;> rfl
  rev_eq _ := rfl
  edge_eq _ := rfl

/-- The capped ribbon surface of the explicit rotation system of `K` is an actual closed
orientable surface of genus at most four, containing the subdivided graph `K` as a closed
subspace. -/
theorem kRotation_genus_le_four : ∃ g : Nat, g≤4 ∧
    kRotation.ribbon.surface.eulerChar = 2 - 2*(g:Int) ∧
    Nonempty (Poly kRotation.ribbon.surface ≃ₜ WordSpace (SurfaceType.orientable g).word) ∧
    Topology.IsClosedEmbedding kRotation.ribbon.graphInclusion := by
  obtain ⟨g,h1,h2,h3,h4⟩ := glued_surface starData
  refine ⟨g,?_,h2,h3,h4⟩
  push_cast at h1
  omega

/-! ## The embedding of `K` as a drawing -/

theorem three_le : (3:Nat)≤3 := le_rfl

def starWalks : StarWalks starData three_le where
  walk s := singleWalk starData (innerDart (s,false))
  simple s := singleWalk_simple starData _
  start s := by rw [singleWalk_vtx0]; rfl
  finish s := by change (singleWalk starData _).vtx 1 = _; rw [singleWalk_vtx1]; rfl
  inner s i h0 h1 := by change i<1 at h1; omega
  inner_edges s i _ := ⟨s,rfl⟩
  disjoint s t i j hst _ _ := by
    change (Sum.inr (Sum.inr s) : UEdge 12) ≠ .inr (.inr t)
    simpa using hst

theorem kWalk_r_one (e : KEdge) : (kWalk starData starWalks e).r = 1 := by
  rcases e with g|g|s <;> rfl

theorem walkVerts_star (e : KEdge) (a : UVertex 3) :
    a ∈ walkVerts starData starWalks e ↔
      a = uK three_le (ends e).1 ∨ a = uK three_le (ends e).2 := by
  have hr := kWalk_r_one e
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact .inl (kWalk_start _ _ e)
    · have := kWalk_finish starData starWalks e; rw [hr] at this; exact .inr this
  · rintro (rfl|rfl)
    · exact ⟨0,by omega,kWalk_start _ _ e⟩
    · refine ⟨1,by omega,?_⟩
      have := kWalk_finish starData starWalks e; rwa [hr] at this

/-- In the glued surface, distinct edges of `K` meet exactly at their common endpoints. -/
theorem starDrawing_isEmbedding : (gluedDrawing starData starWalks).IsEmbedding := by
  intro e f hef
  rw [gluedDrawing_inter _ _ e f hef]
  change _ = vertexSite _ ∘ uK three_le '' _
  rw [image_comp]
  congr 1
  ext a
  simp only [mem_inter_iff,walkVerts_star,mem_image,mem_ofPred_eq]
  constructor
  · rintro ⟨h1,h2⟩
    rcases h1 with rfl|rfl
    · refine ⟨_,⟨.inl rfl,?_⟩,rfl⟩
      rcases h2 with h|h
      · exact .inl (uK_injective three_le h)
      · exact .inr (uK_injective three_le h)
    · refine ⟨_,⟨.inr rfl,?_⟩,rfl⟩
      rcases h2 with h|h
      · exact .inl (uK_injective three_le h)
      · exact .inr (uK_injective three_le h)
  · rintro ⟨v,⟨h1,h2⟩,rfl⟩
    constructor
    · rcases h1 with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rcases h2 with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl

/-- **`K` embeds in the closed orientable surface of some genus `g ≤ 4`**: a drawing on the
normal-form surface by closed embedded arcs, meeting no other vertex, in which two distinct
edges meet exactly at their common endpoints. -/
theorem K_embedding_genus_le_four : ∃ g : Nat, g≤4 ∧
    ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable g).word), Dr.IsEmbedding := by
  obtain ⟨g,hg,-,⟨φ⟩,-⟩ := kRotation_genus_le_four
  exact ⟨g,hg,(gluedDrawing starData starWalks).map φ,
    KDrawing.map_isEmbedding _ φ starDrawing_isEmbedding⟩

end HananiTutteGenusThree.Upper
