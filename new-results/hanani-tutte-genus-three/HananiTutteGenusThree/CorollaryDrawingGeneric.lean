import HananiTutteGenusThree.CorollaryDrawingCopy
import HananiTutteGenusThree.CorollaryDefs

/-!
# Drawings of `K_k` from walk systems of `K` in a rotation system

A *walk system* of `K` in a finite rotation system `R` assigns distinct vertices of `R` to the
vertices of `K` and to each edge of `K` a simple dart walk between the vertices of its ends,
meeting no other vertex of `K`, with the walks of distinct edges edge-disjoint.

For the bridged rotation system `bridged R n a` (`n+1` copies of `R`), copying the walk system
into every copy and drawing each copied walk by its PL arc gives a drawing of `K_{n+1}` on the
actual bridged surface (`copyDrawing`). We transfer three properties from combinatorial
conditions on the walk system:

* `copyDrawing_independentlyEven`: if the walks of two independent edges have an even number of
  common vertices;
* `copyDrawing_isEmbedding`: if the walks of two distinct edges meet exactly at the vertices of
  their common ends;
* `copyDrawing_isProper`: if every common vertex of the walks of two distinct edges is the vertex
  of a common end, or an interior vertex of both walks of degree four, not an attachment vertex,
  where the two walks use alternating ports and no third walk passes.
-/

namespace HananiTutteGenusThree.CorollaryDrawing

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper
open HananiTutteGenusThree.Corollary
open TopComb.Nerve Set

set_option linter.unusedSectionVars false

variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype D] [Fintype V] [Fintype E] [Fintype F]

/-- A walk system of `K` in the rotation system `R`. -/
structure KWalks (R : RibbonData D V E F) where
  site : KVertex → V
  site_injective : Function.Injective site
  walk : KEdge → DartWalk R
  simple : ∀ e, (walk e).Simple
  start : ∀ e, (walk e).vtx 0 = site (ends e).1
  finish : ∀ e, (walk e).vtx (walk e).r = site (ends e).2
  avoid : ∀ e v i, i ≤ (walk e).r → (walk e).vtx i = site v → v = (ends e).1 ∨ v = (ends e).2
  edges : ∀ e f, e ≠ f → ∀ i i', i < (walk e).r → i' < (walk f).r →
    R.edge ((walk e).ds i) ≠ R.edge ((walk f).ds i')

variable {R : RibbonData D V E F} (W : KWalks R) (n : Nat) (a : D)

namespace KWalks

/-- The vertex set of the walk of an edge. -/
def verts (e : KEdge) : Set V := {x | ∃ i ≤ (W.walk e).r, (W.walk e).vtx i = x}

end KWalks

theorem walk_r_pos' {R' : RibbonData D V E F} (w : DartWalk R') :
    (0:ℝ) < ((4*w.r : Nat) : ℝ) := by
  have := w.r_pos
  exact_mod_cast (show 0<4*w.r by omega)

/-- The reparametrization of the unit interval onto the parameter interval of a walk arc. -/
noncomputable def wreparam {R' : RibbonData D V E F} (w : DartWalk R') :
    unitInterval ≃ₜ Icc (0:ℝ) ((4*w.r:Nat):ℝ) :=
  (iccHomeoI (0:ℝ) _ (walk_r_pos' w)).symm

theorem wreparam_zero {R' : RibbonData D V E F} (w : DartWalk R') :
    wreparam w 0 = WalkArc.param 0 (by omega) := by
  apply Subtype.ext; simp [wreparam,WalkArc.param]

theorem wreparam_one {R' : RibbonData D V E F} (w : DartWalk R') :
    wreparam w 1 = WalkArc.param (4*w.r) le_rfl := by
  apply Subtype.ext; simp [wreparam,WalkArc.param]

local notation "B" => bridged R n a

/-- The arc of edge `e` of copy `j`. -/
noncomputable def cArc (e : KkEdge (n+1)) : WalkArcPL (B) (copyWalk R n a e.1 (W.walk e.2)) :=
  copyArc R n a e.1 (W.walk e.2) (W.simple e.2)

/-- **The drawing of `K_{n+1}` on the bridged surface.** -/
noncomputable def copyDrawing : KkDrawing (n+1) (Poly (B).surface) where
  site v := vertexSite (B) (v.1,W.site v.2)
  site_injective := by
    rintro ⟨j,v⟩ ⟨j',v'⟩ h
    have h' := Prod.mk.inj (vertexSite_injective (B) h)
    simp only at h'
    rw [h'.1,W.site_injective h'.2]
  arc e := (cArc W n a e).g.comp (wreparam (copyWalk R n a e.1 (W.walk e.2)) : C(unitInterval,_))
  arc_embedding e := (cArc W n a e).emb.comp (wreparam _).isClosedEmbedding
  arc_zero e := by
    change (cArc W n a e).g (wreparam _ 0) = _
    rw [wreparam_zero]
    have h := (cArc W n a e).toWalkArc.at_vertex 0 (by omega)
    simp only [Nat.mul_zero] at h
    rw [h,copyWalk_vtx,W.start]
    rfl
  arc_one e := by
    change (cArc W n a e).g (wreparam _ 1) = _
    rw [wreparam_one,(cArc W n a e).toWalkArc.at_vertex _ le_rfl,copyWalk_vtx,copyWalk_r,
      W.finish]
    rfl
  arc_vertex e v t h := by
    have hm : vertexSite (B) (v.1,W.site v.2) ∈ range (cArc W n a e).g :=
      ⟨wreparam _ t,h⟩
    obtain ⟨i,hi,hv⟩ := ((cArc W n a e).toWalkArc.mem_range_vertexSite _).1 hm
    rw [copyWalk_vtx] at hv
    obtain ⟨h1,h2⟩ := Prod.mk.inj hv
    rcases W.avoid e.2 v.2 i hi h2 with h|h
    · left; change v = (e.1,(ends e.2).1); rw [← h,h1]
    · right; change v = (e.1,(ends e.2).2); rw [← h,h1]

theorem copyDrawing_range (e : KkEdge (n+1)) :
    range ((copyDrawing W n a).arc e) = range (cArc W n a e).g := by
  change range ((cArc W n a e).g ∘ wreparam _) = _
  rw [range_comp,(wreparam _).surjective.range_eq,image_univ]

theorem copyDrawing_inter_ne (e f : KkEdge (n+1)) (h : e.1 ≠ f.1) :
    range ((copyDrawing W n a).arc e) ∩ range ((copyDrawing W n a).arc f) = ∅ := by
  rw [copyDrawing_range,copyDrawing_range]
  exact copyArc_inter_ne R n a h _ _

theorem copyDrawing_inter_same (j : Fin (n+1)) (e f : KEdge) (hef : e ≠ f) :
    range ((copyDrawing W n a).arc (j,e)) ∩ range ((copyDrawing W n a).arc (j,f)) =
      vertexSite (B) '' ((fun v => ((j,v) : BV V n)) '' (W.verts e ∩ W.verts f)) := by
  rw [copyDrawing_range,copyDrawing_range]
  exact copyArc_inter_same R n a j _ _ (W.edges e f hef)

theorem copyDrawing_mem_site (g : KkEdge (n+1)) (x : BV V n) :
    vertexSite (B) x ∈ range ((copyDrawing W n a).arc g) ↔ g.1 = x.1 ∧ x.2 ∈ W.verts g.2 := by
  rw [copyDrawing_range,cArc,copyArc_mem_vertexSite]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨rfl,i,hi,rfl⟩
  · rintro ⟨h1,i,hi,h2⟩; exact ⟨i,hi,by rw [h2,h1]⟩

/-! ## Transfer of independent evenness -/

theorem kIndependent_of_kk {j : Fin (n+1)} {e f : KEdge}
    (h : KkIndependent ((j,e) : KkEdge (n+1)) (j,f)) : KIndependent e f := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun h => h1 ?_,fun h => h2 ?_,fun h => h3 ?_,fun h => h4 ?_⟩ <;>
    simp [kkEnds,h]

theorem copyDrawing_independentlyEven
    (hW : ∀ e f, KIndependent e f → (W.verts e ∩ W.verts f).ncard % 2 = 0) :
    (copyDrawing W n a).IndependentlyEven := by
  rintro ⟨j,e⟩ ⟨j',f⟩ hef
  by_cases hj : j = j'
  · subst hj
    have hind := kIndependent_of_kk n hef
    have hne : e ≠ f := by
      rintro rfl; exact hind.1 rfl
    rw [copyDrawing_inter_same W n a j e f hne]
    refine ⟨toFinite _,?_⟩
    rw [ncard_image_of_injective _ (vertexSite_injective _),
      ncard_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
    exact hW e f hind
  · rw [copyDrawing_inter_ne W n a (j,e) (j',f) hj]
    simp

/-! ## Transfer of embeddings -/

theorem copyDrawing_isEmbedding
    (hW : ∀ e f, e ≠ f → W.verts e ∩ W.verts f =
      W.site '' {v | (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2)}) :
    (copyDrawing W n a).IsEmbedding := by
  rintro ⟨j,e⟩ ⟨j',f⟩ hef
  by_cases hj : j = j'
  · subst hj
    have hne : e ≠ f := fun h => hef (by rw [h])
    rw [copyDrawing_inter_same W n a j e f hne,hW e f hne]
    ext x
    simp only [mem_image,mem_ofPred_eq]
    constructor
    · rintro ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
      refine ⟨(j,v),?_,rfl⟩
      simp only [kkEnds,Prod.mk.injEq,true_and]
      exact hv
    · rintro ⟨⟨j',v⟩,hv,rfl⟩
      simp only [kkEnds,Prod.mk.injEq] at hv
      obtain ⟨h1|h1,h2|h2⟩ := hv <;>
        exact ⟨(j,W.site v),⟨W.site v,⟨v,⟨by tauto,by tauto⟩,rfl⟩,rfl⟩,by rw [h1.1]; rfl⟩
  · rw [copyDrawing_inter_ne W n a (j,e) (j',f) hj]
    symm
    rw [image_eq_empty]
    ext ⟨j'',v⟩
    simp only [kkEnds,Prod.mk.injEq,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
    intro h1 h2
    apply hj
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [← h1.1,h2.1]

/-! ## Transfer of properness -/

local notation "PtR" => RibbonData.Point D V E F

/-- Combinatorial properness of a walk system, relative to the attachment dart `a`. -/
def KWalks.CombProper : Prop :=
  ∀ e f, e ≠ f → ∀ x, x ∈ W.verts e → x ∈ W.verts f →
    (∃ v, (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2) ∧ x = W.site v) ∨
    (x ≠ R.vertex a ∧ x ≠ R.vertex (bdart R a) ∧
      (∃ (S : Deg4 R x) (i i' : Nat), 0 < i ∧ i < (W.walk e).r ∧ 0 < i' ∧ i' < (W.walk f).r ∧
        (W.walk e).vtx i = x ∧ (W.walk f).vtx i' = x ∧
        ({.l (R.rev ((W.walk e).ds (i-1))),.l ((W.walk e).ds i)} : Finset PtR) =
          {S.lP 0,S.lP 2} ∧
        ({.l (R.rev ((W.walk f).ds (i'-1))),.l ((W.walk f).ds i')} : Finset PtR) =
          {S.lP 1,S.lP 3}) ∧
      ∀ g, x ∈ W.verts g → g = e ∨ g = f)

theorem copyDrawing_isProper (hW : W.CombProper a) : (copyDrawing W n a).IsProper := by
  rintro ⟨j,e⟩ ⟨j',f⟩ hef
  by_cases hj : j = j'
  · subst hj
    have hne : e ≠ f := fun h => hef (by rw [h])
    rw [copyDrawing_inter_same W n a j e f hne]
    refine ⟨toFinite _,?_⟩
    rintro _ ⟨_,⟨x,⟨hxe,hxf⟩,rfl⟩,rfl⟩
    rcases hW e f hne x hxe hxf with ⟨v,h1,h2,rfl⟩|⟨ha,hb,⟨S,i,i',hi0,hir,hi0',hir',hx,hx',h02,h13⟩,
      hthird⟩
    · refine .inl ⟨(j,v),?_,?_,rfl⟩
      · rcases h1 with h|h <;> [left; right] <;> simp [kkEnds,h]
      · rcases h2 with h|h <;> [left; right] <;> simp [kkEnds,h]
    · refine .inr ⟨?_,?_⟩
      · rw [copyDrawing_range,copyDrawing_range]
        exact copy_transversal R n a S j ha hb (W.simple e) (W.simple f) hi0 hir hi0' hir'
          hx hx' h02 h13
      · rintro ⟨j'',g⟩ hg
        obtain ⟨h1,h2⟩ := (copyDrawing_mem_site W n a (j'',g) (j,x)).1 hg
        simp only at h1 h2
        subst h1
        rcases hthird g h2 with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl
  · rw [copyDrawing_inter_ne W n a (j,e) (j',f) hj]
    exact ⟨finite_empty,fun x hx => hx.elim⟩

end HananiTutteGenusThree.CorollaryDrawing
