import RandomThresholds.ActualChartDensity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds.TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance minimumNullSupportFinite (S : Set F) : Fintype S := Fintype.ofFinite _

/-- Genuine minimum-face support of a specified actual null dart word,
not a minimum disk area and not a homological filling. -/
def MinimumNullFaceSet (a : V) (w : List (Dart E)) (S : Set F) : Prop :=
  (X.restrictFaces S).PathRel a a w [] ∧
    ∀ T : Set F, (X.restrictFaces T).PathRel a a w [] → Nat.card S ≤ Nat.card T

theorem exists_minimum_null_faceSet (a : V) (w : List (Dart E))
    (h : X.PathRel a a w []) : ∃ S, X.MinimumNullFaceSet a w S := by
  let Q (k : ℕ) := ∃ S : Set F, (X.restrictFaces S).PathRel a a w [] ∧ Nat.card S=k
  have hQ : ∃ k,Q k := ⟨_,Set.univ,(X.pathRel_restrict_iff Set.univ (by simp)).mpr h,rfl⟩
  obtain ⟨S,hs,hcard⟩ := Nat.find_spec hQ
  refine ⟨S,hs,?_⟩
  intro T hT
  rw [hcard]
  exact Nat.find_min' hQ ⟨T,hT,rfl⟩

theorem MinimumNullFaceSet.rational_free {a : V} {w : List (Dart E)} {S : Set F}
    (h : X.MinimumNullFaceSet a w S) (flag : Bool) (hd : X.SelectiveDensity flag) :
    ((X.restrictFaces S).boundary2 (K:=ℚ)).ker=⊥ := by
  by_contra hn
  obtain ⟨f,hf⟩ := (X.restrictFaces S).selective_rational_cycle_redundancy flag
    (X.selectiveDensity_restrictFaces flag hd S) hn
  have hnew := X.restrict_remove_face_rel S f (((X.restrictFaces S).delete_one_face_pathRel f hf).mpr h.1)
  have hmin := h.2 _ hnew
  have H : Nat.card (↑(S \ {f.val} : Set F)) < Nat.card S := by
    exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr f.property)
  omega

namespace FreePair
variable {X} (p : X.FreePair)

def collapse_into_faceRestriction : p.collapse.VertexFixedCellMap (X.restrictFaces {f | f≠p.face}) where
  edge := Subtype.val
  face := id
  endpoint _ _ := rfl
  boundary _ _ := rfl

theorem retraction_kept_word {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (havoid : ∀ d∈w,d.1≠p.removedEdge) :
    p.collapse_into_faceRestriction.toWordMorphism.mapClass
      (p.retraction.mapClass (WordClass.mk hw)) =
      WordClass.mk ((X.restrict_walk_iff {f | f≠p.face}).mpr hw) := by
  induction hw with
  | nil => rfl
  | cons d hw ih =>
    have hd := havoid d (List.mem_cons_self)
    rw [show WordClass.mk (.cons d hw : X.Walk _ _ _) =
      (WordClass.ofDart d).comp (WordClass.mk hw) from rfl]
    rw [WordMorphism.mapClass_comp,WordMorphism.mapClass_comp,WordMorphism.mapClass_ofDart,
      show p.retraction.dart d=p.replaceDart d from rfl,p.replaceDart_of_kept d hd,
      ih (fun e he => havoid e (List.mem_cons_of_mem _ he))]
    rfl

/-- Deleting the unique face on a free edge unused by the boundary
preserves actual nullity of the specified word. -/
theorem delete_face_of_avoiding_free {a : V} {w : List (Dart E)} (h : X.PathRel a a w [])
    (havoid : ∀ d∈w,d.1≠p.removedEdge) :
    (X.restrictFaces {f | f≠p.face}).PathRel a a w [] := by
  have H := congrArg (fun x => p.collapse_into_faceRestriction.toWordMorphism.mapClass
    (p.retraction.mapClass x)) (WordClass.sound h)
  rw [p.retraction_kept_word h.valid.1 havoid] at H
  exact WordClass.eq_of_mk _ (Walk.nil a) H

end FreePair

/-- Every actual degree-one edge of a minimum nullhomotopy support
must occur on the original word. Otherwise collapse that free edge
and keep exactly the same boundary word with fewer triangular cells. -/
theorem MinimumNullFaceSet.free_edge_in_word {a : V} {w : List (Dart E)} {S : Set F}
    (h : X.MinimumNullFaceSet a w S) (e : E)
    (he : (X.restrictFaces S).degree e=1) :
    ∃ d∈w,d.1=e := by
  let Q := X.restrictFaces S
  have he' : (univ.filter (fun f : S => Q.incident e f)).card=1 := he
  obtain ⟨f,hf⟩ := card_eq_one.mp he'
  have heinc : Q.incident e f := (mem_filter.mp (by rw [hf]; simp)).2
  obtain ⟨i,hi⟩ := heinc
  let p : Q.FreePair := ⟨f,i,by
    intro g j hge
    have hg : g∈univ.filter (fun f : S => Q.incident e f) :=
      mem_filter.mpr ⟨mem_univ _,j,hge.trans hi⟩
    rw [hf] at hg
    simpa using hg⟩
  by_contra! havoid
  have hnew := X.restrict_remove_face_rel S f
    (p.delete_face_of_avoiding_free h.1 (by intro d hd; rw [show p.removedEdge=e from hi]; exact havoid d hd))
  have hmin := h.2 _ hnew
  have H : Nat.card (↑(S \ {f.val} : Set F)) < Nat.card S :=
    Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr f.property)
  omega

end RandomThresholds.TriComplex
