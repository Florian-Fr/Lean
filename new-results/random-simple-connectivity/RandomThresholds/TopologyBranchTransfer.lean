import RandomThresholds.TopologyCellWordMap

/-! Actual sheet and branch projection into an original face-deleted
complex. Degree-one sides map to the actual branch graph. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable local instance : Fintype X.BranchEdge := Fintype.ofFinite _
noncomputable local instance (e₀ : X.BranchEdge) : Fintype (X.AwayBranchEdge e₀) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetFace c) := Fintype.ofFinite _

def branchCellMap (P : Set F) : X.branchGraph.CellMap (X.restrictFaces P) where
  vertex := id
  edge := Subtype.val
  face := fun f => f.elim
  endpoint_comm _ _ := rfl
  boundary_comm f := f.elim

def branchAwayCellMap (e₀ : X.BranchEdge) (P : Set F) :
    (X.branchAwayGraph e₀).CellMap (X.restrictFaces P) where
  vertex := id
  edge := fun e => e.1.1
  face := fun f => f.elim
  endpoint_comm _ _ := rfl
  boundary_comm f := f.elim

/-- Lift an actual original walk using only branch edges to the branch
graph with its original edge identities. -/
theorem lift_branch_walk (P : Set F) {a b : V} {w : List (Dart E)}
    (h : (X.restrictFaces P).Walk a b w) (hf : ∀ d ∈ w, X.degree d.1 ≠ 2) :
    ∃ p : List (Dart X.BranchEdge), X.branchGraph.Walk a b p ∧
      p.map (X.branchCellMap P).dart = w := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons d h ih =>
    have hd := hf d (by simp)
    obtain ⟨p,hp,hmap⟩ := ih (fun k hk => hf k (by simp [hk]))
    exact ⟨(⟨d.1,hd⟩,d.2)::p,Walk.cons (X:=X.branchGraph) (⟨d.1,hd⟩,d.2) hp,congrArg (List.cons d) hmap⟩

theorem lift_away_walk (e₀ : X.BranchEdge) (P : Set F) {a b : V} {w : List (Dart E)}
    (h : (X.restrictFaces P).Walk a b w)
    (hf : ∀ d ∈ w, X.degree d.1 ≠ 2 ∧ d.1 ≠ e₀.1) :
    ∃ p : List (Dart (X.AwayBranchEdge e₀)), (X.branchAwayGraph e₀).Walk a b p ∧
      p.map (X.branchAwayCellMap e₀ P).dart = w := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons d h ih =>
    have hd := hf d (by simp)
    obtain ⟨p,hp,hmap⟩ := ih (fun k hk => hf k (by simp [hk]))
    let z : Dart (X.AwayBranchEdge e₀) := (⟨⟨d.1,hd.1⟩,fun H => hd.2 (congrArg Subtype.val H)⟩,d.2)
    exact ⟨z::p,Walk.cons (X:=X.branchAwayGraph e₀) z hp,congrArg (List.cons d) hmap⟩

/-- Every original loop using only edges of a rank-zero branch graph is
already null in the actual target, independently of its remaining faces. -/
theorem branch_loop_null_zero (P : Set F) (hz : X.branchRank = 0)
    {a : V} {w : List (Dart E)} (h : (X.restrictFaces P).Walk a a w)
    (hf : ∀ d ∈ w, X.degree d.1 ≠ 2) :
    WordClass.mk h = WordClass.id a := by
  obtain ⟨p,hp,hmap⟩ := X.lift_branch_walk P h hf
  let g := X.branchCellMap P
  have H := X.branchGraph.graphRank_zero_all_loops (X.restrictFaces P) g.vertex
    g.toVertexWordMorphism (X.branchGraph_rank_eq.trans hz) hp
  change X.branchGraph.evalMappedWord (X.restrictFaces P) g.vertex g.dartClass p hp =
    WordClass.id a at H
  rw [g.evalMapped_eq] at H
  exact (show ∀ w' (h' : (X.restrictFaces P).Walk a a w'), w' = w →
    WordClass.mk h' = WordClass.mk h from fun w' h' H => by subst w'; rfl) _ _ hmap ▸ H

/-- Every original branch loop avoiding the distinguished branch edge
contracts in any actual target obtained by deleting original faces. -/
theorem branch_loop_null_away (P : Set F)
    (hdeg : ∀ e : E, 2 ≤ X.degree e) (hb : (∑ e : E, (X.degree e - 2)) ≤ 3)
    (e₀ : X.BranchEdge) {a : V} {w : List (Dart E)}
    (h : (X.restrictFaces P).Walk a a w)
    (hf : ∀ d ∈ w, X.degree d.1 ≠ 2 ∧ d.1 ≠ e₀.1) :
    WordClass.mk h = WordClass.id a := by
  obtain ⟨p,hp,hmap⟩ := X.lift_away_walk e₀ P h hf
  let g := X.branchAwayCellMap e₀ P
  have H := (X.branchAwayGraph e₀).graphRank_zero_all_loops (X.restrictFaces P) g.vertex
    g.toVertexWordMorphism (X.branchAway_rank_zero hdeg hb e₀) hp
  change (X.branchAwayGraph e₀).evalMappedWord (X.restrictFaces P) g.vertex g.dartClass p hp =
    WordClass.id a at H
  rw [g.evalMapped_eq] at H
  exact (show ∀ w' (h' : (X.restrictFaces P).Walk a a w'), w' = w →
    WordClass.mk h' = WordClass.mk h from fun w' h' H => by subst w'; rfl) _ _ hmap ▸ H

noncomputable def sheetCellMap (c : X.CutSheetClass) (P : Set F)
    (hP : ∀ f : X.Cut.SheetFace c, f.1 ∈ P) :
    (X.cutSheet c).CellMap (X.restrictFaces P) where
  vertex := X.cutSheetProjection
  edge := fun e => X.splitProjection e.1
  face := fun f => ⟨f.1,hP f⟩
  endpoint_comm _ _ := rfl
  boundary_comm f i := by
    change X.boundary f.1 i = (X.splitProjection (X.splitSide f.1 i),(X.boundary f.1 i).2)
    rw [X.splitProjection_side]

noncomputable def puncturedSheetCellMap (c : X.CutSheetClass) (f₀ : X.Cut.SheetFace c) :
    ((X.cutSheet c).PuncturedSheet f₀).CellMap (X.restrictFaces {f | f ≠ f₀.1}) where
  vertex := X.cutSheetProjection
  edge := fun e => X.splitProjection e.1
  face := fun f => ⟨f.1.1,fun h => f.2 (Subtype.ext h)⟩
  endpoint_comm _ _ := rfl
  boundary_comm f i := by
    change X.boundary f.1.1 i = (X.splitProjection (X.splitSide f.1.1 i),(X.boundary f.1.1 i).2)
    rw [X.splitProjection_side]

/-- If the branch graph is a forest, all boundary loops of every
punctured sheet have null image in the original face-deleted target. -/
theorem punctured_sheet_boundary_null_zero (c : X.CutSheetClass) (f₀ : X.Cut.SheetFace c)
    (hz : X.branchRank = 0) :
    BoundaryMapsNull (g:=(X.puncturedSheetCellMap c f₀).toVertexWordMorphism) := by
  intro a w h hf
  let g := X.puncturedSheetCellMap c f₀
  change ((X.cutSheet c).PuncturedSheet f₀).evalMappedWord _ g.vertex g.dartClass w h = _
  rw [g.evalMapped_eq]
  apply X.branch_loop_null_zero _ hz (g.mapWalk h)
  intro d hd
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  exact X.cutSheet_free_projects_branch ⟨k.1,hf k hk⟩

/-- All boundary loops not visiting a specified original branch edge
contract in the actual original face-deleted target. -/
theorem sheet_boundary_null_away (c : X.CutSheetClass) (P : Set F)
    (hP : ∀ f : X.Cut.SheetFace c, f.1 ∈ P)
    (hdeg : ∀ e : E, 2 ≤ X.degree e) (hb : (∑ e : E, (X.degree e - 2)) ≤ 3)
    (e₀ : X.BranchEdge) (q : (X.cutSheet c).BoundaryEdge)
    (hq : ∀ e : (X.cutSheet c).BoundaryEdge, X.splitProjection e.1.1 = e₀.1 → e = q) :
    BoundaryAwayMapsNull (g:=(X.sheetCellMap c P hP).toVertexWordMorphism) q := by
  intro a w h hf
  let g := X.sheetCellMap c P hP
  change (X.cutSheet c).evalMappedWord _ g.vertex g.dartClass w h = _
  rw [g.evalMapped_eq]
  apply X.branch_loop_null_away P hdeg hb e₀ (g.mapWalk h)
  intro d hd
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  have hfree := hf k hk
  refine ⟨X.cutSheet_free_projects_branch ⟨k.1,hfree.1⟩,?_⟩
  intro heq
  exact hfree.2 (congrArg Subtype.val (hq ⟨k.1,hfree.1⟩ heq))

theorem punctured_sheet_boundary_null_away (c : X.CutSheetClass) (f₀ : X.Cut.SheetFace c)
    (hdeg : ∀ e : E, 2 ≤ X.degree e) (hb : (∑ e : E, (X.degree e - 2)) ≤ 3)
    (e₀ : X.BranchEdge)
    (hn : ∀ q : (X.cutSheet c).BoundaryEdge, X.splitProjection q.1.1 ≠ e₀.1) :
    BoundaryMapsNull (g:=(X.puncturedSheetCellMap c f₀).toVertexWordMorphism) := by
  intro a w h hf
  let g := X.puncturedSheetCellMap c f₀
  change ((X.cutSheet c).PuncturedSheet f₀).evalMappedWord _ g.vertex g.dartClass w h = _
  rw [g.evalMapped_eq]
  apply X.branch_loop_null_away _ hdeg hb e₀ (g.mapWalk h)
  intro d hd
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  exact ⟨X.cutSheet_free_projects_branch ⟨k.1,hf k hk⟩,hn ⟨k.1,hf k hk⟩⟩

/-- If the distinguished branch edge is equivalent to an actual away
path, replace its occurrences in any original branch walk. -/
theorem branch_walk_avoid_after_relation (P : Set F) (e₀ : X.BranchEdge)
    {p : List (Dart E)}
    (hp : (X.restrictFaces P).Walk (X.endpoint e₀.1 false) (X.endpoint e₀.1 true) p)
    (hpf : ∀ d ∈ p, X.degree d.1 ≠ 2 ∧ d.1 ≠ e₀.1)
    (hr : WordClass.ofDart (X:=X.restrictFaces P) (e₀.1,false) = WordClass.mk hp)
    {a b : V} {w : List (Dart E)} (h : (X.restrictFaces P).Walk a b w)
    (hwf : ∀ d ∈ w, X.degree d.1 ≠ 2) :
    ∃ q : List (Dart E), ∃ hq : (X.restrictFaces P).Walk a b q,
      (∀ d ∈ q, X.degree d.1 ≠ 2 ∧ d.1 ≠ e₀.1) ∧ WordClass.mk hq = WordClass.mk h := by
  classical
  let Y := X.restrictFaces P
  have step (d : Dart E) (hd : X.degree d.1 ≠ 2) :
      ∃ q : List (Dart E), ∃ hq : Y.Walk (Y.start d) (Y.finish d) q,
        (∀ k ∈ q, X.degree k.1 ≠ 2 ∧ k.1 ≠ e₀.1) ∧ WordClass.mk hq = WordClass.ofDart d := by
    rcases d with ⟨e,b⟩
    by_cases he : e = e₀.1
    · subst e
      cases b
      · exact ⟨p,hp,hpf,hr.symm⟩
      · refine ⟨reverseWord p,Walk.reverse Y hp,?_,?_⟩
        · intro k hk
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
          exact hpf t (List.mem_reverse.mp ht)
        · exact (congrArg WordClass.inv hr).symm.trans (eq_of_heq (WordClass.inv_ofDart (X:=Y) (e₀.1,false)))
    · exact ⟨[(e,b)],Walk.single (X:=Y) (e,b),fun k hk => by
        rw [List.mem_singleton.mp hk]; exact ⟨hd,he⟩,rfl⟩
  induction h with
  | nil => exact ⟨[],.nil _,by simp,rfl⟩
  | cons d h ih =>
    obtain ⟨q,hq,hqf,heq⟩ := step d (hwf d (by simp))
    obtain ⟨r,hrw,hrf,hre⟩ := ih (fun k hk => hwf k (by simp [hk]))
    refine ⟨q++r,hq.append hrw,fun k hk => (List.mem_append.mp hk).elim (hqf k) (hrf k),?_⟩
    exact (WordClass.comp_mk hq hrw).symm.trans
      (congrArg₂ WordClass.comp heq hre)

theorem branch_loop_null_after_relation (P : Set F)
    (hdeg : ∀ e : E, 2 ≤ X.degree e) (hb : (∑ e : E, (X.degree e - 2)) ≤ 3)
    (e₀ : X.BranchEdge) {p : List (Dart E)}
    (hp : (X.restrictFaces P).Walk (X.endpoint e₀.1 false) (X.endpoint e₀.1 true) p)
    (hpf : ∀ d ∈ p, X.degree d.1 ≠ 2 ∧ d.1 ≠ e₀.1)
    (hr : WordClass.ofDart (X:=X.restrictFaces P) (e₀.1,false) = WordClass.mk hp)
    {a : V} {w : List (Dart E)} (h : (X.restrictFaces P).Walk a a w)
    (hwf : ∀ d ∈ w, X.degree d.1 ≠ 2) :
    WordClass.mk h = WordClass.id a := by
  obtain ⟨q,hq,hqf,heq⟩ := X.branch_walk_avoid_after_relation P e₀ hp hpf hr h hwf
  exact heq.symm.trans (X.branch_loop_null_away P hdeg hb e₀ hq hqf)

section Counts
open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces
noncomputable local instance : Fintype X.SplitEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.Cut.NormalVertex := by
  classical
  exact Fintype.ofSurjective (Quotient.mk X.Cut.linkSetoid) Quotient.mk_surjective
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetEdge X.cutEveryEdge c) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype (X.Cut.SheetVertex X.cutEveryEdge c) := Fintype.ofFinite _
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryVertex) := Fintype.ofFinite _
local instance (c : X.CutSheetClass) : Finite ((X.cutSheet c).BoundaryComponent) :=
  Finite.of_surjective (Quotient.mk (X.cutSheet c).boundarySetoid) Quotient.mk_surjective
noncomputable local instance (c : X.CutSheetClass) : Fintype ((X.cutSheet c).BoundaryComponent) := Fintype.ofFinite _

theorem sheet_degree_weak (c : X.CutSheetClass) :
    ∀ e, (X.cutSheet c).degree e = 1 ∨ (X.cutSheet c).degree e = 2 := by
  intro e
  rw [X.Cut.sheet_degree X.cutEveryEdge]
  exact X.branchCut_degree_one_or_two e.1

/-- A genus-zero sheet with null boundary image has an actually redundant
original face, not merely a redundant abstract relator. -/
theorem genus_zero_sheet_redundant (c : X.CutSheetClass) (f₀ : X.Cut.SheetFace c)
    (hχ : (X.cutSheet c).chi + (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) = 2)
    (hn : BoundaryMapsNull (g:=(X.puncturedSheetCellMap c f₀).toVertexWordMorphism)) :
    (X.restrictFaces {f | f ≠ f₀.1}).PathRel (X.start (X.boundary f₀.1 0))
      (X.start (X.boundary f₀.1 0)) (X.faceWord f₀.1) [] := by
  classical
  let Z := X.cutSheet c
  let g := X.puncturedSheetCellMap c f₀
  have H := Z.genusZero_missing_face_null
    (X.Cut.sheet_every_edge X.cutEveryEdge) (X.Cut.sheet_every_vertex X.cutEveryEdge)
    (X.sheet_degree_weak c) (X.Cut.sheet_connected_links X.cutEveryEdge)
    (X.Cut.sheet_graphConnected X.cutEveryEdge c) (X.Cut.sheet_dualConnected X.cutEveryEdge c) hχ hn
  have hs := (Z.restrict_walk_iff {f | f ≠ f₀}).mpr (Z.faceWord_walk f₀)
  have heq : ((Z.faceWord f₀).map g.dart) = X.faceWord f₀.1 := by
    simp [Z,g,faceWord,CellMap.dart,puncturedSheetCellMap,cutSheet,
      sheet,sheetBoundary,branchCut,splitBoundary]
  have hstart : g.vertex (Z.start (Z.boundary f₀ 0)) = X.start (X.boundary f₀.1 0) := by
    change X.endpoint (X.splitProjection (X.splitSide f₀.1 0)) (X.boundary f₀.1 0).2 = _
    rw [X.splitProjection_side]
    rfl
  have H' : WordClass.mk (g.mapWalk hs) =
      WordClass.id (X:=X.restrictFaces {f | f ≠ f₀.1}) (g.vertex (Z.start (Z.boundary f₀ 0))) := by
    have T := g.evalMapped_eq hs
    exact T.symm.trans H
  have Hr := Quotient.exact H'
  change (X.restrictFaces {f | f ≠ f₀.1}).PathRel (g.vertex (Z.start (Z.boundary f₀ 0))) (g.vertex (Z.start (Z.boundary f₀ 0))) ((Z.faceWord f₀).map g.dart) [] at Hr
  rw [heq,hstart] at Hr
  exact Hr

/-- A genuine genus-zero sheet with exactly one incidence of the
distinguished branch edge kills all original branch loops in any
face-deleted target containing that entire sheet. -/
theorem one_copy_sheet_kills_branch (c : X.CutSheetClass) (P : Set F)
    (hP : ∀ f : X.Cut.SheetFace c, f.1 ∈ P)
    (hdeg : ∀ e : E, 2 ≤ X.degree e) (hb : (∑ e : E, (X.degree e - 2)) ≤ 3)
    (e₀ : X.BranchEdge) (q : (X.cutSheet c).BoundaryEdge)
    (hq₀ : X.splitProjection q.1.1 = e₀.1)
    (hq : ∀ e : (X.cutSheet c).BoundaryEdge, X.splitProjection e.1.1 = e₀.1 → e = q)
    (hχ : (X.cutSheet c).chi + (Fintype.card ((X.cutSheet c).BoundaryComponent) : ℤ) = 2)
    {a : V} {w : List (Dart E)} (h : (X.restrictFaces P).Walk a a w)
    (hwf : ∀ d ∈ w, X.degree d.1 ≠ 2) :
    WordClass.mk h = WordClass.id a := by
  classical
  let Z := X.cutSheet c
  let Y := X.restrictFaces P
  let g := X.sheetCellMap c P hP
  let he := X.Cut.sheet_every_edge X.cutEveryEdge (c:=c)
  let hv := X.Cut.sheet_every_vertex X.cutEveryEdge (c:=c)
  let hd := X.sheet_degree_weak c
  let hc := X.Cut.sheet_connected_links X.cutEveryEdge (c:=c)
  have hnb := Z.boundary_edge_not_bridge he hv hd hc q
  obtain ⟨p,hp,hpf⟩ := Z.boundaryAway_walk q (Z.boundaryEndpoint q false) (Z.boundaryEndpoint q true) hnb
  have hn := X.sheet_boundary_null_away c P hP hdeg hb e₀ q hq
  let g' := g.toVertexWordMorphism
  have loop := (Walk.single (X:=Z) (q.1,false)).append (Walk.reverse Z hp)
  have hfree : ∀ d ∈ ([(q.1,false)] ++ reverseWord p), Z.degree d.1 = 1 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · rw [List.mem_singleton.mp hd]; exact q.2
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      exact (hpf e (List.mem_reverse.mp he)).1
  have H := Z.single_boundary_edge_genus_zero_kill he hv hd hc
    (X.Cut.sheet_graphConnected X.cutEveryEdge c) (X.Cut.sheet_dualConnected X.cutEveryEdge c)
    hχ hn _ _ loop hfree
  let u : Z.WordClass (Z.endpoint q.1 false) (Z.endpoint q.1 true) := WordClass.ofDart (X:=Z) (q.1,false)
  let v : Z.WordClass (Z.endpoint q.1 false) (Z.endpoint q.1 true) := WordClass.mk hp
  have Hmap : g'.mapClass (u.comp v.inv) = WordClass.id (g.vertex (Z.endpoint q.1 false)) := H
  have H' : (g'.mapClass u).comp (g'.mapClass v).inv = WordClass.id (g.vertex (Z.endpoint q.1 false)) := by
    calc
      _ = (g'.mapClass u).comp (g'.mapClass v.inv) :=
          congrArg (fun t => (g'.mapClass u).comp t) (g'.mapClass_inv v).symm
      _ = g'.mapClass (u.comp v.inv) := (g'.mapClass_comp u v.inv).symm
      _ = WordClass.id (g.vertex (Z.endpoint q.1 false)) := Hmap
  have T' := congrArg (fun t => t.comp (g'.mapClass v)) H'
  have T : g'.mapClass u = g'.mapClass v := by
    calc
      _ = (g'.mapClass u).comp (WordClass.id _) := (WordClass.comp_id _).symm
      _ = (g'.mapClass u).comp ((g'.mapClass v).inv.comp (g'.mapClass v)) :=
        congrArg _ (WordClass.inv_comp _).symm
      _ = ((g'.mapClass u).comp (g'.mapClass v).inv).comp (g'.mapClass v) := (WordClass.comp_assoc _ _ _).symm
      _ = (WordClass.id _).comp (g'.mapClass v) := T'
      _ = _ := WordClass.id_comp _
  have heq : WordClass.ofDart (X:=Y) (X.splitProjection q.1.1,false) =
      WordClass.mk (g.mapWalk hp) := by
    change g'.mapClass (WordClass.ofDart (q.1,false)) = g'.mapClass (WordClass.mk hp) at T
    rw [g'.mapClass_ofDart,VertexWordMorphism.mapClass_mk] at T
    change g.dartClass (q.1,false) = Z.evalMappedWord Y g.vertex g.dartClass p hp at T
    rw [g.evalMapped_eq] at T
    exact T
  have hpath : Y.Walk (X.endpoint e₀.1 false) (X.endpoint e₀.1 true) (p.map g.dart) := by
    have hp' := g.mapWalk hp
    change Y.Walk (X.endpoint (X.splitProjection q.1.1) false)
      (X.endpoint (X.splitProjection q.1.1) true) (p.map g.dart) at hp'
    rwa [hq₀] at hp'
  have hmap : ∀ d ∈ p.map g.dart, X.degree d.1 ≠ 2 ∧ d.1 ≠ e₀.1 := by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    have hfree := (hpf k hk)
    exact ⟨X.cutSheet_free_projects_branch ⟨k.1,hfree.1⟩,fun heq =>
      hfree.2 (congrArg Subtype.val (hq ⟨k.1,hfree.1⟩ heq))⟩
  have Haux (e : E) (he : e = e₀.1) {p : List (Dart E)}
      (hp : Y.Walk (X.endpoint e false) (X.endpoint e true) p)
      (heq : WordClass.ofDart (X:=Y) (e,false) = WordClass.mk hp)
      (hp' : Y.Walk (X.endpoint e₀.1 false) (X.endpoint e₀.1 true) p) :
      WordClass.ofDart (X:=Y) (e₀.1,false) = WordClass.mk hp' := by
    subst e; exact heq
  exact X.branch_loop_null_after_relation P hdeg hb e₀ hpath hmap
    (Haux _ hq₀ (g.mapWalk hp) heq hpath) h hwf

/-- If all original branch loops already contract in a face-deleted
target, every boundary loop of the corresponding punctured sheet does. -/
theorem punctured_sheet_boundary_null_of_branch (c : X.CutSheetClass) (f₀ : X.Cut.SheetFace c)
    (hbranch : ∀ (a : V) (w : List (Dart E))
       (h : (X.restrictFaces {f | f ≠ f₀.1}).Walk a a w),
       (∀ d ∈ w, X.degree d.1 ≠ 2) → WordClass.mk h = WordClass.id a) :
    BoundaryMapsNull (g:=(X.puncturedSheetCellMap c f₀).toVertexWordMorphism) := by
  intro a w h hf
  let g := X.puncturedSheetCellMap c f₀
  change ((X.cutSheet c).PuncturedSheet f₀).evalMappedWord _ g.vertex g.dartClass w h = _
  rw [g.evalMapped_eq]
  apply hbranch _ _ (g.mapWalk h)
  intro d hd
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  exact X.cutSheet_free_projects_branch ⟨k.1,hf k hk⟩

end Counts
end TriComplex
end RandomThresholds
