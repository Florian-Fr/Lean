import RandomThresholds.TopologyMorphism
import RandomThresholds.TopologyInverse

/-! Elementary deletion of a free edge and its unique incident triangle,
with inverse actual word-class maps. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

structure FreePair where
  face : F
  side : Fin 3
  free : ∀ g j, (X.boundary g j).1 = (X.boundary face side).1 → g = face

namespace FreePair

variable {X} (p : X.FreePair)

def removedEdge : E := (X.boundary p.face p.side).1

abbrev EKeep := {e : E // e ≠ p.removedEdge}
abbrev FKeep := {f : F // f ≠ p.face}

def keptBoundary (f : p.FKeep) (i : Fin 3) : Dart p.EKeep :=
  (⟨(X.boundary f.1 i).1, fun h => f.2 (p.free f.1 i h)⟩, (X.boundary f.1 i).2)

/-- The actual subcomplex after the elementary free pair collapse. -/
def collapse : TriComplex V p.EKeep p.FKeep where
  endpoint e := X.endpoint e.1
  endpoint_ne e := X.endpoint_ne e.1
  boundary := p.keptBoundary
  cyclic f i := X.cyclic f.1 i
  edge_inj f := fun _i _j h => X.edge_inj f.1 (congrArg Subtype.val h)
  corner_inj f := X.corner_inj f.1

def inclusion : p.collapse.VertexFixedCellMap X where
  edge := Subtype.val
  face := Subtype.val
  endpoint _ _ := rfl
  boundary _ _ := rfl

def includedDart (d : Dart E) (h : d.1 ≠ p.removedEdge) : Dart p.EKeep := (⟨d.1,h⟩,d.2)

def keptDartClass (d : Dart E) (h : d.1 ≠ p.removedEdge) :
    p.collapse.WordClass (X.start d) (X.finish d) :=
  WordClass.ofDart (X := p.collapse) (p.includedDart d h)

theorem keptDartClass_rev (d : Dart E) (h : d.1 ≠ p.removedEdge)
    (h' : d.rev.1 ≠ p.removedEdge) :
    HEq (p.keptDartClass d.rev h') (p.keptDartClass d h).inv := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

theorem side_ne_removed (j : Fin 3) (h : j ≠ p.side) :
    (X.boundary p.face j).1 ≠ p.removedEdge :=
  fun he => h (X.edge_inj p.face he)

def keptSide (j : Fin 3) (h : j ≠ p.side) :
    p.collapse.WordClass (X.corner p.face j) (X.corner p.face (j+1)) :=
  X.corner_finish p.face j ▸ p.keptDartClass (X.boundary p.face j) (p.side_ne_removed j h)

theorem next_ne : p.side + 1 ≠ p.side := by
  have h : ∀ j : Fin 3, j + 1 ≠ j := by decide
  exact h _

theorem nextnext_ne : (p.side+1)+1 ≠ p.side := by
  have h : ∀ j : Fin 3, (j+1)+1 ≠ j := by decide
  exact h _

theorem nextnextnext : ((p.side+1)+1)+1 = p.side := by
  have h : ∀ j : Fin 3, ((j+1)+1)+1 = j := by decide
  exact h _

/-- The surviving two-side route, from the end of the removed dart to its
start, uses only the two genuinely surviving actual edge identities. -/
def remainingRoute : p.collapse.WordClass (X.corner p.face (p.side+1)) (X.corner p.face p.side) :=
  cast (congrArg (fun j => p.collapse.WordClass (X.corner p.face (p.side+1)) (X.corner p.face j)) p.nextnextnext)
    ((p.keptSide (p.side+1) p.next_ne).comp (p.keptSide ((p.side+1)+1) p.nextnext_ne))

/-- The replacement of the removed forward dart. -/
def forwardReplacement : p.collapse.WordClass
    (X.start (X.boundary p.face p.side)) (X.finish (X.boundary p.face p.side)) :=
  (X.corner_finish p.face p.side).symm ▸ p.remainingRoute.inv

/-- The replacement of any dart; the removed actual edge is replaced by
the opposite sides of its unique face, in the correct orientation. -/
noncomputable def replaceDart (d : Dart E) :
    p.collapse.WordClass (X.start d) (X.finish d) := by
  classical
  by_cases he : d.1 = p.removedEdge
  · by_cases hb : d.2 = (X.boundary p.face p.side).2
    · have hd : d = X.boundary p.face p.side := Prod.ext he hb
      exact hd.symm ▸ p.forwardReplacement
    · have hb' : d.2 = !(X.boundary p.face p.side).2 := by
        cases h₁ : d.2 <;> cases h₂ : (X.boundary p.face p.side).2 <;> simp_all
      have hd : d = (X.boundary p.face p.side).rev := Prod.ext he hb'
      exact hd.symm ▸ (X.finish_rev (X.boundary p.face p.side)).symm ▸ p.forwardReplacement.inv
  · exact p.keptDartClass d he

theorem replaceDart_of_kept (d : Dart E) (h : d.1 ≠ p.removedEdge) :
    p.replaceDart d = p.keptDartClass d h := by
  classical
  unfold replaceDart
  simp only [dite_eq_right h]

theorem replaceDart_forward :
    p.replaceDart (X.boundary p.face p.side) = p.forwardReplacement := by
  classical
  unfold replaceDart
  simp [removedEdge]

theorem replaceDart_back :
    HEq (p.replaceDart (X.boundary p.face p.side).rev) p.forwardReplacement.inv := by
  classical
  unfold replaceDart
  simp [Dart.rev, removedEdge]
  exact eqRec_heq _ _


theorem replaceDart_rev (d : Dart E) : HEq (p.replaceDart d.rev) (p.replaceDart d).inv := by
  classical
  by_cases hd : d.1 = p.removedEdge
  · have hf : d = X.boundary p.face p.side ∨ d = (X.boundary p.face p.side).rev := by
      rcases d with ⟨e,b⟩
      change e = (X.boundary p.face p.side).1 at hd
      subst e
      cases b <;> cases hb : (X.boundary p.face p.side).2 <;> simp [Dart.rev,hb] <;>
        (apply Prod.ext <;> simp [hb])
    rcases hf with rfl | rfl
    · rw [p.replaceDart_forward]
      exact p.replaceDart_back
    · rw [Dart.rev_rev, p.replaceDart_forward]
      have h := p.replaceDart_back
      have haux {a b c d : V} (ha : a = c) (hb : b = d)
          {u : p.collapse.WordClass a b} {v : p.collapse.WordClass c d} (he : HEq u v) :
          HEq u.inv v.inv := by
        subst c
        subst d
        exact heq_of_eq (congrArg WordClass.inv (eq_of_heq he))
      have h' := haux (X.start_rev _) (X.finish_rev _) h
      rw [WordClass.inv_inv] at h'
      exact h'.symm
  · rw [p.replaceDart_of_kept d hd, p.replaceDart_of_kept d.rev hd]
    exact p.keptDartClass_rev d hd hd

theorem replacement_spur (d : Dart E) :
    X.evalWord p.collapse p.replaceDart [d,d.rev] (Walk.spur (X := X) d) =
      WordClass.id (X.start d) := by
  rcases d with ⟨e,b⟩
  cases b
  · have h := p.replaceDart_rev (e,false)
    have he : p.replaceDart (e,true) = (p.replaceDart (e,false)).inv := eq_of_heq h
    change (p.replaceDart (e,false)).comp
      ((p.replaceDart (e,true)).comp (WordClass.id _)) = _
    rw [WordClass.comp_id, he]
    exact WordClass.comp_inv _
  · have h := p.replaceDart_rev (e,true)
    have he : p.replaceDart (e,false) = (p.replaceDart (e,true)).inv := eq_of_heq h
    change (p.replaceDart (e,true)).comp
      ((p.replaceDart (e,false)).comp (WordClass.id _)) = _
    rw [WordClass.comp_id, he]
    exact WordClass.comp_inv _

/-- The replacement's evaluation on a side retained in the unique face. -/
theorem evalSide_kept (j : Fin 3) (h : j ≠ p.side) :
    X.evalSide p.collapse p.replaceDart p.face j = p.keptSide j h := by
  unfold evalSide keptSide
  -- An endpoint transport commutes with evaluation of the single-word path.
  have haux (a b : V) (d : Dart E) (ha : X.start d = a) (hb : X.finish d = b)
      (hw : X.Walk a b [d])
      (hkept : d.1 ≠ p.removedEdge) :
      X.evalWord p.collapse p.replaceDart [d] hw =
        (ha ▸ hb ▸ p.keptDartClass d hkept) := by
    subst a
    subst b
    rw [X.evalWord_single, p.replaceDart_of_kept d hkept]
  exact haux _ _ _ rfl (X.corner_finish p.face j) _ (p.side_ne_removed j h)

theorem evalSide_removed :
    X.evalSide p.collapse p.replaceDart p.face p.side = p.remainingRoute.inv := by
  have haux (a b : V) (d : Dart E) (ha : X.start d = a) (hb : X.finish d = b)
      (hw : X.Walk a b [d]) :
      X.evalWord p.collapse p.replaceDart [d] hw = (ha ▸ hb ▸ p.replaceDart d) := by
    subst a
    subst b
    exact X.evalWord_single p.collapse _ d
  have he := haux (X.corner p.face p.side) (X.corner p.face (p.side+1))
    (X.boundary p.face p.side) rfl (X.corner_finish p.face p.side)
    (X.corner_finish p.face p.side ▸ Walk.single (X.boundary p.face p.side))
  change X.evalSide p.collapse p.replaceDart p.face p.side =
    (X.corner_finish p.face p.side ▸ p.replaceDart (X.boundary p.face p.side)) at he
  refine he.trans ?_
  rw [p.replaceDart_forward]
  unfold forwardReplacement
  exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))


theorem evalSide_surviving (g : p.FKeep) (j : Fin 3) :
    X.evalSide p.collapse p.replaceDart g.1 j = p.collapse.sideClass g j := by
  have hkeep : (X.boundary g.1 j).1 ≠ p.removedEdge := fun h => g.2 (p.free g.1 j h)
  have haux (a b : V) (d : Dart E) (ha : X.start d = a) (hb : X.finish d = b)
      (hw : X.Walk a b [d]) (hkept : d.1 ≠ p.removedEdge) :
      X.evalWord p.collapse p.replaceDart [d] hw =
        (ha ▸ hb ▸ p.keptDartClass d hkept) := by
    subst a
    subst b
    rw [X.evalWord_single, p.replaceDart_of_kept d hkept]
  have he := haux (X.corner g.1 j) (X.corner g.1 (j+1)) (X.boundary g.1 j)
    rfl (X.corner_finish g.1 j) (X.corner_finish g.1 j ▸ Walk.single _) hkeep
  refine he.trans ?_
  have transport (a b c : V) (hc : b = c) (w : List (Dart p.EKeep))
      (hw : p.collapse.Walk a b w) :
      (hc ▸ WordClass.mk hw) = WordClass.mk (hc ▸ hw) := by subst c; rfl
  change (X.corner_finish g.1 j ▸ WordClass.mk (Walk.single (X := p.collapse)
      (p.includedDart (X.boundary g.1 j) hkeep))) = p.collapse.sideClass g j
  exact (transport _ _ _ (X.corner_finish g.1 j) _ (Walk.single (X := p.collapse)
    (p.includedDart (X.boundary g.1 j) hkeep))).trans rfl

theorem replacement_deleted_face :
    X.evalWord p.collapse p.replaceDart (X.faceWord p.face) (X.faceWord_walk p.face) =
      WordClass.id (X.start (X.boundary p.face 0)) := by
  rw [X.evalFace_eq]
  cases p with
  | mk f i hf =>
    fin_cases i
    · let p : X.FreePair := ⟨f,0,hf⟩
      change ((X.evalSide p.collapse p.replaceDart p.face 0).comp
        (X.evalSide p.collapse p.replaceDart p.face 1)).comp
        (X.evalSide p.collapse p.replaceDart p.face 2) = _
      have h1 : (1 : Fin 3) ≠ p.side := by change (1 : Fin 3) ≠ 0; decide
      have h2 : (2 : Fin 3) ≠ p.side := by change (2 : Fin 3) ≠ 0; decide
      rw [p.evalSide_removed, p.evalSide_kept 1 h1, p.evalSide_kept 2 h2]
      change (((p.keptSide 1 h1).comp (p.keptSide 2 h2)).inv.comp
        (p.keptSide 1 h1)).comp (p.keptSide 2 h2) = _
      rw [WordClass.comp_assoc, WordClass.inv_comp]
      rfl
    · let p : X.FreePair := ⟨f,1,hf⟩
      change ((X.evalSide p.collapse p.replaceDart p.face 0).comp
        (X.evalSide p.collapse p.replaceDart p.face 1)).comp
        (X.evalSide p.collapse p.replaceDart p.face 2) = _
      have h0 : (0 : Fin 3) ≠ p.side := by change (0 : Fin 3) ≠ 1; decide
      have h2 : (2 : Fin 3) ≠ p.side := by change (2 : Fin 3) ≠ 1; decide
      rw [p.evalSide_kept 0 h0, p.evalSide_removed, p.evalSide_kept 2 h2]
      change ((p.keptSide 0 h0).comp
        ((p.keptSide 2 h2).comp (p.keptSide 0 h0)).inv).comp (p.keptSide 2 h2) = _
      rw [WordClass.inv_comp_distrib, ← WordClass.comp_assoc, WordClass.comp_inv,
        WordClass.id_comp, WordClass.inv_comp]
      rfl
    · let p : X.FreePair := ⟨f,2,hf⟩
      change ((X.evalSide p.collapse p.replaceDart p.face 0).comp
        (X.evalSide p.collapse p.replaceDart p.face 1)).comp
        (X.evalSide p.collapse p.replaceDart p.face 2) = _
      have h0 : (0 : Fin 3) ≠ p.side := by change (0 : Fin 3) ≠ 2; decide
      have h1 : (1 : Fin 3) ≠ p.side := by change (1 : Fin 3) ≠ 2; decide
      rw [p.evalSide_kept 0 h0, p.evalSide_kept 1 h1, p.evalSide_removed]
      change ((p.keptSide 0 h0).comp (p.keptSide 1 h1)).comp
        ((p.keptSide 0 h0).comp (p.keptSide 1 h1)).inv = _
      rw [WordClass.comp_inv]
      rfl

theorem replacement_triangle (g : F) :
    X.evalWord p.collapse p.replaceDart (X.faceWord g) (X.faceWord_walk g) =
      WordClass.id (X.start (X.boundary g 0)) := by
  by_cases h : g = p.face
  · subst g
    exact p.replacement_deleted_face
  · rw [X.evalFace_eq, p.evalSide_surviving ⟨g,h⟩ 0,
      p.evalSide_surviving ⟨g,h⟩ 1, p.evalSide_surviving ⟨g,h⟩ 2]
    exact p.collapse.sideClass_cycle ⟨g,h⟩

/-- Elementary collapse gives a genuine map of word presentations,
with every actual triangular relator respected. -/
noncomputable def retraction : X.WordMorphism p.collapse where
  dart := p.replaceDart
  spur := p.replacement_spur
  triangle := p.replacement_triangle


/-- Collapse followed by inclusion on a surviving dart is the original
actual dart class. -/
theorem inclusion_keptDart (d : Dart E) (h : d.1 ≠ p.removedEdge) :
    p.inclusion.toWordMorphism.mapClass (p.keptDartClass d h) =
      WordClass.ofDart (X := X) d := by
  change p.inclusion.toWordMorphism.mapClass (WordClass.ofDart
    (X := p.collapse) (p.includedDart d h)) = _
  rw [p.inclusion.toWordMorphism.mapClass_ofDart]
  rfl

theorem retraction_inclusion_dart (d : Dart p.EKeep) :
    p.retraction.mapClass (p.inclusion.toWordMorphism.dart d) =
      WordClass.ofDart (X := p.collapse) d := by
  change p.retraction.mapClass (WordClass.ofDart (X := X) (p.inclusion.dart d)) = _
  rw [p.retraction.mapClass_ofDart]
  exact p.replaceDart_of_kept (p.inclusion.dart d) d.1.2

theorem inclusion_keptSide (j : Fin 3) (h : j ≠ p.side) :
    p.inclusion.toWordMorphism.mapClass (p.keptSide j h) = X.sideClass p.face j := by
  have he := p.inclusion.toWordMorphism.mapClass_transport (X.corner_finish p.face j)
    (p.keptDartClass (X.boundary p.face j) (p.side_ne_removed j h))
  refine he.trans ?_
  rw [p.inclusion_keptDart]
  have transport (a b c : V) (hc : b = c) (w : List (Dart E)) (hw : X.Walk a b w) :
      (hc ▸ WordClass.mk hw) = WordClass.mk (hc ▸ hw) := by subst c; rfl
  exact transport _ _ _ (X.corner_finish p.face j) _ (Walk.single (X.boundary p.face j))

/-- The surviving opposite route maps to the inverse of the removed
actual side class. -/
theorem inclusion_remainingRoute :
    p.inclusion.toWordMorphism.mapClass p.remainingRoute = (X.sideClass p.face p.side).inv := by
  cases p with
  | mk f i hf =>
    fin_cases i
    · let p : X.FreePair := ⟨f,0,hf⟩
      have h1 : (1 : Fin 3) ≠ p.side := by change (1 : Fin 3) ≠ 0; decide
      have h2 : (2 : Fin 3) ≠ p.side := by change (2 : Fin 3) ≠ 0; decide
      change p.inclusion.toWordMorphism.mapClass ((p.keptSide 1 h1).comp (p.keptSide 2 h2)) =
        (X.sideClass f 0).inv
      rw [WordMorphism.mapClass_comp, p.inclusion_keptSide, p.inclusion_keptSide]
      have hc := X.sideClass_cycle f
      have hh := congrArg (fun x => (X.sideClass f 0).inv.comp x) hc
      rw [WordClass.comp_assoc, ← WordClass.comp_assoc (X.sideClass f 0).inv,
        WordClass.inv_comp, WordClass.id_comp, WordClass.comp_id] at hh
      exact hh
    · let p : X.FreePair := ⟨f,1,hf⟩
      have h0 : (0 : Fin 3) ≠ p.side := by change (0 : Fin 3) ≠ 1; decide
      have h2 : (2 : Fin 3) ≠ p.side := by change (2 : Fin 3) ≠ 1; decide
      change p.inclusion.toWordMorphism.mapClass ((p.keptSide 2 h2).comp (p.keptSide 0 h0)) =
        (X.sideClass f 1).inv
      rw [WordMorphism.mapClass_comp, p.inclusion_keptSide, p.inclusion_keptSide]
      rw [X.sideClass_potential f 2, X.sideClass_potential f 0,
        WordClass.comp_assoc, ← WordClass.comp_assoc (X.cornerPotential f (2+1))]
      change (X.cornerPotential f 2).inv.comp
        (((X.cornerPotential f 0).comp (X.cornerPotential f 0).inv).comp (X.cornerPotential f 1)) =
          (X.sideClass f 1).inv
      rw [WordClass.comp_inv, WordClass.id_comp, X.sideClass_inv_potential f 1]
      rfl
    · let p : X.FreePair := ⟨f,2,hf⟩
      have h0 : (0 : Fin 3) ≠ p.side := by change (0 : Fin 3) ≠ 2; decide
      have h1 : (1 : Fin 3) ≠ p.side := by change (1 : Fin 3) ≠ 2; decide
      change p.inclusion.toWordMorphism.mapClass ((p.keptSide 0 h0).comp (p.keptSide 1 h1)) =
        (X.sideClass f 2).inv
      rw [WordMorphism.mapClass_comp, p.inclusion_keptSide, p.inclusion_keptSide]
      have hc := X.sideClass_cycle f
      have hh := congrArg (fun x => x.comp (X.sideClass f 2).inv) hc
      rw [WordClass.comp_assoc, WordClass.comp_inv, WordClass.comp_id, WordClass.id_comp] at hh
      exact hh

theorem inclusion_forwardReplacement :
    p.inclusion.toWordMorphism.mapClass p.forwardReplacement =
      WordClass.ofDart (X := X) (X.boundary p.face p.side) := by
  have he := p.inclusion.toWordMorphism.mapClass_transport
    (X.corner_finish p.face p.side).symm p.remainingRoute.inv
  refine he.trans ?_
  rw [WordMorphism.mapClass_inv,
    p.inclusion_remainingRoute, WordClass.inv_inv]
  have haux (a b c : V) (h : b = c) (w : List (Dart E)) (hw : X.Walk a b w) :
      (h.symm ▸ WordClass.mk (h ▸ hw)) = WordClass.mk hw := by subst c; rfl
  exact haux _ _ _ (X.corner_finish p.face p.side) _ (Walk.single (X.boundary p.face p.side))

theorem inclusion_retraction_dart (d : Dart E) :
    p.inclusion.toWordMorphism.mapClass (p.retraction.dart d) = WordClass.ofDart (X := X) d := by
  change p.inclusion.toWordMorphism.mapClass (p.replaceDart d) = _
  by_cases hd : d.1 = p.removedEdge
  · have hf : d = X.boundary p.face p.side ∨ d = (X.boundary p.face p.side).rev := by
      rcases d with ⟨e,b⟩
      change e = (X.boundary p.face p.side).1 at hd
      subst e
      cases b <;> cases hb : (X.boundary p.face p.side).2 <;> simp [Dart.rev,hb] <;>
        (apply Prod.ext <;> simp [hb])
    rcases hf with rfl | rfl
    · rw [p.replaceDart_forward, p.inclusion_forwardReplacement]
    · have he := p.replaceDart_back
      have haux {a b c d : V} (ha : a = c) (hb : b = d)
          {u : p.collapse.WordClass a b} {v : p.collapse.WordClass c d} (he : HEq u v) :
          HEq (p.inclusion.toWordMorphism.mapClass u) (p.inclusion.toWordMorphism.mapClass v) := by
        subst c
        subst d
        exact heq_of_eq (congrArg p.inclusion.toWordMorphism.mapClass (eq_of_heq he))
      apply eq_of_heq
      exact (haux (X.start_rev _) (X.finish_rev _) he).trans (by
        rw [WordMorphism.mapClass_inv, p.inclusion_forwardReplacement]
        exact WordClass.inv_ofDart _)
  · rw [p.replaceDart_of_kept d hd, p.inclusion_keptDart]

/-- Elementary free-edge collapse preserves the genuine based loop group. -/
noncomputable def collapseLoopEquiv (a : V) : X.EdgeLoopClass a ≃* p.collapse.EdgeLoopClass a :=
  MulEquiv.ofBijective (p.retraction.loopHom a)
    ⟨(p.retraction.loopHom_leftInverse p.inclusion.toWordMorphism p.inclusion_retraction_dart a).injective,
      (p.inclusion.toWordMorphism.loopHom_leftInverse p.retraction p.retraction_inclusion_dart a).surjective⟩

/-- The actual topological fundamental groups are isomorphic before and
after a free edge and its unique incident triangular cell are deleted. -/
noncomputable def collapseRealizationEquiv
    [DecidableEq V] [DecidableEq E] [DecidableEq F] (a : V) :
    FundamentalGroup (AbstractSimplicialComplex.Realization X.barycentric)
      (AbstractSimplicialComplex.vertex X.barycentric (.vertex a)) ≃*
    FundamentalGroup (AbstractSimplicialComplex.Realization p.collapse.barycentric)
      (AbstractSimplicialComplex.vertex p.collapse.barycentric (.vertex a)) :=
  (X.realizationLoopEquiv a).symm.trans
    ((p.collapseLoopEquiv a).trans (p.collapse.realizationLoopEquiv a))

end FreePair
end TriComplex
end RandomThresholds
