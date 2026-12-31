import RandomThresholds.PruningVoltagePaths

/-! The actual universal edge-word cover: voltage is the based path
group itself (or any explicitly isomorphic group). All lifted loops are
null and vertices are connected; the deck action on each fiber is regular. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
namespace RootPaths

variable {V E F G : Type*} [Group G]
variable {X : TriComplex V E F} {a : V} (p : X.RootPaths a)
variable (e : X.WordClass a a ≃* G)

def rootVoltage (k : E) : G := e (p.edgeGenerator k)

theorem rootVoltage_value (w : List (Dart E)) :
    wordValue (p.rootVoltage e) w = e (wordValue p.edgeGenerator w) := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [wordValue_cons,wordValue_cons,map_mul,ih]
    rcases d with ⟨k,b⟩
    cases b <;> simp [dartValue,rootVoltage]

theorem rootVoltage_face (f : F) :
    wordValue (p.rootVoltage e) (X.faceWord f) = 1 := by
  rw [p.rootVoltage_value e,p.edgeGenerator_face,map_one]

def universalWordCover := X.voltageCover (p.rootVoltage e) (p.rootVoltage_face e)

theorem universalWordCover_connected (b : G × V) :
    ∃ w, (p.universalWordCover e).Walk (1,a) b w := by
  rcases b with ⟨g,v⟩
  obtain ⟨q,hq⟩ := e.surjective g
  obtain ⟨w,hw,rfl⟩ : ∃ (w : List (Dart E)) (hw : X.Walk a a w),
      WordClass.mk hw = q := by
    induction q using Quotient.inductionOn with
    | _ q => exact ⟨q.1,q.2,rfl⟩
  have hp := p.wordValue_edgeGenerator hw
  rw [p.pathClass_base,WordClass.id_comp,WordClass.inv_id,WordClass.comp_id] at hp
  have hg : wordValue (p.rootVoltage e) (w ++ (p.path v).1) = g := by
    rw [wordValue_append, p.rootVoltage_value, hp, hq,
      p.rootVoltage_value, p.edgeGenerator_path, map_one,mul_one]
  refine ⟨liftWord (p.rootVoltage e) 1 (w ++ (p.path v).1),?_⟩
  have hh := X.liftWalk (p.rootVoltage e) (p.rootVoltage_face e) (hw.append (p.path v).2) 1
  rw [hg,one_mul] at hh
  exact hh

/-- Any closed lifted walk is null by actual triangle/backtrack moves. -/
theorem universalWordCover_null {b : G × V} {w : List (Dart (G × E))}
    (hw : (p.universalWordCover e).Walk b b w) :
    (p.universalWordCover e).PathRel b b w [] := by
  let v := w.map projectCoverDart
  have hv : X.Walk b.2 b.2 v := X.project_cover_walk _ _ hw
  have he := X.cover_walk_eq_lift _ _ hw
  have hg : wordValue (p.rootVoltage e) v = 1 := by
    exact mul_left_cancel (he.2.symm.trans (mul_one b.1).symm)
  rw [p.rootVoltage_value] at hg
  have hi : wordValue p.edgeGenerator v = 1 := e.injective (hg.trans (map_one e).symm)
  rw [p.wordValue_edgeGenerator hv] at hi
  have hj : WordClass.mk hv = WordClass.id b.2 := by
    have h := congrArg (fun q : X.WordClass a a => (p.pathClass b.2).inv.comp
        (q.comp (p.pathClass b.2))) hi
    change (p.pathClass b.2).inv.comp
      ((((p.pathClass b.2).comp (WordClass.mk hv)).comp (p.pathClass b.2).inv).comp
        (p.pathClass b.2)) =
      (p.pathClass b.2).inv.comp ((WordClass.id a).comp (p.pathClass b.2)) at h
    simp only [WordClass.comp_assoc, WordClass.inv_comp,WordClass.comp_id,
      WordClass.id_comp] at h
    rw [← WordClass.comp_assoc (p.pathClass b.2).inv,WordClass.inv_comp,
      WordClass.id_comp] at h
    exact h
  have hr : X.PathRel b.2 b.2 v [] := WordClass.eq_of_mk hv (.nil _) hj
  have hl := X.lift_pathRel (p.rootVoltage e) (p.rootVoltage_face e) hr b.1
  rw [← he.1, ← he.2] at hl
  exact hl

/-- Fiber identification with genuine based path classes, not a freely
chosen group labeling. -/
def wordFiberEquiv (v : V) : G ≃ X.WordClass a v where
  toFun g := (e.symm g).comp (p.pathClass v)
  invFun q := e (q.comp (p.pathClass v).inv)
  left_inv g := by simp only [WordClass.comp_assoc,WordClass.comp_inv,
    WordClass.comp_id,e.apply_symm_apply]
  right_inv q := by simp only [e.symm_apply_apply,WordClass.comp_assoc,
    WordClass.inv_comp,WordClass.comp_id]

/-- The genuine fiber equivalence intertwines the lifted dart with
right concatenation by the actual edge path. -/
theorem wordFiberEquiv_dart (g : G) (d : Dart E) :
    p.wordFiberEquiv e (X.finish d) (g * dartValue (p.rootVoltage e) d) =
      (p.wordFiberEquiv e (X.start d) g).comp (WordClass.ofDart (X := X) d) := by
  have hv : dartValue (p.rootVoltage e) d = e (p.basedDart d) := by
    rw [← p.dartValue_edgeGenerator]
    rcases d with ⟨k,b⟩
    cases b <;> simp [dartValue,rootVoltage]
  rw [hv]
  change (e.symm (g * e (p.basedDart d))).comp (p.pathClass (X.finish d)) =
    ((e.symm g).comp (p.pathClass (X.start d))).comp _
  rw [map_mul,e.symm_apply_apply]
  change ((e.symm g).comp (p.basedDart d)).comp _ = _
  simp [basedDart,WordClass.comp_assoc]

#print axioms universalWordCover_connected
#print axioms universalWordCover_null
#print axioms wordFiberEquiv
#print axioms wordFiberEquiv_dart

end RootPaths
end RandomThresholds.TriComplex
