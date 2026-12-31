import RandomThresholds.TopologyRationalSpine

/-! When the actual corner equivalence already connects every vertex link,
normalization changes only vertex names and gives the same genuine
fundamental groups. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex

namespace CellMap
variable {V E F W D H : Type*} {X : TriComplex V E F} {Y : TriComplex W D H}
variable (g : X.CellMap Y)

theorem mapPathRel {a b : V} {u v : List (Dart E)} (h : X.PathRel a b u v) :
    Y.PathRel (g.vertex a) (g.vertex b) (u.map g.dart) (v.map g.dart) := by
  induction h with
  | refl h => exact .refl (g.mapWalk h)
  | spur d =>
    rw [← g.start_comm d]
    exact .spur (g.dart d)
  | triangle f =>
    have hs : g.vertex (X.start (X.boundary f 0)) = Y.start (Y.boundary (g.face f) 0) := by
      rw [g.boundary_comm]
      exact (g.start_comm _).symm
    have hw : (X.faceWord f).map g.dart = Y.faceWord (g.face f) := by
      simp only [faceWord,List.map_cons,List.map_nil]
      exact congrArg₂ List.cons (g.boundary_comm f 0).symm
        (congrArg₂ List.cons (g.boundary_comm f 1).symm
          (congrArg₂ List.cons (g.boundary_comm f 2).symm rfl))
    rw [hs,hw]
    exact .triangle (g.face f)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | append _ _ ih ih' =>
    simp only [List.map_append]
    exact .append ih ih'

end CellMap

variable {V E F : Type*} (X : TriComplex V E F)

theorem normalProjection_injective_of_connected_germs
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e) :
    Function.Injective X.normalProjection := by
  intro v w h
  obtain ⟨d,rfl⟩ := Quotient.exists_rep v
  obtain ⟨e,rfl⟩ := Quotient.exists_rep w
  exact Quotient.sound (hconn d e h)

noncomputable def normalVertexEquiv
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) : X.NormalVertex ≃ V :=
  Equiv.ofBijective X.normalProjection
    ⟨X.normalProjection_injective_of_connected_germs hconn,
      X.normalProjection_surjective (fun v => by obtain ⟨e,b,h⟩ := hv v; exact ⟨(e,b),h⟩)⟩

def normalizeCellMap : X.normalize.CellMap X where
  vertex := X.normalProjection
  edge := id
  face := id
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

noncomputable def inverseNormalizeCellMap
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) : X.CellMap X.normalize where
  vertex := (X.normalVertexEquiv hconn hv).symm
  edge := id
  face := id
  endpoint_comm e b := by
    apply (X.normalVertexEquiv hconn hv).injective
    rw [Equiv.apply_symm_apply]
    rfl
  boundary_comm _ _ := rfl

theorem normalize_walk_iff_of_connected_germs
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    {a b : X.NormalVertex} {w : List (Dart E)} :
    X.normalize.Walk a b w ↔ X.Walk (X.normalProjection a) (X.normalProjection b) w := by
  constructor
  · intro h
    have H := X.normalizeCellMap.mapWalk h
    have hd : X.normalizeCellMap.dart = id := by funext d; cases d; rfl
    rw [hd] at H
    simpa [normalizeCellMap] using H
  · intro h
    have H := (X.inverseNormalizeCellMap hconn hv).mapWalk h
    have ha : (X.normalVertexEquiv hconn hv).symm (X.normalProjection a) = a :=
      Equiv.symm_apply_apply (X.normalVertexEquiv hconn hv) a
    have hb : (X.normalVertexEquiv hconn hv).symm (X.normalProjection b) = b :=
      Equiv.symm_apply_apply (X.normalVertexEquiv hconn hv) b
    have hd : (X.inverseNormalizeCellMap hconn hv).dart = id := by funext d; cases d; rfl
    rw [hd] at H
    simpa [inverseNormalizeCellMap,ha,hb] using H

theorem normalize_pathRel_iff_of_connected_germs
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    {a b : X.NormalVertex} {u v : List (Dart E)} :
    X.normalize.PathRel a b u v ↔
      X.PathRel (X.normalProjection a) (X.normalProjection b) u v := by
  constructor
  · intro h
    have H := X.normalizeCellMap.mapPathRel h
    have hd : X.normalizeCellMap.dart = id := by funext d; cases d; rfl
    rw [hd] at H
    simpa [normalizeCellMap] using H
  · intro h
    have H := (X.inverseNormalizeCellMap hconn hv).mapPathRel h
    have ha : (X.normalVertexEquiv hconn hv).symm (X.normalProjection a) = a :=
      Equiv.symm_apply_apply (X.normalVertexEquiv hconn hv) a
    have hb : (X.normalVertexEquiv hconn hv).symm (X.normalProjection b) = b :=
      Equiv.symm_apply_apply (X.normalVertexEquiv hconn hv) b
    have hd : (X.inverseNormalizeCellMap hconn hv).dart = id := by funext d; cases d; rfl
    rw [hd] at H
    simpa [inverseNormalizeCellMap,ha,hb] using H

/-- Actual based loop group isomorphism when normalization is merely a
renaming of original vertices. -/
noncomputable def normalizeLoopEquiv_of_connected_germs
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) (a : X.NormalVertex) :
    X.normalize.EdgeLoopClass a ≃* X.EdgeLoopClass (X.normalProjection a) where
  toFun := Quotient.map
    (fun w => ⟨w.1,(X.normalize_walk_iff_of_connected_germs hconn hv).mp w.2⟩)
    (fun _ _ h => (X.normalize_pathRel_iff_of_connected_germs hconn hv).mp h)
  invFun := Quotient.map
    (fun w => ⟨w.1,(X.normalize_walk_iff_of_connected_germs hconn hv).mpr w.2⟩)
    (fun _ _ h => (X.normalize_pathRel_iff_of_connected_germs hconn hv).mpr h)
  left_inv := fun u => Quotient.inductionOn u (fun _ => rfl)
  right_inv := fun u => Quotient.inductionOn u (fun _ => rfl)
  map_mul' := by
    intro u v
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v => rfl

end TriComplex
end RandomThresholds
