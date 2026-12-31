import RandomThresholds.LocalGlobalAllCapConnector
import RandomThresholds.LocalGlobalCapFunctor
import RandomThresholds.LocalGlobalActualShortening
import RandomThresholds.PruningBaseConnectorCost
import RandomThresholds.PruningOriginalPatches

/-! Actual coarse linear area in an ambient simultaneous cap target
over a chart with the checked universal-cover metric certificate.
Combines genuine capped and barycentric connector comparisons
with the actual finite shortening chain. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false

namespace PathCost
variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
variable {f : ι → κ} (hf : IsSimplicialVertexMap K L f)
theorem map {a b : ι} {p q : K.EdgePath a b} {n : ℕ} (h : PathCost n p q) :
    PathCost n (hf.edgePath p) (hf.edgePath q) := by
  obtain ⟨k,hk,hh⟩ := h
  refine ⟨k,hk,?_⟩
  clear hk
  induction hh with
  | zero => exact .zero _
  | succ _ ht ih => exact .succ ih (hf.edgePathStep ht)
end PathCost

theorem map_edgePathLength {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {f : ι → κ} (hf : IsSimplicialVertexMap K L f) {a b : ι} (p : K.EdgePath a b) :
    edgePathLength (hf.edgePath p)=edgePathLength p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [IsSimplicialVertexMap.edgePath,ih]

variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F) {m : ℕ} (Q : ThinVoltageCertificate X (fullState X) m)

include Q in
theorem originalNull_coarseDrawing (a : V) (w : List (Dart E)) (hw : X.PathRel a a w []) (hl : 2≤w.length) :
    WordDrawing (multiCapComplex (shortNullCap (K:=X.barycentric) (capRadius m)))
      (capBaryWord X (capRadius m) w) (capStepCost m*(w.length+1)) := by
  obtain ⟨z,k,hz,hproj,hk,⟨H⟩⟩ := ThinVoltageCertificate.originalNull_shorteningChain X Q a w hw
  have hd := shorteningChain_drawing X Q H (by omega)
  have hproj' : ambientWord X Q z=w := by
    rw [ambientWord]
    exact hproj
  rw [hproj'] at hd
  exact hd.mono (Nat.mul_le_mul_left _ (by omega))

theorem idSimplicial {ι : Type*} (K : AbstractSimplicialComplex ι) : IsSimplicialVertexMap K K id :=
  fun s hs => ⟨s,hs,fun _ hv => hv⟩

theorem CapIndex.map_id {ι : Type*} {K : AbstractSimplicialComplex ι} (c : CapIndex K) :
    c.map (idSimplicial K)=c := by
  cases c with
  | mk b γ =>
    cases γ
    rfl

variable (r : ℕ) (hr : capRadius m≤r)
variable (S : CapIndex X.barycentric → Prop)
variable (hS : ∀ c, S c ↔ shortNullCap r c)
local notation "Kp" => multiCapComplex S
local notation "baseMap" => multiCap_base_simplicial S

include Q hr hS in
/-- The short-cap drawing from the metric certificate is promoted
to the target's possibly larger radius with unchanged area. -/
theorem originalNull_promoted (a : V) (w : List (Dart E)) (hw : X.PathRel a a w []) (hl : 2≤w.length) :
    WordDrawing (Kp) ((baryWord X w).map Sum.inl) ((5*r+8)*(w.length+1)) := by
  have h := originalNull_coarseDrawing X Q a w hw hl
  let hf := idSimplicial X.barycentric
  have hinc (c : CapIndex X.barycentric) (hc : shortNullCap (capRadius m) c) :
      S (c.map hf) := by
    rw [show c.map hf=c from c.map_id]
    exact (hS c).mpr ⟨hc.1.trans hr,hc.2⟩
  have hd := WordDrawing.map (multiCap_map_simplicial_functor hf hinc) h
  change WordDrawing (Kp) (((baryWord X w).map Sum.inl).map (mapMultiCapVertex hf hinc)) _ at hd
  rw [capFunctor_boundary,List.map_id] at hd
  apply hd.mono
  apply Nat.mul_le_mul_right
  unfold capStepCost
  omega

omit [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E] in
include hS in
/-- Any actual null capped loop has a genuine weak disk with
area at most 200 r² times its perimeter, under the actual
chart metric certificate. The length reductions include
constant steps and both short-loop terminal cases. -/
theorem coarse_loop_of_wordDrawings (hr' : 1≤r)
    (hsupplier : ∀ (a : V) (w : List (Dart E)), X.PathRel a a w [] → 2≤w.length →
      WordDrawing (Kp) ((baryWord X w).map Sum.inl) ((5*r+8)*(w.length+1)))
    {a : MultiCapVertex S} (p : (Kp).EdgePath a a)
    (hn : EdgePathGroup.mk p=1) (hl : 3≤edgePathLength p) :
    WordDrawing (Kp) (edgeWord p) (200*r^2*edgePathLength p) := by
  let P := baryWordProjection X
  have hcap (c : {c : CapIndex X.barycentric // S c}) : c.val.b+3≤r := ((hS c.val).mp c.property).1
  have hcapnull (c : {c : CapIndex X.barycentric // S c}) : P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0)) :=
    P.path_null _ ((hS c.val).mp c.property).2
  have hclass := (extendWordProjection S P hcapnull).path_null p hn
  let q := capPath S p
  have hqnull : X.liftClass q=WordClass.id (X.anchor (capAnchor S a)) := by
    rw [← baryWordProjection_path]
    exact (capPath_class S P hcapnull p).trans hclass
  obtain ⟨w,hw,hwl,hclass',H⟩ := base_path_connector_cost X q
  have hwNull : X.PathRel _ _ w [] := WordClass.eq_of_mk hw (.nil _) (hclass'.trans hqnull)
  have hql := capPath_length_le S r hr' hcap p
  let A := (5*r+8)*(w.length+1)
  have hwDraw : edgePathLength ((baseMap).edgePath (X.baryPath hw))<3 ∨
      WordDrawing (Kp) (edgeWord ((baseMap).edgePath (X.baryPath hw))) A := by
    by_cases hwl' : w.length<2
    · left
      rw [map_edgePathLength,baryPath_length]
      omega
    · right
      have hd := hsupplier _ w hwNull (by omega)
      rw [edgeWord_map,baryWord_eq_edgeWord]
      exact hd
  have hqb : edgePathLength ((baseMap).edgePath q)<3 ∨
      WordDrawing (Kp) (edgeWord ((baseMap).edgePath q)) (A+45*edgePathLength q+20) := by
    by_cases hq' : 3≤edgePathLength ((baseMap).edgePath q)
    · right
      have HM := H.map baseMap
      rw [IsSimplicialVertexMap.edgePath_append,IsSimplicialVertexMap.edgePath_append] at HM
      have hg := drawing_of_conjugate_connector ((baseMap).edgePath q) ((baseMap).edgePath (X.baryPath hw))
        ((baseMap).edgePath (anchorConnector X (capAnchor S a))) _ A HM hwDraw hq'
      have hc : edgePathLength ((baseMap).edgePath (anchorConnector X (capAnchor S a)))=1 := by
        rw [map_edgePathLength]
        rfl
      apply hg.mono
      rw [hc,← Nat.mul_assoc]
    · exact Or.inl (by omega)
  have hh := capConnector_drawing S r hcap p (A+45*edgePathLength q+20) hqb hl
  apply hh.mono
  have hqle : edgePathLength q≤r*edgePathLength p := hql
  have hwle : w.length≤r*edgePathLength p := hwl.trans hqle
  have hcost : A≤(5*r+8)*(r*edgePathLength p+1) :=
    Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (5*r+8)*(r*edgePathLength p+1)+45*(r*edgePathLength p)+20+5*(3*r+11)*edgePathLength p+40 := by omega
    _ ≤ 200*r^2*edgePathLength p := by
      have h₁ : r≤r*r := by
        nlinarith
      have h₂ : 1≤r*r := by nlinarith
      have h₃ := Nat.mul_le_mul_right (edgePathLength p) h₁
      have h₄ := Nat.mul_le_mul_right (edgePathLength p) h₂
      have h₅ : 1≤edgePathLength p := by omega
      have h₆ := Nat.mul_le_mul_left (r*r) h₅
      have h₇ := Nat.mul_le_mul_left (r*r) hl
      nlinarith

include Q hr hS in
theorem coarse_loop {a : MultiCapVertex S} (p : (Kp).EdgePath a a)
    (hn : EdgePathGroup.mk p=1) (hl : 3≤edgePathLength p) :
    WordDrawing (Kp) (edgeWord p) (200*r^2*edgePathLength p) :=
  coarse_loop_of_wordDrawings X r S hS (by unfold capRadius at hr; omega)
    (fun a w hw hl => originalNull_promoted X Q r hr S hS a w hw hl) p hn hl

end
end RandomThresholds.LocalGlobal
