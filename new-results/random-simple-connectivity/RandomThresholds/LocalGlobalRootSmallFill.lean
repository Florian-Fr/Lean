import RandomThresholds.LocalGlobalProjectedDisk
import RandomThresholds.PruningChartRootWord
import RandomThresholds.LowerChartFill

/-! A genuine drawn disk of an ambient subdivided root induces an
actually null root word in the selected small chart, and hence an
actual cellular mod-two filling using only chart faces. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning
noncomputable section
set_option linter.unusedSectionVars false

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {r b : ℕ}
variable {γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b}
variable {d : WeakDrawnDisk γ} {C : ℕ} (B : CappedDiskChart X d C)

theorem chart_root_null {a : V} {w : List (Dart E)} (hw : X.Walk a a w)
    (hn : 0<w.length) (hγ : γ.word=capBaryWord X r w) :
    ∃ (ha : a∈B.support) (q : List (Dart (X.ChartE B.support))),
      (X.vertexChart B.support).PathRel ⟨a,ha⟩ ⟨a,ha⟩ q [] ∧
      q.map (X.vertexChartMap B.support).dart=w := by
  obtain ⟨ha,he⟩ := B.root_support hw hn hγ
  obtain ⟨q,hq,hproj⟩ := X.chartWalk_lift B.support hw ha ha he
  let Y := X.vertexChart B.support
  let P := baryWordProjection Y
  have hcap (c : {c : CapIndex B.BaryChart // B.localCapPred c}) :
      P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0)) := by
    rw [show P.path c.val.circle.edgeLoop=Y.liftClass c.val.circle.edgeLoop from baryWordProjection_path _ _]
    exact c.property.2
  let Pc := extendWordProjection B.localCapPred P hcap
  let p := Y.baryPath hq
  let p' := (multiCap_base_simplicial B.localCapPred).edgePath p
  have hword : B.restrictedCircle.word=edgeWord p' := by
    rw [B.restricted_boundary_word (hproj.symm ▸ hγ)]
    change (baryWord Y q).map Sum.inl = edgeWord ((multiCap_base_simplicial B.localCapPred).edgePath p)
    rw [edgeWord_map]
    exact congrArg (List.map Sum.inl) (baryWord_eq_edgeWord Y hq).symm
  have hd : WordDrawing (multiCapComplex B.localCapPred) (edgeWord p') d.domain.area :=
    ⟨b,B.restrictedCircle,B.restrictedDisk,hword,le_rfl⟩
  have hnull := hd.null_loop p'
  have hclass := Pc.path_null p' hnull
  have hprojclass : P.path p=Pc.path p' := by
    have h := capPath_class B.localCapPred P hcap p'
    rw [show capPath B.localCapPred p'=p from capPath_base B.localCapPred p] at h
    exact h
  have heq : Y.liftClass p=WordClass.id (Y.anchor (.vertex ⟨a,ha⟩)) := by
    rw [← baryWordProjection_path]
    change P.path p=_
    rw [hprojclass]
    exact hclass
  have hqnull : Y.PathRel ⟨a,ha⟩ ⟨a,ha⟩ q [] :=
    WordClass.eq_of_mk hq (.nil _) ((Y.liftClass_baryPath hq).symm.trans heq)
  exact ⟨ha,q,hqnull,hproj⟩

variable [Fintype V] [Fintype E] [Fintype F]

/-- From the genuine drawn root disk and a proved chart-face budget,
obtain the actual lower-certificate obstruction's SmallFill object. -/
theorem rootSmallFill_of_chart {m M : ℕ} (A : X.ActualCycle m)
    (hγ : γ.word=capBaryWord X r (List.ofFn A.darts))
    (hM : Nat.card (X.ChartF B.support)≤M) : A.SmallFill X M := by
  classical
  obtain ⟨ha,q,hq,hproj⟩ := chart_root_null B A.walk (by simp; have := A.hm; omega) hγ
  let := Fintype.ofFinite (X.ChartF B.support)
  exact (X.vertexChartMap B.support).smallFill_of_chart_word A hq hproj (by rwa [← Nat.card_eq_fintype_card])

end
end RandomThresholds.LocalGlobal
