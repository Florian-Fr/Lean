import RandomThresholds.PruningGeometricCover
import RandomThresholds.PruningShorteningChain

/-! The short null patches, in the original chart's actual darts,
and an additive support budget for any family of compressed patches. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
variable (X : TriComplex V E F) {m : ℕ}

structure OriginalShortPatch where
  base : V
  word : List (Dart E)
  null : X.PathRel base base word []
  short : word.length < 4*(6*m+1)

noncomputable def ProjectedPatch.original
    (p : ProjectedPatch X (S := fullState X) (m := m)) :
    OriginalShortPatch X (m := m) where
  base := p.base
  word := p.word.map (fullState_relabel X).dart
  null := by
    simpa [fullState_relabel] using (fullState_relabel X).mapPathRel p.null
  short := by simpa using p.short

@[simp] theorem ProjectedPatch.original_length
    (p : ProjectedPatch X (S := fullState X) (m := m)) :
    (p.original X).word.length = p.word.length := by simp [ProjectedPatch.original]

variable (Q : ThinVoltageCertificate X (fullState X) m)
variable {b : Q.G × V} {z : List (LiftedDart X Q)} {k : ℕ}

noncomputable def ShorteningChain.originalPatches (H : ShorteningChain X Q b z k) :
    List (OriginalShortPatch X (m := m)) :=
  H.patches.map (ProjectedPatch.original X)

theorem ShorteningChain.originalPatches_length (H : ShorteningChain X Q b z k) :
    (H.originalPatches X Q).length = k+1 := by
  simp [ShorteningChain.originalPatches,H.patches_length]

theorem ShorteningChain.originalPatches_total (H : ShorteningChain X Q b z k) :
    ((H.originalPatches X Q).map fun p => p.word.length).sum ≤ (k+1)*(4*(6*m+1)) := by
  simpa [ShorteningChain.originalPatches,List.map_map,Function.comp_def] using H.patch_total_length

theorem ThinVoltageCertificate.originalNull_shorteningChain
    (a : V) (w : List (Dart E)) (hw : X.PathRel a a w []) :
    ∃ (z : List (LiftedDart X Q)) (k : ℕ),
      z.length = w.length ∧
      (projectedWord X Q z).map (fullState_relabel X).dart = w ∧
      k ≤ w.length ∧ Nonempty (ShorteningChain X Q (1,a) z k) := by
  let r := fullState_relabel X
  let v := w.map r.symm.dart
  have hv : (stateComplex X (fullState X)).PathRel a a v [] := by
    simpa [r,v,fullState_relabel,CellRelabel.symm] using r.symm.mapPathRel hw
  obtain ⟨z,k,hlen,hproj,hk,H⟩ := baseNull_shorteningChain (X := X) (Q := Q) a v hv
  refine ⟨z,k,by simpa [v] using hlen,?_,by simpa [v] using hk,H⟩
  rw [hproj,List.map_map]
  have h : r.dart ∘ r.symm.dart = id := by
    funext d
    exact Prod.ext (r.edge.apply_symm_apply d.1) rfl
  rw [h,List.map_id]

/-- Actual finite label supports can be united at additive cost.
The compressing hypothesis may choose completely different supports for
different occurrences of the same short patch. -/
theorem list_support_union {P D : Type} [DecidableEq D]
    (l : List P) (cost : P → ℕ) (ok : P → Finset D → Prop)
    (small : ∀ p ∈ l, ∃ A, ok p A ∧ A.card ≤ cost p) :
    ∃ U : Finset D, U.card ≤ (l.map cost).sum ∧
      ∀ p ∈ l, ∃ A ⊆ U, ok p A := by
  induction l with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons p l ih =>
    obtain ⟨A,hA,hc⟩ := small p (by simp)
    obtain ⟨B,hB,hrest⟩ := ih (fun q hq => small q (by simp [hq]))
    refine ⟨A ∪ B,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      exact (Finset.card_union_le A B).trans (Nat.add_le_add hc hB)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨A,Finset.subset_union_left,hA⟩
      · obtain ⟨C,hC,hok⟩ := hrest q hq
        exact ⟨C,hC.trans Finset.subset_union_right,hok⟩

theorem ShorteningChain.compressed_patch_union {D : Type} [DecidableEq D]
    (H : ShorteningChain X Q b z k) (C : ℕ)
    (ok : OriginalShortPatch X (m := m) → Finset D → Prop)
    (small : ∀ p : OriginalShortPatch X (m := m),
      ∃ A, ok p A ∧ A.card ≤ C*(p.word.length+1)) :
    ∃ U : Finset D,
      U.card ≤ C*((k+1)*(4*(6*m+1)+1)) ∧
      ∀ p ∈ H.originalPatches X Q, ∃ A ⊆ U, ok p A := by
  obtain ⟨U,hU,h⟩ := list_support_union (H.originalPatches X Q)
    (fun p => C*(p.word.length+1)) ok (fun p _ => small p)
  refine ⟨U,hU.trans ?_,h⟩
  have aux (l : List (OriginalShortPatch X (m := m))) :
      (l.map fun p => C*(p.word.length+1)).sum ≤ C*(l.length*(4*(6*m+1)+1)) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have hp : C*(p.word.length+1) ≤ C*(4*(6*m+1)+1) :=
        Nat.mul_le_mul_left C (by have := p.short; omega)
      calc
        _ ≤ C*(4*(6*m+1)+1) + C*(l.length*(4*(6*m+1)+1)) := Nat.add_le_add hp ih
        _ = _ := by ring
  simpa [H.originalPatches_length X Q] using aux (H.originalPatches X Q)

#print axioms ThinVoltageCertificate.originalNull_shorteningChain
#print axioms ShorteningChain.compressed_patch_union
end RandomThresholds.Pruning
