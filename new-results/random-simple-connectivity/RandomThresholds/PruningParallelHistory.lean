import RandomThresholds.PruningStateComplex

/-! Transport the actual faithful voltage backward through all cells of
a genuine simultaneous free round, by a sequential proof of its
homotopy effect (not sequential counting of metric depth). -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
variable {V E F W D H G : Type*} [Group G]
variable {X : TriComplex V E F} {Y : TriComplex W D H}
variable (r : X.CellRelabel Y) (ψ : D → G)
variable (hψ : ∀ f : H, wordValue ψ (Y.faceWord f) = 1)

theorem CellRelabel.wordValue_map (w : List (Dart E)) :
    wordValue (ψ ∘ r.edge) w = wordValue ψ (w.map r.dart) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [List.map_cons,wordValue_cons,ih]
    rfl

include hψ in
theorem CellRelabel.pull_face (f : F) :
    wordValue (ψ ∘ r.edge) (X.faceWord f) = 1 := by
  rw [r.wordValue_map,r.faceWord_map]
  exact hψ _

theorem CellRelabel.pull_eval (a : V) (q : X.WordClass a a) :
    X.evalClass (ψ ∘ r.edge) (r.pull_face ψ hψ) q =
      Y.evalClass ψ hψ (r.mapClass q) := by
  induction q using Quotient.inductionOn with
  | _ q => exact r.wordValue_map ψ q.1

theorem CellRelabel.pull_eval_bijective (a : V)
    (hb : Function.Bijective (Y.evalClass ψ hψ (a := r.vertex a) (b := r.vertex a))) :
    Function.Bijective (X.evalClass (ψ ∘ r.edge) (r.pull_face ψ hψ) (a := a) (b := a)) := by
  have he : X.evalClass (ψ ∘ r.edge) (r.pull_face ψ hψ) (a := a) (b := a) =
      Y.evalClass ψ hψ ∘ r.wordEquiv a := funext (r.pull_eval ψ hψ a)
  rw [he]
  exact hb.comp (r.wordEquiv a).bijective

end RandomThresholds.TriComplex

namespace RandomThresholds.Pruning
open TriComplex
variable {V E F G : Type*} [DecidableEq E] [DecidableEq F] [Group G]
variable (X : TriComplex V E F) (S : FaceState X.incident)

/-- A genuine faithful deck voltage on a finite retained state. -/
structure StateVoltage where
  val : StateEdge X S → G
  faces : ∀ f : StateFace X S, wordValue val ((stateComplex X S).faceWord f) = 1
  faithful : ∀ b : V, Function.Bijective ((stateComplex X S).evalClass val faces (a := b) (b := b))

theorem stateCast_val {S T : FaceState X.incident} (h : S = T) (e : StateEdge X S) :
    (h ▸ e : StateEdge X T).1 = e.1 := by cases h; rfl

theorem stateCast_voltage {S T : FaceState X.incident} (h : S = T)
    (ψ : StateVoltage (G := G) X S) (e : StateEdge X S) :
    (h ▸ ψ : StateVoltage (G := G) X T).val (h ▸ e) = ψ.val e := by cases h; rfl

variable {S} (P : FreeStep S)

noncomputable def FreeStep.extendOne (f : F) (hf : f ∈ P.remove)
    (ψ : StateVoltage (G := G) X ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced)) :
    StateVoltage (G := G) X S := by
  let p := P.onePair X f hf
  let r := P.onePair_relabel X f hf
  let φ := ψ.val ∘ r.edge
  let hφ := r.pull_face ψ.val ψ.faces
  exact ⟨p.extendVoltage φ hφ,p.extendVoltage_face φ hφ,
    fun b => p.extendVoltage_eval_bijective φ hφ b
      (r.pull_eval_bijective ψ.val ψ.faces b (ψ.faithful b))⟩

theorem FreeStep.extendOne_kept (f : F) (hf : f ∈ P.remove)
    (ψ : StateVoltage (G := G) X ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced))
    (e : StateEdge X ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced)) :
    (P.extendOne X f hf ψ).val ⟨e.1,(Finset.mem_sdiff.mp e.2).1⟩ = ψ.val e := by
  let p := P.onePair X f hf
  let r := P.onePair_relabel X f hf
  let k := r.edge.symm e
  have he : k.1 = ⟨e.1,(Finset.mem_sdiff.mp e.2).1⟩ := Subtype.ext rfl
  rw [← he]
  change p.extendVoltage (ψ.val ∘ r.edge) (r.pull_face ψ.val ψ.faces) k.1 = ψ.val e
  rw [p.extendVoltage_kept]
  change ψ.val (r.edge (r.edge.symm e)) = ψ.val e
  rw [Equiv.apply_symm_apply]

/-- Exact backward extension for any entire parallel round. All kept
edge voltages agree, and actual loop evaluation remains bijective. -/
theorem FreeStep.extendRound (ψ : StateVoltage (G := G) X P.reduced) :
    ∃ φ : StateVoltage (G := G) X S,
      ∀ e : StateEdge X P.reduced,
        φ.val ⟨e.1,(Finset.mem_sdiff.mp e.2).1⟩ = ψ.val e := by
  classical
  have aux (n : ℕ) : ∀ (S : FaceState X.incident) (P : FreeStep S), P.remove.card = n →
      ∀ ψ : StateVoltage (G := G) X P.reduced,
        ∃ φ : StateVoltage (G := G) X S, ∀ e : StateEdge X P.reduced,
          φ.val ⟨e.1,(Finset.mem_sdiff.mp e.2).1⟩ = ψ.val e := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S P hn ψ
      by_cases h : P.remove.Nonempty
      · obtain ⟨f,hf⟩ := h
        let R := P.remainingAfter X f hf
        have hr : R.reduced = P.reduced := P.remainingAfter_reduced X f hf
        have hlt : R.remove.card < n := by
          change (P.remove.erase f).card < n
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hf
        let ψ' : StateVoltage (G := G) X R.reduced := hr.symm ▸ ψ
        obtain ⟨θ,hθ⟩ := ih _ hlt _ R rfl ψ'
        refine ⟨P.extendOne X f hf θ,?_⟩
        intro e
        let e' : StateEdge X R.reduced := hr.symm ▸ e
        have he : e'.1 = e.1 := stateCast_val X hr.symm e
        have hv : ψ'.val e' = ψ.val e := stateCast_voltage X hr.symm ψ e
        rw [← hv,← hθ e']
        let k : StateEdge X ((P.partial X {f} (Finset.singleton_subset_iff.mpr hf)).reduced) :=
          ⟨e'.1,(Finset.mem_sdiff.mp e'.2).1⟩
        have hk : (⟨e.1,(Finset.mem_sdiff.mp e.2).1⟩ : StateEdge X S) =
          ⟨k.1,(Finset.mem_sdiff.mp k.2).1⟩ := Subtype.ext he.symm
        rw [hk,P.extendOne_kept X f hf θ k]
      · have hempty : P.remove = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        have hr : P.reduced = S := by apply FaceState.ext_sets <;> simp [FreeStep.reduced,hempty]
        let φ : StateVoltage (G := G) X S := hr ▸ ψ
        refine ⟨φ,?_⟩
        intro e
        have he : (⟨e.1,(Finset.mem_sdiff.mp e.2).1⟩ : StateEdge X S) = hr ▸ e := by
          apply Subtype.ext
          exact (stateCast_val X hr e).symm
        rw [he]
        exact stateCast_voltage X hr ψ e
  exact aux _ S P rfl ψ

#print axioms FreeStep.extendOne_kept
#print axioms FreeStep.extendRound
end RandomThresholds.Pruning
