import SphericalRips.RipsRightPair

/-!
# Gluing and sandwiching equivariant pair data

Manuscript, proof of Proposition `prop:right` at a rigid critical bound. Two constructions of
`PairData` (equivariant homotopy-equivalence data of the pairs `(E_N, A_N)` at two closed bounds,
module `RipsRightPair`):

* `PairData.union`: the labeled tuples with full positive span split into the open and closed
  parts with and without an admissible condition `C₀`; data for both parts glue to data for the
  condition satisfied by every set;
* `PairData.sandwich`: the three-level argument replacing a regular-neighbourhood retraction.
  Given levels `α ≤ α₁ ≤ α₂`, data for `E_N(α₁) ↪ E_N(α₂)`, an equivariant stratum-preserving
  left inverse `ρ` of `E_N(α) ↪ E_N(α₁)`, and an equivariant stratum-preserving homotopy in
  `E_N(α₂)` from the inclusion to the inclusion of `ρ`, the inclusion `E_N(α) ↪ E_N(α₁)` has data.
-/

noncomputable section

open Finset Topology unitInterval

namespace SphericalRips.Law

variable {m N : ℕ} {α α' : ℝ}

/-! ## Gluing over `C₀` and its negation -/

section Union

variable (C₀ : Finset (Eu m) → Prop)

theorem ofCond_toCond (z : BalLab m N α fun _ => True) (hz : C₀ (univ.image z.1.1)) :
    ofCond C₀ (toCond C₀ z hz) = z := rfl

theorem toCond_smul (z : BalLab m N α fun _ => True) (ρ : Equiv.Perm (Fin N))
    (hz : C₀ (univ.image z.1.1)) (hz' : C₀ (univ.image (ρ • z).1.1)) :
    toCond C₀ (ρ • z) hz' = ρ • toCond C₀ z hz := rfl

theorem ofCond_smul (z : BalLab m N α C₀) (ρ : Equiv.Perm (Fin N)) :
    ofCond C₀ (ρ • z) = ρ • ofCond C₀ z := rfl

theorem cond_smul_iff (z : BalLab m N α fun _ => True) (ρ : Equiv.Perm (Fin N)) :
    C₀ (univ.image (ρ • z).1.1) ↔ C₀ (univ.image z.1.1) := by
  rw [coe_smul]
  change C₀ (univ.image (z.1.1 ∘ ρ.symm)) ↔ _
  rw [image_comp_equiv]

variable {C₀}

/-- Gluing a family indexed by `C₀` and `¬ C₀`. -/
def condCase {α'' : ℝ} {T : Type*} [TopologicalSpace T] (hα : BandParam m α)
    (hadm : CAdm m N α C₀) (F₁ : C(T × BalLab m N α C₀, BalLab m N α'' C₀))
    (F₂ : C(T × BalLab m N α (fun S => ¬ C₀ S), BalLab m N α'' fun S => ¬ C₀ S)) :
    C(T × BalLab m N α (fun _ => True), BalLab m N α'' fun _ => True) := by
  classical
  refine ⟨fun q => if hq : C₀ (univ.image q.2.1.1) then ofCond C₀ (F₁ (q.1, toCond C₀ q.2 hq))
    else ofCond _ (F₂ (q.1, toCond (fun S => ¬ C₀ S) q.2 hq)), ?_⟩
  refine continuous_dite_of_isClopen (P := fun q : T × BalLab m N α (fun _ => True) =>
    C₀ (univ.image q.2.1.1)) ((isClopen_cond C₀ hα hadm).preimage continuous_snd) _ _ ?_ ?_
  · exact (ofCond C₀).continuous.comp (F₁.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_toCond C₀).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
          (p := fun z : BalLab m N α (fun _ => True) => C₀ (univ.image z.1.1)) fun x => x.2))))
  · exact (ofCond _).continuous.comp (F₂.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_toCond (fun S => ¬ C₀ S)).comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk
          (p := fun z : BalLab m N α (fun _ => True) => ¬ C₀ (univ.image z.1.1)) fun x => x.2))))

theorem condCase_pos {α'' : ℝ} {T : Type*} [TopologicalSpace T] (hα : BandParam m α)
    (hadm : CAdm m N α C₀) (F₁ : C(T × BalLab m N α C₀, BalLab m N α'' C₀))
    (F₂ : C(T × BalLab m N α (fun S => ¬ C₀ S), BalLab m N α'' fun S => ¬ C₀ S)) (t : T)
    (z : BalLab m N α fun _ => True) (hz : C₀ (univ.image z.1.1)) :
    condCase hα hadm F₁ F₂ (t, z) = ofCond C₀ (F₁ (t, toCond C₀ z hz)) := by
  simp only [condCase, ContinuousMap.coe_mk, hz, ↓reduceDIte]

theorem condCase_neg {α'' : ℝ} {T : Type*} [TopologicalSpace T] (hα : BandParam m α)
    (hadm : CAdm m N α C₀) (F₁ : C(T × BalLab m N α C₀, BalLab m N α'' C₀))
    (F₂ : C(T × BalLab m N α (fun S => ¬ C₀ S), BalLab m N α'' fun S => ¬ C₀ S)) (t : T)
    (z : BalLab m N α fun _ => True) (hz : ¬ C₀ (univ.image z.1.1)) :
    condCase hα hadm F₁ F₂ (t, z) = ofCond _ (F₂ (t, toCond (fun S => ¬ C₀ S) z hz)) := by
  simp only [condCase, ContinuousMap.coe_mk, hz, ↓reduceDIte]

/-- A map as a family over the one-point space. -/
def constFam {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(Unit × X, Y) := f.comp ContinuousMap.snd

/-- Evaluate a family over the one-point space. -/
def atUnit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (F : C(Unit × X, Y)) :
    C(X, Y) := F.comp ⟨fun x => ((), x), by fun_prop⟩

theorem condCase_good {α'' : ℝ} {T : Type*} [TopologicalSpace T] (hα : BandParam m α)
    (hadm : CAdm m N α C₀) {F₁ : C(T × BalLab m N α C₀, BalLab m N α'' C₀)}
    {F₂ : C(T × BalLab m N α (fun S => ¬ C₀ S), BalLab m N α'' fun S => ¬ C₀ S)}
    (h₁ : ∀ (ρ : Equiv.Perm (Fin N)) t z, F₁ (t, ρ • z) = ρ • F₁ (t, z))
    (h₂ : ∀ (ρ : Equiv.Perm (Fin N)) t z, F₂ (t, ρ • z) = ρ • F₂ (t, z))
    (z₁ : ∀ t z, z ∈ zeroStr m N α C₀ → F₁ (t, z) ∈ zeroStr m N α'' C₀)
    (z₂ : ∀ t z, z ∈ zeroStr m N α (fun S => ¬ C₀ S) →
      F₂ (t, z) ∈ zeroStr m N α'' fun S => ¬ C₀ S) :
    (∀ (ρ : Equiv.Perm (Fin N)) t z,
      condCase hα hadm F₁ F₂ (t, ρ • z) = ρ • condCase hα hadm F₁ F₂ (t, z)) ∧
    ∀ t z, z ∈ zeroStr m N α (fun _ => True) →
      condCase hα hadm F₁ F₂ (t, z) ∈ zeroStr m N α'' fun _ => True := by
  refine ⟨fun ρ t z => ?_, fun t z hz => ?_⟩
  · by_cases hz : C₀ (univ.image z.1.1)
    · have hz' := (cond_smul_iff C₀ z ρ).mpr hz
      rw [condCase_pos hα hadm F₁ F₂ t _ hz', condCase_pos hα hadm F₁ F₂ t _ hz,
        toCond_smul C₀ z ρ hz hz', h₁, ofCond_smul]
    · have hz' : ¬ C₀ (univ.image (ρ • z).1.1) := fun h => hz ((cond_smul_iff C₀ z ρ).mp h)
      rw [condCase_neg hα hadm F₁ F₂ t _ hz', condCase_neg hα hadm F₁ F₂ t _ hz,
        toCond_smul (fun S => ¬ C₀ S) z ρ hz hz', h₂, ofCond_smul]
  · by_cases hc : C₀ (univ.image z.1.1)
    · rw [condCase_pos hα hadm F₁ F₂ t _ hc]; exact z₁ t _ hz
    · rw [condCase_neg hα hadm F₁ F₂ t _ hc]; exact z₂ t _ hz

namespace PairData

variable {h : α ≤ α'}

/-- **Gluing pair data** over an admissible condition `C₀` and its negation. -/
def union (hα : BandParam m α) (hα' : BandParam m α') (hadm : CAdm m N α C₀)
    (hadm' : CAdm m N α' C₀) (D₁ : PairData m N α α' C₀ h)
    (D₂ : PairData m N α α' (fun S => ¬ C₀ S) h) : PairData m N α α' (fun _ => True) h where
  i := balLabMono h
  r := atUnit (condCase hα' hadm' (constFam D₁.r) (constFam D₂.r))
  HX := condCase hα hadm D₁.HX D₂.HX
  HY := condCase hα' hadm' D₁.HY D₂.HY
  HX0 z := by
    by_cases hz : C₀ (univ.image z.1.1)
    · rw [condCase_pos hα hadm _ _ _ _ hz, D₁.HX0]; rfl
    · rw [condCase_neg hα hadm _ _ _ _ hz, D₂.HX0]; rfl
  HX1 z := by
    by_cases hz : C₀ (univ.image z.1.1)
    · change _ = condCase hα' hadm' (constFam D₁.r) (constFam D₂.r) ((), balLabMono h z)
      rw [condCase_pos hα hadm _ _ _ _ hz, D₁.HX1,
        condCase_pos hα' hadm' _ _ _ _ hz, D₁.i_apply]; rfl
    · change _ = condCase hα' hadm' (constFam D₁.r) (constFam D₂.r) ((), balLabMono h z)
      rw [condCase_neg hα hadm _ _ _ _ hz, D₂.HX1,
        condCase_neg hα' hadm' _ _ _ _ hz, D₂.i_apply]; rfl
  HY0 z := by
    by_cases hz : C₀ (univ.image z.1.1)
    · rw [condCase_pos hα' hadm' _ _ _ _ hz, D₁.HY0]; rfl
    · rw [condCase_neg hα' hadm' _ _ _ _ hz, D₂.HY0]; rfl
  HY1 z := by
    by_cases hz : C₀ (univ.image z.1.1)
    · change _ = balLabMono h (condCase hα' hadm' (constFam D₁.r) (constFam D₂.r) ((), z))
      rw [condCase_pos hα' hadm' _ _ _ _ hz, D₁.HY1, condCase_pos hα' hadm' _ _ _ _ hz,
        D₁.i_apply]; rfl
    · change _ = balLabMono h (condCase hα' hadm' (constFam D₁.r) (constFam D₂.r) ((), z))
      rw [condCase_neg hα' hadm' _ _ _ _ hz, D₂.HY1, condCase_neg hα' hadm' _ _ _ _ hz,
        D₂.i_apply]; rfl
  i_eq := rfl
  r_good := by
    have := condCase_good hα' hadm' (F₁ := constFam D₁.r) (F₂ := constFam D₂.r)
      (fun ρ _ z => D₁.r_good.1 ρ z) (fun ρ _ z => D₂.r_good.1 ρ z)
      (fun _ z hz => D₁.r_good.2 z hz) (fun _ z hz => D₂.r_good.2 z hz)
    exact ⟨fun ρ z => this.1 ρ () z, fun z hz => this.2 () z hz⟩
  HX_good := condCase_good hα hadm D₁.HX_good.1 D₂.HX_good.1 D₁.HX_good.2 D₂.HX_good.2
  HY_good := condCase_good hα' hadm' D₁.HY_good.1 D₂.HY_good.1 D₁.HY_good.2 D₂.HY_good.2

theorem union_i (hα : BandParam m α) (hα' : BandParam m α') (hadm : CAdm m N α C₀)
    (hadm' : CAdm m N α' C₀) (D₁ : PairData m N α α' C₀ h)
    (D₂ : PairData m N α α' (fun S => ¬ C₀ S) h) :
    (union hα hα' hadm hadm' D₁ D₂).i = balLabMono h := rfl

end PairData

end Union

/-! ## The three-level sandwich -/

section Sandwich

variable {C : Finset (Eu m) → Prop} {α₁ α₂ : ℝ}

theorem mGood_balLabMono (h : α ≤ α') :
    MGood (G := Equiv.Perm (Fin N)) (balLabMono (C := C) (m := m) (N := N) h)
      (zeroStr m N α C) (zeroStr m N α' C) :=
  ⟨fun ρ z => balLabMono_smul h ρ z, fun _ hz => hz⟩

namespace PairData

variable (h₁ : α ≤ α₁) (h₂ : α₁ ≤ α₂) (J : PairData m N α₁ α₂ C h₂)
  (ρ : C(BalLab m N α₁ C, BalLab m N α C))
  (Gh : C(I × BalLab m N α₁ C, BalLab m N α₂ C))

/-- The first leg: `id ≃ J.r ∘ J.i` on `E_N(α₁)`. -/
def legA : ContinuousMap.Homotopy (ContinuousMap.id _) (J.r.comp J.i) :=
  toHomotopy J.HX _ _ J.HX0 J.HX1

/-- The second leg: `J.r ∘ Gh`. -/
def legB (hG0 : ∀ y, Gh (0, y) = balLabMono h₂ y)
    (hG1 : ∀ y, Gh (1, y) = balLabMono (h₁.trans h₂) (ρ y)) :
    ContinuousMap.Homotopy (J.r.comp J.i) (J.r.comp (J.i.comp ((balLabMono h₁).comp ρ))) :=
  toHomotopy (J.r.comp Gh) _ _ (fun y => by
      change J.r (Gh (0, y)) = J.r (J.i y); rw [hG0, J.i_apply])
    (fun y => by
      change J.r (Gh (1, y)) = J.r (J.i (balLabMono h₁ (ρ y))); rw [hG1, J.i_apply]; rfl)

/-- The third leg, reversed: `J.r ∘ J.i ∘ i ∘ ρ ≃ i ∘ ρ`. -/
def legC : ContinuousMap.Homotopy (J.r.comp (J.i.comp ((balLabMono h₁).comp ρ)))
    ((balLabMono h₁).comp ρ) :=
  (toHomotopy (J.HX.comp (ContinuousMap.prodMap (ContinuousMap.id I) ((balLabMono h₁).comp ρ)))
    ((balLabMono h₁).comp ρ) (J.r.comp (J.i.comp ((balLabMono h₁).comp ρ)))
    (fun _ => J.HX0 _) (fun _ => J.HX1 _)).symm

/-- **The sandwich**: pair data for `E_N(α) ↪ E_N(α₁)` from pair data for `E_N(α₁) ↪ E_N(α₂)`,
a left inverse `ρ` and a homotopy in `E_N(α₂)`. -/
def sandwich (hρ : MGood (G := Equiv.Perm (Fin N)) ρ (zeroStr m N α₁ C) (zeroStr m N α C))
    (hρi : ∀ z, ρ (balLabMono h₁ z) = z)
    (hG : HGood (G := Equiv.Perm (Fin N)) Gh (zeroStr m N α₁ C) (zeroStr m N α₂ C))
    (hG0 : ∀ y, Gh (0, y) = balLabMono h₂ y)
    (hG1 : ∀ y, Gh (1, y) = balLabMono (h₁.trans h₂) (ρ y)) : PairData m N α α₁ C h₁ where
  i := balLabMono h₁
  r := ρ
  HX := ContinuousMap.snd
  HY := ((legA h₂ J).trans ((legB h₁ h₂ J ρ Gh hG0 hG1).trans (legC h₁ h₂ J ρ))).toContinuousMap
  HX0 _ := rfl
  HX1 z := (hρi z).symm
  HY0 y := ContinuousMap.Homotopy.apply_zero _ y
  HY1 y := ContinuousMap.Homotopy.apply_one _ y
  i_eq := rfl
  r_good := hρ
  HX_good := ⟨fun _ _ _ => rfl, fun _ _ hz => hz⟩
  HY_good := by
    have hA : HGood (G := Equiv.Perm (Fin N)) (legA h₂ J).toContinuousMap (zeroStr m N α₁ C)
        (zeroStr m N α₁ C) := J.HX_good
    have hB : HGood (G := Equiv.Perm (Fin N)) (legB h₁ h₂ J ρ Gh hG0 hG1).toContinuousMap
        (zeroStr m N α₁ C) (zeroStr m N α₁ C) := HGood.comp_left hG J.r_good
    have hC : HGood (G := Equiv.Perm (Fin N)) (legC h₁ h₂ J ρ).toContinuousMap
        (zeroStr m N α₁ C) (zeroStr m N α₁ C) := by
      refine HGood.symm (F := toHomotopy _ _ _ _ _) ?_
      exact HGood.comp_right J.HX_good (MGood.comp hρ (mGood_balLabMono h₁))
    exact hA.trans (hB.trans hC)

end PairData

end Sandwich

end SphericalRips.Law
