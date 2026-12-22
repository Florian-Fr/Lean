module

public import GHSpheres.KatzJoinContinuity
public import Mathlib.Topology.Homotopy.Equiv

/-!
# The join of compact models of the two factors in Remark 5.7

If the two weak realizations have compact models up to homotopy, the
realization of their simplicial join has the homotopy type of the ordinary
topological join of these models. In the direction into the realization,
compactness supplies the finite supports needed for continuity.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz.Join

open TopComb AbstractSimplicialComplex
open scoped unitInterval ContinuousMap

variable {α β X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

private def connect (u : X → K.Realization) (v : Y → L.Realization) :
    QuotientJoin X Y → (K.join L).Realization :=
  Quotient.lift (s := joinSetoid X Y) (fun p => interpolate (u p.1) (v p.2.1) p.2.2) (by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ h
    rcases (QuotientJoin.mk_eq_mk_iff.mp (Quotient.sound h)) with h | ⟨h₁, h₂, h₃⟩ |
      ⟨h₁, h₂, h₃⟩
    · rw [h]
    · rw [h₁, h₂, h₃]
      exact interpolate_zero ..
    rw [h₁, h₂, h₃]
    exact interpolate_one ..)

private theorem connect_mk (u : X → K.Realization) (v : Y → L.Realization)
    (p : X × Y × I) :
    connect u v (QuotientJoin.mk p) = interpolate (u p.1) (v p.2.1) p.2.2 := rfl

private theorem continuous_connect [CompactSpace X] [CompactSpace Y]
    (u : C(X, K.Realization)) (v : C(Y, L.Realization)) :
    Continuous (connect u v) := by
  apply QuotientJoin.isQuotientMap_mk.continuous_iff.mpr
  exact continuous_interpolate (u.continuous.comp continuous_fst)
    (v.continuous.comp continuous_snd.fst) continuous_snd.snd

private theorem joined_homotopy {f : C(X, X)} {g : C(Y, Y)}
    (h : f.Homotopic (.id _)) (k : g.Homotopic (.id _)) :
    (QuotientJoin.map f g).Homotopic (.id _) := by
  obtain ⟨H⟩ := h
  obtain ⟨G⟩ := k
  let F := fun p : I × QuotientJoin X Y => QuotientJoin.map (H.curry p.1) (G.curry p.1) p.2
  have hc : Continuous F := by
    apply QuotientJoin.isQuotientMap_mk.continuous_lift_prod_right
    exact QuotientJoin.continuous_mk.comp
      ((H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        ((G.continuous.comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk
          continuous_snd.snd.snd))
  refine ⟨⟨⟨F, hc⟩, ?_, ?_⟩⟩ <;> intro z <;> obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
  · change F (0, QuotientJoin.mk p) = _
    simp [F]
  change F (1, QuotientJoin.mk p) = _
  simp [F]


variable [Nonempty α] [Nonempty β] [CompactSpace X] [CompactSpace Y]

/-- The ordinary join of compact models computes the homotopy type of the
simplicial join, even for complexes with infinitely many vertices. -/
theorem equivalence (e : K.Realization ≃ₕ X) (d : L.Realization ≃ₕ Y) :
    Nonempty ((K.join L).Realization ≃ₕ QuotientJoin X Y) := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨G⟩ := d.left_inv
  let a := (QuotientJoin.map e.toFun d.toFun).comp ⟨extract, continuous_extract⟩
  let b : C(QuotientJoin X Y, (K.join L).Realization) :=
    ⟨connect e.invFun d.invFun, continuous_connect _ _⟩
  have ha (x : K.Realization) (y : L.Realization) (t : I) :
      a (interpolate x y t) = QuotientJoin.mk (e x, d y, t) := by
    change QuotientJoin.map _ _ (extract _) = _
    rw [extract_interpolate, QuotientJoin.map_mk]
  have hb (p : X × Y × I) :
      b (QuotientJoin.mk p) = interpolate (e.invFun p.1) (d.invFun p.2.1) p.2.2 := rfl
  refine ⟨⟨a, b, ?_, ?_⟩⟩
  · let F := fun p : I × (K.join L).Realization =>
      connect (H.curry p.1) (G.curry p.1) (extract p.2)
    have hc : Continuous F := by
      apply continuous_test
      intro A B _ _
      simp only [F, extract_interpolate, connect_mk]
      apply continuous_interpolate
      · exact H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd.fst))
      · exact G.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd.snd.fst))
      exact continuous_snd.snd.snd
    refine ⟨⟨⟨F, hc⟩, ?_, ?_⟩⟩ <;> intro z <;> obtain ⟨x, y, t, rfl⟩ := representation z
    · change F (0, interpolate x y t) = b (a _)
      simp [F, extract_interpolate, connect_mk, ha, hb]
    change F (1, interpolate x y t) = _
    simp [F, extract_interpolate, connect_mk]
  · have he : a.comp b = QuotientJoin.map (e.toFun.comp e.invFun) (d.toFun.comp d.invFun) := by
      apply ContinuousMap.ext
      intro z
      obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
      rw [ContinuousMap.comp_apply, hb, ha, QuotientJoin.map_mk]
      rfl
    rw [he]
    exact joined_homotopy e.right_inv d.right_inv

end GHSpheres.Katz.Join
