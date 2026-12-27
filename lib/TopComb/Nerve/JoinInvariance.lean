module

public import TopComb.Connectivity.Join
public import TopComb.Nerve.Stable
public import TopComb.PosetFibers.Attach
public import TopComb.SimplicialTopology.JoinRealization

/-!
# Homotopy invariance of joins and suspensions of simplicial complexes

* `TopComb.QuotientJoin.homotopyEquivLeft`: a homotopy equivalence `X ≃ₕ X'` induces a homotopy
  equivalence of the joins `X * Y ≃ₕ X' * Y`.
* `TopComb.Nerve.nonempty_homotopyEquiv_join_of_homotopyEquiv`: if the polyhedra of the simplicial
  complexes `P` and `Q` are homotopy equivalent and `L` is a finite complex, then the polyhedra of
  `P * L` and `Q * L` are homotopy equivalent. The complexes `P` and `Q` are arbitrary.
* `TopComb.Nerve.nonempty_homotopyEquiv_suspension_of_homotopyEquiv`: the case of the suspension.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap
open TopComb.SimplicialTopology
open scoped unitInterval

namespace TopComb

namespace QuotientJoin

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

/-- Homotopic maps `X → X'` induce homotopic maps of the joins with `Y`. -/
theorem homotopic_map {f f' : C(X, X')} (h : f.Homotopic f') :
    (map f (ContinuousMap.id Y)).Homotopic (map f' (ContinuousMap.id Y)) := by
  obtain ⟨H⟩ := h
  let F : QuotientJoin X Y × I → QuotientJoin X' Y := fun q => map (H.curry q.2) (.id Y) q.1
  have hF : Continuous F := continuous_of_continuous_mk_prod (by
    change Continuous fun q : (X × Y × I) × I => mk (H (q.2, q.1.1), q.1.2.1, q.1.2.2)
    exact continuous_mk.comp (by fun_prop))
  refine ⟨⟨⟨fun q => F (q.2, q.1), hF.comp continuous_swap⟩, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := exists_mk z
    exact congrArg (fun x => mk (x, p.2.1, p.2.2)) (H.apply_zero p.1)
  · obtain ⟨p, rfl⟩ := exists_mk z
    exact congrArg (fun x => mk (x, p.2.1, p.2.2)) (H.apply_one p.1)

/-- A homotopy equivalence `X ≃ₕ X'` induces a homotopy equivalence `X * Y ≃ₕ X' * Y`. -/
def homotopyEquivLeft (Y : Type*) [TopologicalSpace Y] (e : X ≃ₕ X') :
    QuotientJoin X Y ≃ₕ QuotientJoin X' Y where
  toFun := map e.toFun (.id Y)
  invFun := map e.invFun (.id Y)
  left_inv := by
    have h := homotopic_map (Y := Y) e.left_inv
    have h₁ : map (e.invFun.comp e.toFun) (.id Y) =
        (map e.invFun (.id Y)).comp (map e.toFun (.id Y)) := by
      ext z
      obtain ⟨p, rfl⟩ := exists_mk z
      rfl
    have h₂ : map (.id X) (.id Y) = .id (QuotientJoin X Y) := by
      ext z
      obtain ⟨p, rfl⟩ := exists_mk z
      rfl
    rwa [h₁, h₂] at h
  right_inv := by
    have h := homotopic_map (Y := Y) e.right_inv
    have h₁ : map (e.toFun.comp e.invFun) (.id Y) =
        (map e.toFun (.id Y)).comp (map e.invFun (.id Y)) := by
      ext z
      obtain ⟨p, rfl⟩ := exists_mk z
      rfl
    have h₂ : map (.id X') (.id Y) = .id (QuotientJoin X' Y) := by
      ext z
      obtain ⟨p, rfl⟩ := exists_mk z
      rfl
    rwa [h₁, h₂] at h

end QuotientJoin

namespace Nerve

variable {α β γ : Type*}

theorem nonempty_vertices {P : PreAbstractSimplicialComplex α} (hP : P ≠ ⊥) :
    Nonempty {x : α // ({x} : Finset α) ∈ P} := by
  by_contra h
  refine hP (eq_bot_iff.2 fun s hs => ?_)
  obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces hs).1
  exact (h ⟨v, (P.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)⟩).elim

/-- A complex without faces has an empty polyhedron, and conversely. -/
theorem isEmpty_poly_iff {P : PreAbstractSimplicialComplex α} : IsEmpty (Poly P) ↔ P = ⊥ := by
  classical
  constructor
  · intro h
    by_contra hP
    obtain ⟨v, hv⟩ := nonempty_vertices hP
    exact h.false (polyVertex hv)
  · rintro rfl
    exact ⟨fun x => x.2⟩

/-- The join of the void complex with `L` is a copy of `L`. -/
def botJoinHomeomorph (α : Type*) (L : PreAbstractSimplicialComplex γ) :
    Poly L ≃ₜ Poly ((⊥ : PreAbstractSimplicialComplex α).join L) := by
  classical
  exact (joinBotHomeomorph (β := α) L).trans
    ((relabelHomeomorph _ (Equiv.sumComm γ α).toEmbedding).trans
      (congrHomeomorph (map_join_comm _ _)))

/-- The polyhedron of `P * L` is homeomorphic to the join of the polyhedra, for complexes with at
least one vertex, where `L` is finite. -/
theorem nonempty_homeomorph_join {P : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex γ} (hP : P ≠ ⊥) (hL : L ≠ ⊥) (hLf : L.faces.Finite) :
    Nonempty (QuotientJoin (Poly P) (Poly L) ≃ₜ Poly (P.join L)) := by
  classical
  have := nonempty_vertices hP
  have := nonempty_vertices hL
  have := hLf.to_subtype
  have : Finite {x : γ // ({x} : Finset γ) ∈ L} :=
    Finite.of_injective (fun x : {x : γ // ({x} : Finset γ) ∈ L} => (⟨{x.1}, x.2⟩ : L.faces))
      fun x y h => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  have : LocallyCompactSpace (PreCx.toCx L).Realization :=
    locallyCompactSpace_realization_of_finite_faces _ fun v => Set.toFinite _
  let f := Function.Embedding.sumMap (Function.Embedding.subtype fun x : α => ({x} : Finset α) ∈ P)
    (Function.Embedding.subtype fun x : γ => ({x} : Finset γ) ∈ L)
  have hmap : ((PreCx.toCx P).join (PreCx.toCx L)).toPreAbstractSimplicialComplex.map f =
      P.join L := by
    rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
    rw [show (⇑f : _ → α ⊕ γ) = Sum.map Subtype.val Subtype.val from rfl,
      PreAbstractSimplicialComplex.map_join]
    rw [show (Subtype.val : {x : α // ({x} : Finset α) ∈ P} → α) =
      ⇑(Function.Embedding.subtype _) from rfl, PreCx.toCx_map,
      show (Subtype.val : {x : γ // ({x} : Finset γ) ∈ L} → γ) =
      ⇑(Function.Embedding.subtype _) from rfl, PreCx.toCx_map]
  exact ⟨((QuotientJoin.congr
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top P)).symm
    (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top L)).symm).trans
    (joinRealizationHomeomorphRight (PreCx.toCx P) (PreCx.toCx L))).trans
      ((realizationHomeomorph _).trans ((relabelHomeomorph _ f).trans (congrHomeomorph hmap)))⟩

/-- **Joins are homotopy invariant.** If the polyhedra of `P` and `Q` are homotopy equivalent and
the complex `L` is finite, then the polyhedra of `P * L` and `Q * L` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_join_of_homotopyEquiv {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β} (e : Poly P ≃ₕ Poly Q)
    {L : PreAbstractSimplicialComplex γ} (hL : L.faces.Finite) :
    Nonempty (Poly (P.join L) ≃ₕ Poly (Q.join L)) := by
  classical
  by_cases hP : P = ⊥
  · have hQ : Q = ⊥ := by
      rw [← isEmpty_poly_iff] at hP ⊢
      exact ⟨fun x => hP.false (e.invFun x)⟩
    subst hP hQ
    exact ⟨((botJoinHomeomorph α L).symm.trans (botJoinHomeomorph β L)).toHomotopyEquiv⟩
  · have hQ : Q ≠ ⊥ := fun hQ => hP (by
      rw [← isEmpty_poly_iff] at hQ ⊢
      exact ⟨fun x => hQ.false (e x)⟩)
    by_cases hL' : L = ⊥
    · subst hL'
      exact ⟨(joinBotHomeomorph P).symm.toHomotopyEquiv.trans
        (e.trans (joinBotHomeomorph Q).toHomotopyEquiv)⟩
    · obtain ⟨h₁⟩ := nonempty_homeomorph_join hP hL' hL
      obtain ⟨h₂⟩ := nonempty_homeomorph_join hQ hL' hL
      exact ⟨h₁.symm.toHomotopyEquiv.trans
        ((QuotientJoin.homotopyEquivLeft (Poly L) e).trans h₂.toHomotopyEquiv)⟩

/-- **Suspensions are homotopy invariant.** -/
theorem nonempty_homotopyEquiv_suspension_of_homotopyEquiv {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β} (e : Poly P ≃ₕ Poly Q) :
    Nonempty (Poly (suspension P) ≃ₕ Poly (suspension Q)) :=
  nonempty_homotopyEquiv_join_of_homotopyEquiv e finite_sphereZero

end Nerve

end TopComb
