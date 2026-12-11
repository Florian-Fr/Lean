module

public import TopologicalFLM.OrderedTuplePrimitives
public import TopologicalFLM.SingularFaceMap
import all TopologicalFLM.FaceCupClasses

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory TauCeti FieldMatrix
variable {V F : Type} [LinearOrder V] [Field F] {K : AbstractSimplicialComplex V} {fs : Facets V}

theorem listed_of_sorted (P : OrderedPresentation fs K) (n : ℕ) {w : List V}
    (hw : w.toFinset ∈ K) (hn : w.length = n+1) (hs : w.Pairwise (· < ·)) : w ∈ level fs n := by
  obtain ⟨a,ha,he⟩ := face_word fs P.full hw
  have sort := P.sorted a ha
  have perm := List.perm_of_nodup_nodup_toFinset_eq (sort.imp (fun h => ne_of_lt h))
    (hs.imp (fun h => ne_of_lt h)) he
  exact mem_level.mpr ⟨perm.eq_of_pairwise' sort hs ▸ ha,hn⟩

theorem affine_cycle_closed (n : ℕ) (z : (singularCx F K.Realization).cycles n)
    (w : List V) (hw : w.toFinset ∈ K) (hl : w.length = n+2) :
    delta (pullWord n ((singularCx F K.Realization).iCycles n z)) w = 0 := by
  rw [← pull_differential n _ w hl hw,(singularCx F K.Realization).moduleCat_d_iCycles_apply]
  classical
  unfold pullWord
  split_ifs
  · exact congrFun (map_zero (cochainValuesEquiv F (RF F) (Height.Sing K.Realization) (n+1))) _
  rfl

/-- If the affine restriction of a singular class vanishes, its cocycle values on all carried affine simplices
are the coboundary of a single cochain on vertex words. -/
theorem affine_tuple_primitive [Fintype V] (P : OrderedPresentation fs K) (d : ℕ)
    (z : (singularCx F K.Realization).cycles (d+1))
    (zero : singularToFaces fs P.presentation P.carried (d+1)
      ((singularCx F K.Realization).homologyπ (d+1) z) = 0) :
    ∃ g : List V → F, ∀ w : List V, w.toFinset ∈ K → w.length = d+2 →
      delta g w = pullWord (d+1) ((singularCx F K.Realization).iCycles (d+1) z) w := by
  rw [singularToFaces_π] at zero
  have eq := congrArg Subtype.val zero
  change (B F fs (d+1)).mkQ (wordVec fs (d+1) (pullWord (d+1) ((singularCx F K.Realization).iCycles (d+1) z))) = 0 at eq
  obtain ⟨g,hg⟩ := primitive ((Submodule.Quotient.mk_eq_zero _).mp eq)
  apply primitive_on_all_tuples d _ (affine_cycle_closed (d+1) z) g
  exact fun w hw hl hs => hg w (listed_of_sorted P (d+1) hw hl hs)

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
