module

public import TopologicalFLM.Projective
public import TauCeti.Topology.Covering.Pullback

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

open Examples
variable {Q : Type*} [MetricSpace Q]

/-- A space dominating projective space has the same cover obstruction. -/
theorem projective_dominated {V : Type*} [Fintype V] (d : ℕ) (K : AbstractSimplicialComplex V)
    (e : K.Realization ≃ₜ Q) (f : C(RP d,Q)) (g : C(Q,RP d))
    (hh : (ContinuousMap.id _).Homotopic (g.comp f)) :
    Real.exp (Real.sqrt (d : ℝ)/2)/2 ≤ (Fintype.card V : ℝ) := by
  let p := projection d
  let τ := antipode d
  have hp := projectiveDoubleCover d
  let W := {w : Q × Sphere d // g w.1 = p w.2}
  let P : C(W,Q) := ⟨fun w => w.val.1,by fun_prop⟩
  let T : C(W,W) := ⟨fun w => ⟨(w.val.1,τ w.val.2),w.property.trans (hp.deck _).symm⟩,by fun_prop⟩
  have hp' : IsDoubleCover P T := by
    refine ⟨hp.covering.pullback_fst g.continuous,?_,fun _ => rfl,?_,?_,?_⟩
    · intro x; obtain ⟨y,hy⟩ := hp.onto (g x); exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
    · intro x; exact Subtype.ext (Prod.ext rfl (hp.involutive _))
    · intro x h; exact hp.free _ (congrArg (fun w : W => w.val.2) h)
    · intro x y h
      rcases hp.fiber _ _ (y.property.symm.trans ((congrArg g h).trans x.property)) with a|a
      · exact .inl (Subtype.ext (Prod.ext h a))
      · exact .inr (Subtype.ext (Prod.ext h a))
  obtain ⟨u,hu,he⟩ := hp.transport _ hh
  let v : C(Sphere d,W) := ⟨fun x => ⟨(f (p x),u x),(hu x).symm⟩,by fun_prop⟩
  have hco : CoindexGE T d := ⟨v,fun x => Subtype.ext (Prod.ext (congrArg f (hp.deck x)) (he x))⟩
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨i,_⟩ := Stars.covered K (e.symm (f (p x)))
  have : Nonempty V := ⟨i⟩
  have h := hco.le_index.trans (IsDoubleCover.index_of_triangulation hp' K e)
  rw [WithTop.coe_le_coe] at h
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (Fintype.card_pos (α := V))
  simpa using exponential_bound (r := 1) hn zero_lt_one (x := d) (by simpa using h)

/-- The final assertion of Corollary 27 for arbitrary homotopy triangulations. -/
theorem projective_homotopy_triangulation {V : Type*} [Finite V] (d : ℕ)
    (K : AbstractSimplicialComplex V) (e : ContinuousMap.HomotopyEquiv K.Realization (RP d)) :
    Real.exp (Real.sqrt (d : ℝ)/2)/2 ≤ (Nat.card V : ℝ) := by
  classical
  let _ := Fintype.ofFinite V
  have := (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric K.Realization
  rw [Nat.card_eq_fintype_card]
  exact projective_dominated d K (Homeomorph.refl _) e.invFun e.toFun e.right_inv.symm

end TopologicalFLM
