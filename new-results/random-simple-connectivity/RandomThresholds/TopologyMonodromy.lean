import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A genuine finite quotient of the fundamental group of the actual
clique complex gives flat group labels and a connected regular transport
cover. No abstract monodromy-supply hypothesis. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
open TauCeti.SetLike
open AbstractSimplicialComplex
open AbstractSimplicialComplex.EdgePathClass
variable {V Γ : Type*} [Group Γ] [DecidableEq V]
variable (G : SimpleGraph V)

/-- Actual clique edge relation, including degenerate loops. -/
theorem clique_isEdge_iff {x y : V} :
    G.cliqueComplex.IsEdge x y ↔ x = y ∨ G.Adj x y := by
  classical
  constructor
  · rintro ⟨s,hs,hx,hy⟩
    by_cases h : x = y
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.mem_cliqueComplex_iff.mp hs).2 hx hy h)
  · rintro (rfl | h)
    · exact G.cliqueComplex.isEdge_self x
    · refine ⟨{x,y},SimpleGraph.mem_cliqueComplex_iff.mpr ⟨by simp,?_⟩,by simp,by simp⟩
      simpa using SimpleGraph.isClique_pair.mpr (fun _ => h)

theorem clique_isTriangle_of_adj {x y z : V} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hxz : G.Adj x z) : G.cliqueComplex.IsTriangle x y z := by
  classical
  refine ⟨{x,y,z},SimpleGraph.mem_cliqueComplex_iff.mpr ⟨by simp,?_⟩,by simp,by simp,by simp⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | assumption | exact hxy.symm | exact hyz.symm | exact hxz.symm

variable (a : V) (q : G.cliqueComplex.EdgePathGroup a →* Γ)
variable (root : ∀ x : V, G.cliqueComplex.EdgePathClass a x)

/-- Actual label of a path between arbitrary vertices after conjugating
by their chosen root paths. -/
def voltage {x y : V} (p : G.cliqueComplex.EdgePathClass x y) : Γ :=
  q (((root x).comp p).comp (root y).inv)

theorem voltage_comp {x y z : V} (p : G.cliqueComplex.EdgePathClass x y)
    (r : G.cliqueComplex.EdgePathClass y z) :
    voltage G a q root (p.comp r) = voltage G a q root p * voltage G a q root r := by
  rw [voltage,voltage,voltage,← map_mul]
  apply congrArg q
  change ((root x).comp (p.comp r)).comp (root z).inv =
    (((root x).comp p).comp (root y).inv).comp (((root y).comp r).comp (root z).inv)
  have H : (root y).inv.comp (((root y).comp r).comp (root z).inv) =
      r.comp (root z).inv := by
    rw [← comp_assoc,← comp_assoc,inv_comp,id_comp]
  rw [comp_assoc ((root x).comp p) (root y).inv _,H]
  simp only [comp_assoc]

theorem voltage_id (x : V) : voltage G a q root (id (K:=G.cliqueComplex) x) = 1 := by
  rw [voltage,comp_id,comp_inv]
  exact q.map_one

theorem voltage_inv {x y : V} (p : G.cliqueComplex.EdgePathClass x y) :
    voltage G a q root p.inv = (voltage G a q root p)⁻¹ := by
  have H := (voltage_comp G a q root p p.inv).symm
  rw [comp_inv,voltage_id] at H
  exact eq_inv_of_mul_eq_one_right H

/-- Labels equal the actual conjugated edge-loop voltage on a genuine
graph edge and are identity elsewhere (in particular on the diagonal). -/
noncomputable def monodromyLabel (x y : V) : Γ := by
  classical
  exact if h : G.Adj x y then voltage G a q root (ofEdge ((clique_isEdge_iff G).mpr (.inr h))) else 1

theorem monodromyLabel_edge {x y : V} (h : G.Adj x y) :
    monodromyLabel G a q root x y =
      voltage G a q root (ofEdge ((clique_isEdge_iff G).mpr (.inr h))) := by
  classical
  simp [monodromyLabel,h]

theorem monodromyLabel_symm (x y : V) :
    monodromyLabel G a q root y x = (monodromyLabel G a q root x y)⁻¹ := by
  classical
  by_cases h : G.Adj x y
  · rw [monodromyLabel_edge G a q root h,monodromyLabel_edge G a q root h.symm]
    exact voltage_inv G a q root (ofEdge ((clique_isEdge_iff G).mpr (.inr h)))
  · have hn : ¬ G.Adj y x := fun h' => h h'.symm
    simp [monodromyLabel,h,hn]

theorem monodromyLabel_flat {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    monodromyLabel G a q root x y * monodromyLabel G a q root y z =
      monodromyLabel G a q root x z := by
  rw [monodromyLabel_edge G a q root hxy,monodromyLabel_edge G a q root hyz,
    monodromyLabel_edge G a q root hxz,← voltage_comp]
  rw [ofEdge_comp_ofEdge _ _ _ (clique_isTriangle_of_adj G hxy hyz hxz)]

/-- Concrete transport relation of the regular cover, with no edges on
degenerate self-steps. -/
def monodromyStep (u v : V × Γ) : Prop :=
  G.Adj u.1 v.1 ∧ v.2 = u.2 * monodromyLabel G a q root u.1 v.1

theorem monodromy_path_lift {x y : V} (p : G.cliqueComplex.EdgePath x y) (g : Γ) :
    Relation.ReflTransGen (monodromyStep G a q root) (x,g)
      (y,g * voltage G a q root (EdgePathClass.mk p)) := by
  induction p generalizing g with
  | @nil x =>
    change Relation.ReflTransGen _ (x,g) (x,g * voltage G a q root (id (K:=G.cliqueComplex) x))
    rw [voltage_id,mul_one]
  | @cons u v w h p ih =>
    rw [mk_cons,voltage_comp,← mul_assoc]
    have H := ih (g * voltage G a q root (ofEdge h))
    rcases (clique_isEdge_iff G).mp h with rfl | hadj
    · rw [ofEdge_self,voltage_id,mul_one] at H ⊢
      exact H
    · exact (Relation.ReflTransGen.single (show monodromyStep G a q root (u,g)
        (v,g * voltage G a q root (ofEdge h)) from
          ⟨hadj,by rw [monodromyLabel_edge G a q root hadj]⟩)).trans H

/-- A surjective genuine edge-path group quotient produces connected
regular transport of every vertex and every group element. -/
theorem monodromy_connected (hq : Function.Surjective q) :
    ∀ u v : V × Γ, Relation.ReflTransGen (monodromyStep G a q root) u v := by
  rintro ⟨x,g⟩ ⟨y,h⟩
  obtain ⟨u,hu⟩ := hq (g⁻¹*h)
  let p : G.cliqueComplex.EdgePathClass x y := ((root x).inv.comp u).comp (root y)
  have H : voltage G a q root p = g⁻¹*h := by
    change q (((root x).comp (((root x).inv.comp u).comp (root y))).comp (root y).inv) = _
    rw [← comp_assoc (root x) ((root x).inv.comp u) (root y),
      ← comp_assoc (root x) (root x).inv u,comp_inv,id_comp,comp_assoc u (root y) (root y).inv,
      comp_inv,comp_id,hu]
  obtain ⟨r,hr⟩ := Quotient.exists_rep p
  have H' : voltage G a q root (EdgePathClass.mk r) = g⁻¹*h := by
    change voltage G a q root (Quotient.mk _ r) = _
    rw [hr]
    exact H
  have Hlift := monodromy_path_lift G a q root r g
  rw [H',← mul_assoc,mul_inv_cancel,one_mul] at Hlift
  exact Hlift

/-- Original graph connectivity supplies actual clique-complex root paths. -/
noncomputable def graphWalkEdgePath {x y : V} (w : G.Walk x y) : G.cliqueComplex.EdgePath x y := by
  induction w with
  | nil => exact .nil
  | cons h w ih => exact .cons ((clique_isEdge_iff G).mpr (.inr h)) ih

noncomputable def monodromyRoots (hc : G.Connected) (a : V) :
    ∀ x : V, G.cliqueComplex.EdgePathClass a x := fun x =>
  EdgePathClass.mk (graphWalkEdgePath G (Classical.choice (hc.preconnected a x)))

/-- Complete actual flat connected label existence from any surjective
quotient of the genuine clique complex fundamental group. -/
theorem actual_clique_fundamental_quotient_labels (hc : G.Connected) (a : V)
    (q : FundamentalGroup (AbstractSimplicialComplex.Realization G.cliqueComplex)
       (AbstractSimplicialComplex.vertex G.cliqueComplex a) →* Γ)
    (hq : Function.Surjective q) :
    ∃ label : V → V → Γ,
      (∀ x y, label y x = (label x y)⁻¹) ∧
      (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → label x y * label y z = label x z) ∧
      (∀ u v : V × Γ, Relation.ReflTransGen
        (fun u v => G.Adj u.1 v.1 ∧ v.2 = u.2 * label u.1 v.1) u v) := by
  let iso := G.cliqueComplex.edgePathGroupMulEquivFundamentalGroup a
  let q' := q.comp iso.toMonoidHom
  let root := monodromyRoots G hc a
  have hq' : Function.Surjective q' := hq.comp iso.surjective
  exact ⟨monodromyLabel G a q' root,monodromyLabel_symm G a q' root,
    fun _ _ _ => monodromyLabel_flat G a q' root,monodromy_connected G a q' root hq'⟩

end RandomThresholds
