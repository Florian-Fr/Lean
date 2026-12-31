import RandomThresholds.LMClosureTests
import RandomThresholds.GiantSection
open Finset
open scoped Classical
noncomputable section
namespace RandomThresholds.LMRootNull
open AbstractSimplicialComplex AbstractSimplicialComplex.EdgePathClass
open TopComb.LinialMeshulam

variable {n : ℕ}
abbrev K (Y : Set (Finset (Fin n))) := lmSimplicial 2 Y

theorem edge (Y : Set (Finset (Fin n))) (x y : Fin n) : (K Y).IsEdge x y := by
  refine ⟨{x,y},?_,by simp,by simp⟩
  apply (mem_lmSimplicial (by decide : 1≤2)).mpr
  refine ⟨by simp,Or.inl ?_⟩
  exact le_trans (card_insert_le _ _) (by simp)

def e (Y : Set (Finset (Fin n))) (x y : Fin n) : (K Y).EdgePathClass x y :=
  ofEdge (edge Y x y)

/-- The triangle at the chosen base root is null, as a genuine equality
    in the edge-path groupoid of the sampled LM complex. -/
def RootNull (Y : Set (Finset (Fin n))) (r x y : Fin n) : Prop :=
  (e Y r x).comp (e Y x y)=e Y r y

theorem triangle_of_present (Y : Set (Finset (Fin n))) (x y z : Fin n)
    (h : ({x,y,z}:Finset (Fin n))∈Y) : (K Y).IsTriangle x y z := by
  refine ⟨{x,y,z},?_,by simp,by simp,by simp⟩
  apply (mem_lmSimplicial (by decide : 1≤2)).mpr
  refine ⟨by simp,?_⟩
  have hc : ({x,y,z}:Finset (Fin n)).card≤3 := by
    have h1 := card_insert_le x ({y,z}:Finset (Fin n))
    have h2 := card_insert_le y ({z}:Finset (Fin n))
    simp at h2
    omega
  by_cases h' : ({x,y,z}:Finset (Fin n)).card≤2
  · exact Or.inl h'
  · exact Or.inr ⟨by omega,h⟩

theorem rootNull_triangle (Y : Set (Finset (Fin n))) (r x y : Fin n)
    (h : ({r,x,y}:Finset (Fin n))∈Y) : RootNull Y r x y :=
  ofEdge_comp_ofEdge _ _ _ (triangle_of_present Y r x y h)

theorem rootNull_of_triangle (Y : Set (Finset (Fin n))) (r x y z : Fin n)
    (hxz : RootNull Y r x z) (hzy : RootNull Y r z y)
    (h : ({x,z,y}:Finset (Fin n))∈Y) : RootNull Y r x y := by
  unfold RootNull at *
  have h1 : (e Y x z).comp (e Y z y)=e Y x y :=
    ofEdge_comp_ofEdge _ _ _ (triangle_of_present Y x z y h)
  rw [← h1,← comp_assoc,hxz,hzy]

theorem rootNull_symm (Y : Set (Finset (Fin n))) (r x y : Fin n)
    (h : RootNull Y r x y) : RootNull Y r y x := by
  unfold RootNull at *
  have hT : (K Y).IsTriangle x y x := by
    obtain ⟨s,hs,hx,hy⟩ := edge Y x y
    exact ⟨s,hs,hx,hy,hx⟩
  have h1 : (e Y x y).comp (e Y y x)=e Y x x := ofEdge_comp_ofEdge _ _ _ hT
  have hT' : (K Y).IsTriangle r x x := by
    obtain ⟨s,hs,hr,hx⟩ := edge Y r x
    exact ⟨s,hs,hr,hx,hx⟩
  have h2 : (e Y r x).comp (e Y x x)=e Y r x :=
    ofEdge_comp_ofEdge _ _ _ hT'
  rw [← h,comp_assoc,h1,h2]

theorem rootNull_degenerate (Y : Set (Finset (Fin n))) (r x y : Fin n)
    (h : r=x ∨ r=y ∨ x=y) : RootNull Y r x y := by
  unfold RootNull
  apply ofEdge_comp_ofEdge
  rcases h with h|h|h
  · subst x
    obtain ⟨s,hs,hr,hy⟩ := edge Y r y
    exact ⟨s,hs,hr,hr,hy⟩
  · subst y
    obtain ⟨s,hs,hr,hx⟩ := edge Y r x
    exact ⟨s,hs,hr,hx,hr⟩
  · subst y
    obtain ⟨s,hs,hr,hx⟩ := edge Y r x
    exact ⟨s,hs,hr,hx,hx⟩

theorem lm_mono {Y Z : Set (Finset (Fin n))} (h : Y⊆Z) : K Y≤K Z := by
  intro s hs
  change s ∈ K Y at hs
  change s ∈ K Z
  rw [mem_lmSimplicial (by decide : 1≤2)] at hs ⊢
  exact ⟨hs.1,hs.2.imp id (fun h' => ⟨h'.1,h h'.2⟩)⟩

theorem rootNull_mono {Y Z : Set (Finset (Fin n))} (h : Y⊆Z) (r x y : Fin n)
    (hN : RootNull Y r x y) : RootNull Z r x y := by
  have H := congrArg (edgePathClassMono (lm_mono h)) hN
  rw [edgePathClassMono_comp] at H
  exact H

theorem path_class_canonical (Y : Set (Finset (Fin n))) (r : Fin n)
    (h : ∀ x y,RootNull Y r x y) {x y : Fin n} (p : (K Y).EdgePath x y) :
    (e Y r x).comp (EdgePathClass.mk p)=e Y r y := by
  induction p with
  | nil => exact comp_id _
  | @cons x z y hz p ih =>
    rw [EdgePathClass.mk_cons,← comp_assoc]
    change ((e Y r x).comp (e Y x z)).comp (EdgePathClass.mk p)=_
    rw [h x z,ih]

/-- If all root triangles are null then the actual LM realization is
    simply connected. The complete one-skeleton gives path connectedness. -/
theorem simplyConnected_of_all_rootNull (Y : Set (Finset (Fin n))) (r : Fin n)
    (h : ∀ x y,RootNull Y r x y) : SimplyConnectedSpace (K Y).Realization := by
  let :=  (K Y).pathConnectedSpace_realization_of_edgePath r (fun x =>
    ⟨EdgePath.cons (edge Y r x) EdgePath.nil⟩)
  have hsub : Subsingleton ((K Y).EdgePathGroup r) := by
    constructor
    intro a b
    obtain ⟨p,rfl⟩ := Quotient.exists_rep a
    obtain ⟨q,rfl⟩ := Quotient.exists_rep b
    have hp := path_class_canonical Y r h p
    have hq := path_class_canonical Y r h q
    have H := congrArg (fun P => (e Y r r).inv.comp P) (hp.trans hq.symm)
    change EdgePathClass.mk p=EdgePathClass.mk q
    simpa only [←comp_assoc,inv_comp,id_comp] using H
  let : Subsingleton (FundamentalGroup (K Y).Realization
      (AbstractSimplicialComplex.vertex (K Y) r)) :=
    ⟨fun a b => ((K Y).edgePathGroupMulEquivFundamentalGroup r).symm.injective (hsub.elim _ _)⟩
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup
    (AbstractSimplicialComplex.vertex (K Y) r)

end RandomThresholds.LMRootNull
