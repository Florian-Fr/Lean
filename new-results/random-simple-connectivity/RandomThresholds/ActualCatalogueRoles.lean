import RandomThresholds.FlagUpperAssembly
import RandomThresholds.AugmentedWitness
import RandomThresholds.TopologyQuadrangleCatalogue

set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
open scoped BigOperators Classical
namespace RandomThresholds
open ActualWitnessPaths WitnessCounting WitnessTransport AugmentedWitness

variable {U : Type} [Fintype U] [DecidableEq U]

def leftRoles (P : SimpleGraph U) (r x : U) : Finset U :=
  univ.filter fun u => u≠r ∧ u≠x ∧ P.Adj r u ∧ ¬P.Adj x u

def rightRoles (P : SimpleGraph U) (r x : U) : Finset U :=
  univ.filter fun u => u≠r ∧ u≠x ∧ ¬P.Adj r u ∧ P.Adj x u

def neitherRoles (P : SimpleGraph U) (r x : U) : Finset U :=
  univ.filter fun u => u≠r ∧ u≠x ∧ ¬P.Adj r u ∧ ¬P.Adj x u

def graphDiskType (P : SimpleGraph U) (r x : U) : DiskType :=
  ⟨(leftRoles P r x).card,(rightRoles P r x).card,(neitherRoles P r x).card⟩

def enumRolePopulation (F : Finset U) : Fin F.card ↪ U :=
  (Fintype.equivOfCardEq (α := Fin F.card) (β := (↑F : Set U)) (by simp)).toEmbedding.trans
    (Function.Embedding.subtype _)

omit [Fintype U] [DecidableEq U] in
theorem enumRolePopulation_mem (F : Finset U) (i : Fin F.card) :
    enumRolePopulation F i ∈ F := ((Fintype.equivOfCardEq (α := Fin F.card) (β := (↑F : Set U))
      (by simp)) i).property

omit [Fintype U] [DecidableEq U] in
theorem enumRolePopulation_surj (F : Finset U) (u : U) (hu : u ∈ F) :
    ∃ i, enumRolePopulation F i = u := by
  let e := Fintype.equivOfCardEq (α := Fin F.card) (β := (↑F : Set U)) (by simp)
  exact ⟨e.symm ⟨u,hu⟩,congrArg Subtype.val (e.apply_symm_apply ⟨u,hu⟩)⟩

def twoStateMap (z w : U) (h : z≠w) : Fin 2 ↪ U :=
  ⟨fun i => if i=0 then z else w,by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

def twoPoleMap (r x : U) (h : r≠x) : Bool ↪ U :=
  ⟨fun b => if b then x else r,by intro a b hab; cases a <;> cases b <;> simp_all⟩

/-- An actual finite graph with adjacent poles and exactly two common
neighbors has a canonical decomposition into the exposed role pools.
The four distinguished labels are all distinct. -/
structure PoleRoleData (P : SimpleGraph U) (r x z w : U) where
  rx : P.Adj r x
  rz : P.Adj r z
  xz : P.Adj x z
  rw : P.Adj r w
  xw : P.Adj x w
  zw : z≠w
  common : ∀ u, P.Adj r u → P.Adj x u → u=z ∨ u=w

variable {P : SimpleGraph U} {r x z w : U} (h : PoleRoleData P r x z w)

def actualRoleEmbedding : Role (graphDiskType P r x) ↪ U := by
  let l := enumRolePopulation (leftRoles P r x)
  let b := enumRolePopulation (rightRoles P r x)
  let d := enumRolePopulation (neitherRoles P r x)
  let bd := disjointSumEmbedding b d (fun i j he => by
    have hb := (mem_filter.mp (enumRolePopulation_mem (rightRoles P r x) i)).2
    have hd := (mem_filter.mp (enumRolePopulation_mem (neitherRoles P r x) j)).2
    exact hd.2.2.2 (he ▸ hb.2.2.2))
  let lbd := disjointSumEmbedding l bd (fun i j he => by
    have hl := (mem_filter.mp (enumRolePopulation_mem (leftRoles P r x) i)).2
    rcases j with j|j
    · change l i = b j at he
      have hb := (mem_filter.mp (enumRolePopulation_mem (rightRoles P r x) j)).2
      exact hb.2.2.1 (he ▸ hl.2.2.1)
    · change l i = d j at he
      have hd := (mem_filter.mp (enumRolePopulation_mem (neitherRoles P r x) j)).2
      exact hd.2.2.1 (he ▸ hl.2.2.1))
  let st := twoStateMap z w h.zw
  exact disjointSumEmbedding st lbd (fun i j he => by
    have hs1 : P.Adj r (st i) := by fin_cases i <;> first | exact h.rz | exact h.rw
    have hs2 : P.Adj x (st i) := by fin_cases i <;> first | exact h.xz | exact h.xw
    rcases j with j|(j|j)
    · change st i = l j at he
      exact (mem_filter.mp (enumRolePopulation_mem (leftRoles P r x) j)).2.2.2.2 (he ▸ hs2)
    · change st i = b j at he
      exact (mem_filter.mp (enumRolePopulation_mem (rightRoles P r x) j)).2.2.2.1 (he ▸ hs1)
    · change st i = d j at he
      exact (mem_filter.mp (enumRolePopulation_mem (neitherRoles P r x) j)).2.2.2.1 (he ▸ hs1))

@[simp] theorem actualRoleEmbedding_state0 : actualRoleEmbedding h (Sum.inl 0) = z := rfl
@[simp] theorem actualRoleEmbedding_state1 : actualRoleEmbedding h (Sum.inl 1) = w := rfl

theorem actualRoleEmbedding_nopoles (u : Role (graphDiskType P r x)) :
    actualRoleEmbedding h u ≠ r ∧ actualRoleEmbedding h u ≠ x := by
  rcases u with u|(u|(u|u))
  · fin_cases u
    · exact ⟨h.rz.ne.symm,h.xz.ne.symm⟩
    · exact ⟨h.rw.ne.symm,h.xw.ne.symm⟩
  · exact ⟨(mem_filter.mp (enumRolePopulation_mem (leftRoles P r x) u)).2.1,
      (mem_filter.mp (enumRolePopulation_mem (leftRoles P r x) u)).2.2.1⟩
  · exact ⟨(mem_filter.mp (enumRolePopulation_mem (rightRoles P r x) u)).2.1,
      (mem_filter.mp (enumRolePopulation_mem (rightRoles P r x) u)).2.2.1⟩
  · exact ⟨(mem_filter.mp (enumRolePopulation_mem (neitherRoles P r x) u)).2.1,
      (mem_filter.mp (enumRolePopulation_mem (neitherRoles P r x) u)).2.2.1⟩

def actualAugmentedEmbedding : Bool ⊕ Role (graphDiskType P r x) ↪ U :=
  disjointSumEmbedding (twoPoleMap r x h.rx.ne) (actualRoleEmbedding h)
    (fun b u he => by
      cases b
      · exact (actualRoleEmbedding_nopoles h u).1 he.symm
      · exact (actualRoleEmbedding_nopoles h u).2 he.symm)

theorem actualAugmentedEmbedding_surj : Function.Surjective (actualAugmentedEmbedding h) := by
  intro u
  by_cases hr : u=r
  · exact ⟨Sum.inl false,hr.symm⟩
  by_cases hx : u=x
  · exact ⟨Sum.inl true,hx.symm⟩
  by_cases hru : P.Adj r u
  · by_cases hxu : P.Adj x u
    · rcases h.common u hru hxu with hz|hw
      · exact ⟨Sum.inr (Sum.inl 0),hz.symm⟩
      · exact ⟨Sum.inr (Sum.inl 1),hw.symm⟩
    · obtain ⟨i,hi⟩ := enumRolePopulation_surj (leftRoles P r x) u
        (mem_filter.mpr ⟨mem_univ _,hr,hx,hru,hxu⟩)
      exact ⟨Sum.inr (Sum.inr (Sum.inl i)),hi⟩
  · by_cases hxu : P.Adj x u
    · obtain ⟨i,hi⟩ := enumRolePopulation_surj (rightRoles P r x) u
        (mem_filter.mpr ⟨mem_univ _,hr,hx,hru,hxu⟩)
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl i))),hi⟩
    · obtain ⟨i,hi⟩ := enumRolePopulation_surj (neitherRoles P r x) u
        (mem_filter.mpr ⟨mem_univ _,hr,hx,hru,hxu⟩)
      exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i))),hi⟩

def actualAugmentedEquiv : Bool ⊕ Role (graphDiskType P r x) ≃ U :=
  Equiv.ofBijective (actualAugmentedEmbedding h) ⟨(actualAugmentedEmbedding h).injective,actualAugmentedEmbedding_surj h⟩

def actualRoleGraph : SimpleGraph (Role (graphDiskType P r x)) :=
  P.comap (actualRoleEmbedding h)

theorem actualRole_poleAdj (b : Bool) (u : Role (graphDiskType P r x)) :
    P.Adj (actualAugmentedEquiv h (Sum.inl b)) (actualRoleEmbedding h u) ↔ poleAdj b u := by
  cases b <;> rcases u with u|(u|(u|u))
  · fin_cases u
    · exact iff_true_intro h.rz
    · exact iff_true_intro h.rw
  · exact ⟨fun _ => rfl,fun _ => (mem_filter.mp (enumRolePopulation_mem (leftRoles P r x) u)).2.2.2.1⟩
  · change P.Adj r (enumRolePopulation (rightRoles P r x) u) ↔ false=true
    simp [(mem_filter.mp (enumRolePopulation_mem (rightRoles P r x) u)).2.2.2.1]
  · exact iff_false_intro ((mem_filter.mp (enumRolePopulation_mem (neitherRoles P r x) u)).2.2.2.1)
  · fin_cases u
    · exact iff_true_intro h.xz
    · exact iff_true_intro h.xw
  · change P.Adj x (enumRolePopulation (leftRoles P r x) u) ↔ true=false
    simp [(mem_filter.mp (enumRolePopulation_mem (leftRoles P r x) u)).2.2.2.2]
  · exact ⟨fun _ => rfl,fun _ => (mem_filter.mp (enumRolePopulation_mem (rightRoles P r x) u)).2.2.2.2⟩
  · exact iff_false_intro ((mem_filter.mp (enumRolePopulation_mem (neitherRoles P r x) u)).2.2.2.2)

/-- The augmented role graph is exactly the original finite graph,
not merely isomorphic after forgetting pole incidences. -/
def actualAugmentedIso : augmented (actualRoleGraph h) ≃g P where
  toEquiv := actualAugmentedEquiv h
  map_rel_iff' := by
    intro u v
    rcases u with u|u <;> rcases v with v|v
    · cases u <;> cases v
      · change P.Adj r r ↔ false≠false
        simp
      · change P.Adj r x ↔ false≠true
        simp [h.rx]
      · change P.Adj x r ↔ true≠false
        simp [h.rx.symm]
      · change P.Adj x x ↔ true≠true
        simp
    · exact actualRole_poleAdj h u v
    · rw [adj_comm P]
      exact actualRole_poleAdj h v u
    · rfl


section DiskSoundness
open PlanarEnumeration AbstractSimplicialComplex AbstractSimplicialComplex.EdgePathClass
open PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex
open TauCeti.SetLike
variable {V : Type} [Fintype V] [LinearOrder V]
variable {P : SimpleGraph V} {r x z w : V} (h : PoleRoleData P r x z w)

/-- An actual root quadrangle and its pole-role graph determine a
sound template. Only its original disk edges must be exposed or
tested; the artificial pole diagonal of the capped sphere is never
required in the random graph. -/
theorem actual_quadrangle_template_sound
    (D : RootQuadrangle r x z w) (h4 : Distinct4 r x z w)
    (hP : ∀ a b : V, a≠b → ({a,b}:Finset V) ∈ D.disk → P.Adj a b)
    (T : Template (graphDiskType P r x))
    (hT : (↑T.edges : Set (Sym2 (Role (graphDiskType P r x)))) = (actualRoleGraph h).edgeSet) :
    DiskTemplateSound T := by
  intro n G r' x' φ hne hfree hs hl hr ht
  let E := actualAugmentedEquiv h
  let f := disjointSumEmbedding (twoPoleMap r' x' hne) φ (fun b u he => by
    cases b
    · exact (hfree u).1 he.symm
    · exact (hfree u).2 he.symm)
  let ψ : V ↪ Fin n := E.symm.toEmbedding.trans f
  have hψ (u : Bool ⊕ Role (graphDiskType P r x)) : ψ (E u) = f u := by simp [ψ]
  have hpR : E (Sum.inl false) = r := rfl
  have hpX : E (Sum.inl true) = x := rfl
  have hz : E (Sum.inr (Sum.inl 0)) = z := rfl
  have hw : E (Sum.inr (Sum.inl 1)) = w := rfl
  have hψr : ψ r = r' := by rw [← hpR,hψ]; rfl
  have hψx : ψ x = x' := by rw [← hpX,hψ]; rfl
  have hψz : ψ z = φ (Sum.inl 0) := by rw [← hz,hψ]; rfl
  have hψw : ψ w = φ (Sum.inl 1) := by rw [← hw,hψ]; rfl
  have hPole (b : Bool) (a : Role (graphDiskType P r x)) (ha : poleAdj b a) :
      G.Adj (f (Sum.inl b)) (f (Sum.inr a)) := by
    cases b <;> rcases a with a|(a|(a|a))
    · exact (hs a).1
    · exact hl a
    · nomatch ha
    · exact False.elim ha
    · exact (hs a).2.symm
    · nomatch ha
    · exact (hr a).symm
    · exact False.elim ha
  have hedge (a b : V) (hab : a≠b) (he : ({a,b}:Finset V) ∈ D.disk) : G.Adj (ψ a) (ψ b) := by
    obtain ⟨u,rfl⟩ := E.surjective a
    obtain ⟨v,rfl⟩ := E.surjective b
    rw [hψ,hψ]
    have hAdj : (augmented (actualRoleGraph h)).Adj u v :=
      (actualAugmentedIso h).map_rel_iff'.mp (hP _ _ hab he)
    rcases u with u|u <;> rcases v with v|v
    · cases u <;> cases v
      · exact (hab rfl).elim
      · exact (D.absentDiagonal he).elim
      · have he' : ({r,x}:Finset V) ∈ D.disk := by
          change ({x,r}:Finset V) ∈ D.disk at he
          rwa [Finset.pair_comm] at he
        exact (D.absentDiagonal he').elim
      · exact (hab rfl).elim
    · exact hPole u v hAdj
    · exact (hPole v u hAdj).symm
    · have htest : s(u,v) ∈ T.edges := by
        change s(u,v) ∈ (↑T.edges : Set (Sym2 (Role (graphDiskType P r x))))
        rw [hT]
        exact (mem_edgeSet _).mpr hAdj
      have hG := ht _ htest
      exact (mem_edgeSet _).mp hG
  have H := rootQuadrangle_graph_sound G D h4 ψ ψ.injective hedge
  refine ⟨(hs 0).1,(hs 0).2,(hs 1).1,(hs 1).2,?_⟩
  change twoEdgeClass G (ψ r) (ψ z) (ψ x)
      (hedge r z h4.vz (rootQuadrangle_boundary_edges D).1)
      (hedge z x h4.xz.symm (rootQuadrangle_boundary_edges D).2.1) =
    twoEdgeClass G (ψ r) (ψ w) (ψ x)
      (hedge r w h4.vw (rootQuadrangle_boundary_edges D).2.2.1)
      (hedge w x h4.xw.symm (rootQuadrangle_boundary_edges D).2.2.2) at H
  have transport {R X Z W : Fin n}
      (heR : R=r') (heX : X=x') (heZ : Z=φ (Sum.inl 0)) (heW : W=φ (Sum.inl 1))
      (a : G.Adj R Z) (b : G.Adj Z X) (c : G.Adj R W) (d : G.Adj W X)
      (he : twoEdgeClass G R Z X a b = twoEdgeClass G R W X c d) :
      twoEdgeClass G r' (φ (Sum.inl 0)) x' (hs 0).1 (hs 0).2 =
        twoEdgeClass G r' (φ (Sum.inl 1)) x' (hs 1).1 (hs 1).2 := by
    subst R; subst X; subst Z; subst W
    exact he
  exact transport hψr hψx hψz hψw _ _ _ _ H

/-- In particular the checked balanced-cap construction is sound on the
actual rooted disk corresponding to its original graph. -/
theorem balanced_actual_quadrangle_sound
    (D : RootQuadrangle r x z w) (h4 : Distinct4 r x z w)
    (hP : ∀ a b : V, a≠b → ({a,b}:Finset V) ∈ D.disk → P.Adj a b)
    (T : BalancedTemplate (graphDiskType P r x))
    (hJ : T.block.graph = actualRoleGraph h) :
    DiskTemplateSound T.toTemplate := by
  apply actual_quadrangle_template_sound h D h4 hP
  exact T.edges_eq.trans (congrArg SimpleGraph.edgeSet hJ)

end DiskSoundness
end RandomThresholds
