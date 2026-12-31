import RandomThresholds.WitnessTransport
import Mathlib.Tactic

open Finset Set Function TopComb
open scoped BigOperators Classical
noncomputable section

namespace RandomThresholds.AugmentedWitness
open RootedWitnessBalance WitnessForest WitnessTransport ActualWitnessPaths WitnessCounting

variable {D : DiskType}

def poleAdj (p : Bool) : Role D → Prop
  | Sum.inl _ => True
  | Sum.inr (Sum.inl _) => p=false
  | Sum.inr (Sum.inr (Sum.inl _)) => p=true
  | Sum.inr (Sum.inr (Sum.inr _)) => False

def augmented (J : SimpleGraph (Role D)) : SimpleGraph (Bool ⊕ Role D) where
  Adj u v := match u,v with
    | Sum.inl p,Sum.inl q => p≠q
    | Sum.inl p,Sum.inr r => poleAdj p r
    | Sum.inr r,Sum.inl p => poleAdj p r
    | Sum.inr r,Sum.inr s => J.Adj r s
  symm := ⟨by intro u v h; cases u <;> cases v <;> first | exact h | exact Ne.symm h | exact h.symm⟩
  loopless := ⟨by intro u h; cases u <;> first | exact h rfl | exact J.irrefl h⟩

def extended (W : Set (Role D)) : Set (Bool ⊕ Role D) :=
  {u | match u with | Sum.inl _ => True | Sum.inr r => r∈W}

def pole (W : Set (Role D)) (b : Bool) : extended W := ⟨Sum.inl b,trivial⟩

def state (W : Set (Role D)) (r : Role D) (hr : r∈W) : extended W := ⟨Sum.inr r,hr⟩

def statesInto (W : Set (Role D)) : W ↪ extended W :=
  ⟨fun r => state W r r.property,fun _x _y he => Subtype.ext (Sum.inr.inj (congrArg Subtype.val he))⟩

theorem pole_ne_state (W : Set (Role D)) (p : Bool) (r : Role D) (hr : r∈W) :
    pole W p ≠ state W r hr := by
  intro h
  have hh := congrArg Subtype.val h
  cases hh

theorem inr_mem_extended (W : Set (Role D)) (r : Role D) : Sum.inr r ∈ extended W ↔ r∈W := Iff.rfl

theorem extended_eq_univ (W : Set (Role D)) :
    extended W = Set.univ ↔ W=Set.univ := by
  constructor
  · intro h
    exact Set.eq_univ_of_forall fun r => (inr_mem_extended W r).mp (by rw [h]; trivial)
  · intro h
    subst W
    ext u
    cases u <;> simp [extended]

noncomputable instance (W : Set (Role D)) : Fintype (extended W) := Fintype.ofFinite _
noncomputable instance (W : Set (Role D)) (J : SimpleGraph (Role D)) :
    DecidableRel ((augmented J).induce (extended W)).Adj := Classical.decRel _

theorem pole_weight (r : Role D) :
    (3 - (if poleAdj false r then (1:ℤ) else 0) - (if poleAdj true r then 1 else 0)) =
      roleWeight r := by
  rcases r with r|(r|(r|r)) <;> simp [poleAdj,roleWeight]

/-- The role weight is exactly the exposed-edge deficit in the
    augmented graph, on every retained subset containing the root. -/
theorem freeWeight_eq_role (J : SimpleGraph (Role D)) (W : Set (Role D))
    (r : Role D) (hr : r∈W) :
    freeWeight ((augmented J).induce (extended W)) (pole W false) (pole W true) (state W r hr) =
      weight roleWeight r W := by
  classical
  let S := extended W
  let V := (freeVertices (pole W false) (pole W true) (state W r hr))
  let E : {x : Role D // x∈W \ {r}} ≃ {u : S // u∈V} := by
    refine Equiv.ofBijective (fun x => ⟨state W x.val x.property.1,?_⟩) ?_
    · have hx : x.val≠r := by simpa using x.property.2
      simp only [V,freeVertices,mem_filter,Finset.mem_univ,true_and]
      exact ⟨(pole_ne_state W false _ _).symm,(pole_ne_state W true _ _).symm,
        fun he => hx (Sum.inr.inj (congrArg (fun u : S => u.val) he))⟩
    · constructor
      · intro x y h
        exact Subtype.ext (Sum.inr.inj (congrArg (fun u : {u : S // u∈V} => u.val.val) h))
      · rintro ⟨⟨u,hu⟩,hv⟩
        have hvs : (⟨u,hu⟩ : S) ≠ pole W false ∧ (⟨u,hu⟩ : S) ≠ pole W true ∧ (⟨u,hu⟩ : S) ≠ state W r hr := by simpa only [V,freeVertices,mem_filter,Finset.mem_univ,true_and] using hv
        rcases u with p|z
        · cases p
          · exact (hvs.1 rfl).elim
          · exact (hvs.2.1 rfl).elim
        · have hz : z≠r := by
            intro he
            subst z
            exact hvs.2.2 rfl
          exact ⟨⟨z,hu,by simpa using hz⟩,rfl⟩
  unfold freeWeight weight
  push_cast
  calc
    _ = ∑ u : V, (3 - (if ((augmented J).induce S).Adj (pole W false) u.val then 1 else 0) -
        (if ((augmented J).induce S).Adj (pole W true) u.val then 1 else 0) : ℤ) :=
      Finset.sum_subtype V (fun _ => Iff.rfl) _
    _ = ∑ x : {x : Role D // x∈W \ {r}}, (roleWeight x.val : ℤ) := by
      apply Fintype.sum_equiv E.symm
      intro u
      have hu := E.apply_symm_apply u
      have hx : (E.symm u).val ∈ W := (E.symm u).property.1
      have he : u.val = state W (E.symm u).val hx := (congrArg Subtype.val hu).symm
      rw [he]
      exact pole_weight _
    _ = _ := (Finset.sum_subtype (toFinite (W \ {r})).toFinset (show ∀ x : Role D, x∈(toFinite (W \ {r})).toFinset ↔ x∈W \ {r} from by simp) (fun x : Role D => (roleWeight x:ℤ))).symm

def restrictedEdges (W : Set (Role D)) (E : Set (Sym2 (Role D))) : Set (Sym2 W) :=
  {e | Sym2.map Subtype.val e ∈ E}

def liftedEdges (W : Set (Role D)) (E : Set (Sym2 (Role D))) : Set (Sym2 (extended W)) :=
  Sym2.map (statesInto W) '' restrictedEdges W E

theorem restrictedEdges_map (W : Set (Role D)) (E : Set (Sym2 (Role D)))
    (hE : ∀ e∈E,∀ x∈e,x∈W) :
    Sym2.map (Subtype.val : W → Role D) '' restrictedEdges W E=E := by
  ext e
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact hf
  · intro he
    obtain ⟨u,v⟩ := e
    have hu := hE s(u,v) he u (Sym2.mem_mk_left _ _)
    have hv := hE s(u,v) he v (Sym2.mem_mk_right _ _)
    exact ⟨s(⟨u,hu⟩,⟨v,hv⟩),he,rfl⟩

theorem liftedEdges_count (W : Set (Role D)) (E : Set (Sym2 (Role D)))
    (hE : ∀ e∈E,∀ x∈e,x∈W) : (liftedEdges W E).ncard=E.ncard := by
  unfold liftedEdges
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective (statesInto W).injective)]
  calc
    _ = (Sym2.map (Subtype.val : W→Role D) '' restrictedEdges W E).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = _ := congrArg Set.ncard (restrictedEdges_map W E hE)

theorem liftedEdges_subset (J : SimpleGraph (Role D)) (W : Set (Role D)) (E : Set (Sym2 (Role D)))
    (hE : E ⊆ J.edgeSet) : liftedEdges W E ⊆ ((augmented J).induce (extended W)).edgeSet := by
  rintro _ ⟨⟨u,v⟩,he,rfl⟩
  exact hE he

theorem liftedEdges_no_pole (W : Set (Role D)) (E : Set (Sym2 (Role D))) (b : Bool) :
    ∀ e∈liftedEdges W E, pole W b ∉ e := by
  rintro _ ⟨⟨u,v⟩,_,rfl⟩ h
  change pole W b ∈ s(state W u u.property,state W v v.property) at h
  rw [Sym2.mem_iff] at h
  exact h.elim (pole_ne_state W b _ _) (pole_ne_state W b _ _)

theorem exposed_has_pole (J : SimpleGraph (Role D)) (W : Set (Role D)) (r : Role D) (hr : r∈W)
    (e : Sym2 (extended W))
    (he : e ∈ exposedEdges ((augmented J).induce (extended W)) (pole W false) (pole W true) (state W r hr)) :
    pole W false ∈ e ∨ pole W true ∈ e := by
  simp only [exposedEdges,Finset.mem_union] at he
  rcases he with (h|h)|h
  · simp only [rootEdges,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact Or.inl (Sym2.mem_mk_left _ _)
    · exact Or.inl (Sym2.mem_mk_left _ _)
    · exact Or.inr (Sym2.mem_mk_left _ _)
  · simp only [exposureFrom,Finset.mem_image] at h
    rcases h with ⟨u,_,rfl⟩
    exact Or.inl (Sym2.mem_mk_left _ _)
  · simp only [exposureFrom,Finset.mem_image] at h
    rcases h with ⟨u,_,rfl⟩
    exact Or.inr (Sym2.mem_mk_left _ _)

theorem exposed_lifted_disjoint (J : SimpleGraph (Role D)) (W : Set (Role D))
    (E : Set (Sym2 (Role D))) (r : Role D) (hr : r∈W) :
    Disjoint (↑(exposedEdges ((augmented J).induce (extended W)) (pole W false) (pole W true)
      (state W r hr)) : Set (Sym2 (extended W))) (liftedEdges W E) := by
  apply Set.disjoint_left.mpr
  intro e he hl
  have hp := exposed_has_pole J W r hr e he
  exact hp.elim (liftedEdges_no_pole W E false e hl) (liftedEdges_no_pole W E true e hl)

theorem root_cap_adj (J : SimpleGraph (Role D)) (W : Set (Role D)) (i : Fin 2)
    (hi : Sum.inl i ∈ W) :
    ((augmented J).induce (extended W)).Adj (pole W false) (pole W true) ∧
    ((augmented J).induce (extended W)).Adj (pole W false) (state W (Sum.inl i) hi) ∧
    ((augmented J).induce (extended W)).Adj (pole W true) (state W (Sum.inl i) hi) := by
  exact ⟨by change false≠true; decide,trivial,trivial⟩

theorem liftedEdges_empty_iff (W : Set (Role D)) (E : Set (Sym2 (Role D)))
    (hE : ∀ e∈E,∀ x∈e,x∈W) : liftedEdges W E=∅ ↔ E=∅ := by
  rw [← Set.ncard_eq_zero (Set.toFinite (liftedEdges W E)),liftedEdges_count W E hE,
      Set.ncard_eq_zero (Set.toFinite E)]

/-- For any retained rooted role set, all tested edges are strictly
    balanced unless they form the full witness or the lone root. -/
theorem strict_role_overlap (J : SimpleGraph (Role D))
    (hplan : IsPlanarGraph (augmented J)) (hconn : (augmented J).IsVertexConnected 4)
    (r : Role D) (hr : r∈roleStates D) (W : Set (Role D)) (hrW : r∈W)
    (E : Set (Sym2 (Role D))) (hE : E⊆J.edgeSet)
    (hends : ∀ e∈E,∀ x∈e,x∈W) :
    E.ncard ≤ weight roleWeight r W ∧
    (E.ncard = weight roleWeight r W → (W=Set.univ ∧ E=J.edgeSet) ∨ (W={r} ∧ E=∅)) := by
  obtain ⟨i,rfl⟩ := hr
  have hroot := root_cap_adj J W i hrW
  have h := rooted_overlap_balance (augmented J) hplan hconn (extended W)
    (pole W false) (pole W true) (state W (Sum.inl i) hrW) hroot.1 hroot.2.1 hroot.2.2
    (liftedEdges W E) (liftedEdges_subset J W E hE) (exposed_lifted_disjoint J W E _ hrW)
  rw [liftedEdges_count W E hends,freeWeight_eq_role] at h
  constructor
  · exact_mod_cast h.1
  · intro he
    rcases h.2 (by exact_mod_cast he) with hs|hf
    · right
      refine ⟨?_,(liftedEdges_empty_iff W E hends).mp hs.2⟩
      have hcard : W.ncard=1 := by
        let f : Bool ⊕ W ↪ extended W :=
          ⟨Sum.elim (pole W) (statesInto W),by
            rintro (p|u) (q|v) h
            · exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val h))
            · exact (pole_ne_state W p _ _ h).elim
            · exact (pole_ne_state W q _ _ h.symm).elim
            · exact congrArg Sum.inr ((statesInto W).injective h)⟩
        have hle := Nat.card_le_card_of_injective f f.injective
        rw [Nat.card_sum, Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool,Nat.card_coe_set_eq,Nat.card_coe_set_eq,hs.1] at hle
        have hp : 0<W.ncard := (Set.ncard_pos (Set.toFinite W)).mpr ⟨_,hrW⟩
        omega
      exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hrW) (by simp [hcard])).symm
    · have hW : W=Set.univ := (extended_eq_univ W).mp hf.1
      left
      refine ⟨hW,Set.Subset.antisymm hE ?_⟩
      intro e heJ
      obtain ⟨u,v⟩ := e
      have hu : u∈W := by rw [hW]; trivial
      have hv : v∈W := by rw [hW]; trivial
      let e' : Sym2 (extended W) := s(state W u hu,state W v hv)
      have he' : e'∈((augmented J).induce (extended W)).edgeSet := heJ
      have hh := hf.2.ge he'
      rcases hh with hex|hl
      · rcases exposed_has_pole J W (Sum.inl i) hrW e' hex with hh|hh
        all_goals
          rw [show e'=s(state W u hu,state W v hv) from rfl,Sym2.mem_iff] at hh
          exact (hh.elim (pole_ne_state W _ _ _) (pole_ne_state W _ _ _)).elim
      · rcases hl with ⟨⟨a,b⟩,hab,heq⟩
        have hm := congrArg (Sym2.map (Subtype.val : extended W → Bool ⊕ Role D)) heq
        change s(Sum.inr a.val,Sum.inr b.val)=s(Sum.inr u,Sum.inr v) at hm
        have hv : s(a.val,b.val)=s(u,v) := Sym2.map.injective (Sum.inr_injective (α:=Bool)) (show Sym2.map Sum.inr s(a.val,b.val)=Sym2.map Sum.inr s(u,v) from hm)
        change s(a.val,b.val)∈E at hab
        rw [hv] at hab
        exact hab

theorem role_union : roleStates D ∪ Set.range (Sum.inr : _ → Role D) = Set.univ := by
  ext x
  cases x <;> simp [roleStates]

theorem role_disjoint : Disjoint (Set.range (Sum.inr : _ → Role D)) (roleStates D) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u,rfl⟩ ⟨i,h⟩
  cases h

theorem roleWeight_sum : (∑ x : Role D, roleWeight x) = 2+2*D.a+2*D.b+3*D.d := by
  unfold Role
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [roleWeight]
  omega

theorem weight_full_eq (r : Role D) (hr : r∈roleStates D) :
    weight roleWeight r Set.univ = D.edges := by
  obtain ⟨i,rfl⟩ := hr
  unfold weight
  have he : (toFinite ((Set.univ : Set (Role D)) \ {Sum.inl i})).toFinset =
      Finset.univ.erase (Sum.inl i) := by ext x; simp
  rw [he]
  have hh := Finset.sum_erase_add (s:=(Finset.univ : Finset (Role D))) roleWeight (Finset.mem_univ (Sum.inl i))
  rw [roleWeight_sum] at hh
  change _ + 1 = _ at hh
  unfold DiskType.edges
  omega

/-- Concrete test graph of a valid geometric witness, with its two
    distinguished state roles and all labeled interior vertices. -/
def makeBlock (J : SimpleGraph (Role D))
    (hI : (J.induce (Set.range (Sum.inr : _ → Role D))).Connected)
    (hroot : ∀ r∈roleStates D,∃ i∈Set.range (Sum.inr : _ → Role D),J.Adj r i)
    (hno : ∀ {u v}, J.Adj u v → u∈Set.range (Sum.inr : _ → Role D) ∨ v∈Set.range (Sum.inr : _ → Role D)) :
    Block (roleStates D) where
  roots := roleStates D
  interior := Set.range Sum.inr
  graph := J
  root_card := by unfold roleStates; rw [Set.ncard_range_of_injective Sum.inl_injective,Nat.card_eq_fintype_card,Fintype.card_fin]
  root_type := Set.Subset.rfl
  interior_type := role_disjoint
  interior_connected := hI
  edge_support := by intro u v _; rw [role_union]; exact ⟨trivial,trivial⟩
  no_root_edge := hno
  root_neighbor := hroot

theorem makeBlock_vertices (J : SimpleGraph (Role D)) (hI) (hroot) (hno) :
    (makeBlock J hI hroot hno).vertices = Set.univ := role_union

/-- Once the actual cap graph is a 4-connected planar sphere graph,
    the actual tested edges give a balanced template directly. The
    edge count here is the genuine number of unexposed disk edges. -/
def makeBalancedTemplate (J : SimpleGraph (Role D))
    (hI : (J.induce (Set.range (Sum.inr : _ → Role D))).Connected)
    (hroot : ∀ r∈roleStates D,∃ i∈Set.range (Sum.inr : _ → Role D),J.Adj r i)
    (hno : ∀ {u v}, J.Adj u v → u∈Set.range (Sum.inr : _ → Role D) ∨ v∈Set.range (Sum.inr : _ → Role D))
    (hplan : IsPlanarGraph (augmented J)) (hconn : (augmented J).IsVertexConnected 4)
    (hcard : J.edgeSet.ncard=D.edges) : BalancedTemplate D where
  edges := (toFinite J.edgeSet).toFinset
  edge_card := by rw [← Set.ncard_eq_toFinset_card]; exact hcard
  interior_endpoint := by
    rintro ⟨u,v⟩ he
    have hh : J.Adj u v := (Set.Finite.mem_toFinset _).mp he
    rcases hno hh with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨_,Sym2.mem_mk_left _ _,i,rfl⟩
    · exact ⟨_,Sym2.mem_mk_right _ _,i,rfl⟩
  block := makeBlock J hI hroot hno
  roots_eq := rfl
  interior_eq := rfl
  edges_eq := Set.Finite.coe_toFinset _
  strict := by
    intro r hr W hrW _ E hE hends
    rw [makeBlock_vertices]
    exact strict_role_overlap J hplan hconn r hr W hrW E hE hends
  balanced := by
    intro r hr
    rw [makeBlock_vertices,weight_full_eq r hr]
    exact hcard

theorem poleEdge_exposed (J : SimpleGraph (Role D)) (W : Set (Role D)) (r : Role D)
    (hr : r∈W) (b : Bool) (u : extended W)
    (ha : ((augmented J).induce (extended W)).Adj (pole W b) u) :
    s(pole W b,u)∈exposedEdges ((augmented J).induce (extended W))
      (pole W false) (pole W true) (state W r hr) := by
  let H := (augmented J).induce (extended W)
  let p := pole W false
  let q := pole W true
  let z := state W r hr
  rcases u with ⟨u,hu⟩
  rcases u with c|x
  · have he : b≠c := ha
    cases b <;> cases c
    · exact (he rfl).elim
    · change s(p,q)∈exposedEdges H p q z
      simp [exposedEdges,rootEdges]
    · change s(q,p)∈exposedEdges H p q z
      rw [Sym2.eq_swap]
      simp [exposedEdges,rootEdges]
    · exact (he rfl).elim
  · by_cases he : x=r
    · subst x
      cases b
      · change s(p,z)∈exposedEdges H p q z
        simp [exposedEdges,rootEdges]
      · change s(q,z)∈exposedEdges H p q z
        simp [exposedEdges,rootEdges]
    · have hf : (⟨Sum.inr x,hu⟩ : extended W)∈freeVertices p q z := by
        simp only [freeVertices,mem_filter,Finset.mem_univ,true_and]
        exact ⟨(pole_ne_state W false _ _).symm,(pole_ne_state W true _ _).symm,
          fun h => he (Sum.inr.inj (congrArg (fun u : extended W => u.val) h))⟩
      cases b
      · change s(p,⟨Sum.inr x,hu⟩)∈exposedEdges H p q z
        simp only [exposedEdges,Finset.mem_union,exposureFrom,Finset.mem_image,Finset.mem_filter]
        exact Or.inl (Or.inr ⟨_,⟨hf,ha⟩,rfl⟩)
      · change s(q,⟨Sum.inr x,hu⟩)∈exposedEdges H p q z
        simp only [exposedEdges,Finset.mem_union,exposureFrom,Finset.mem_image,Finset.mem_filter]
        exact Or.inr ⟨_,⟨hf,ha⟩,rfl⟩

theorem actual_edge_partition (J : SimpleGraph (Role D)) (W : Set (Role D)) (i : Fin 2)
    (hi : Sum.inl i ∈ W) :
    (↑(exposedEdges ((augmented J).induce (extended W)) (pole W false) (pole W true)
      (state W (Sum.inl i) hi)) : Set (Sym2 (extended W))) ∪ liftedEdges W J.edgeSet =
      ((augmented J).induce (extended W)).edgeSet := by
  have hroot := root_cap_adj J W i hi
  apply Set.Subset.antisymm
  · exact Set.union_subset (exposed_subset_edges _ _ _ _ hroot.1 hroot.2.1 hroot.2.2) (liftedEdges_subset J W _ (Set.Subset.rfl))
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩ he
    rcases u with p|u
    · left
      exact poleEdge_exposed J W _ hi p ⟨v,hv⟩ he
    · rcases v with q|v
      · left
        rw [show (Quot.mk _ (⟨Sum.inr u,hu⟩,⟨Sum.inl q,hv⟩) : Sym2 (extended W)) =
          s(⟨Sum.inr u,hu⟩,pole W q) from rfl,Sym2.eq_swap]
        exact poleEdge_exposed J W _ hi q ⟨Sum.inr u,hu⟩ (show ((augmented J).induce (extended W)).Adj ⟨Sum.inr u,hu⟩ (pole W q) from he).symm
      · right
        exact ⟨s(⟨u,hu⟩,⟨v,hv⟩),he,rfl⟩

theorem full_augmented_edgeCount (J : SimpleGraph (Role D)) :
    (((augmented J).induce (extended (Set.univ : Set (Role D)))).edgeSet).ncard =
      (augmented J).edgeSet.ncard := by
  let S := extended (Set.univ : Set (Role D))
  have hS : S=Set.univ := (extended_eq_univ _).mpr rfl
  have hmap : Sym2.map (Subtype.val : S→Bool ⊕ Role D) '' ((augmented J).induce S).edgeSet =
      (augmented J).edgeSet := by
    ext e
    constructor
    · rintro ⟨⟨u,v⟩,he,rfl⟩
      exact he
    · intro he
      obtain ⟨u,v⟩ := e
      have hu : u∈S := by rw [hS]; trivial
      have hv : v∈S := by rw [hS]; trivial
      exact ⟨s(⟨u,hu⟩,⟨v,hv⟩),he,rfl⟩
  rw [← hmap,Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- The full role graph edge count follows from the actual full cap
    triangulation's Euler edge count, without assuming balance. -/
theorem test_edge_count_of_Euler (J : SimpleGraph (Role D))
    (hE : (augmented J).edgeSet.ncard + 6 = 3*Fintype.card (Bool ⊕ Role D)) :
    J.edgeSet.ncard = D.edges := by
  let W : Set (Role D) := Set.univ
  let r : Role D := Sum.inl 0
  have hr : r∈W := trivial
  have hpart := actual_edge_partition J W 0 hr
  have hdis := exposed_lifted_disjoint J W J.edgeSet r hr
  have hcard := congrArg Set.ncard hpart
  rw [Set.ncard_union_eq hdis,Set.ncard_coe_finset,liftedEdges_count W J.edgeSet
    (fun _ _ _ _ => Set.mem_univ _),full_augmented_edgeCount] at hcard
  have hfree := freeWeight_eq ((augmented J).induce (extended W)) (pole W false) (pole W true)
    (state W r hr) (by intro he; cases congrArg Subtype.val he)
    (pole_ne_state W false _ _) (pole_ne_state W true _ _)
  rw [freeWeight_eq_role J W r hr,weight_full_eq r ⟨0,rfl⟩] at hfree
  -- Use the underlying subtype cardinal directly.
  have hV' : Fintype.card (extended W) = Fintype.card (Bool ⊕ Role D) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,(extended_eq_univ W).mpr rfl,Set.ncard_univ,Nat.card_eq_fintype_card]
  rw [hV'] at hfree
  omega

theorem roleStates_card : (roleStates D).ncard=2 := by
  unfold roleStates
  rw [Set.ncard_range_of_injective Sum.inl_injective,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem state_weight (r : Role D) (hr : r∈roleStates D) : roleWeight r=1 := by
  obtain ⟨i,rfl⟩ := hr
  rfl

theorem role_weight_pos (r : Role D) : 0<roleWeight r := by
  rcases r with r|(r|(r|r)) <;> simp [roleWeight]

theorem weight_pair_states (r q : Role D) (hr : r∈roleStates D) (hq : q∈roleStates D) (hne : r≠q) :
    weight roleWeight r {r,q}=1 := by
  unfold weight
  have he : (toFinite (({r,q} : Set (Role D)) \ {r})).toFinset = {q} := by
    ext x
    simp only [Set.Finite.mem_toFinset,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,Finset.mem_singleton]
    aesop
  rw [he,Finset.sum_singleton,state_weight q hq]

theorem role_no_state_edge (J : SimpleGraph (Role D))
    (hplan : IsPlanarGraph (augmented J)) (hconn : (augmented J).IsVertexConnected 4)
    (hne : (Set.range (Sum.inr : _ → Role D)).Nonempty) :
    ∀ {u v}, J.Adj u v → u∈Set.range (Sum.inr : _ → Role D) ∨ v∈Set.range (Sum.inr : _ → Role D) := by
  intro u v ha
  by_contra hn
  have hu : u∈roleStates D := by
    have hh : u∈roleStates D ∪ Set.range (Sum.inr : _ → Role D) := by rw [role_union]; trivial
    exact hh.resolve_right (fun h => hn (Or.inl h))
  have hv : v∈roleStates D := by
    have hh : v∈roleStates D ∪ Set.range (Sum.inr : _ → Role D) := by rw [role_union]; trivial
    exact hh.resolve_right (fun h => hn (Or.inr h))
  let W : Set (Role D) := {u,v}
  let E : Set (Sym2 (Role D)) := {s(u,v)}
  have h := strict_role_overlap J hplan hconn u hu W (by simp [W]) E
    (Set.singleton_subset_iff.mpr ha) (by
      intro e he x hx
      rw [Set.mem_singleton_iff] at he
      subst e
      simpa only [W,Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.mem_iff] using hx)
  have hw : weight roleWeight u W=1 := weight_pair_states u v hu hv ha.ne
  have hc : E.ncard=1 := Set.ncard_singleton _
  rcases h.2 (hc.trans hw.symm) with hh|hh
  · obtain ⟨x,hx⟩ := hne
    have hmem : x∈W := by rw [hh.1]; trivial
    have hstate : x∈roleStates D := by rcases hmem with h|h; exact h.symm ▸ hu; exact h.symm ▸ hv
    exact Set.disjoint_left.mp role_disjoint hx hstate
  · simp [E] at hh

theorem weight_remove_state (r q : Role D) (hr : r∈roleStates D) (_hq : q∈roleStates D)
    (hne : r≠q) :
    weight roleWeight q (Set.univ \ {r}) + 1 = weight roleWeight q Set.univ := by
  unfold weight
  let S := (Finset.univ : Finset (Role D)).erase q
  have hS : (toFinite ((Set.univ : Set (Role D)) \ {q})).toFinset=S := by ext x; simp [S]
  have hT : (toFinite (((Set.univ : Set (Role D)) \ {r}) \ {q})).toFinset=S.erase r := by
    ext x
    simp [S,and_comm]
  rw [hS,hT]
  have hmem : r∈S := by simp [S,hne]
  have hh := Finset.sum_erase_add (s:=S) roleWeight hmem
  rwa [state_weight r hr] at hh

theorem role_root_neighbor (J : SimpleGraph (Role D))
    (hplan : IsPlanarGraph (augmented J)) (hconn : (augmented J).IsVertexConnected 4)
    (hE : J.edgeSet.ncard = D.edges)
    (hne : (Set.range (Sum.inr : _ → Role D)).Nonempty) :
    ∀ r∈roleStates D,∃ i∈Set.range (Sum.inr : _ → Role D),J.Adj r i := by
  intro r hr
  by_contra hn
  have hno (u v : Role D) (h : J.Adj u v) := role_no_state_edge J hplan hconn hne h
  have hirr : ∀ x, ¬ J.Adj r x := by
    intro x hx
    have hnr : r∉Set.range (Sum.inr : _ → Role D) := fun h => Set.disjoint_left.mp role_disjoint h hr
    have hxi := (hno r x hx).resolve_left hnr
    exact hn ⟨x,hxi,hx⟩
  obtain ⟨i,rfl⟩ := hr
  let q : Role D := Sum.inl (1-i)
  have hq : q∈roleStates D := ⟨_,rfl⟩
  have hqr : q≠Sum.inl i := by
    intro he
    have hh := Sum.inl.inj he
    fin_cases i <;> contradiction
  let W : Set (Role D) := Set.univ \ {Sum.inl i}
  have hqw : q∈W := ⟨trivial,hqr⟩
  have hends : ∀ e∈J.edgeSet,∀ x∈e,x∈W := by
    rintro ⟨u,v⟩ he x hx
    have hadj : J.Adj u v := he
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨trivial,fun hh => hirr v (by simpa [Set.mem_singleton_iff.mp hh] using hadj)⟩
    · exact ⟨trivial,fun hh => hirr u (by simpa [Set.mem_singleton_iff.mp hh] using hadj.symm)⟩
  have hh := (strict_role_overlap J hplan hconn q hq W hqw J.edgeSet (Set.Subset.rfl) hends).1
  have hrem := weight_remove_state (Sum.inl i) q ⟨_,rfl⟩ hq hqr.symm
  rw [weight_full_eq q hq] at hrem
  change J.edgeSet.ncard ≤ weight roleWeight q (Set.univ \ {Sum.inl i}) at hh
  omega

theorem weight_union_interior (r : Role D) (hr : r∈roleStates D) (C : Set (Role D))
    (hC : C⊆Set.range (Sum.inr : _ → Role D)) :
    weight roleWeight r (roleStates D ∪ C) =
      weight roleWeight r (roleStates D) + ∑ x∈(toFinite C).toFinset, roleWeight x := by
  unfold weight
  have hrC : r∉C := fun h => Set.disjoint_left.mp role_disjoint (hC h) hr
  have he : (toFinite ((roleStates D ∪ C) \ {r})).toFinset =
      (toFinite (roleStates D \ {r})).toFinset ∪ (toFinite C).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset,Finset.mem_union,Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
    by_cases hx : x=r
    · subst x; simp [hrC]
    · simp [hx]
  rw [he]
  apply Finset.sum_union
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp role_disjoint (hC ((Set.Finite.mem_toFinset _).mp hy))
    ((Set.Finite.mem_toFinset _).mp hx).1

theorem roleStates_pair : roleStates D = {Sum.inl 0,Sum.inl 1} := by
  ext x
  rcases x with i|x
  · fin_cases i <;> simp [roleStates]
  · simp [roleStates]

theorem root_state_weight : weight roleWeight (Sum.inl (0:Fin 2) : Role D) (roleStates D)=1 := by
  rw [roleStates_pair]
  exact weight_pair_states _ _ ⟨0,rfl⟩ ⟨1,rfl⟩ (fun h => (by decide : (0:Fin 2)≠1) (Sum.inl.inj h))

theorem role_interior_connected (J : SimpleGraph (Role D))
    (hplan : IsPlanarGraph (augmented J)) (hconn : (augmented J).IsVertexConnected 4)
    (hE : J.edgeSet.ncard = D.edges)
    (hne : (Set.range (Sum.inr : _ → Role D)).Nonempty) :
    (J.induce (Set.range (Sum.inr : _ → Role D))).Connected := by
  let I := Set.range (Sum.inr : _ → Role D)
  let R := roleStates D
  let H := J.induce I
  obtain ⟨a,ha⟩ := hne
  let a' : I := ⟨a,ha⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨a',?_⟩
  intro b
  by_contra hbad
  let C : Set (Role D) := {u | ∃ hu : u∈I,H.Reachable a' ⟨u,hu⟩}
  let B := I \ C
  let W₁ := R∪C
  let W₂ := R∪B
  have hC : C⊆I := fun _ h => h.choose
  have hB : B⊆I := Set.sdiff_subset
  have haC : a∈C := ⟨ha,SimpleGraph.Reachable.refl _⟩
  have hbB : b.val∈B := ⟨b.property,fun ⟨_,h⟩ => hbad h⟩
  have hdis : Disjoint C B := Set.disjoint_left.mpr fun _ hc hb => hb.2 hc
  have hR : Disjoint I R := role_disjoint
  have hCB : C∪B=I := Set.union_sdiff_cancel hC
  have hcross (u v : Role D) (hu : u∈C) (hv : v∈B) : ¬ J.Adj u v := by
    intro hadj
    obtain ⟨hui,hreach⟩ := hu
    exact hv.2 ⟨hv.1,hreach.trans (show H.Adj ⟨u,hui⟩ ⟨v,hv.1⟩ from hadj).reachable⟩
  let E₁ : Set (Sym2 (Role D)) := {e | e∈J.edgeSet ∧ ∀ u∈e,u∈W₁}
  let E₂ : Set (Sym2 (Role D)) := {e | e∈J.edgeSet ∧ ∀ u∈e,u∈W₂}
  have hno (u v : Role D) (h : J.Adj u v) := role_no_state_edge J hplan hconn ⟨a,ha⟩ h
  have hpart : E₁∪E₂=J.edgeSet := by
    apply Set.Subset.antisymm
    · exact Set.union_subset (show E₁⊆J.edgeSet from fun _ h => h.1) (show E₂⊆J.edgeSet from fun _ h => h.1)
    rintro ⟨u,v⟩ he
    have hadj : J.Adj u v := he
    have hu : u∈R ∨ u∈C ∨ u∈B := by
      have hh : u∈R∪I := by rw [role_union]; trivial
      rw [← hCB] at hh
      exact hh
    have hv : v∈R ∨ v∈C ∨ v∈B := by
      have hh : v∈R∪I := by rw [role_union]; trivial
      rw [← hCB] at hh
      exact hh
    have h1 (hu : u∈W₁) (hv : v∈W₁) : s(u,v)∈E₁ := ⟨he,fun x hx =>
      (Sym2.mem_iff.mp hx).elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)⟩
    have h2 (hu : u∈W₂) (hv : v∈W₂) : s(u,v)∈E₂ := ⟨he,fun x hx =>
      (Sym2.mem_iff.mp hx).elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)⟩
    rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv
    · exact Or.inl (h1 (Or.inl hu) (Or.inl hv))
    · exact Or.inl (h1 (Or.inl hu) (Or.inr hv))
    · exact Or.inr (h2 (Or.inl hu) (Or.inr hv))
    · exact Or.inl (h1 (Or.inr hu) (Or.inl hv))
    · exact Or.inl (h1 (Or.inr hu) (Or.inr hv))
    · exact (hcross _ _ hu hv hadj).elim
    · exact Or.inr (h2 (Or.inr hu) (Or.inl hv))
    · exact (hcross _ _ hv hu hadj.symm).elim
    · exact Or.inr (h2 (Or.inr hu) (Or.inr hv))
  have hEd : Disjoint E₁ E₂ := by
    apply Set.disjoint_left.mpr
    rintro ⟨u,v⟩ h1 h2
    have hRmem (x : Role D) (h1 : x∈W₁) (h2 : x∈W₂) : x∈R := by
      rcases h1 with h1|h1; exact h1
      rcases h2 with h2|h2; exact h2
      exact (Set.disjoint_left.mp hdis h1 h2).elim
    have hu := hRmem u (h1.2 u (Sym2.mem_mk_left _ _)) (h2.2 u (Sym2.mem_mk_left _ _))
    have hv := hRmem v (h1.2 v (Sym2.mem_mk_right _ _)) (h2.2 v (Sym2.mem_mk_right _ _))
    exact (hno u v h1.1).elim (fun h => Set.disjoint_left.mp hR h hu) (fun h => Set.disjoint_left.mp hR h hv)
  have hEcard := congrArg Set.ncard hpart
  rw [Set.ncard_union_eq hEd,hE] at hEcard
  let r : Role D := Sum.inl 0
  have hr : r∈R := ⟨0,rfl⟩
  have hr1 : r∈W₁ := Or.inl hr
  have hr2 : r∈W₂ := Or.inl hr
  have hW1 : W₁≠Set.univ := by
    intro he
    have hb : b.val∈W₁ := by rw [he]; trivial
    exact hb.elim (fun h => Set.disjoint_left.mp hR b.property h) (fun h => hbB.2 h)
  have hW2 : W₂≠Set.univ := by
    intro he
    have hh : a∈W₂ := by rw [he]; trivial
    exact hh.elim (fun h => Set.disjoint_left.mp hR ha h) (fun h => h.2 haC)
  have hsingle (W : Set (Role D)) (h : R⊆W) : W≠{r} := by
    intro he
    have hh := h (show (Sum.inl (1:Fin 2) : Role D)∈R from ⟨1,rfl⟩)
    rw [he] at hh
    exact (by decide : (1:Fin 2)≠0) (Sum.inl.inj hh)
  have hs1 := strict_role_overlap J hplan hconn r hr W₁ hr1 E₁ (fun _ h => h.1) (fun _ h => h.2)
  have hs2 := strict_role_overlap J hplan hconn r hr W₂ hr2 E₂ (fun _ h => h.1) (fun _ h => h.2)
  have hlt1 : E₁.ncard < weight roleWeight r W₁ := by
    refine lt_of_le_of_ne hs1.1 ?_
    intro he
    exact (hs1.2 he).elim (fun h => hW1 h.1) (fun h => hsingle W₁ Set.subset_union_left h.1)
  have hlt2 : E₂.ncard < weight roleWeight r W₂ := by
    refine lt_of_le_of_ne hs2.1 ?_
    intro he
    exact (hs2.2 he).elim (fun h => hW2 h.1) (fun h => hsingle W₂ Set.subset_union_left h.1)
  have hw1 := weight_union_interior r hr C hC
  have hw2 := weight_union_interior r hr B hB
  have hw := weight_union_interior r hr I Set.Subset.rfl
  change weight roleWeight r W₁ = _ at hw1
  change weight roleWeight r W₂ = _ at hw2
  rw [show R∪I=Set.univ from role_union,weight_full_eq r hr] at hw
  have hwu : (∑ x∈(toFinite C).toFinset,roleWeight x) + (∑ x∈(toFinite B).toFinset,roleWeight x) =
      ∑ x∈(toFinite I).toFinset,roleWeight x := by
    have hd : Disjoint (toFinite C).toFinset (toFinite B).toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp hdis ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy)
    rw [← Finset.sum_union hd]
    congr 1
    ext x
    simp only [Finset.mem_union,Set.Finite.mem_toFinset]
    exact Set.ext_iff.mp hCB x
  have hroot : weight roleWeight r R=1 := root_state_weight
  change weight roleWeight r (roleStates D)=1 at hroot
  rw [hroot] at hw hw1 hw2
  let Cs := ∑ x∈(toFinite C).toFinset,roleWeight x
  let Bs := ∑ x∈(toFinite B).toFinset,roleWeight x
  let Is := ∑ x∈(toFinite I).toFinset,roleWeight x
  have h1 : weight roleWeight r W₁ = 1+Cs := hw1
  have h2 : weight roleWeight r W₂ = 1+Bs := hw2
  have hI : D.edges=1+Is := hw
  have hU : Cs+Bs=Is := hwu
  have hc : E₁.ncard ≤ Cs := by
    rw [h1] at hlt1
    exact Nat.le_of_lt_succ (by simpa only [Nat.add_comm 1] using hlt1)
  have hb : E₂.ncard ≤ Bs := by
    rw [h2] at hlt2
    exact Nat.le_of_lt_succ (by simpa only [Nat.add_comm 1] using hlt2)
  have hbound := Nat.add_le_add hc hb
  rw [hEcard,hU,hI] at hbound
  omega

/-- A nonbare genuine cap graph automatically satisfies all balanced
    template requirements: interior connectedness, root neighbors,
    no root edge, edge count and all strict overlap inequalities. -/
def balancedOfCap (J : SimpleGraph (Role D)) (hplan : IsPlanarGraph (augmented J))
    (hconn : (augmented J).IsVertexConnected 4)
    (hEuler : (augmented J).edgeSet.ncard+6=3*Fintype.card (Bool ⊕ Role D))
    (hne : (Set.range (Sum.inr : _ → Role D)).Nonempty) : BalancedTemplate D :=
  makeBalancedTemplate J (role_interior_connected J hplan hconn (test_edge_count_of_Euler J hEuler) hne)
    (role_root_neighbor J hplan hconn (test_edge_count_of_Euler J hEuler) hne)
    (role_no_state_edge J hplan hconn hne) hplan hconn (test_edge_count_of_Euler J hEuler)

end RandomThresholds.AugmentedWitness
