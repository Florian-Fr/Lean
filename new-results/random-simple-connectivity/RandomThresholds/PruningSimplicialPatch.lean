import RandomThresholds.PruningGeometricCapSwap
import TopComb.TriangulatedSurfaces.Numbers
import TopComb.Combinatorics.Pseudomanifold.Sphere
import TopComb.AlgebraicShifting.BjornerKalai
import TopComb.FaceNumbers.CohenMacaulay

/-! Convert a genuine labelled simplicial leaf sphere to a triangular
cell model. Labels may identify vertices outside single triangles;
the exact oriented side and endpoint labels are retained. The
sphere condition itself supplies connectedness, degree two and χ=2. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex TopComb TopComb.Pseudomanifold
open TopComb.TriangulatedSurfaces
variable {V E F L : Type} [DecidableEq E] [DecidableEq F] [DecidableEq L] [Fintype L]
variable (X : TriComplex V E F) (K : PreAbstractSimplicialComplex L)

abbrev PatchV := {v : L // ({v} : Finset L) ∈ K}
abbrev PatchE := {e : Finset L // e ∈ K ∧ e.card = 2}
abbrev PatchF := {f : Finset L // f ∈ K ∧ f.card = 3}

/-- The actual clean encoding retains its endpoint/side incidence
labels, not an assumption about the homotopy type of the leaf. -/
structure SimplicialPatchLabels where
  vertex : PatchV K → V
  edge : PatchE K → E
  face : PatchF K → F
  endpoint : PatchE K → Bool → PatchV K
  endpoint_mem : ∀ e b, (endpoint e b).1 ∈ e.1
  endpoint_label : ∀ e b, X.endpoint (edge e) b = vertex (endpoint e b)
  side : PatchF K → Fin 3 → PatchE K
  side_subset : ∀ f i, (side f i).1 ⊆ f.1
  side_label : ∀ f i, (X.boundary (face f) i).1 = edge (side f i)
  local_injective : ∀ f : PatchF K, ∀ a b : PatchV K,
    a.1 ∈ f.1 → b.1 ∈ f.1 → vertex a = vertex b → a = b
  side_complete : ∀ (f : PatchF K) (e : PatchE K), e.1 ⊆ f.1 → ∃ i, side f i = e

variable (P : SimplicialPatchLabels X K)

def SimplicialPatchLabels.complex : TriComplex (PatchV K) (PatchE K) (PatchF K) where
  endpoint := P.endpoint
  endpoint_ne e h := X.endpoint_ne (P.edge e) (by rw [P.endpoint_label,P.endpoint_label,h])
  boundary f i := (P.side f i,(X.boundary (P.face f) i).2)
  cyclic f i := by
    apply P.local_injective f
    · exact P.side_subset f i (P.endpoint_mem _ _)
    · exact P.side_subset f (i+1) (P.endpoint_mem _ _)
    · rw [← P.endpoint_label,← P.endpoint_label,← P.side_label,← P.side_label]
      exact X.cyclic (P.face f) i
  edge_inj f i j h := X.edge_inj (P.face f) (by
    change P.side f i = P.side f j at h
    change (X.boundary (P.face f) i).1 = (X.boundary (P.face f) j).1
    rw [P.side_label,P.side_label,h])
  corner_inj f i j h := X.corner_inj (P.face f) (by
    change X.endpoint (X.boundary (P.face f) i).1 (X.boundary (P.face f) i).2 =
      X.endpoint (X.boundary (P.face f) j).1 (X.boundary (P.face f) j).2
    rw [P.side_label,P.side_label,P.endpoint_label,P.endpoint_label]
    exact congrArg P.vertex h)

def SimplicialPatchLabels.cellMap : P.complex X K |>.CellMap X where
  vertex := P.vertex
  edge := P.edge
  face := P.face
  endpoint_comm := P.endpoint_label
  boundary_comm f i := Prod.ext (P.side_label f i) rfl

theorem SimplicialPatchLabels.incident_iff (e : PatchE K) (f : PatchF K) :
    (P.complex X K).incident e f ↔ e.1 ⊆ f.1 := by
  constructor
  · rintro ⟨i,hi⟩
    change P.side f i = e at hi
    exact hi ▸ P.side_subset f i
  · exact P.side_complete f e

theorem SimplicialPatchLabels.every_edge_in_face (hK : K.IsCombinatorialSphere 2) (e : PatchE K) :
    ∃ f i, ((P.complex X K).boundary f i).1 = e := by
  obtain ⟨f,hf,hs,hc⟩ := hK.isPure.exists_coface e.2.1
  obtain ⟨i,hi⟩ := P.side_complete ⟨f,hf,hc⟩ e hs
  exact ⟨⟨f,hf,hc⟩,i,hi⟩

theorem SimplicialPatchLabels.endpoint_pair (e : PatchE K) :
    ({(P.endpoint e false).1,(P.endpoint e true).1} : Finset L) = e.1 := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset (P.endpoint_mem e false) (Finset.singleton_subset_iff.mpr (P.endpoint_mem e true))
  · rw [e.2.2,Finset.card_pair]
    intro h
    exact (P.complex X K).endpoint_ne e (Subtype.ext h)

theorem SimplicialPatchLabels.every_vertex_in_edge (hK : K.IsCombinatorialSphere 2) (v : PatchV K) :
    ∃ e b, (P.complex X K).endpoint e b = v := by
  obtain ⟨f,hf,hs,hc⟩ := hK.isPure.exists_coface v.2
  have hm : v.1 ∈ f := Finset.singleton_subset_iff.mp hs
  obtain ⟨u,hu,hne⟩ : ∃ u ∈ f, u ≠ v.1 := by
    by_contra h
    push Not at h
    have he : f ⊆ {v.1} := fun a ha => Finset.mem_singleton.mpr (h a ha)
    have hl := Finset.card_le_card he
    simp at hl
    omega
  let e : PatchE K := ⟨{v.1,u},(K.isRelLowerSet_faces hf).2
    (Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hu)) (Finset.insert_nonempty _ _),
    Finset.card_pair hne.symm⟩
  have hp := P.endpoint_pair X K e
  have hv : v.1 ∈ ({(P.endpoint e false).1,(P.endpoint e true).1} : Finset L) := by
    rw [hp]; simp [e]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with h|h
  · exact ⟨e,false,Subtype.ext h.symm⟩
  · exact ⟨e,true,Subtype.ext h.symm⟩

theorem SimplicialPatchLabels.sphere_dual (hK : K.IsCombinatorialSphere 2) :
    (P.complex X K).DualConnected := by
  obtain ⟨hw,hconn⟩ := isPseudomanifold_iff.mp hK.isPseudomanifold
  obtain ⟨v,hv⟩ := TopComb.Pseudomanifold.exists_singleton_mem_of_ne_bot hK.ne_bot
  obtain ⟨f,hf,_,hc⟩ := hw.isPure.exists_coface hv
  refine ⟨⟨⟨f,hf,hc⟩⟩,?_⟩
  intro f g
  have hh := hconn f g
  induction hh with
  | refl => exact .refl _
  | @tail g k h hadj ih =>
    have hcard : (g.1 ∩ k.1).card = 2 := by
      simpa only [← Finset.coe_inter,Set.ncard_coe_finset] using (ridgeAdjacent_def 2 _ _).mp hadj |>.2
    let e : PatchE K := ⟨g.1 ∩ k.1,(K.isRelLowerSet_faces g.2.1).2 Finset.inter_subset_left
      (Finset.card_pos.mp (by omega)),hcard⟩
    exact .trans _ _ _ ih (.rel _ _ ⟨e,(P.incident_iff X K e g).mpr Finset.inter_subset_left,
      (P.incident_iff X K e k).mpr Finset.inter_subset_right⟩)

theorem SimplicialPatchLabels.sphere_connected (hK : K.IsCombinatorialSphere 2) :
    (P.complex X K).GraphConnected :=
  (P.complex X K).graphConnected_of_dual
    (P.every_edge_in_face X K hK) (P.every_vertex_in_edge X K hK) (P.sphere_dual X K hK)

noncomputable local instance : Fintype (PatchV K) := Fintype.ofFinite _
noncomputable local instance : Fintype (PatchE K) := Fintype.ofFinite _
noncomputable local instance : Fintype (PatchF K) := Fintype.ofFinite _

theorem SimplicialPatchLabels.sphere_degree (hK : K.IsCombinatorialSphere 2) (e : PatchE K) :
    (P.complex X K).degree e ≤ 2 := by
  classical
  have hs := (isWeakPseudomanifold_iff.mp
    (isClosedWeakPseudomanifold_iff.mp hK.isClosedWeakPseudomanifold).1).2
    (isRidge_iff.mpr ⟨e.2.1,e.2.2⟩)
  let R := {f : PatchF K // (P.complex X K).incident e f}
  let eq : R ≃ K.incidentFacets 2 e.1 := {
    toFun := fun f => ⟨f.1.1,f.1.2.1,(P.incident_iff X K e f.1).mp f.2,f.1.2.2⟩
    invFun := fun f => ⟨⟨f.1,f.2.1,f.2.2.2⟩,(P.incident_iff X K e _).mpr f.2.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc : Nat.card R = (K.incidentFacets 2 e.1).ncard :=
    (Nat.card_congr eq).trans (Nat.card_coe_set_eq _)
  have hl : (K.incidentFacets 2 e.1).ncard ≤ 2 := by
    have hh := (Set.ncard_le_encard _).trans hs
    exact_mod_cast hh
  have hcard : Nat.card R = (P.complex X K).degree e := by
    let : Fintype R := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  omega

noncomputable def patchV_faceEquiv : PatchV K ≃ {f : Finset L // f ∈ K ∧ f.card = 1} :=
  Equiv.ofBijective (fun v => ⟨{v.1},v.2,Finset.card_singleton _⟩)
    ⟨fun a b h => Subtype.ext (Finset.singleton_inj.mp (congrArg Subtype.val h)),
      fun f => by
        obtain ⟨v,hv⟩ := Finset.card_eq_one.mp f.2.2
        exact ⟨⟨v,hv ▸ f.2.1⟩,Subtype.ext hv.symm⟩⟩

theorem SimplicialPatchLabels.sphere_chi (hK : K.IsCombinatorialSphere 2) :
    (P.complex X K).chi = 2 := by
  classical
  have ht : IsTriangulatedSurface K := by
    apply isTriangulatedSurface_iff.mpr
    refine ⟨Set.toFinite _,hK.isClosedWeakPseudomanifold,?_⟩
    intro v hv
    have hl : (link K {v}).IsCombinatorialSphere 1 := by
      simpa using hK.link_isCombinatorialSphere hv (by simp)
    exact TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex (by decide) hl
  have he : K.eulerChar = 2 := by
    rw [PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.eulerChar_eq hK]
    norm_num
  have h₁ := ht.faceCount_one_eq
  have h₂ := ht.faceCount_two_eq
  have hv : Fintype.card (PatchV K) = K.faceCount 0 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr (patchV_faceEquiv K)]
    exact Nat.card_coe_set_eq ({f : Finset L | f ∈ K ∧ f.card = 1} : Set (Finset L))
  have he' : Fintype.card (PatchE K) = K.faceCount 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq ({f : Finset L | f ∈ K ∧ f.card = 2} : Set (Finset L))
  have hf : Fintype.card (PatchF K) = K.faceCount 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq ({f : Finset L | f ∈ K ∧ f.card = 3} : Set (Finset L))
  simp only [chi,hv,he',hf]
  omega

/-- A genuine labelled combinatorial sphere with selected cap and
pivot becomes the actual capped patch witness used by simultaneous
cap swaps, deriving all topological/count properties from the sphere. -/
noncomputable def SimplicialPatchLabels.cappedPatch (hK : K.IsCombinatorialSphere 2)
    (cap pivot : PatchF K) (hne : cap ≠ pivot) : CappedPatch X where
  V' := PatchV K
  E' := PatchE K
  F' := PatchF K
  Z := P.complex X K
  g := P.cellMap X K
  cap := cap
  pivot := pivot
  different := hne
  graphConnected := P.sphere_connected X K hK
  dualConnected := P.sphere_dual X K hK
  degreeTwo := P.sphere_degree X K hK
  chiTwo := P.sphere_chi X K hK

#print axioms SimplicialPatchLabels.cellMap
#print axioms SimplicialPatchLabels.sphere_connected
#print axioms SimplicialPatchLabels.sphere_degree
#print axioms SimplicialPatchLabels.cappedPatch
end RandomThresholds.Pruning
