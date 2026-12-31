import RandomThresholds.PlanarEnumerationGraftEdges
import RandomThresholds.RootedWitnessBalance
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TauCeti TauCeti.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

/-- A set is closed under edges avoiding a designated separator. -/
def ClosedAway (K : PC V) (t : Finset V) (W : Set V) : Prop :=
  ∀ a∈W,∀ b, a∉t → b∉t → ({a,b}:Finset V)∈K → b∈W

omit [Finite V] in theorem irred_all_triangles (b : IrredBlock V) (f : Finset V) (hc : f.card=3)
    (h : ∀ a∈f,∀ c∈f,({a,c}:Finset V)∈b.sphere) :
    f∈b.sphere := by
  by_contra hn
  apply b.irreducible f
  refine ⟨hc,?_,hn⟩
  intro s hs
  obtain ⟨hne,hsub⟩ := mem_simplexBoundary.mp hs
  have hlt := card_lt_card hsub
  rw [hc] at hlt
  have hpos := hne.card_pos
  by_cases h1 : s.card=1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h1
    change ({a}:Finset V)∈b.sphere
    simpa using h a (hsub.subset (mem_singleton_self _)) a (hsub.subset (mem_singleton_self _))
  · have h2 : s.card=2 := by omega
    obtain ⟨a,c,_,rfl⟩ := card_eq_two.mp h2
    exact h a (hsub.subset (by simp)) c (hsub.subset (by simp))

theorem sphere_four_vertices_complete (b : IrredBlock V)
    (hcard : b.sphere.vertices.ncard=4) {u v : V}
    (hu : u∈b.sphere.vertices) (hv : v∈b.sphere.vertices) (hne : u≠v) :
    ({u,v}:Finset V)∈b.sphere := by
  obtain ⟨F,hF,huF,hFc⟩ := b.sphere_isSphere.isPure.exists_coface hu
  have huF' : u∈F := singleton_subset_iff.mp huF
  by_cases hvF : v∈F
  · exact (b.sphere.isRelLowerSet_faces hF).2 (by simp [insert_subset,huF',hvF]) (by simp)
  · have hFu : (F \ {u}).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr huF'),hFc,card_singleton]
      omega
    obtain ⟨w,hw⟩ := hFu
    have hwF := (mem_sdiff.mp hw).1
    have huw : u≠w := fun h => (mem_sdiff.mp hw).2 (mem_singleton.mpr h.symm)
    have he : ({u,w}:Finset V)∈b.sphere :=
      (b.sphere.isRelLowerSet_faces hF).2 (by simp [insert_subset,huF',hwF]) (by simp)
    obtain ⟨A,B,hAB,hI⟩ := all_sphere_edges b.sphere_isSphere he (card_pair huw)
    have hFI : F∈b.sphere.incidentFacets 2 {u,w} :=
      mem_incidentFacets_iff.mpr ⟨hF,by simp [insert_subset,huF',hwF],hFc⟩
    have hother : ∃ G : Finset V, G≠F ∧ G∈b.sphere.incidentFacets 2 {u,w} := by
      rw [hI] at hFI
      rcases (show F=A∨F=B by simpa using hFI) with h|h
      · exact ⟨B,h ▸ hAB.symm,by rw [hI]; simp⟩
      · exact ⟨A,h ▸ hAB,by rw [hI]; simp⟩
    obtain ⟨G,hGF,hG⟩ := hother
    obtain ⟨hGm,hGsub,hGc⟩ := mem_incidentFacets_iff.mp hG
    have hV : (↑(insert v F):Set V)=b.sphere.vertices := by
      apply Set.eq_of_subset_of_ncard_le
      · intro a ha
        simp only [Finset.mem_coe,mem_insert] at ha
        rcases ha with rfl|ha
        · exact hv
        · exact mem_vertices_of_mem hF ha
      · rw [Set.ncard_coe_finset,card_insert_of_notMem hvF,hFc,hcard]
      · exact Set.toFinite _
    have hvG : v∈G := by
      by_contra hn
      have hsub : G⊆F := by
        intro a ha
        have hm := mem_vertices_of_mem hGm ha
        rw [← hV] at hm
        rcases mem_insert.mp hm with h|h
        · exact False.elim (hn (h ▸ ha))
        · exact h
      exact hGF (eq_of_subset_of_card_le hsub (by omega))
    exact (b.sphere.isRelLowerSet_faces hGm).2 (by simp [insert_subset,hGsub (by simp : u∈({u,w}:Finset V)),hvG]) (by simp)

theorem irred_closedAway (b : IrredBlock V) {u v : V} (hu : u∈b.sphere.vertices)
    (hv : v∈b.sphere.vertices) {t : Finset V} (ht : t.card≤3) (hut : u∉t) (hvt : v∉t)
    {W : Set V} (hW : ClosedAway b.sphere t W) (huW : u∈W) : v∈W := by
  by_cases hne : u=v
  · rwa [← hne]
  have hge := block_vertices_ge_four b
  by_cases h4 : b.sphere.vertices.ncard=4
  · exact hW u huW v hut hvt (sphere_four_vertices_complete b h4 hu hv hne)
  · have hgt : 4 < (Rigidity.vertices b.sphere).ncard := by
      change 4 < b.sphere.vertices.ncard
      omega
    have hconn := RandomThresholds.RootedWitnessBalance.four_connected_sphere_of_no_missing_triangles
      b.sphere b.sphere_isSphere hgt (irred_all_triangles b)
    let T : Set (Rigidity.vertices b.sphere) := {a | a.val∈t}
    have ht3 : T.encard < 4 := by
      have hn : T.ncard ≤ t.card := by
        have hsub : Subtype.val '' T ⊆ (↑t:Set V) := by rintro a ⟨w,hw,rfl⟩; exact hw
        have hh := Set.ncard_le_ncard hsub
        rwa [Set.ncard_image_of_injective _ Subtype.coe_injective,Set.ncard_coe_finset] at hh
      rw [Set.Finite.encard_eq_coe (Set.toFinite T)]
      change (T.ncard : ENat)<4
      exact_mod_cast (show T.ncard<4 by omega)
    have hp := (SimpleGraph.isVertexConnected_iff.mp hconn).2 ht3
    let a : ↥(Tᶜ) := ⟨⟨u,hu⟩,hut⟩
    let c : ↥(Tᶜ) := ⟨⟨v,hv⟩,hvt⟩
    have hreach := hp a c
    obtain ⟨p⟩ := hreach
    have hpath : ∀ a c : ↥(Tᶜ),
        ((b.sphere.oneSkeleton.induce (Rigidity.vertices b.sphere)).induce Tᶜ).Walk a c →
        a.val.val∈W → c.val.val∈W := by
      intro a c p
      induction p with
      | nil => exact id
      | @cons x y z hadj p ih =>
        intro hx
        have hm : ({x.val.val,y.val.val}:Finset V)∈b.sphere :=
          (oneSkeleton_adj.mp (show b.sphere.oneSkeleton.Adj x.val.val y.val.val from hadj)).2
        exact ih (hW _ hx _ x.2 y.2 hm)
    exact hpath a c p huW

#print axioms irred_closedAway
end RandomThresholds.PlanarEnumeration
