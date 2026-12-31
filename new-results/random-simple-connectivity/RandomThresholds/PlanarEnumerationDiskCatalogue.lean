import RandomThresholds.PlanarEnumerationChordCut
import RandomThresholds.PlanarEnumerationShape
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb TopComb.TriangulatedSurfaces TopComb.Pseudomanifold
variable {V : Type} [LinearOrder V] [Finite V]

/-- Rooted polygonal triangulation: boundary coordinates follow the
oriented cycle, with root directed edge from 0 to 1. The root order is
explicit, so reflections are not silently identified. -/
structure OrderedDisk (V : Type) [LinearOrder V] (b : ℕ) where
  disk : PC V
  isBall : disk.IsCombinatorialBall 2
  order : Fin (b+3) → V
  injective : Function.Injective order
  boundary : ∀ f, f ∈ disk.pseudomanifoldBoundary 2 ↔
    f.Nonempty ∧ ∃ i, f ⊆ {order i,order (i+1)}

def OrderedDisk.Rel {b : ℕ} (A B : OrderedDisk V b) : Prop :=
  ∃ e : Equiv.Perm V, A.disk.map e = B.disk ∧ ∀ i, e (A.order i)=B.order i

instance orderedDiskSetoid (b : ℕ) : Setoid (OrderedDisk V b) where
  r := OrderedDisk.Rel
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro A; exact ⟨Equiv.refl _,by simp [PreAbstractSimplicialComplex.map_id],fun _ => rfl⟩
    · rintro A B ⟨e,he,hr⟩
      refine ⟨e.symm,?_,?_⟩
      · rw [← he,PreAbstractSimplicialComplex.map_map]
        have hc : (e.symm : V→V) ∘ e = id := by funext x; simp
        rw [hc,PreAbstractSimplicialComplex.map_id]
      · intro i; rw [← hr]; simp
    · rintro A B C ⟨e,he,hr⟩ ⟨g,hg,hs⟩
      refine ⟨e.trans g,?_,?_⟩
      · change A.disk.map (g ∘ e) = _
        rw [← PreAbstractSimplicialComplex.map_map,he,hg]
      · intro i; simp only [Equiv.trans_apply,hr,hs]

abbrev RootedDiskClass (V : Type) [LinearOrder V] (b : ℕ) := Quotient (orderedDiskSetoid (V:=V) b)

def OrderedDisk.data {b : ℕ} (D : OrderedDisk V b) : Set (Finset V) × (Fin (b+3) → V) :=
  (D.disk.faces,D.order)

omit [Finite V] in theorem orderedDisk_data_injective {b : ℕ} :
    Function.Injective (OrderedDisk.data : OrderedDisk V b → _) := by
  intro A B he
  have hd : A.disk=B.disk := PreAbstractSimplicialComplex.ext (congrArg Prod.fst he)
  have ho : A.order=B.order := congrArg Prod.snd he
  cases A
  cases B
  cases hd
  cases ho
  rfl

instance finiteOrderedDisk (b : ℕ) : Finite (OrderedDisk V b) :=
  Finite.of_injective _ orderedDisk_data_injective

instance finiteRootedDiskClass (b : ℕ) : Finite (RootedDiskClass V b) :=
  Finite.of_surjective (Quotient.mk (orderedDiskSetoid (V:=V) b)) fun q => ⟨q.out,Quotient.out_eq q⟩

noncomputable def OrderedDisk.interiorCount {b : ℕ} (D : OrderedDisk V b) : ℕ :=
  D.disk.vertices.ncard - (b+3)

omit [Finite V] in theorem orderedDisk_boundary_vertices {b : ℕ} (D : OrderedDisk V b) :
    (D.disk.pseudomanifoldBoundary 2).vertices = Set.range D.order := by
  ext v
  rw [mem_vertices,singleton_mem_of_cycle D.boundary,Set.mem_range]
  exact exists_congr (fun i => eq_comm)

omit [Finite V] in theorem orderedDisk_boundary_card {b : ℕ} (D : OrderedDisk V b) :
    (D.disk.pseudomanifoldBoundary 2).vertices.ncard = b+3 := by
  rw [orderedDisk_boundary_vertices]
  simpa using Set.ncard_range_of_injective D.injective

omit [Finite V] in
theorem orderedDisk_boundary_edge {b : ℕ} (D : OrderedDisk V b) (i : Fin (b+3)) :
    D.disk.IsBoundaryRidge 2 {D.order i,D.order (i+1)} := by
  have hcard : ({D.order i,D.order (i+1)} : Finset V).card=2 :=
    card_pair (fun h => fin_ne_add_one i (D.injective h))
  have hm := mem_of_cycle D.boundary i
  rw [mem_pseudomanifoldBoundary_iff] at hm
  obtain ⟨_,r,hr,hsub⟩ := hm
  have he := eq_of_subset_of_card_le hsub (by rw [hcard,(isRidge_iff.mp hr.1).2])
  exact he.symm ▸ hr

theorem disk_chart_aut_rigid {b : ℕ} (D : OrderedDisk V b) (e : Equiv.Perm V)
    (he : D.disk.map e = D.disk)
    (horder : ∀ i, e (D.order i)=D.order i) :
    ∀ v ∈ D.disk.vertices, e v=v := by
  have hmap : ∀ f∈D.disk, f.map e.toEmbedding ∈ D.disk := by
    intro f hf
    rw [← he,mem_map_iff]
    exact ⟨f,hf,by simp [Finset.map_eq_image]⟩
  refine disk_aut_rigid_boundary_edge D.isBall e hmap (orderedDisk_boundary_edge D 0) ?_
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact horder 0
  · exact horder (0+1)

omit [Finite V] in theorem disk_chart_count_eq {b : ℕ} {A B : OrderedDisk V b}
    (h : OrderedDisk.Rel A B) : A.interiorCount=B.interiorCount := by
  obtain ⟨e,he,_⟩ := h
  unfold OrderedDisk.interiorCount
  have hv := congrArg PreAbstractSimplicialComplex.vertices he
  rw [vertices_map_perm] at hv
  rw [← hv,Set.ncard_image_of_injective _ e.injective]

noncomputable def diskClassInterior {b : ℕ} (q : RootedDiskClass V b) : ℕ :=
  Quotient.lift OrderedDisk.interiorCount (fun _ _ h => disk_chart_count_eq h) q

/-- Any combinatorial disk has an actual finite ordered boundary cycle.
The absence of a prescribed root is intentional here, not an orientation
convention used in subsequent counts. -/
theorem exists_orderedDisk (D : PC V) (hD : D.IsCombinatorialBall 2) :
    ∃ (b : ℕ) (A : OrderedDisk V b), A.disk=D := by
  have hB : (D.pseudomanifoldBoundary 2).IsCombinatorialSphere 1 :=
    PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hD (by decide)
  have hc : IsCycleComplex (D.pseudomanifoldBoundary 2) :=
    isCycleComplex_iff.mpr ⟨Set.toFinite _,hB.isClosedWeakPseudomanifold,
      IsCombinatorialSphere.isConnectedComplex (by decide) hB⟩
  obtain ⟨b,c,hi,hb⟩ := hc
  exact ⟨b,⟨D,hD,c,hi,hb⟩,rfl⟩

#print axioms disk_chart_aut_rigid
#print axioms exists_orderedDisk
end RandomThresholds.PlanarEnumeration
