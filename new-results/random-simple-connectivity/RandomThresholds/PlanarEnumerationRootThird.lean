import RandomThresholds.PlanarEnumerationTwoChordRecognition
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem root_third_exists_unique {m : ℕ} (K : OrderedDisk V m) :
    ∃! z : V, z≠K.order 0 ∧ z≠K.order 1 ∧ ({K.order 0,K.order 1,z}:Finset V)∈K.disk := by
  let x := K.order 0
  let y := K.order 1
  have hxy : x≠y := fun h => fin_ne_add_one (0:Fin (m+3)) (K.injective h)
  obtain ⟨F,hF,huniq⟩ := (boundary_iff_unique_incident (card_pair hxy)).mp (orderedDisk_boundary_edge K 0)
  obtain ⟨hf,hsub,hc⟩ := mem_incidentFacets_iff.mp hF
  have hd : (F \ {x,y}).card=1 := by
    rw [card_sdiff_of_subset hsub,card_pair hxy]
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hd
  have hzF : z∈F := mem_sdiff.mp (hz.symm ▸ mem_singleton_self z) |>.1
  have hzN : z∉({x,y}:Finset V) := mem_sdiff.mp (hz.symm ▸ mem_singleton_self z) |>.2
  have hzx : z≠x := fun hh => hzN (by simp [hh])
  have hzy : z≠y := fun hh => hzN (by simp [hh])
  have hEq : ({x,y,z}:Finset V)=F := by
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hzF
    · rw [hc]
      simp [hxy,hzx.symm,hzy.symm]
  refine ⟨z,⟨hzx,hzy,hEq.symm ▸ hf⟩,?_⟩
  rintro w ⟨hwx,hwy,hw⟩
  change w≠x at hwx
  change w≠y at hwy
  have hWI : ({x,y,w}:Finset V)∈K.disk.incidentFacets 2 {x,y} :=
    mem_incidentFacets_iff.mpr ⟨hw,by simp [insert_subset],by simp [hxy,hwx.symm,hwy.symm]⟩
  have hh := huniq _ hWI
  have hm : w∈({x,y,z}:Finset V) := hEq.symm ▸ hh ▸ (by simp)
  simp only [mem_insert,mem_singleton] at hm
  exact (hm.resolve_left hwx).resolve_left hwy

noncomputable def rootThird {m : ℕ} (K : OrderedDisk V m) : V :=
  Classical.choose (root_third_exists_unique K)

omit [Finite V] in theorem rootThird_spec {m : ℕ} (K : OrderedDisk V m) :
    rootThird K≠K.order 0 ∧ rootThird K≠K.order 1 ∧
      ({K.order 0,K.order 1,rootThird K}:Finset V)∈K.disk :=
  (Classical.choose_spec (root_third_exists_unique K)).1

omit [Finite V] in theorem rootThird_unique {m : ℕ} (K : OrderedDisk V m) {z : V}
    (h0 : z≠K.order 0) (h1 : z≠K.order 1) (hf : ({K.order 0,K.order 1,z}:Finset V)∈K.disk) :
    rootThird K=z :=
  ((Classical.choose_spec (root_third_exists_unique K)).2 z ⟨h0,h1,hf⟩).symm

omit [Finite V] in theorem rootThird_relabel {m : ℕ} (K : OrderedDisk V m) (p : Equiv.Perm V) :
    rootThird (K.relabel p)=p (rootThird K) := by
  apply rootThird_unique
  · exact fun h => (rootThird_spec K).1 (p.injective h)
  · exact fun h => (rootThird_spec K).2.1 (p.injective h)
  · apply mem_map_iff.mpr
    exact ⟨_,(rootThird_spec K).2.2,by simp; rfl⟩

/-- Boundary index of the root triangle's third vertex, or none if
the third vertex is interior. -/
noncomputable def rootPosition {m : ℕ} (K : OrderedDisk V m) : Option (Fin (m+3)) :=
  if h : ∃ i, K.order i=rootThird K then some (Classical.choose h) else none

omit [Finite V] in theorem rootPosition_some {m : ℕ} (K : OrderedDisk V m) (i : Fin (m+3)) :
    rootPosition K=some i ↔ K.order i=rootThird K := by
  classical
  unfold rootPosition
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun he => he ▸ Classical.choose_spec h,
      fun he => K.injective ((Classical.choose_spec h).trans he.symm)⟩
  · simp only [false_iff]
    exact fun he => h ⟨i,he⟩

omit [Finite V] in theorem rootPosition_none {m : ℕ} (K : OrderedDisk V m) :
    rootPosition K=none ↔ rootThird K∉(K.disk.pseudomanifoldBoundary 2).vertices := by
  classical
  unfold rootPosition
  have hb : rootThird K∈(K.disk.pseudomanifoldBoundary 2).vertices ↔ ∃ i,K.order i=rootThird K := by
    change ({rootThird K}:Finset V)∈K.disk.pseudomanifoldBoundary 2 ↔ _
    rw [K.boundary]
    constructor
    · rintro ⟨_,i,hi⟩
      have hm := hi (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with h|h
      · exact ⟨i,h.symm⟩
      · exact ⟨i+1,h.symm⟩
    · rintro ⟨i,hi⟩
      exact ⟨by simp,i,by simp [hi]⟩
  rw [hb]
  split_ifs <;> simp_all

omit [Finite V] in theorem rootPosition_relabel {m : ℕ} (K : OrderedDisk V m) (p : Equiv.Perm V) :
    rootPosition (K.relabel p)=rootPosition K := by
  cases h : rootPosition K with
  | none =>
    cases h' : rootPosition (K.relabel p) with
    | none => rfl
    | some j =>
      have hh := (rootPosition_some _ _).mp h'
      rw [rootThird_relabel] at hh
      have hEq := (rootPosition_some K j).mpr (p.injective hh)
      rw [h] at hEq; contradiction
  | some i =>
    apply (rootPosition_some _ _).mpr
    rw [rootThird_relabel]
    exact congrArg p ((rootPosition_some _ _).mp h)

noncomputable def diskClassPosition {m : ℕ} (q : RootedDiskClass V m) : Option (Fin (m+3)) :=
  Quotient.lift rootPosition (by
    intro a b hab
    obtain ⟨p,hD,hO⟩ := hab
    rw [← OrderedDisk.rel_extensional p hD hO,rootPosition_relabel]) q

#print axioms root_third_exists_unique
#print axioms diskClassPosition
end RandomThresholds.PlanarEnumeration
