import RandomThresholds.LocalGlobalDiskHomology

/-! Identify mod-two simplicial chains (as finitely supported functions)
with actual finite face families and their degree-one boundaries. This
connects the contractible disk's homology with the local-global incidence
model. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb Finsupp

variable {α : Type*} [LinearOrder α]

/-- Characteristic mod-two chain of a finite family of simplices. -/
noncomputable def faceIndicator (S : Finset (Finset α)) : Finset α →₀ ZMod 2 :=
  ∑ s ∈ S, Finsupp.single s 1

@[simp] theorem faceIndicator_apply (S : Finset (Finset α)) (t : Finset α) :
    faceIndicator S t = if t ∈ S then 1 else 0 := by
  classical
  simp [faceIndicator,Finsupp.finsetSum_apply,Finsupp.single_apply,eq_comm]

@[simp] theorem faceIndicator_support (S : Finset (Finset α)) : (faceIndicator S).support = S := by
  classical
  ext t
  rw [Finsupp.mem_support_iff,faceIndicator_apply]
  split <;> simp_all

/-- Over Z/2 every chain is exactly the characteristic chain of its support. -/
theorem faceIndicator_of_support (z : Finset α →₀ ZMod 2) : faceIndicator z.support = z := by
  ext t
  have hAll : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hAll (z t) with h | h <;> simp [faceIndicator_apply,Finsupp.mem_support_iff,h]

/-- Mod-two incidence coefficient of a face boundary. -/
theorem bdFace_mod2 (s t : Finset α) : SetChain.bdFace (ZMod 2) s t =
    if t ⊆ s ∧ t.card+1 = s.card then 1 else 0 := by
  classical
  have hsgn (v : α) : SetChain.sgn (ZMod 2) s v = 1 := by
    unfold SetChain.sgn
    rw [show (-1 : ZMod 2) = 1 by decide,one_pow]
  rw [SetChain.bdFace_apply]
  simp only [hsgn]
  rw [sum_boole]
  by_cases h : t ⊆ s ∧ t.card+1 = s.card
  · rw [ite_eq_left h]
    obtain ⟨v,hv⟩ : (s \ t).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset h.1]; omega)
    obtain ⟨hvS,hvT⟩ := mem_sdiff.mp hv
    have he : s.erase v = t := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_erase.mpr ⟨fun he => hvT (he ▸ hx),h.1 hx⟩
      · rw [card_erase_of_mem hvS]; omega
    have heq : s.filter (fun w => s.erase w = t) = {v} := by
      ext w
      simp only [mem_filter,mem_singleton]
      exact ⟨fun h => (erase_inj s hvS).mp (he.trans h.2.symm) |>.symm,fun h => h.symm ▸ ⟨hvS,he⟩⟩
    rw [heq,card_singleton]
    rfl
  · rw [ite_eq_right h]
    have heq : s.filter (fun w => s.erase w = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvs,rfl⟩ := mem_filter.mp hv
      exact h ⟨erase_subset _ _,by rw [card_erase_of_mem hvs]; have := card_pos.mpr ⟨v,hvs⟩; omega⟩
    simp [heq]

/-- Boundary coefficient equals coface-count parity. -/
theorem bd_faceIndicator_apply (S : Finset (Finset α)) (t : Finset α) :
    SetChain.bd (ZMod 2) (faceIndicator S) t =
      ((S.filter fun s => t ⊆ s ∧ t.card+1 = s.card).card : ZMod 2) := by
  classical
  rw [faceIndicator,map_sum,Finsupp.finsetSum_apply]
  simp_rw [SetChain.bd_single_one,bdFace_mod2]
  rw [sum_boole]

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

theorem faceIndicator_supp {k : ℕ} (S : Finset (Finset (Fin D.n))) (hS : S ⊆ sizeFaces D.complex k) :
    SetChain.supp (ZMod 2) (SetChain.cxFaces D.complex) k (faceIndicator S) := by
  rw [SetChain.supp_iff]
  intro s hs
  have hm : s ∈ S := by rw [← faceIndicator_support S]; exact Finsupp.mem_support_iff.mpr hs
  obtain ⟨hK,hcard⟩ := (mem_sizeFaces _ _).mp (hS hm)
  exact ⟨Or.inr hK,hcard⟩

/-- A chain on the disk supported on four-vertex faces must be zero. -/
theorem no_four_chain {z : Finset (Fin D.n) →₀ ZMod 2}
    (hz : SetChain.supp (ZMod 2) (SetChain.cxFaces D.complex) 4 z) : z = 0 := by
  ext s
  by_contra h
  have hs := ((SetChain.supp_iff (ZMod 2)).mp hz) s (by simpa using h)
  rcases hs.1 with he | hK
  · simp [he] at hs
  · exact (by have := D.dimension_two s hK; omega : False)

/-- The actual disk has no nonzero simplicial two-cycle. -/
theorem two_cycle_zero {z : Finset (Fin D.n) →₀ ZMod 2}
    (hz : SetChain.supp (ZMod 2) (SetChain.cxFaces D.complex) 3 z)
    (hbd : SetChain.bd (ZMod 2) z = 0) : z = 0 := by
  obtain ⟨y,hy,hEq⟩ := D.disk_hZero 1 z hz hbd
  rw [D.no_four_chain hy,map_zero] at hEq
  exact hEq.symm

/-- The characteristic 2-chain boundary is the characteristic chain of the
actual edge boundary, since each edge has at most two cofaces. -/
theorem bd_triangles_eq_indicator {S : Finset (Finset (Fin D.n))} (hS : S ⊆ sizeFaces D.complex 3) :
    SetChain.bd (ZMod 2) (faceIndicator S) = faceIndicator (D.incidence.boundary S) := by
  classical
  ext t
  rw [bd_faceIndicator_apply,faceIndicator_apply]
  by_cases ht : t ∈ D.incidence.edges
  · have htcard := (mem_sizeFaces _ _).mp ht |>.2
    have heq : S.filter (fun f => t ⊆ f ∧ t.card+1 = f.card) = S.filter (fun f => t ∈ f.powersetCard 2) := by
      ext f
      simp only [mem_filter,mem_powersetCard,htcard]
      constructor
      · rintro ⟨hf,hs,_⟩; exact ⟨hf,hs,trivial⟩
      · rintro ⟨hf,hs,_⟩; exact ⟨hf,hs,((mem_sizeFaces _ _).mp (hS hf)).2.symm⟩
    rw [heq]
    change (D.incidence.degree S t : ZMod 2) = if t ∈ D.incidence.boundary S then 1 else 0
    have hle := D.incidence.degree_le_two_of_subset hS ht
    have hm : t ∈ D.incidence.boundary S ↔ D.incidence.degree S t = 1 := by simp [TriangleIncidence.boundary,ht]
    rcases (show D.incidence.degree S t = 0 ∨ D.incidence.degree S t = 1 ∨ D.incidence.degree S t = 2 by omega) with h | h | h <;>
      simp only [h,hm] <;> decide
  · have heq : S.filter (fun f => t ⊆ f ∧ t.card+1 = f.card) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hf,hs,hcard⟩ := mem_filter.mp hf
      have hfK := (mem_sizeFaces _ _).mp (hS hf)
      have htcard : t.card = 2 := by omega
      exact ht ((mem_sizeFaces _ _).mpr ⟨(D.complex.isRelLowerSet_faces hfK.1).2 hs (card_pos.mp (by omega)),htcard⟩)
    have hn : t ∉ D.incidence.boundary S := fun h => ht (mem_filter.mp h).1
    simp [heq,hn]

/-- No nonempty family of triangles in the disk has empty boundary. -/
theorem boundary_empty_implies_empty {S : Finset (Finset (Fin D.n))} (hS : S ⊆ D.incidence.faces)
    (hbd : D.incidence.boundary S = ∅) : S = ∅ := by
  have hz := D.faceIndicator_supp S hS
  have h := D.two_cycle_zero hz (by rw [D.bd_triangles_eq_indicator hS,hbd,faceIndicator,sum_empty])
  rw [← faceIndicator_support S,h,Finsupp.support_zero]

/-- Two triangle families with the same boundary are equal, using actual
homology vanishing of the disk. -/
theorem boundary_injective {S U : Finset (Finset (Fin D.n))}
    (hS : S ⊆ D.incidence.faces) (hU : U ⊆ D.incidence.faces)
    (hEq : D.incidence.boundary S = D.incidence.boundary U) : S = U := by
  have hz : SetChain.supp (ZMod 2) (SetChain.cxFaces D.complex) 3 (faceIndicator S - faceIndicator U) :=
    Submodule.sub_mem _ (D.faceIndicator_supp S hS) (D.faceIndicator_supp U hU)
  have h := D.two_cycle_zero hz (by rw [map_sub,D.bd_triangles_eq_indicator hS,D.bd_triangles_eq_indicator hU,hEq,sub_self])
  have h' := sub_eq_zero.mp h
  rw [← faceIndicator_support S,h',faceIndicator_support U]

/-- An even edge family gives a closed simplicial one-chain. -/
theorem bd_even_edges_zero {C : Finset (Finset (Fin D.n))} (hC : C ⊆ D.incidence.edges)
    (hEven : EvenEdges id C) : SetChain.bd (ZMod 2) (faceIndicator C) = 0 := by
  classical
  ext t
  rw [bd_faceIndicator_apply,Finsupp.zero_apply]
  by_cases ht : t.card = 1
  · obtain ⟨v,rfl⟩ := card_eq_one.mp ht
    have heq : C.filter (fun s => ({v}:Finset (Fin D.n)) ⊆ s ∧ ({v}:Finset (Fin D.n)).card+1 = s.card) =
        C.filter (fun s => v ∈ s) := by
      ext s
      simp only [mem_filter,singleton_subset_iff,card_singleton]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,((mem_sizeFaces _ _).mp (hC h.1)).2.symm⟩⟩
    rw [heq]
    have h := hEven v
    unfold parity at h
    rwa [sum_boole] at h
  · have heq : C.filter (fun s => t ⊆ s ∧ t.card+1 = s.card) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs,_,hc⟩ := mem_filter.mp hs
      have hcard := (mem_sizeFaces _ _).mp (hC hs) |>.2
      exact ht (by omega)
    simp [heq]

/-- Every even edge family is the boundary of a triangle family in a
contractible disk. This is actual H_1=0, not a presumed filling property. -/
theorem even_edges_fill {C : Finset (Finset (Fin D.n))} (hC : C ⊆ D.incidence.edges)
    (hEven : EvenEdges id C) : ∃ S ⊆ D.incidence.faces, D.incidence.boundary S = C := by
  classical
  obtain ⟨z,hz,hbd⟩ := D.disk_hZero 0 (faceIndicator C) (D.faceIndicator_supp C hC) (D.bd_even_edges_zero hC hEven)
  let S := z.support
  have hs : S ⊆ D.incidence.faces := by
    intro s hs
    obtain ⟨hS,hcard⟩ := (SetChain.supp_iff (ZMod 2)).mp hz s (Finsupp.mem_support_iff.mp hs)
    rcases hS with h | h
    · simp [h] at hcard
    · exact (mem_sizeFaces _ _).mpr ⟨h,hcard⟩
  have hSame : z = faceIndicator S := (faceIndicator_of_support z).symm
  rw [hSame,D.bd_triangles_eq_indicator hs] at hbd
  refine ⟨S,hs,?_⟩
  rw [← faceIndicator_support (D.incidence.boundary S),hbd,faceIndicator_support C]

end DiskDomain
end RandomThresholds.LocalGlobal
