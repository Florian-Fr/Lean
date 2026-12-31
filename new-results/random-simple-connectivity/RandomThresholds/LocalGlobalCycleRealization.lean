import RandomThresholds.LocalGlobalRimGluing
import RandomThresholds.LocalGlobalCaps
import TopComb.Planar.SimplePolygon
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization

/-! Convert the verified graph-theoretic cycles to actual topological
Jordan curves in the coordinate realization of a simplicial disk. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb

/-- An actual injective cyclic ordering of the vertices and edges of a
simple graph cycle. -/
theorem cycle_word {V : Type*} [DecidableEq V] {C : Finset (Finset V)}
    {v : ↥(C.biUnion id)} (p : (edgeFamilyGraph C).Walk v v) (hp : p.IsCycle)
    (hC : walkLabels C p = C) :
    ∃ (b : ℕ) (word : Fin (b+3) → V), Function.Injective word ∧
      (univ.image fun i => ({word i,word (i+1)} : Finset V)) = C := by
  classical
  let b := p.length-3
  have hb : b+3 = p.length := by have := hp.isCircuit.three_le_length; omega
  let word : Fin (b+3) → V := fun i => (p.getVert i.val).val
  have hnext (i : Fin (b+3)) : p.getVert (i+1).val = p.getVert (i.val+1) := by
    rw [Fin.val_add_one]
    by_cases hlast : i = Fin.last (b+2)
    · have hi : i.val+1 = p.length := by rw [hlast,Fin.val_last]; omega
      rw [ite_eq_left hlast,hi,p.getVert_zero,p.getVert_length]
    · rw [ite_eq_right hlast]
  refine ⟨b,word,?_,?_⟩
  · intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by have := i.isLt; simp only [Set.mem_ofPred_eq]; omega)
      (by have := j.isLt; simp only [Set.mem_ofPred_eq]; omega) (Subtype.ext h)
  · rw [← hC]
    ext e
    rw [mem_image,walkLabels,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      refine ⟨s(p.getVert i.val,p.getVert (i.val+1)),List.mem_toFinset.mpr ?_,?_⟩
      · exact (p.mk_mem_edges_iff_exists).mpr ⟨i.val,by simpa [hb] using i.isLt,rfl⟩
      · rw [edgeLabel_pair]
        simp only [word,hnext]
    · rintro ⟨e,he,rfl⟩
      obtain ⟨a,c,rfl⟩ : ∃ a c : ↥(C.biUnion id), e = s(a,c) := Sym2.inductionOn e fun a c => ⟨a,c,rfl⟩
      obtain ⟨i,hi,heq⟩ := p.mk_mem_edges_iff_exists.mp (List.mem_toFinset.mp he)
      let j : Fin (b+3) := ⟨i,by simpa [hb] using hi⟩
      refine ⟨j,mem_univ _,?_⟩
      change {((p.getVert j.val).val),((p.getVert (j+1).val).val)} = edgeLabel C s(a,c)
      rw [hnext,← edgeLabel_pair]
      exact congrArg (edgeLabel C) heq

/-- The coordinate vertex of the standard realization, in a finite
normed function space. -/
def coordVertex {n : ℕ} (v : Fin n) : Fin n → ℝ := fun w => if w = v then 1 else 0

theorem coordVertex_injective (n : ℕ) : Function.Injective (coordVertex (n:=n)) := by
  intro v w he
  by_contra h
  have h' := congrFun he v
  simp [coordVertex,h] at h'

private theorem cyclePos_ne_next {b : ℕ} (i : Fin (b+3)) : i ≠ i+1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add_one] at hv
  by_cases hlast : i = Fin.last (b+2)
  · simp [hlast,Fin.val_last] at hv
  · simp [hlast] at hv

/-- Each coordinate edge is the segment of the two distinct standard unit
vectors. Distinct edges meet only at common endpoints. -/
theorem coordPolygon_simple {n b : ℕ} (word : Fin (b+3) → Fin n) (hinj : Function.Injective word) :
    Planar.IsSimplePolygon (coordVertex ∘ word) := by
  classical
  refine ⟨by omega,(coordVertex_injective n).comp hinj,?_⟩
  intro i j hne x hx
  have hi : word i ≠ word (i+1) := fun h => cyclePos_ne_next i (hinj h)
  have hj : word j ≠ word (j+1) := fun h => cyclePos_ne_next j (hinj h)
  have hpair : ({word i,word (i+1)} : Finset (Fin n)) ≠ {word j,word (j+1)} := by
    intro h
    have heq : ({i,i+1}:Finset (Fin (b+3))) = {j,j+1} := by
      apply image_injective hinj
      simpa using h
    exact hne (cycle_pair_inj heq)
  obtain ⟨t,ht,rfl⟩ := (by simpa [Planar.edge,segment_eq_image,Function.comp_apply] using hx.1 :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (1-t) • coordVertex (word i) + t • coordVertex (word (i+1)) = x)
  obtain ⟨r,hr,heq⟩ := (by simpa [Planar.edge,segment_eq_image,Function.comp_apply] using hx.2 :
    ∃ r ∈ Set.Icc (0:ℝ) 1, (1-r) • coordVertex (word j) + r • coordVertex (word (j+1)) =
      (1-t) • coordVertex (word i) + t • coordVertex (word (i+1)))
  have h_end_i : t = 0 ∨ t = 1 := by
    by_contra! ht'
    have hpos : 0 < t := lt_of_le_of_ne ht.1 ht'.1.symm
    have hlt : t < 1 := lt_of_le_of_ne ht.2 ht'.2
    have ha : word i ∈ ({word j,word (j+1)} : Finset (Fin n)) := by
      by_contra ha
      simp only [mem_insert,mem_singleton,not_or] at ha
      have h := congrFun heq (word i)
      simp [coordVertex,ha.1,ha.2,hi] at h
      linarith
    have hb : word (i+1) ∈ ({word j,word (j+1)} : Finset (Fin n)) := by
      by_contra hb
      simp only [mem_insert,mem_singleton,not_or] at hb
      have h := congrFun heq (word (i+1))
      simp [coordVertex,hb.1,hb.2,hi.symm] at h
      linarith
    exact hpair (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩)
      (by rw [card_pair hi,card_pair hj]))
  have h_end_j : r = 0 ∨ r = 1 := by
    by_contra! hr'
    have hpos : 0 < r := lt_of_le_of_ne hr.1 hr'.1.symm
    have hlt : r < 1 := lt_of_le_of_ne hr.2 hr'.2
    have ha : word j ∈ ({word i,word (i+1)} : Finset (Fin n)) := by
      by_contra ha
      simp only [mem_insert,mem_singleton,not_or] at ha
      have h := congrFun heq (word j)
      simp [coordVertex,ha.1,ha.2,hj] at h
      linarith
    have hb : word (j+1) ∈ ({word i,word (i+1)} : Finset (Fin n)) := by
      by_contra hb
      simp only [mem_insert,mem_singleton,not_or] at hb
      have h := congrFun heq (word (j+1))
      simp [coordVertex,hb.1,hb.2,hj.symm] at h
      linarith
    exact hpair (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩)
      (by rw [card_pair hi,card_pair hj])).symm
  refine ⟨?_,?_⟩
  · rcases h_end_i with rfl | rfl <;> simp [Function.comp_apply]
  · rw [← heq]
    rcases h_end_j with rfl | rfl <;> simp [Function.comp_apply]

/-- Pair supports are exactly coordinate segments in the realization. -/
theorem coord_segment_iff {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (x : K.Realization)
    {a c : Fin n} (hne : a ≠ c) :
    (fun v => x.val v) ∈ segment ℝ (coordVertex a) (coordVertex c) ↔ x.val.support ⊆ {a,c} := by
  classical
  rw [segment_eq_image]
  constructor
  · rintro ⟨t,ht,heq⟩
    intro v hv
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have h := congrFun heq v
    have hz : x.val v = 0 := by simpa [coordVertex,hn.1,hn.2] using h.symm
    exact (Finsupp.mem_support_iff.mp hv) hz
  · intro hs
    have hsum := AbstractSimplicialComplex.Realization.sum_eq_one K x
    rw [x.val.sum_of_support_subset hs (fun _ r => r) (by simp),sum_pair hne] at hsum
    refine ⟨x.val c,⟨AbstractSimplicialComplex.Realization.nonneg K x c,by linarith [AbstractSimplicialComplex.Realization.nonneg K x a]⟩,?_⟩
    funext v
    by_cases hv : v = a
    · subst v
      simp [coordVertex,hne]
      linarith
    · by_cases hv' : v = c
      · subst v; simp [coordVertex,hv]
      · have hz : x.val v = 0 := Finsupp.notMem_support_iff.mp (fun h => by simpa [hv,hv'] using hs h)
        simp [coordVertex,hv,hv',hz]

/-- The coordinate segment of an actual edge is fully represented in the
simplicial realization. -/
theorem exists_coord_segment_point {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) {a c : Fin n}
    (hface : ({a,c}:Finset (Fin n)) ∈ K) {y : Fin n → ℝ}
    (hy : y ∈ segment ℝ (coordVertex a) (coordVertex c)) :
    ∃ x : K.Realization, (fun v => x.val v) = y := by
  rw [segment_eq_image] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  let z := (1-t) • (Finsupp.single a (1:ℝ)) + t • Finsupp.single c (1:ℝ)
  have ha : Finsupp.single a (1:ℝ) ∈ convexHull ℝ ((fun v : Fin n => Finsupp.single v (1:ℝ)) '' ({a,c}:Finset (Fin n))) :=
    subset_convexHull ℝ _ ⟨a,by simp,rfl⟩
  have hc : Finsupp.single c (1:ℝ) ∈ convexHull ℝ ((fun v : Fin n => Finsupp.single v (1:ℝ)) '' ({a,c}:Finset (Fin n))) :=
    subset_convexHull ℝ _ ⟨c,by simp,rfl⟩
  have hz := (convex_convexHull ℝ _) ha hc (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
  refine ⟨⟨z,AbstractSimplicialComplex.mem_realization_iff.mpr ⟨{a,c},hface,?_⟩⟩,?_⟩
  · simpa only [coe_image] using hz
  · funext v
    change z v = _
    simp [z,Finsupp.single_apply,coordVertex,eq_comm]
    split <;> ring

/-- The actual carrier of the polygonal cycle in the domain's
realization. -/
def cycleCarrier {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (C : Finset (Finset (Fin n))) : Set K.Realization :=
  {x | ∃ e ∈ C, x.val.support ⊆ e}

/-- The coordinate image of the carrier is the explicit simple polygon. -/
theorem cycleCarrier_coordinate_image {n b : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (word : Fin (b+3) → Fin n) (hinj : Function.Injective word)
    (hfaces : ∀ i, ({word i,word (i+1)}:Finset (Fin n)) ∈ K) :
    (fun x : K.Realization => fun v => x.val v) '' cycleCarrier K (univ.image fun i => ({word i,word (i+1)}:Finset (Fin n))) =
      Planar.polygon (coordVertex ∘ word) := by
  classical
  ext y
  constructor
  · rintro ⟨x,⟨e,he,hsub⟩,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact Planar.mem_polygon.mpr ⟨i,(coord_segment_iff K x (fun h => cyclePos_ne_next i (hinj h))).mpr hsub⟩
  · intro hy
    obtain ⟨i,hi⟩ := Planar.mem_polygon.mp hy
    obtain ⟨x,hx⟩ := exists_coord_segment_point K (hfaces i) hi
    refine ⟨x,⟨{word i,word (i+1)},mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩,hx⟩
    apply (coord_segment_iff K x (fun h => cyclePos_ne_next i (hinj h))).mp
    rw [hx]
    exact hi

/-- The actual cycle carrier is homeomorphic to a circle. -/
theorem cycleCarrier_homeo_circle {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    {C : Finset (Finset (Fin n))} (hfaces : ∀ e ∈ C, e ∈ K)
    {v : ↥(C.biUnion id)} (p : (edgeFamilyGraph C).Walk v v) (hp : p.IsCycle) (hC : walkLabels C p = C) :
    Nonempty (↥(cycleCarrier K C) ≃ₜ Circle) := by
  classical
  obtain ⟨b,word,hinj,heq⟩ := cycle_word p hp hC
  have hF : ∀ i, ({word i,word (i+1)}:Finset (Fin n)) ∈ K := fun i =>
    hfaces _ (heq ▸ mem_image_of_mem _ (mem_univ i))
  have hImg := cycleCarrier_coordinate_image K word hinj hF
  rw [heq] at hImg
  let f : ↥(cycleCarrier K C) → (Fin n → ℝ) := fun x v => x.val.val v
  have hemb : Topology.IsEmbedding f := (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = Planar.polygon (coordVertex ∘ word) := by
    rw [← hImg]
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,h,h'⟩ => ⟨⟨x,h⟩,h'⟩⟩
  obtain ⟨e⟩ := (coordPolygon_simple word hinj).isOArc
  exact ⟨hemb.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans e.symm)⟩

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

/-- Embed the actual disk realization into the complex plane via its
provided disk homeomorphism. -/
noncomputable def planeEmbedding (x : D.complex.Realization) : ℂ :=
  Complex.equivRealProdCLM.symm ((Classical.choice D.diskHomeo) x).val

theorem planeEmbedding_embedding : Topology.IsEmbedding D.planeEmbedding :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal.comp (Classical.choice D.diskHomeo).isEmbedding)

/-- The embedded edge-cycle carrier in the plane is a genuine Jordan
curve; the unrestricted cached Schoenflies theorem applies. -/
theorem plane_cycle_isJordan {C : Finset (Finset (Fin D.n))} (hC : C ⊆ D.incidence.edges)
    {v : ↥(C.biUnion id)} (p : (edgeFamilyGraph C).Walk v v) (hp : p.IsCycle)
    (hEq : walkLabels C p = C) : TauCeti.IsJordanCurve (D.planeEmbedding '' cycleCarrier D.complex C) := by
  obtain ⟨e⟩ := cycleCarrier_homeo_circle D.complex (fun e he => ((mem_sizeFaces _ _).mp (hC he)).1) p hp hEq
  let f : ↥(cycleCarrier D.complex C) → ℂ := fun x => D.planeEmbedding x.val
  have hEmb : Topology.IsEmbedding f := D.planeEmbedding_embedding.comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = D.planeEmbedding '' cycleCarrier D.complex C := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => ⟨y.val,y.property,hy⟩,fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
  exact ⟨((hEmb.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm).trans e⟩

end DiskDomain
end RandomThresholds.LocalGlobal
