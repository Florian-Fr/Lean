module

public import TopologicalFLM.OrbitStarCohomology

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Rounding
open TopComb

open Set Topology Height
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

omit [LinearOrder V] in
theorem exists_max_coordinate (x : K.Realization) :
    ∃ v ∈ x.val.support, ∀ w, x.val w ≤ x.val v := by
  classical
  obtain ⟨v,hv,hm⟩ := x.val.support.exists_max_image x.val (K.isRelLowerSet_faces.prop_of_mem (K.support_mem x))
  refine ⟨v,hv,fun w => ?_⟩
  by_cases hw : w ∈ x.val.support
  · exact hm w hw
  · rw [Finsupp.notMem_support_iff.mp hw]
    exact (AbstractSimplicialComplex.Realization.pos_of_mem_support K x hv).le

omit [LinearOrder V] in
def maxVertex (x : K.Realization) : V := (exists_max_coordinate x).choose

omit [LinearOrder V] in
theorem maxVertex_spec (x : K.Realization) :
    maxVertex x ∈ x.val.support ∧ ∀ w, x.val w ≤ x.val (maxVertex x) := (exists_max_coordinate x).choose_spec

/-- An equivariant choice of a vertex of maximal barycentric weight. -/
def rounded (x : K.Realization) : V :=
  if sheetLabelValue t x = 0 then maxVertex x else t.s (maxVertex (t.map x))

theorem rounded_flip (x : K.Realization) : rounded t (t.map x) = t.s (rounded t x) := by
  simp only [rounded,sheetLabel_flip,t.map_involutive x]
  rcases (show ∀ b : F, b = 0 ∨ b = 1 by decide) (sheetLabelValue t x) with h | h <;>
    simp [h,t.ss (maxVertex (t.map x)),show (1:F)+1=0 by decide]

theorem map_coordinate (x : K.Realization) (v : V) : (t.map x).val v = x.val (t.s v) :=
  congrFun (t.coord x) v

theorem rounded_spec (x : K.Realization) :
    rounded t x ∈ x.val.support ∧ ∀ w, x.val w ≤ x.val (rounded t x) := by
  unfold rounded
  split
  · exact maxVertex_spec x
  · refine ⟨(FaceStars.support_flip t x _).1 (maxVertex_spec (t.map x)).1,fun w => ?_⟩
    simpa only [map_coordinate,t.ss w] using (maxVertex_spec (t.map x)).2 (t.s w)

def region (x : K.Realization) : Set K.Realization :=
  Stars.star K (rounded t x) ∩ ⋂ v : {v : V // v ∉ x.val.support}, {y | y.val v.val < y.val (rounded t x)}

theorem region_open [Finite V] (x : K.Realization) : IsOpen (region t x) := by
  apply (Stars.open_star K _).inter
  apply isOpen_iInter_of_finite
  exact fun v => isOpen_lt ((continuous_apply v.val).comp K.continuous_realization_coe)
    ((continuous_apply _).comp K.continuous_realization_coe)

theorem region_self (x : K.Realization) : x ∈ region t x := by
  have pos := AbstractSimplicialComplex.Realization.pos_of_mem_support K x (rounded_spec t x).1
  exact ⟨pos,mem_iInter.mpr fun v => by
    change x.val v.val < _
    rw [Finsupp.notMem_support_iff.mp v.property]
    exact pos⟩

theorem rounded_mem {x y : K.Realization} (hy : y ∈ region t x) : rounded t y ∈ x.val.support := by
  by_contra hn
  exact (not_lt_of_ge ((rounded_spec t y).2 (rounded t x))) (mem_iInter.mp hy.2 ⟨rounded t y,hn⟩)

def regionMap (x : K.Realization) (y : region t x) := OrbitCover.projection t.map y.val

def chart (x : K.Realization) : Set (QuotientSpace t) := range (regionMap t x)

theorem embedding [Finite V] (x : K.Realization) : IsOpenEmbedding (regionMap t x) := by
  let := OrbitCover.signs t.map t.map_involutive
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(OrbitCover.projection _).continuous.comp continuous_subtype_val,?_,
    t.principal_cover.isCoveringMap.isOpenMap.domRestrict (region_open t x)⟩
  intro y z eq
  rcases (OrbitCover.same_fiber _ t.map_involutive).1 eq with e | e
  · exact Subtype.ext e
  let v := rounded t x
  have hy : v ∈ y.val.val.support := Finsupp.mem_support_iff.mpr (show 0 < y.val.val v from y.property.1).ne'
  have hz : v ∈ z.val.val.support := Finsupp.mem_support_iff.mpr (show 0 < z.val.val v from z.property.1).ne'
  rw [e] at hy
  exact (t.noPair _ (K.support_mem z.val) v hz ((FaceStars.support_flip t z.val v).1 hy)).elim

theorem chart_open [Finite V] (x : K.Realization) : IsOpen (chart t x) := (embedding t x).isOpen_range

theorem chart_cover : (⋃ x, chart t x) = univ := by
  apply eq_univ_of_forall
  intro b
  induction b using Quot.ind with | _ x => exact mem_iUnion.mpr ⟨x,⟨x,region_self t x⟩,rfl⟩

end TopologicalFLM.Algorithms.Sheets.Rounding
