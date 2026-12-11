module

public import TopologicalFLM.QuotientFaceStars
public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.FaceStars
open TopComb

open Set Topology CategoryTheory CategoryTheory.Limits TauCeti Height
open FaceOrder (rank)
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

/-- The components are indexed by actual face orbits over a prescribed set of vertex orbits. -/
def Keys (T : Finset V) := { k : Key V // ∃ a ∈ K, a.image (rank t.s) = T.image (rank t.s) ∧ key t.s a = k }

def face {T : Finset V} (i : Keys t T) : Finset V := i.property.choose

theorem face_spec {T : Finset V} (i : Keys t T) :
    face t i ∈ K ∧ (face t i).image (rank t.s) = T.image (rank t.s) ∧ key t.s (face t i) = i.val :=
  i.property.choose_spec

def piece {T : Finset V} (i : Keys t T) := projected t (face t i)

abbrev overlap (T : Finset V) := ⋂ v ∈ T, projected t {v}

theorem piece_eq {T a : Finset V} (i : Keys t T) (he : key t.s a = i.val) : piece t i = projected t a := by
  have h := (face_spec t i).2.2.trans he.symm
  rcases (key_eq _ t.ss).1 h with e | e
  · exact congrArg (projected t) e
  · exact (congrArg (projected t) e).trans (projected_flip t a)

theorem union_pieces (T : Finset V) (hn : T.Nonempty) : (⋃ i : Keys t T, piece t i) = overlap t T := by
  rw [overlap,intersection t T hn]
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨face t i,⟨(face_spec t i).1,(face_spec t i).2.1⟩,hi⟩
  · rintro ⟨a,⟨ha,e⟩,hq⟩
    let i : Keys t T := ⟨key t.s a,a,ha,e,rfl⟩
    exact ⟨i,(piece_eq t i (a := a) rfl).symm ▸ hq⟩

theorem disjoint_pieces (T : Finset V) : Pairwise (Function.onFun Disjoint (piece t (T := T))) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro q hi hj
  have e := key_eq_of_intersects t ((face_spec t i).2.1.trans (face_spec t j).2.1.symm)
    (show (projected t (face t i) ∩ projected t (face t j)).Nonempty from ⟨q,hi,hj⟩)
  exact ne (Subtype.ext ((face_spec t i).2.2.symm.trans (e.trans (face_spec t j).2.2)))

/-- The full vertex-star intersection is homeomorphic to the topological sum over its face orbits. -/
def decomposition (T : Finset V) (hn : T.Nonempty) :
    (Σ i : Keys t T, piece t i) ≃ₜ overlap t T := by
  let P := piece t (T := T)
  let e := Equiv.ofBijective (Set.sigmaToiUnion P) (Set.sigmaToiUnion_bijective P (disjoint_pieces t T))
  have hc : Continuous e := continuous_sigma fun _ => continuous_subtype_val.subtype_mk _
  have ho : IsOpenMap e := isOpenMap_sigma.mpr fun i =>
    (open_projected t (face t i)).isOpenMap_subtype_val.codRestrict _
  exact (e.toHomeomorphOfContinuousOpen hc ho).trans (Homeomorph.setCongr (union_pieces t T hn))

/-- All positive-degree mod-two singular cohomology of a nonempty family of vertex stars vanishes
on its intersection, even when several face orbits have the same projected vertices. -/
theorem cohomology_vanishes [Finite V] (T : Finset V) (hn : T.Nonempty) (n : ℕ) (pos : n ≠ 0) :
    IsZero (H (overlap t T) n) := by
  let X (i : Keys t T) := TopCat.of (piece t i)
  have zero (i : Keys t T) : IsZero ((X i).singularCohomology R F R n) := by
    let : ContractibleSpace (piece t i) := contractible t (face t i) (face_spec t i).1
    exact isZero_singularCohomology_of_contractibleSpace R F R (TopCat.of (piece t i)) pos
  have sumZero : IsZero ((TopCat.of (Σ i, X i)).singularCohomology R F R n) := by
    rw [IsZero.iff_id_eq_zero]
    apply (isLimitFanSingularCohomology X (ModuleCat.{0} F) R F R n).hom_ext
    intro ⟨i⟩
    exact (zero i).eq_of_tgt _ _
  let e := TopCat.isoOfHomeo (X := TopCat.of (Σ i, X i)) (Y := TopCat.of (overlap t T)) (decomposition t T hn)
  exact sumZero.of_iso ((singularCohomologyFunctor R F R n).mapIso e.op)

/-- The positive rows of the ordered Čech chain comparison also vanish in mod-two homology. -/
theorem homology_vanishes [Finite V] (T : Finset V) (hn : T.Nonempty) (n : ℕ) (pos : n ≠ 0) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} F) n).obj R).obj (TopCat.of (overlap t T))) := by
  let X (i : Keys t T) := TopCat.of (piece t i)
  let Hn := (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} F) n).obj R
  have zero (i : Keys t T) : IsZero (Hn.obj (X i)) := by
    let : ContractibleSpace (piece t i) := contractible t (face t i) (face_spec t i).1
    exact isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of (piece t i)) pos
  have sumZero : IsZero (Hn.obj (TopCat.of (Σ i, X i))) := by
    rw [IsZero.iff_id_eq_zero]
    apply (isColimitCofanSingularHomology X (ModuleCat.{0} F) R n).hom_ext
    intro ⟨i⟩
    exact (zero i).eq_of_src _ _
  let e := TopCat.isoOfHomeo (X := TopCat.of (Σ i, X i)) (Y := TopCat.of (overlap t T)) (decomposition t T hn)
  exact sumZero.of_iso (Hn.mapIso e).symm

def sample [Finite V] {T : Finset V} (i : Keys t T) : piece t i := by
  let : ContractibleSpace (piece t i) := contractible t (face t i) (face_spec t i).1
  exact Classical.choice inferInstance

/-- Evaluate a degree-zero singular cohomology class on the chosen point of each face orbit. -/
def evaluate [Finite V] (T : Finset V) (hn : T.Nonempty) : H (overlap t T) 0 →ₗ[F] (Keys t T → F) :=
  LinearMap.pi fun i => singularCohomologyZeroEval (X := TopCat.of (overlap t T))
    (decomposition t T hn ⟨i,sample t i⟩)

theorem evaluate_at [Finite V] {T : Finset V} (hn : T.Nonempty) (i : Keys t T) (x : piece t i)
    (u : H (overlap t T) 0) :
    singularCohomologyZeroEval (X := TopCat.of (overlap t T)) (decomposition t T hn ⟨i,x⟩) u =
      evaluate t T hn u i := by
  let : ContractibleSpace (piece t i) := contractible t (face t i) (face_spec t i).1
  apply singularCohomologyZeroEval_eq_of_joined
  exact (PathConnectedSpace.joined x (sample t i)).map ((decomposition t T hn).continuous.comp continuous_sigmaMk)

/-- The surviving Čech coefficient group is exactly the functions on face orbits. -/
theorem evaluate_bijective [Finite V] (T : Finset V) (hn : T.Nonempty) : Function.Bijective (evaluate t T hn) := by
  let e := decomposition t T hn
  constructor
  · intro u v eq
    apply singularCohomologyZero_ext (X := TopCat.of (overlap t T))
    intro x
    obtain ⟨⟨i,y⟩,rfl⟩ := e.surjective x
    exact (evaluate_at t hn i y u).trans ((congrFun eq i).trans (evaluate_at t hn i y v).symm)
  · intro f
    let label (x : overlap t T) := (e.symm x).1
    let : TopologicalSpace (Keys t T) := ⊥
    let : DiscreteTopology (Keys t T) := ⟨rfl⟩
    have hc : Continuous label := (continuous_sigma (f := fun z : Σ i : Keys t T, piece t i => z.1)
      (fun _ => continuous_const)).comp e.symm.continuous
    have same {x y : overlap t T} (h : Joined x y) : label x = label y := by
      obtain ⟨p⟩ := h.map hc
      exact (isPreconnected_range p.continuous).subsingleton ⟨0,p.source⟩ ⟨1,p.target⟩
    obtain ⟨u,hu⟩ := exists_singularCohomologyZeroEval_eq (X := TopCat.of (overlap t T))
      (fun x => f (label x)) (fun _ _ h => congrArg f (same h))
    refine ⟨u,funext fun i => ?_⟩
    exact (hu (e ⟨i,sample t i⟩)).trans (by simp [label])

/-- Keep the vertices whose orbits occur in the smaller intersection. -/
def subface {T : Finset V} (S : Finset V) (i : Keys t T) :=
  (face t i).filter (fun v => rank t.s v ∈ S.image (rank t.s))

theorem subface_spec {S T : Finset V} (hn : S.Nonempty) (h : S ⊆ T) (i : Keys t T) :
    subface t S i ∈ K ∧ (subface t S i).image (rank t.s) = S.image (rank t.s) := by
  have eq : (subface t S i).image (rank t.s) = S.image (rank t.s) := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro hv
      have hv' := Finset.image_mono (rank t.s) h hv
      rw [← (face_spec t i).2.1] at hv'
      obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hv'
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,e ▸ hv⟩,e⟩
  have ne : (subface t S i).Nonempty := Finset.image_nonempty.mp (eq.symm ▸ hn.image (rank t.s))
  exact ⟨K.isRelLowerSet_faces.mem_of_le (face_spec t i).1 (Finset.filter_subset _ _) ne,eq⟩

def restrictKey {S T : Finset V} (hn : S.Nonempty) (h : S ⊆ T) (i : Keys t T) : Keys t S :=
  ⟨key t.s (subface t S i),subface t S i,(subface_spec t hn h i).1,(subface_spec t hn h i).2,rfl⟩

def overlapMap {S T : Finset V} (h : S ⊆ T) : C(overlap t T,overlap t S) :=
  ⟨Set.inclusion (fun _ hq => by
    simp only [overlap,Set.mem_iInter] at hq ⊢
    exact fun v hv => hq v (h hv)), continuous_inclusion _⟩

/-- Restriction of degree-zero classes is pullback along deletion of the missing vertex orbits. -/
theorem evaluate_restrict [Finite V] {S T : Finset V} (hn : S.Nonempty) (h : S ⊆ T)
    (u : H (overlap t S) 0) (i : Keys t T) :
    evaluate t T (hn.mono h) (TopCat.singularCohomologyMap (TopCat.ofHom (overlapMap t h)) 0 u) i =
      evaluate t S hn u (restrictKey t hn h i) := by
  let j := restrictKey t hn h i
  let y := sample t i
  have mem : y.val ∈ piece t j := by
    rw [piece_eq t j (a := subface t S i) rfl]
    obtain ⟨x,hx,eq⟩ := y.property
    exact ⟨x,fun v hv => hx v (Finset.mem_filter.mp hv).1,eq⟩
  let z : piece t j := ⟨y.val,mem⟩
  have eq : overlapMap t h (decomposition t T (hn.mono h) ⟨i,y⟩) = decomposition t S hn ⟨j,z⟩ := by
    apply Subtype.ext
    rfl
  change singularCohomologyZeroEval (X := TopCat.of (overlap t T)) (decomposition t T (hn.mono h) ⟨i,y⟩)
    (TopCat.singularCohomologyMap (TopCat.ofHom (overlapMap t h)) 0 u) = _
  rw [singularCohomologyZeroEval_naturality]
  exact (congrArg (fun q => singularCohomologyZeroEval (X := TopCat.of (overlap t S)) q u) eq).trans
    (evaluate_at t hn j z u)

end TopologicalFLM.Algorithms.Sheets.FaceStars
