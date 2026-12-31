import RandomThresholds.LocalGlobalCycleArcSeam
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import Mathlib.Topology.MetricSpace.Isometry

/-! A disk with a designated proper initial boundary arc has an actual
marked homeomorphism onto a standard triangle, taking precisely that
arc onto the first triangle side with the prescribed parametrization.
Two such triangles are the two halves of a common unit square. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex Set Metric
noncomputable section

abbrev topTriangle : AbstractSimplicialComplex (Fin 3) := ⊤

theorem indexCycle0_mem_iff {s : Finset (Fin 3)} :
    s ∈ indexCycleComplex 0 ↔ s.Nonempty ∧ s≠Finset.univ := by
  rw [mem_indexCycleComplex]
  exact (show ∀ s : Finset (Fin 3), (s.Nonempty ∧ ∃ i : Fin 3, s⊆indexEdge i) ↔
    s.Nonempty ∧ s≠Finset.univ from by decide) s

def triangleRimPre : PreAbstractSimplicialComplex (Fin 3) := (indexCycleComplex 0).toPreAbstractSimplicialComplex

theorem triangleRimPre_le : triangleRimPre≤topTriangle.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.le_top _

def triangleRimSet : Set topTriangle.Realization := {x | x.val.support≠Finset.univ}

theorem triangleRimPre_map_id :
    (indexCycleComplex 0).toPreAbstractSimplicialComplex.map (Function.Embedding.refl (Fin 3))=triangleRimPre := by
  rw [Function.Embedding.coe_refl,PreAbstractSimplicialComplex.map_id]
  rfl

def triangleRimCarrierHomeo : (indexCycleComplex 0).Realization ≃ₜ
    {x : topTriangle.Realization // x.val.support∈triangleRimPre} :=
  (indexCycleComplex 0).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.refl _) triangleRimPre_map_id rfl triangleRimPre_le

def triangleRimHomeo : (indexCycleComplex 0).Realization ≃ₜ ↥triangleRimSet :=
  triangleRimCarrierHomeo.trans (Homeomorph.setCongr (s:={x : topTriangle.Realization | x.val.support∈triangleRimPre}) (t:=triangleRimSet) (by
      ext x
      change x.val.support∈indexCycleComplex 0 ↔ x.val.support≠Finset.univ
      rw [indexCycle0_mem_iff,and_iff_right ((topTriangle.isRelLowerSet_faces (topTriangle.support_mem x)).1)]))

theorem triangleRimHomeo_val (x : (indexCycleComplex 0).Realization) :
    (triangleRimHomeo x).val.val=x.val := by
  change (triangleRimCarrierHomeo x).val.val=x.val
  have h := PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val
    (indexCycleComplex 0).toPreAbstractSimplicialComplex (Function.Embedding.refl _) triangleRimPre_map_id rfl triangleRimPre_le x
  unfold triangleRimCarrierHomeo
  simpa only [Function.Embedding.coe_refl,Finsupp.mapDomain_id] using h

def piTwoBallHomeo : ↥(closedBall (0 : Fin 2 → ℝ) 1) ≃ₜ DiskBall :=
  (IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).toHomeomorph.subtype (fun x => by
    change dist x 0≤1 ↔ dist ((IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) x) 0≤1
    rw [← show (IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) 0=0 from rfl,
      (IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).isometry.dist_eq])

theorem piTwoBallHomeo_norm (x : ↥(closedBall (0 : Fin 2 → ℝ) 1)) :
    ‖(piTwoBallHomeo x).val‖=‖x.val‖ := by
  rw [← dist_zero_right,← dist_zero_right]
  change dist ((IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) x.val) 0=dist x.val 0
  rw [← show (IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) 0=0 from rfl,
    (IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).isometry.dist_eq]

def triangleDiskChart : topTriangle.Realization ≃ₜ DiskBall :=
  (realizationTopHomeomorphPiClosedBall 2).trans piTwoBallHomeo

theorem triangleDiskChart_marked (x : topTriangle.Realization) :
    (x.val.support≠Finset.univ) ↔ ‖(triangleDiskChart x).val‖=1 := by
  change _ ↔ ‖(piTwoBallHomeo (realizationTopHomeomorphPiClosedBall 2 x)).val‖=1
  rw [piTwoBallHomeo_norm,realizationTopHomeomorphPiClosedBall_norm_eq_one_iff]

/-- A marked disk homeomorphism onto the triangle with initial arc
taken to its first side. -/
def diskArcTriangle {b : ℕ} (D : DiskDomain b) (k : ℕ) (hk : 0<k) (hk' : k<b+3) :
    D.complex.Realization ≃ₜ topTriangle.Realization := by
  let h := Classical.choose D.disk_pair_homeo
  let hs := Classical.choose_spec D.disk_pair_homeo
  let u := (arcCycleHomeo b k hk hk').trans
    (markedSphereHomeo triangleRimSet triangleDiskChart triangleDiskChart_marked triangleRimHomeo)
  exact (reMarkDisk _ h hs D.domainRimHomeo u).trans triangleDiskChart.symm

theorem diskArcTriangle_rim {b : ℕ} (D : DiskDomain b) (k : ℕ) (hk : 0<k) (hk' : k<b+3)
    (x : (indexCycleComplex b).Realization) :
    diskArcTriangle D k hk hk' (D.domainRimHomeo x).val =
      (triangleRimHomeo (arcCycleHomeo b k hk hk' x)).val := by
  let h := Classical.choose D.disk_pair_homeo
  let hs := Classical.choose_spec D.disk_pair_homeo
  let u := (arcCycleHomeo b k hk hk').trans
    (markedSphereHomeo triangleRimSet triangleDiskChart triangleDiskChart_marked triangleRimHomeo)
  apply triangleDiskChart.injective
  change triangleDiskChart (triangleDiskChart.symm (reMarkDisk _ h hs D.domainRimHomeo u (D.domainRimHomeo x).val)) = _
  rw [triangleDiskChart.apply_symm_apply]
  apply Subtype.ext
  rw [reMarkDisk_boundary]
  exact markedSphereHomeo_val triangleRimSet triangleDiskChart triangleDiskChart_marked triangleRimHomeo _

theorem diskArcTriangle_seam {b : ℕ} (D : DiskDomain b) (k : ℕ) (hk : 0<k) (hk' : k<b+3)
    (x : D.complex.Realization) :
    (diskArcTriangle D k hk hk' x).val 2=0 ↔
      ∃ y∈initialArc b k, x=(D.domainRimHomeo y).val := by
  constructor
  · intro h
    let z := diskArcTriangle D k hk hk' x
    have hz : z.val.support≠Finset.univ := fun h' =>
      Finsupp.mem_support_iff.mp (show (2:Fin 3)∈z.val.support from h'.symm ▸ mem_univ _) h
    let y := triangleRimHomeo.symm ⟨z,hz⟩
    have hy : (triangleRimHomeo y).val=z := congrArg Subtype.val (triangleRimHomeo.apply_symm_apply ⟨z,hz⟩)
    let w := (arcCycleHomeo b k hk hk').symm y
    have hw : arcCycleHomeo b k hk hk' w=y := (arcCycleHomeo b k hk hk').apply_symm_apply y
    refine ⟨w,?_,(diskArcTriangle D k hk hk').injective ?_⟩
    · rw [arcCycleHomeo_initialArc b k hk hk',hw]
      refine ⟨0,by decide,?_⟩
      intro v hv
      by_contra hn
      have h2 : v=2 := by
        fin_cases v <;> simp [indexEdge] at hn ⊢
      have hzero : y.val 2=0 := by rw [← triangleRimHomeo_val y,hy]; exact h
      rw [h2] at hv
      exact Finsupp.mem_support_iff.mp hv hzero
    · rw [diskArcTriangle_rim,hw,hy]
  · rintro ⟨y,hy,rfl⟩
    rw [diskArcTriangle_rim,triangleRimHomeo_val]
    obtain ⟨i,hi,hsub⟩ := (arcCycleHomeo_initialArc b k hk hk' y).mp hy
    have hz : i=0 := Fin.ext (by change i.val=0; omega)
    subst i
    exact Finsupp.notMem_support_iff.mp (fun h => by have := hsub h; simp [indexEdge] at this)

def triangleUpper (x : topTriangle.Realization) : DiskBall :=
  ⟨(2*x.val 1-1,1-2*x.val 0),by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    constructor <;> rw [Real.norm_eq_abs,abs_le] <;>
      constructor <;> linarith [Realization.nonneg _ x 0,Realization.nonneg _ x 1,
        Realization.le_one _ x 0,Realization.le_one _ x 1]⟩

def triangleLower (x : topTriangle.Realization) : DiskBall :=
  ⟨((triangleUpper x).val.2,(triangleUpper x).val.1),by
    have h := (triangleUpper x).property
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at h ⊢
    exact h.symm⟩

theorem continuous_triangleUpper : Continuous triangleUpper := by
  apply Continuous.subtype_mk
  have h (i : Fin 3) : Continuous (fun x : topTriangle.Realization => x.val i) :=
    (continuous_apply i).comp (topTriangle.isClosedEmbedding_realization_coe (Set.toFinite _)).continuous
  exact ((continuous_const.mul (h 1)).sub continuous_const).prodMk (continuous_const.sub (continuous_const.mul (h 0)))

theorem continuous_triangleLower : Continuous triangleLower := by
  exact ((continuous_snd.comp (continuous_subtype_val.comp continuous_triangleUpper)).prodMk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_triangleUpper))).subtype_mk _

theorem triangle_sum (x : topTriangle.Realization) : x.val 0+x.val 1+x.val 2=1 := by
  have h := Realization.sum_eq_one topTriangle x
  rw [Finsupp.sum_fintype,Fin.sum_univ_three] at h
  · exact h
  · intro i; rfl

theorem triangleUpper_injective : Function.Injective triangleUpper := by
  intro x y h
  have h₁ := congrArg (fun z : DiskBall => z.val.1) h
  have h₂ := congrArg (fun z : DiskBall => z.val.2) h
  change 2*x.val 1-1=2*y.val 1-1 at h₁
  change 1-2*x.val 0=1-2*y.val 0 at h₂
  apply Subtype.ext
  ext i
  fin_cases i
  · change x.val 0=y.val 0; linarith [triangle_sum x,triangle_sum y]
  · change x.val 1=y.val 1; linarith [triangle_sum x,triangle_sum y]
  · change x.val 2=y.val 2; linarith [triangle_sum x,triangle_sum y]

theorem triangleLower_injective : Function.Injective triangleLower := by
  intro x y h
  apply triangleUpper_injective
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : DiskBall => z.val.2) h) (congrArg (fun z : DiskBall => z.val.1) h)

theorem triangleUpper_lower_eq (x y : topTriangle.Realization) :
    triangleUpper x=triangleLower y ↔ x=y ∧ x.val 2=0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun z : DiskBall => z.val.1) h
    have h₂ := congrArg (fun z : DiskBall => z.val.2) h
    change 2*x.val 1-1=1-2*y.val 0 at h₁
    change 1-2*x.val 0=2*y.val 1-1 at h₂
    have hx : x.val 2=0 := by
      linarith [triangle_sum x,triangle_sum y,Realization.nonneg topTriangle x 2,Realization.nonneg topTriangle y 2]
    have hy : y.val 2=0 := by linarith [triangle_sum x,triangle_sum y,Realization.nonneg topTriangle x 2]
    refine ⟨Subtype.ext (Finsupp.ext ?_),hx⟩
    intro i
    fin_cases i
    · change x.val 0=y.val 0; linarith [triangle_sum x,triangle_sum y]
    · change x.val 1=y.val 1; linarith [triangle_sum x,triangle_sum y]
    · change x.val 2=y.val 2; linarith [triangle_sum x,triangle_sum y]
  · rintro ⟨rfl,h⟩
    apply Subtype.ext
    apply Prod.ext <;> simp [triangleUpper,triangleLower] <;> linarith [triangle_sum x]

theorem triangle_cover (z : DiskBall) : z∈Set.range triangleUpper ∨ z∈Set.range triangleLower := by
  have hz := ball_norm_le z
  rw [Prod.norm_def,max_le_iff] at hz
  have h₁ := abs_le.mp (by simpa only [Real.norm_eq_abs] using hz.1)
  have h₂ := abs_le.mp (by simpa only [Real.norm_eq_abs] using hz.2)
  have hUpper (v : DiskBall) (h₁ : -1≤v.val.1 ∧ v.val.1≤1) (h₂ : -1≤v.val.2 ∧ v.val.2≤1)
      (h : v.val.1≤v.val.2) : v∈Set.range triangleUpper := by
    let a : Fin 3 →₀ ℝ := Finsupp.equivFunOnFinite.symm ![(1-v.val.2)/2,(1+v.val.1)/2,(v.val.2-v.val.1)/2]
    have ha0 : a 0=(1-v.val.2)/2 := rfl
    have ha1 : a 1=(1+v.val.1)/2 := rfl
    have ha2 : a 2=(v.val.2-v.val.1)/2 := rfl
    let x : topTriangle.Realization := ⟨a,by
      apply mem_realization_iff.mpr
      refine ⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr univ_nonempty,?_⟩
      have hn : ∀ i, 0≤a i := by
        intro i
        fin_cases i
        · change 0≤a 0; rw [ha0]; linarith [h₂.2]
        · change 0≤a 1; rw [ha1]; linarith [h₁.1]
        · change 0≤a 2; rw [ha2]; linarith
      have hs : a.sum (fun _ v => v)=1 := by
        rw [Finsupp.sum_fintype,Fin.sum_univ_three,ha0,ha1,ha2]
        · ring
        · intro i; rfl
      have h' := mem_standardSimplex_iff.mpr ⟨hn,hs,(Finset.subset_univ a.support)⟩
      simpa only [coe_image] using h'⟩
    refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change 2*a 1-1=v.val.1
      rw [ha1]
      ring
    · change 1-2*a 0=v.val.2
      rw [ha0]
      ring
  by_cases h : z.val.1≤z.val.2
  · exact Or.inl (hUpper z h₁ h₂ h)
  · let v : DiskBall := ⟨(z.val.2,z.val.1),by rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]; exact hz.symm⟩
    obtain ⟨x,hx⟩ := hUpper v h₂ h₁ (le_of_not_ge h)
    exact Or.inr ⟨x,Subtype.ext (Prod.ext (congrArg (fun z : DiskBall => z.val.2) hx)
      (congrArg (fun z : DiskBall => z.val.1) hx))⟩

end
end RandomThresholds.LocalGlobal
