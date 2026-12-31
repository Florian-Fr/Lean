import RandomThresholds.LocalGlobalScale
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-! Exact radial realization of the fan on an indexed cyclic rim.
The cone's actual barycentric point is the affine radial parameter;
the compact same-fiber quotient gives a disk chart without assuming
a triangulated ball recognition theorem. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex Set Metric
noncomputable section

theorem indexCycleCarrier_univ (b : ℕ) :
    cycleCarrier (indexCycleComplex b) (Finset.univ.image indexEdge) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨_,i,hi⟩ := mem_indexCycleComplex.mp ((indexCycleComplex b).support_mem x)
  exact ⟨indexEdge i,mem_image_of_mem _ (mem_univ i),hi⟩

/-- The actual cyclic realization with b+3 positions is a circle. -/
def indexCycleCircleHomeo (b : ℕ) : (indexCycleComplex b).Realization ≃ₜ Circle := by
  have hImg := cycleCarrier_coordinate_image (indexCycleComplex b) (id : Fin (b+3) → Fin (b+3))
    Function.injective_id indexEdge_mem
  rw [show (Finset.univ.image (fun i : Fin (b+3) => ({id i,id (i+1)}:Finset _))) =
    Finset.univ.image indexEdge from rfl,indexCycleCarrier_univ] at hImg
  let f : (indexCycleComplex b).Realization → (Fin (b+3) → ℝ) := fun x v => x.val v
  have hemb : Topology.IsEmbedding f := ((indexCycleComplex b).isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding
  have hrange : Set.range f = Planar.polygon (coordVertex ∘ id) := by
    simpa only [Set.image_univ] using hImg
  let e := Classical.choice (coordPolygon_simple (id : Fin (b+3) → Fin (b+3)) Function.injective_id).isOArc
  exact hemb.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans e.symm)

def indexCycleSphereHomeo (b : ℕ) : (indexCycleComplex b).Realization ≃ₜ DiskSphere :=
  (indexCycleCircleHomeo b).trans ((Complex.equivRealProdCLM.unitBallHomeomorph.image (sphere 0 1)).trans
    (Homeomorph.setCongr Complex.equivRealProdCLM.image_unitBallHomeomorph_sphere))

abbrev fanComplex (b : ℕ) : AbstractSimplicialComplex (Fin (b+3) ⊕ PUnit.{1}) := (indexCycleComplex b).cone
abbrev fanApex (b : ℕ) : Fin (b+3) ⊕ PUnit.{1} := Sum.inr PUnit.unit

def fanBasePre (b : ℕ) : PreAbstractSimplicialComplex (Fin (b+3) ⊕ PUnit.{1}) :=
  (indexCycleComplex b).toPreAbstractSimplicialComplex.map Sum.inl

theorem fanBasePre_le (b : ℕ) : fanBasePre b ≤ (fanComplex b).toPreAbstractSimplicialComplex := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hs
  change t.image Sum.inl ∈ fanComplex b
  have hmap : t.map (Function.Embedding.inl : Fin (b+3) ↪ Fin (b+3) ⊕ PUnit.{1}) = t.image Sum.inl := by
    rw [map_eq_image]
    rfl
  rw [← hmap]
  exact AbstractSimplicialComplex.map_inl_mem_cone_iff.mpr ht

def fanBaseHomeo (b : ℕ) : (indexCycleComplex b).Realization ≃ₜ
    {x : (fanComplex b).Realization // x.val.support∈fanBasePre b} :=
  (indexCycleComplex b).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    ⟨Sum.inl,Sum.inl_injective⟩ rfl rfl (fanBasePre_le b)

theorem fanBaseHomeo_val (b : ℕ) (x : (indexCycleComplex b).Realization) :
    (fanBaseHomeo b x).val.val = Finsupp.mapDomain Sum.inl x.val :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val (indexCycleComplex b).toPreAbstractSimplicialComplex ⟨Sum.inl,Sum.inl_injective⟩ (R:=fanBasePre b) rfl rfl (fanBasePre_le b) x

def fanRadial (b : ℕ) (p : (indexCycleComplex b).Realization × unitInterval) : (fanComplex b).Realization :=
  coneContraction (isCone_cone (indexCycleComplex b)) (p.2,(fanBaseHomeo b p.1).val)

theorem continuous_fanRadial (b : ℕ) : Continuous (fanRadial b) :=
  (coneContraction (isCone_cone (indexCycleComplex b))).continuous.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp ((fanBaseHomeo b).continuous.comp continuous_fst)))

theorem fanRadial_val (b : ℕ) (p : (indexCycleComplex b).Realization × unitInterval) :
    (fanRadial b p).val =
      (1-(p.2:ℝ)) • Finsupp.mapDomain Sum.inl p.1.val + (p.2:ℝ) • Finsupp.single (fanApex b) 1 := by
  rw [fanRadial,coneContraction_val,fanBaseHomeo_val]

theorem fanRadial_left (b : ℕ) (p : (indexCycleComplex b).Realization × unitInterval) (i : Fin (b+3)) :
    (fanRadial b p).val (Sum.inl i)=(1-(p.2:ℝ))*p.1.val i := by
  rw [fanRadial_val,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  simp [fanApex]

theorem fanRadial_apex (b : ℕ) (p : (indexCycleComplex b).Realization × unitInterval) :
    (fanRadial b p).val (fanApex b)=(p.2:ℝ) := by
  rw [fanRadial_val,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply]
  have hz : (Finsupp.mapDomain (Sum.inl : Fin (b+3) → Fin (b+3) ⊕ PUnit.{1}) p.1.val) (fanApex b)=0 :=
    Finsupp.mapDomain_of_notMem_range p.1.val (fanApex b) (by simp [fanApex])
  rw [hz]
  simp

theorem fanRadial_fibers (b : ℕ) (p q : (indexCycleComplex b).Realization × unitInterval) :
    fanRadial b p=fanRadial b q ↔ p.2=q.2 ∧ (p.2=1 ∨ p.1=q.1) := by
  constructor
  · intro h
    have ht : p.2=q.2 := Subtype.ext (by
      have hv := congrArg (fun x : (fanComplex b).Realization => x.val (fanApex b)) h
      rwa [fanRadial_apex,fanRadial_apex] at hv)
    refine ⟨ht,?_⟩
    by_cases h1 : p.2=1
    · exact Or.inl h1
    · right
      apply Subtype.ext
      ext i
      have hi := congrArg (fun x : (fanComplex b).Realization => x.val (Sum.inl i)) h
      rw [fanRadial_left,fanRadial_left,← ht] at hi
      have hne : 1-(p.2:ℝ)≠0 := by
        intro h
        exact h1 (Subtype.ext (by change (p.2:ℝ)=1; linarith))
      exact mul_left_cancel₀ hne hi
  · rintro ⟨ht,h⟩
    rcases h with h|h
    · apply Subtype.ext
      rw [fanRadial_val,fanRadial_val,← ht,h]
      simp
    · exact congrArg (fanRadial b) (Prod.ext h ht)

theorem fanRadial_surjective (b : ℕ) : Function.Surjective (fanRadial b) := by
  intro z
  let t : ℝ := z.val (fanApex b)
  have ht0 : 0≤t := Realization.nonneg _ z _
  have ht1 : t≤1 := Realization.le_one _ z _
  have hsum : t + ∑ i : Fin (b+3), z.val (Sum.inl i) = 1 := by
    have h := Realization.sum_eq_one (fanComplex b) z
    rw [Finsupp.sum_fintype] at h
    · rw [Fintype.sum_sum_type] at h
      simpa [t,fanApex,add_comm] using h
    · intro i
      rfl
  by_cases ht : t=1
  · let q : (indexCycleComplex b).Realization := vertex _ 0
    refine ⟨(q,1),Subtype.ext (Finsupp.ext ?_)⟩
    intro a
    cases a with
    | inl i =>
      rw [fanRadial_left]
      change (1-(1:ℝ))*q.val i=z.val (Sum.inl i)
      simp only [sub_self,zero_mul]
      have hs : ∑ j : Fin (b+3), z.val (Sum.inl j)=0 := by linarith
      have hle := Finset.single_le_sum (f:=fun j : Fin (b+3) => z.val (Sum.inl j))
        (fun j _ => Realization.nonneg _ z _) (mem_univ i)
      exact le_antisymm (Realization.nonneg _ z _) (by linarith)
    | inr u =>
      cases u
      rw [show (Sum.inr PUnit.unit : Fin (b+3) ⊕ PUnit.{1})=fanApex b from rfl,fanRadial_apex]
      change (1:ℝ)=t
      exact ht.symm
  · have htpos : 0<1-t := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
    let a : Fin (b+3) →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i => z.val (Sum.inl i)/(1-t))
    have ha (i : Fin (b+3)) : a i=z.val (Sum.inl i)/(1-t) := rfl
    have hasupp : a.support=z.val.support.toLeft := by
      ext i
      simp [Finsupp.mem_support_iff,ha,htpos.ne']
    have hane : a.support.Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have hzero : ∀ i : Fin (b+3), z.val (Sum.inl i)=0 := by
        intro i
        have h := Finsupp.notMem_support_iff.mp (show i∉a.support by rw [he]; simp)
        simpa [ha,htpos.ne'] using h
      simp [hzero] at hsum
      exact ht hsum
    have haface : a.support∈indexCycleComplex b := by
      have h := (AbstractSimplicialComplex.mem_cone_iff.mp ((fanComplex b).support_mem z)).2
      rw [← hasupp] at h
      exact h.resolve_left hane.ne_empty
    let x : (indexCycleComplex b).Realization := ⟨a,by
      apply mem_realization_iff.mpr
      refine ⟨a.support,haface,?_⟩
      have hs : a.sum (fun _ v => v)=1 := by
        rw [Finsupp.sum_fintype]
        · simp only [ha,← Finset.sum_div]
          rw [div_eq_one_iff_eq htpos.ne']
          linarith
        · intro i
          rfl
      have h := mem_standardSimplex_iff.mpr
        ⟨fun i => div_nonneg (Realization.nonneg _ z _) htpos.le,hs,(subset_rfl : a.support⊆a.support)⟩
      simpa only [coe_image] using h⟩
    refine ⟨(x,⟨t,ht0,ht1⟩),Subtype.ext (Finsupp.ext ?_)⟩
    intro i
    cases i with
    | inl i =>
      rw [fanRadial_left]
      change (1-t)*a i=z.val (Sum.inl i)
      rw [ha]
      field_simp
    | inr u =>
      cases u
      rw [show (Sum.inr PUnit.unit : Fin (b+3) ⊕ PUnit.{1})=fanApex b from rfl,fanRadial_apex]

def ballRadial {X : Type*} [TopologicalSpace X] (u : X ≃ₜ DiskSphere) (p : X × unitInterval) : DiskBall :=
  ⟨(1-(p.2:ℝ)) • (u p.1).val,by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg,sphere_norm_one,mul_one]
    · linarith [p.2.property.1]
    · linarith [p.2.property.2]⟩

theorem continuous_ballRadial {X : Type*} [TopologicalSpace X] (u : X ≃ₜ DiskSphere) :
    Continuous (ballRadial u) := by unfold ballRadial; fun_prop

theorem ballRadial_norm {X : Type*} [TopologicalSpace X] (u : X ≃ₜ DiskSphere) (p : X × unitInterval) :
    ‖(ballRadial u p).val‖=1-(p.2:ℝ) := by
  change ‖(1-(p.2:ℝ)) • (u p.1).val‖=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg,sphere_norm_one,mul_one]
  linarith [p.2.property.2]

theorem ballRadial_fibers {X : Type*} [TopologicalSpace X] (u : X ≃ₜ DiskSphere) (p q : X × unitInterval) :
    ballRadial u p=ballRadial u q ↔ p.2=q.2 ∧ (p.2=1 ∨ p.1=q.1) := by
  constructor
  · intro h
    have hn := congrArg (fun x : DiskBall => ‖x.val‖) h
    rw [ballRadial_norm,ballRadial_norm] at hn
    have ht : p.2=q.2 := Subtype.ext (by linarith)
    refine ⟨ht,?_⟩
    by_cases h1 : p.2=1
    · exact Or.inl h1
    · right
      apply u.injective
      apply Subtype.ext
      have he := congrArg Subtype.val h
      change (1-(p.2:ℝ)) • (u p.1).val=(1-(q.2:ℝ)) • (u q.1).val at he
      rw [← ht] at he
      apply smul_right_injective (ℝ × ℝ) _ he
      intro hz
      exact h1 (Subtype.ext (by change (p.2:ℝ)=1; linarith))
  · rintro ⟨ht,h⟩
    rcases h with h|h
    · apply Subtype.ext
      change (1-(p.2:ℝ)) • (u p.1).val=(1-(q.2:ℝ)) • (u q.1).val
      simp [← ht,h]
    · exact congrArg (ballRadial u) (Prod.ext h ht)

theorem ballRadial_surjective {X : Type*} [TopologicalSpace X] (u : X ≃ₜ DiskSphere) :
    Function.Surjective (ballRadial u) := by
  intro x
  by_cases hz : x.val=0
  · let a : DiskSphere := ⟨(1,0),by simp⟩
    exact ⟨(u.symm a,1),Subtype.ext (by change (1-(1:ℝ)) • (u (u.symm a)).val=x.val; simp [hz])⟩
  · have hn := norm_ne_zero_iff.mpr hz
    let a : DiskSphere := ⟨‖x.val‖⁻¹ • x.val,by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]⟩
    let t : unitInterval := ⟨1-‖x.val‖,by constructor <;> linarith [ball_norm_le x,norm_nonneg x.val]⟩
    refine ⟨(u.symm a,t),Subtype.ext ?_⟩
    change (1-(1-‖x.val‖)) • (u (u.symm a)).val=x.val
    rw [u.apply_symm_apply]
    change (1-(1-‖x.val‖)) • (‖x.val‖⁻¹ • x.val)=x.val
    rw [smul_smul,show 1-(1-‖x.val‖)=‖x.val‖ by ring,mul_inv_cancel₀ hn,one_smul]

/-- The actual cone on the index cycle is homeomorphic to the closed
unit disk, with no missing fan realization assumption. -/
def fanDiskHomeo (b : ℕ) : (fanComplex b).Realization ≃ₜ DiskBall :=
  homeoOfSameFibers (fanRadial b) (ballRadial (indexCycleSphereHomeo b))
    (continuous_fanRadial b) (continuous_ballRadial _) (fanRadial_surjective b) (ballRadial_surjective _)
    (fun p q => (fanRadial_fibers b p q).trans (ballRadial_fibers _ p q).symm)

theorem fanDiskHomeo_apply (b : ℕ) (p : (indexCycleComplex b).Realization × unitInterval) :
    fanDiskHomeo b (fanRadial b p)=ballRadial (indexCycleSphereHomeo b) p :=
  homeoOfSameFibers_apply _ _ _ _ _ _ _ p

end
end RandomThresholds.LocalGlobal
