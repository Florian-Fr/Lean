import RandomThresholds.LocalGlobalFanDisk

/-! Parametrize the actual cyclic simplicial realization by a closed
interval with identified endpoints. Rescale any designated proper
initial arc to a single side of the standard three-position rim,
with precise barycentric formulas. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex Set Metric
noncomputable section

def cycleVertex (b : ℕ) : Fin (b+3) → (Fin (b+3) → ℝ) := coordVertex

abbrev CycleTime (b : ℕ) := ↥(Set.Icc (0:ℝ) (b+3:ℕ))

def cycleCoord (b : ℕ) (x : (indexCycleComplex b).Realization) : Fin (b+3) → ℝ :=
  fun i => x.val i

theorem cycleCoord_embedding (b : ℕ) : Topology.IsEmbedding (cycleCoord b) :=
  ((indexCycleComplex b).isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding

theorem cycleCoord_range (b : ℕ) : Set.range (cycleCoord b) = Planar.polygon (cycleVertex b) := by
  have h := cycleCarrier_coordinate_image (indexCycleComplex b) (id : Fin (b+3) → Fin (b+3))
    Function.injective_id indexEdge_mem
  rw [show (Finset.univ.image (fun i : Fin (b+3) => ({id i,id (i+1)}:Finset _))) =
    Finset.univ.image indexEdge from rfl,indexCycleCarrier_univ,Set.image_univ] at h
  exact h

def cycleCoordHomeo (b : ℕ) :
    (indexCycleComplex b).Realization ≃ₜ ↥(Planar.polygon (cycleVertex b)) :=
  (cycleCoord_embedding b).toHomeomorph.trans (Homeomorph.setCongr (cycleCoord_range b))

def cycleParam (b : ℕ) (t : CycleTime b) : (indexCycleComplex b).Realization :=
  (cycleCoordHomeo b).symm ⟨Planar.polygonPath (cycleVertex b) t.val,
    (Planar.polygonPath_image_Icc (cycleVertex b)) ▸ Set.mem_image_of_mem _ t.property⟩

theorem cycleParam_coord (b : ℕ) (t : CycleTime b) :
    cycleCoord b (cycleParam b t)=Planar.polygonPath (cycleVertex b) t.val :=
  congrArg Subtype.val ((cycleCoordHomeo b).apply_symm_apply _)

theorem continuous_cycleParam (b : ℕ) : Continuous (cycleParam b) := by
  unfold cycleParam
  apply (cycleCoordHomeo b).symm.continuous.comp
  exact ((Planar.continuous_polygonPath (cycleVertex b)).comp continuous_subtype_val).subtype_mk _

theorem surjective_cycleParam (b : ℕ) : Function.Surjective (cycleParam b) := by
  intro x
  have h : cycleCoord b x ∈ Planar.polygon (cycleVertex b) := (cycleCoordHomeo b x).property
  rw [← Planar.polygonPath_image_Icc] at h
  obtain ⟨t,ht,he⟩ := h
  refine ⟨⟨t,ht⟩,(cycleCoord_embedding b).injective ?_⟩
  rw [cycleParam_coord]
  exact he

theorem cycleParam_endpoints (b : ℕ) :
    cycleParam b ⟨0,⟨le_rfl,by positivity⟩⟩ =
      cycleParam b ⟨(b+3:ℕ),⟨by positivity,le_rfl⟩⟩ := by
  apply (cycleCoord_embedding b).injective
  rw [cycleParam_coord,cycleParam_coord,Planar.polygonPath_zero,Planar.polygonPath_n]

/-- Equality of the actual circle parametrization occurs only for
equal parameters or for the two identified endpoints. -/
theorem cycleParam_fibers (b : ℕ) (s t : CycleTime b) :
    cycleParam b s=cycleParam b t ↔ s=t ∨
      (s.val=0 ∧ t.val=(b+3:ℕ)) ∨ (t.val=0 ∧ s.val=(b+3:ℕ)) := by
  let n : ℝ := (b+3:ℕ)
  have hnp : 0<n := by positivity
  have hinj : Set.InjOn (Planar.polygonPath (cycleVertex b)) (Set.Ico (0:ℝ) (b+3:ℕ)) :=
    (coordPolygon_simple (id : Fin (b+3) → Fin (b+3)) Function.injective_id).injOn_polygonPath
  constructor
  · intro h
    have hp := congrArg (cycleCoord b) h
    rw [cycleParam_coord,cycleParam_coord] at hp
    rcases eq_or_lt_of_le s.property.2 with hs|hs <;> rcases eq_or_lt_of_le t.property.2 with ht|ht
    · exact Or.inl (Subtype.ext (hs.trans ht.symm))
    · have h0 : t.val=0 := hinj ⟨t.property.1,ht⟩ ⟨le_rfl,hnp⟩ (by
        calc
          _ = Planar.polygonPath (cycleVertex b) s.val := hp.symm
          _ = Planar.polygonPath (cycleVertex b) (b+3:ℕ) := congrArg _ hs
          _ = Planar.polygonPath (cycleVertex b) 0 := (Planar.polygonPath_n _).trans (Planar.polygonPath_zero _).symm)
      exact Or.inr (Or.inr ⟨h0,hs⟩)
    · have h0 : s.val=0 := hinj ⟨s.property.1,hs⟩ ⟨le_rfl,hnp⟩ (by
        calc
          _ = Planar.polygonPath (cycleVertex b) t.val := hp
          _ = Planar.polygonPath (cycleVertex b) (b+3:ℕ) := congrArg _ ht
          _ = Planar.polygonPath (cycleVertex b) 0 := (Planar.polygonPath_n _).trans (Planar.polygonPath_zero _).symm)
      exact Or.inr (Or.inl ⟨h0,ht⟩)
    · exact Or.inl (Subtype.ext (hinj ⟨s.property.1,hs⟩ ⟨t.property.1,ht⟩ hp))
  · rintro (rfl|⟨hs,ht⟩|⟨ht,hs⟩)
    · rfl
    · have hs' : s=⟨0,⟨le_rfl,by positivity⟩⟩ := Subtype.ext hs
      have ht' : t=⟨(b+3:ℕ),⟨by positivity,le_rfl⟩⟩ := Subtype.ext ht
      rw [hs',ht',cycleParam_endpoints]
    · have hs' : s=⟨(b+3:ℕ),⟨by positivity,le_rfl⟩⟩ := Subtype.ext hs
      have ht' : t=⟨0,⟨le_rfl,by positivity⟩⟩ := Subtype.ext ht
      rw [hs',ht',cycleParam_endpoints]

/-- Continuous strictly increasing piecewise linear parameter change:
[0,k] maps to [0,1], the complementary arc to [1,3]. -/
def arcTime (b k : ℕ) (s : ℝ) : ℝ :=
  if s≤k then s/k else 1+2*(s-k)/((b+3:ℕ)-k)

theorem continuous_arcTime (b k : ℕ) (hk : 0<k) :
    Continuous (arcTime b k) := by
  unfold arcTime
  change Continuous ({s : ℝ | s ≤ (k:ℝ)}.piecewise (fun s => s/k) (fun s => 1+2*(s-k)/((b+3:ℕ)-k)))
  apply Continuous.piecewise
  · intro x hx
    have he : x=(k:ℝ) := by
      have hx := frontier_le_subset_eq continuous_id continuous_const hx
      exact hx
    rw [he]
    have h : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  · fun_prop
  · fun_prop

theorem arcTime_strictMono (b k : ℕ) (hk : 0<k) (hk' : k<b+3) :
    StrictMono (arcTime b k) := by
  intro s t hst
  have hkpos : 0<(k:ℝ) := by exact_mod_cast hk
  have hlt : (k:ℝ)<((b+3:ℕ):ℝ) := by exact_mod_cast hk'
  have hdpos : 0<((b+3:ℕ):ℝ)-k := sub_pos.mpr hlt
  unfold arcTime
  split_ifs with hs ht
  · exact div_lt_div_of_pos_right hst hkpos
  · have h₁ : s/(k:ℝ)≤1 := (div_le_iff₀ hkpos).2 (by linarith)
    have h₂ : 0<2*(t-k)/((b+3:ℕ)-k:ℝ) := div_pos (by linarith) hdpos
    linarith
  · linarith
  · have h : 2*(s-k)/((b+3:ℕ)-k:ℝ)<2*(t-k)/((b+3:ℕ)-k:ℝ) :=
      div_lt_div_of_pos_right (by linarith) hdpos
    linarith

theorem arcTime_zero (b k : ℕ) : arcTime b k 0=0 := by simp [arcTime]

theorem arcTime_end (b k : ℕ) (hk' : k<b+3) : arcTime b k (b+3:ℕ)=3 := by
  have h : ¬ ((b+3:ℕ):ℝ)≤k := by exact_mod_cast (not_le_of_gt hk')
  rw [arcTime,ite_eq_right h]
  rw [mul_div_assoc,div_self (sub_ne_zero.mpr (by exact_mod_cast hk'.ne.symm))]
  norm_num

def arcTimeMap (b k : ℕ) (hk : 0<k) (hk' : k<b+3) (t : CycleTime b) : CycleTime 0 :=
  ⟨arcTime b k t.val,by
    constructor
    · exact (arcTime_zero b k).symm.le.trans ((arcTime_strictMono b k hk hk').monotone t.property.1)
    · rw [show ((0+3:ℕ):ℝ)=3 by norm_num,← arcTime_end b k hk']
      exact (arcTime_strictMono b k hk hk').monotone t.property.2⟩

theorem continuous_arcTimeMap (b k : ℕ) (hk : 0<k) (hk' : k<b+3) :
    Continuous (arcTimeMap b k hk hk') :=
  ((continuous_arcTime b k hk).comp continuous_subtype_val).subtype_mk _

theorem surjective_arcTimeMap (b k : ℕ) (hk : 0<k) (hk' : k<b+3) :
    Function.Surjective (arcTimeMap b k hk hk') := by
  intro s
  have h := intermediate_value_Icc (show (0:ℝ)≤(b+3:ℕ) by positivity)
    (continuous_arcTime b k hk).continuousOn
  rw [arcTime_zero,arcTime_end b k hk'] at h
  obtain ⟨t,ht,he⟩ := h s.property
  exact ⟨⟨t,ht⟩,Subtype.ext he⟩

/-- Actual homeomorphism of the marked cycle to the triangular cycle,
with the designated initial arc rescaled to the first triangle edge. -/
def arcCycleHomeo (b k : ℕ) (hk : 0<k) (hk' : k<b+3) :
    (indexCycleComplex b).Realization ≃ₜ (indexCycleComplex 0).Realization :=
  homeoOfSameFibers (cycleParam b) (cycleParam 0 ∘ arcTimeMap b k hk hk')
    (continuous_cycleParam b) ((continuous_cycleParam 0).comp (continuous_arcTimeMap b k hk hk'))
    (surjective_cycleParam b) ((surjective_cycleParam 0).comp (surjective_arcTimeMap b k hk hk')) (by
      intro s t
      rw [Function.comp_apply,Function.comp_apply,cycleParam_fibers,cycleParam_fibers]
      have hinj := (arcTime_strictMono b k hk hk').injective
      have hst : arcTimeMap b k hk hk' s=arcTimeMap b k hk hk' t ↔ s=t :=
        ⟨fun h => Subtype.ext (hinj (congrArg Subtype.val h)),fun h => congrArg (arcTimeMap b k hk hk') h⟩
      have hzero (s : CycleTime b) : (arcTimeMap b k hk hk' s).val=0 ↔ s.val=0 := by
        change arcTime b k s.val=0 ↔ _
        exact ⟨fun h => hinj (h.trans (arcTime_zero b k).symm),fun h => h.symm ▸ arcTime_zero b k⟩
      have hend (s : CycleTime b) : (arcTimeMap b k hk hk' s).val=(0+3:ℕ) ↔ s.val=(b+3:ℕ) := by
        change arcTime b k s.val=(0+3:ℕ) ↔ _
        have he := arcTime_end b k hk'
        exact ⟨fun h => hinj (h.trans he.symm),fun h => by rw [h]; exact he⟩
      simp only [hst,hzero,hend])

theorem arcCycleHomeo_param (b k : ℕ) (hk : 0<k) (hk' : k<b+3) (t : CycleTime b) :
    arcCycleHomeo b k hk hk' (cycleParam b t)=cycleParam 0 (arcTimeMap b k hk hk' t) :=
  homeoOfSameFibers_apply _ _ _ _ _ _ _ t

end
end RandomThresholds.LocalGlobal
