module

public import NeuralCodes.GridGeometry
public import NeuralCodes.GridWeights

/-!
# From a grid witness to a contraction

For Lemma 4.2, interpolate the labels in the simplex with continuous weights on
space-time nodes. The support of the interpolation lies in a common face. On the
initial slice the support lies in the starting face, so a straight-line homotopy
connects the identity to the initial slice.
-/

@[expose] public section

noncomputable section

namespace NeuralCodes.Grid

open scoped ContinuousMap

variable {n m : ℕ} {K : Complex n}

private theorem geom_mem {x : E n} :
    x ∈ geomReal K ↔ x ∈ simplexPts ∧ posSet x ∈ K :=
  mem_cellUnion

private theorem in_face {x : E n} {σ : Finset (Fin n)}
    (hx : x ∈ simplexPts) (hs : σ ∈ K) (h : posSet x ⊆ σ) : x ∈ geomReal K :=
  geom_mem.mpr ⟨hx, (K.isRelLowerSet_faces hs).2 h (posSet_nonempty hx)⟩

private theorem segment_mem (x y : geomReal K) (h : posSet y.val ⊆ posSet x.val)
    (t : unitInterval) :
    (1 - t.val) • x.val + t.val • y.val ∈ geomReal K := by
  obtain ⟨hx, hs⟩ := geom_mem.mp x.property
  have hy := (geom_mem.mp y.property).1
  refine in_face (combo_mem_simplexPts hx hy (sub_nonneg.mpr t.property.2)
    t.property.1 (sub_add_cancel _ _)) hs ?_
  intro i hi
  by_contra hn
  have hn' : i ∉ posSet y.val := mt (@h i) hn
  have hp := mem_posSet.mp hi
  simp [PiLp.add_apply, PiLp.smul_apply, eq_zero_of_notMem_posSet hx hn,
    eq_zero_of_notMem_posSet hy hn'] at hp

private theorem homotopic_id (g : C(geomReal K, geomReal K))
    (h : ∀ x, posSet (g x).val ⊆ posSet x.val) :
    (ContinuousMap.id _).Homotopic g := by
  refine ⟨{
    toFun := fun z => ⟨_, segment_mem z.2 (g z.2) (h z.2) z.1⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    fun_prop
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

private theorem vertex_mem {v : Fin n} (hv : {v} ∈ K) : indicator {v} ∈ geomReal K := by
  refine in_face ⟨?_, ?_⟩ hv ?_
  · intro i
    simp [indicator]
    split <;> norm_num
  · simp [indicator]
  · intro i hi
    by_contra hn
    have hp := mem_posSet.mp hi
    simp [indicator, show i ≠ v from mt Finset.mem_singleton.mpr hn] at hp

private theorem eq_vertex {x : E n} {v : Fin n} (hx : x ∈ simplexPts)
    (h : posSet x ⊆ {v}) : x = indicator {v} := by
  have hz (i : Fin n) (hi : i ≠ v) : x i = 0 :=
    eq_zero_of_notMem_posSet hx fun hh => hi (Finset.mem_singleton.mp (h hh))
  have hv : x v = 1 := by
    rw [← hx.2, Finset.sum_eq_single v (fun i _ hi => hz i hi) (by simp)]
  apply PiLp.ext
  intro i
  by_cases hi : i = v
  · simp [indicator, hi, hv]
  · simp [indicator, hi, hz i hi]

private theorem contraction {v : Fin n} (hv : {v} ∈ K)
    (H : unitInterval × geomReal K → E n) (hc : Continuous H)
    (hm : ∀ z, H z ∈ geomReal K)
    (hs : ∀ x, posSet (H (0, x)) ⊆ posSet x.val)
    (he : ∀ x, posSet (H (1, x)) ⊆ {v}) : IsContractible K := by
  let g : C(geomReal K, geomReal K) :=
    ⟨fun x => ⟨H (0, x), hm _⟩, (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_geomReal K
  refine e.contractibleSpace_iff.mp ((contractible_iff_id_nullhomotopic _).mpr
    ⟨⟨_, vertex_mem hv⟩, (homotopic_id g hs).trans ?_⟩)
  exact ⟨{
    toFun := fun z => ⟨H z, hm z⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun x => rfl
    map_one_left := fun x => Subtype.ext (eq_vertex (geom_mem.mp (hm _)).1 (he x)) }⟩

/-- Each coordinate is the sum of the weights at sites carrying that label. -/
private def mix (f : Site K m → Fin n) (z : unitInterval × cube K) : E n :=
  WithLp.toLp 2 fun i => ∑ p : Site K m, if f p = i then weight p z else 0

private theorem continuous_mix (hm : 0 < m) (f : Site K m → Fin n) : Continuous (mix f) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro p _
  by_cases he : f p = i
  · simpa only [ite_eq_left he] using continuous_weight hm p
  · simp only [ite_eq_right he]
    exact continuous_const

private theorem mix_simplex (hm : 0 < m) (f : Site K m → Fin n) (z : unitInterval × cube K) :
    mix f z ∈ simplexPts := by
  constructor
  · intro i
    apply Finset.sum_nonneg
    intro p _
    split
    · exact weight_nonneg p z
    · exact le_rfl
  · simp only [mix, PiLp.toLp_apply]
    rw [Finset.sum_comm]
    simpa using sum_weight hm z

private theorem mix_support (f : Site K m → Fin n) (z : unitInterval × cube K)
    {σ : Finset (Fin n)} (h : ∀ p, 0 < weight p z → f p ∈ σ) : posSet (mix f z) ⊆ σ := by
  intro i hi
  by_contra hn
  apply (mem_posSet.mp hi).not_ge
  apply Finset.sum_nonpos
  intro p _
  split
  · next he => exact not_lt.mp fun hp => hn (he ▸ h p hp)
  · exact le_rfl

/-- **Lemma 4.2, soundness of grid witnesses.** Every accepted labeling yields a
contraction of the realization of the given complex. -/
theorem isContractible_of_witness (h : Witness K m) : IsContractible K := by
  obtain ⟨hm, v, f, hv, hzero, hone, hface⟩ := h
  let g : Site K m → Fin n := fun p => f p.1 p.2
  let toGrid : unitInterval × geomReal K → unitInterval × cube K :=
    fun z => (z.1, normalize K z.2)
  refine contraction hv (mix g ∘ toGrid)
    ((continuous_mix hm g).comp (continuous_fst.prodMk ((normalize K).continuous.comp
      continuous_snd))) ?_ ?_ ?_
  · intro z
    obtain ⟨p, hp⟩ := exists_weight_pos hm (toGrid z)
    obtain ⟨σ, hs, hσ⟩ := hface p.1 p.2
    refine in_face (mix_simplex hm g (toGrid z)) hs (mix_support _ _ ?_)
    intro q hq
    obtain ⟨hnear, hclose⟩ := near_of_weight_pos hp hq
    exact hσ q.1 q.2 hnear hclose
  · intro x
    refine mix_support g (0, normalize K x) ?_
    intro p hp
    rw [← posSet_normalize K x]
    apply supp_subset_of_weight_pos hp
    change f p.1 p.2 ∈ _
    rw [time_zero_of_weight_pos hp]
    exact hzero p.1
  · intro x
    refine mix_support g (1, normalize K x) ?_
    intro p hp
    change f p.1 p.2 ∈ _
    rw [time_one_of_weight_pos hp, hone]
    exact Finset.mem_singleton_self _

end NeuralCodes.Grid
