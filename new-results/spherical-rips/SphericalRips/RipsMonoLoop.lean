import SphericalRips.RipsMonoOrient
import SphericalRips.RipsFinal

/-!
# The boundary loop of the balancing pentagon

The balancing pentagon `P_*` of `X^*_d` is the image of the balancing pentagon of the regular
pentagon under the lift of weights `liftVec` (ring weights scaled by a positive constant,
apex weights fixed; `liftVec_inl`, `liftVec_inr`, `balanced_liftVec`). Its vertices are the
lifts of the five vertices `pentVtx a` of the regular pentagon (module `RipsFinal`); the vertex
`pentVtx a` vanishes at two ring labels. Going around the boundary of `P_*`,

  `V₀ → V₂ → V₄ → V₁ → V₃ → V₀`,

consecutive vertices share a vanishing ring label (`2, 4, 1, 3, 0`), so each edge lies in the
boundary of `P_*`; in ring labels, the supports of the successive vertices are
`{1,3,4}, {0,1,3}, {0,2,3}, {0,2,4}, {1,2,4}`, the positive bases of `lem:monodromy`.

With the centred pentagon `pentDisk` of module `RipsMonoOrient` and its gauge `μ`, this gives
an explicit loop `pentLoop k` in the boundary circle `∂P = {μ = 1}` of the fibre, running once
along the five edges (`edgePath`, `edgePath_coe`); it is the loop through which the attaching
map is compared with a loop of regular simplices in the pentagon loop hypothesis
(`SphericalRips.Mono.PentagonLoop`). That hypothesis, the geometric content of
`lem:monodromy`, is not discharged in this module; for the concrete `Y_d` it is discharged by the
`loop` field of `Yd.pentagonFrameData` (module `RipsYdHom`).
-/

noncomputable section

open Real Finset Module SphericalRips.AttHom

namespace SphericalRips.Mono

/-! ### Lifting ring weights -/

/-- The lift of ring weights of the regular pentagon to weights on `X^*_d` (iterating the lift of
the zero slice, `liftWeights`). -/
def liftVec : (k : ℕ) → (ZMod 5 → ℝ) → CIdx k → ℝ
  | 0, w => Sum.elim w fun j => j.elim0
  | k + 1, w => liftWeights (critA (k + 1)) (liftVec k w) ∘ critIdxSucc k

theorem balanced_liftVec {w : ZMod 5 → ℝ} (hw : Balanced (poly 5) w) :
    ∀ k, Balanced (critM k) (liftVec k w)
  | 0 => by
    obtain ⟨h0, h1, h2⟩ := hw
    refine ⟨fun I => ?_, ?_, ?_⟩
    · rcases I with a | j
      · exact h0 a
      · exact j.elim0
    · rw [Fintype.sum_sum_type]
      simp only [liftVec, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact h1
    · rw [Fintype.sum_sum_type]
      simp only [liftVec, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact h2
  | k + 1 => by
    have hl := (balanced_lift_iff (critM k) (critA_pos (k + 1)) (critA_lt_one k) _).mpr
      ⟨liftVec k w, balanced_liftVec hw k, rfl⟩
    exact balanced_comp_bijective (critIdxSucc_bijective k) hl

/-- On the ring, the lift scales the weights by a fixed positive constant. -/
theorem liftVec_inl : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ w a, liftVec k w (.inl a) = c * w a
  | 0 => ⟨1, one_pos, fun w a => by simp [liftVec]⟩
  | k + 1 => by
    obtain ⟨c, hc, h⟩ := liftVec_inl k
    have := critA_pos (k + 1)
    refine ⟨c / (1 + critA (k + 1)), by positivity, fun w a => ?_⟩
    change liftWeights (critA (k + 1)) (liftVec k w) (some (.inl a)) = _
    simp only [liftWeights, h]; ring

/-- On the apices, the lift does not depend on the ring weights. -/
theorem liftVec_inr : ∀ k (w w' : ZMod 5 → ℝ) (j : Fin k),
    liftVec k w (.inr j) = liftVec k w' (.inr j)
  | 0, _, _, j => j.elim0
  | k + 1, w, w', j => by
    change liftWeights (critA (k + 1)) (liftVec k w) (critIdxSucc k (.inr j)) =
      liftWeights (critA (k + 1)) (liftVec k w') (critIdxSucc k (.inr j))
    induction j using Fin.lastCases with
    | last => simp [critIdxSucc, liftWeights]
    | cast j =>
      simp only [critIdxSucc, Fin.lastCases_castSucc, liftWeights]
      rw [liftVec_inr k w w' j]

/-- The lift is affine. -/
theorem liftVec_lineMap : ∀ k (w w' : ZMod 5 → ℝ) (s : ℝ),
    liftVec k ((1 - s) • w + s • w') = (1 - s) • liftVec k w + s • liftVec k w'
  | 0, w, w', s => by
    funext I; rcases I with a | j
    · rfl
    · exact j.elim0
  | k + 1, w, w', s => by
    funext I
    change liftWeights (critA (k + 1)) (liftVec k ((1 - s) • w + s • w')) (critIdxSucc k I) =
      (1 - s) * liftWeights (critA (k + 1)) (liftVec k w) (critIdxSucc k I) +
        s * liftWeights (critA (k + 1)) (liftVec k w') (critIdxSucc k I)
    rw [liftVec_lineMap k w w' s]
    rcases critIdxSucc k I with _ | J
    · simp only [liftWeights]; ring
    · simp only [liftWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Points of the boundary circle -/

/-- The gauge of the centred pentagon. -/
abbrev pentGauge (k : ℕ) : pentDir k → ℝ := gauge (pentDisk k)

/-- A weight vector of `P_*` with a vanishing coordinate lies on the boundary circle. -/
theorem pentGauge_eq_one {k : ℕ} {v : pentDir k} (hv : v ∈ pentDisk k) {I : CIdx k}
    (hI : pentBary k I + (v : CIdx k → ℝ) I = 0) : pentGauge k v = 1 := by
  refine le_antisymm (gauge_le_one_of_mem hv) (not_lt.mp fun hlt => ?_)
  obtain ⟨b, hb0, hb1, u, hu, rfl⟩ :=
    exists_lt_of_gauge_lt (absorbent_nhds_zero (pentDisk_mem_nhds k)) hlt
  have h1 := hu I
  have h2 := pentBary_pos k I
  change pentBary k I + b * (u : CIdx k → ℝ) I = 0 at hI
  nlinarith

/-- The centred point of the balanced vector `liftVec k w` of `P_*`. -/
def centred (k : ℕ) {w : ZMod 5 → ℝ} (hw : Balanced (poly 5) w) : pentDir k :=
  ⟨liftVec k w - pentBary k, by
    have hb := critDep_pentBary k
    have hl : critDep k (liftVec k w) = (0, 1) := by
      obtain ⟨-, h1, h0⟩ := balanced_liftVec hw k
      rw [critDep_apply]; exact Prod.ext h0 h1
    change critDep k (liftVec k w - pentBary k) = 0
    rw [map_sub, hl, hb, sub_self]⟩

theorem centred_mem_pentDisk (k : ℕ) {w : ZMod 5 → ℝ} (hw : Balanced (poly 5) w) :
    centred k hw ∈ pentDisk k := fun I => by
  change 0 ≤ pentBary k I + (liftVec k w I - pentBary k I)
  rw [add_sub_cancel]; exact (balanced_liftVec hw k).1 I

/-- A balanced ring weight vector with a vanishing coordinate gives a point of `∂P`. -/
def bdryPt (k : ℕ) {w : ZMod 5 → ℝ} (hw : Balanced (poly 5) w) {z : ZMod 5} (hz : w z = 0) :
    sphereIn (pentGauge k) :=
  ⟨⟨centred k hw, gauge_le_one_of_mem (centred_mem_pentDisk k hw)⟩,
    pentGauge_eq_one (I := .inl z) (centred_mem_pentDisk k hw) (by
      obtain ⟨c, -, hc⟩ := liftVec_inl k
      change pentBary k (.inl z) + (liftVec k w (.inl z) - pentBary k (.inl z)) = 0
      rw [add_sub_cancel, hc, hz, mul_zero])⟩

theorem bdryPt_coe (k : ℕ) {w : ZMod 5 → ℝ} (hw : Balanced (poly 5) w) {z : ZMod 5}
    (hz : w z = 0) : ((bdryPt k hw hz : Disk (pentGauge k)) : pentDir k) = centred k hw := rfl

/-! ### The vertices and edges of `P_*` -/

/-- The vertex `pentVtx a` of the balancing pentagon of the regular pentagon, as ring weights. -/
def pv (a : Fin 5) : ZMod 5 → ℝ := pentVtx a

theorem balanced_pentVtx (a : Fin 5) : Balanced (poly 5) (pv a) := (pentVtx_isVertex a).1

/-- The convex combination `(1 - s) V_a + s V_b` of two vertices of the regular pentagon's
balancing pentagon (indexed by `Fin 5`). -/
def edgeWF (a b : Fin 5) (s : ℝ) : Fin 5 → ℝ := (1 - s) • pentVtx a + s • pentVtx b

theorem balanced_edgeWF (a b : Fin 5) {s : ℝ} (hs : s ∈ unitInterval) :
    Balanced (poly 5) (edgeWF a b s) := by
  obtain ⟨ha0, ha1, ha2⟩ := (pentVtx_isVertex a).1
  obtain ⟨hb0, hb1, hb2⟩ := (pentVtx_isVertex b).1
  obtain ⟨hs0, hs1⟩ := hs
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [edgeWF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := ha0 i; have := hb0 i; nlinarith
  · simp only [edgeWF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha1, hb1]; ring
  · simp only [edgeWF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, ← smul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ha2, hb2]
    simp

/-- The convex combination `(1 - s) V_a + s V_b`, as ring weights. -/
def edgeW (a b : Fin 5) (s : ℝ) : ZMod 5 → ℝ := edgeWF a b s

theorem edgeW_eq (a b : Fin 5) (s : ℝ) : edgeW a b s = (1 - s) • pv a + s • pv b := by
  funext i; rfl

theorem balanced_edgeW (a b : Fin 5) {s : ℝ} (hs : s ∈ unitInterval) :
    Balanced (poly 5) (edgeW a b s) :=
  balanced_edgeWF a b hs

/-- The vertex of `∂P` lifted from the vertex `pentVtx a`, with vanishing ring label `z`. -/
def vtxPt (k : ℕ) (a : Fin 5) {z : ZMod 5} (hz : pv a z = 0) : sphereIn (pentGauge k) :=
  bdryPt k (balanced_pentVtx a) hz

/-- **An edge of `P_*`**: the segment from the lifted vertex `V_a` to the lifted vertex `V_b`,
which share the vanishing ring label `z`, as a path in the boundary circle `∂P`. -/
def edgePath (k : ℕ) (a b : Fin 5) {z : ZMod 5} (ha : pv a z = 0) (hb : pv b z = 0) :
    Path (vtxPt k a ha) (vtxPt k b hb) where
  toFun s := bdryPt k (balanced_edgeW a b s.2) (z := z) (by
    change (1 - (s : ℝ)) * pv a z + (s : ℝ) * pv b z = 0
    rw [ha, hb]; ring)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.subtype_mk ?_ _
    simp_rw [edgeW_eq, liftVec_lineMap]
    fun_prop
  source' := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change liftVec k (edgeW a b 0) - pentBary k = liftVec k (pv a) - pentBary k
    simp [edgeW_eq]
  target' := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change liftVec k (edgeW a b 1) - pentBary k = liftVec k (pv b) - pentBary k
    simp [edgeW_eq]

/-- Along the edge, the weight vector of `P_*` is `(1 - s) V_a + s V_b`. -/
theorem edgePath_coe (k : ℕ) (a b : Fin 5) {z : ZMod 5} (ha : pv a z = 0)
    (hb : pv b z = 0) (s : unitInterval) :
    pentBary k + (((edgePath k a b ha hb s : Disk (pentGauge k)) : pentDir k) : CIdx k → ℝ) =
      (1 - (s : ℝ)) • liftVec k (pv a) + (s : ℝ) • liftVec k (pv b) := by
  change pentBary k + (liftVec k (edgeW a b s) - pentBary k) = _
  rw [add_sub_cancel, edgeW_eq, liftVec_lineMap]

theorem pv_zero_2 : pv 0 (2 : ZMod 5) = 0 := rfl
theorem pv_two_2 : pv 2 (2 : ZMod 5) = 0 := rfl
theorem pv_two_4 : pv 2 (4 : ZMod 5) = 0 := rfl
theorem pv_four_4 : pv 4 (4 : ZMod 5) = 0 := rfl
theorem pv_four_1 : pv 4 (1 : ZMod 5) = 0 := rfl
theorem pv_one_1 : pv 1 (1 : ZMod 5) = 0 := rfl
theorem pv_one_3 : pv 1 (3 : ZMod 5) = 0 := rfl
theorem pv_three_3 : pv 3 (3 : ZMod 5) = 0 := rfl
theorem pv_three_0 : pv 3 (0 : ZMod 5) = 0 := rfl
theorem pv_zero_0 : pv 0 (0 : ZMod 5) = 0 := rfl

/-- The base vertex `V₀` of the boundary loop. -/
def pentLoopBase (k : ℕ) : sphereIn (pentGauge k) := vtxPt k 0 pv_zero_2

/-- **The boundary loop of the balancing pentagon** `V₀ → V₂ → V₄ → V₁ → V₃ → V₀` in the
boundary circle `∂P` of the fibre. -/
def pentLoop (k : ℕ) : Path (pentLoopBase k) (pentLoopBase k) :=
  ((((edgePath k 0 2 pv_zero_2 pv_two_2).trans
    ((edgePath k 2 4 pv_two_4 pv_four_4).cast rfl rfl)).trans
    ((edgePath k 4 1 pv_four_1 pv_one_1).cast rfl rfl)).trans
    ((edgePath k 1 3 pv_one_3 pv_three_3).cast rfl rfl)).trans
    ((edgePath k 3 0 pv_three_0 pv_zero_0).cast rfl (by
      apply Subtype.ext; apply Subtype.ext; rfl))

end SphericalRips.Mono
