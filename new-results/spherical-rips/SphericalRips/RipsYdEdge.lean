import SphericalRips.RipsYdFrame
import SphericalRips.RipsAttachCrit
import SphericalRips.RipsMonoLoop

/-!
# The boundary of the balancing pentagon of `X^*_d` and its colourings

Manuscript, Lemma `lem:monodromy` and its proof. Let `n = k + 1`, `d = k + 2`, and let `P_*` be the
balancing pentagon of `X^*_d` (labels `ZMod 5 ⊕ Fin k`, ring and apices). Its vertices are the
lifts `vtxW k b = liftVec k (pv b)` of the vertices of the balancing pentagon of the regular
pentagon; `vtxW k b` vanishes exactly at the ring labels `b` and `b + 2` (`vtxW_ne_zero_iff`).
Going around `∂P_*` along the edges `V_{2j} → V_{2j+2}` (`j = 0, …, 4`), the ring label
`2j + 2` carries no weight on the whole `j`-th edge.

* `edgePt k j s`: the point `(1 - s) V_{2j} + s V_{2j+2}` of the boundary circle of the fibre
  `P_* - ctr` of `D_*`; `ydLoop k`: the loop through the five edges.
* `xz k z`: the points of `X^*_d` with the point of the weightless ring label `z` replaced by a
  neighbouring point; it has `d + 2` distinct points, so it is pentagon-free, and with the weights
  of an edge it is a point of the labelled balanced space (`mem_balLab_xz`) carrying the law of
  the fibre point (`mass_xz`).
* `isColoring_of_pair`, `isColoring_edge`, `sptCol_edge`: the positive bases among the labels of
  an edge are its two vertex supports, so the two ring labels `2j` and `2j + 4` exchanged along
  the edge form one group of Lemma `lem:colors`; the colouring `tupCol k j` (ring groups coloured
  `j, j + 1, j + 2` mod `3`, apex `i` coloured `3 + i`) colours every support along the edge.
-/

noncomputable section

open Finset Topology Real TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
  TopComb.Rips.Plateau
open scoped RealInnerProductSpace

namespace SphericalRips.Yd

open SphericalRips.Law SphericalRips.Mono SphericalRips.Attach SphericalRips.AttHom

/-! ## The vertices of the balancing pentagon -/

section Vertices

theorem zmod_ne : ∀ a : ZMod 5, a ≠ a + 2 ∧ a + 4 ≠ a + 2 ∧ a ≠ a + 4 ∧ a + 1 ≠ a := by
  decide

theorem pv_self (b : ZMod 5) : pv b b = 0 := by fin_cases b <;> rfl

theorem pv_add_two (b : ZMod 5) : pv b (b + 2) = 0 := by fin_cases b <;> rfl

theorem pv_eq (b r : ZMod 5) : pv b r = pentVtx 0 (r - b) := by
  fin_cases b <;> fin_cases r <;> rfl

theorem pentVtx_zero_pos (d : ZMod 5) (h : d ≠ 0) (h' : d ≠ 2) : 0 < pentVtx 0 d := by
  have hs : 0 < pentVtxS := by unfold pentVtxS; positivity
  have ht : 0 < pentVtxT := by unfold pentVtxT; nlinarith [sqrt5_lt_three]
  fin_cases d <;> first | exact absurd rfl h | exact absurd rfl h' | simp [pentVtx, hs, ht]

theorem pv_pos (b r : ZMod 5) (h1 : r ≠ b) (h2 : r ≠ b + 2) : 0 < pv b r := by
  rw [pv_eq]
  refine pentVtx_zero_pos _ (sub_ne_zero.mpr h1) fun h => h2 ?_
  rw [← h]; ring

theorem liftVec_inr_pos : ∀ (k : ℕ) (w : ZMod 5 → ℝ) (j : Fin k), 0 < liftVec k w (.inr j)
  | 0, _, j => j.elim0
  | k + 1, w, j => by
    have ha := critA_pos (k + 1)
    change 0 < liftWeights (critA (k + 1)) (liftVec k w) (critIdxSucc k (.inr j))
    induction j using Fin.lastCases with
    | last => simp only [critIdxSucc, Fin.lastCases_last, liftWeights]; positivity
    | cast j =>
      have := liftVec_inr_pos k w j
      simp only [critIdxSucc, Fin.lastCases_castSucc, liftWeights]; positivity

/-- The vertex `V_b` of the balancing pentagon `P_*` of `X^*_d`. -/
def vtxW (k : ℕ) (b : ZMod 5) : CIdx k → ℝ := liftVec k (pv b)

theorem vtxW_balanced (k : ℕ) (b : ZMod 5) : Balanced (critM k) (vtxW k b) :=
  balanced_liftVec (balanced_pentVtx b) k

/-- **The zero pattern of the vertices**: `V_b` vanishes exactly at the ring labels `b, b + 2`. -/
theorem vtxW_ne_zero_iff (k : ℕ) (b : ZMod 5) (I : CIdx k) :
    vtxW k b I ≠ 0 ↔ I ≠ .inl b ∧ I ≠ .inl (b + 2) := by
  rcases I with r | j
  · obtain ⟨c, hc, h⟩ := liftVec_inl k
    rw [vtxW, h]
    constructor
    · intro hne
      refine ⟨fun e => hne ?_, fun e => hne ?_⟩
      · cases e; rw [pv_self, mul_zero]
      · cases e; rw [pv_add_two, mul_zero]
    · rintro ⟨h1, h2⟩
      exact (mul_pos hc (pv_pos b r (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl)))).ne'
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, iff_true]
    exact (liftVec_inr_pos k _ j).ne'

theorem vtxW_self (k : ℕ) (b : ZMod 5) : vtxW k b (.inl b) = 0 := by
  by_contra h; exact ((vtxW_ne_zero_iff k b _).mp h).1 rfl

theorem vtxW_add_two (k : ℕ) (b : ZMod 5) : vtxW k b (.inl (b + 2)) = 0 := by
  by_contra h; exact ((vtxW_ne_zero_iff k b _).mp h).2 rfl

/-- The first vertex `2j` of the `j`-th edge. -/
def ea (j : ℕ) : ZMod 5 := ((2 * j : ℕ) : ZMod 5)

theorem ea_succ (j : ℕ) : ea (j + 1) = ea j + 2 := by
  simp only [ea]; push_cast; ring

theorem ea_five : ea 4 + 2 = ea 0 := by decide

/-- The weights `(1 - s) V_{2j} + s V_{2j+2}` along the `j`-th edge of `P_*`. -/
def edgeWt (k j : ℕ) (s : ℝ) : CIdx k → ℝ := (1 - s) • vtxW k (ea j) + s • vtxW k (ea j + 2)

theorem edgeWt_balanced (k j : ℕ) {s : ℝ} (hs : s ∈ unitInterval) :
    Balanced (critM k) (edgeWt k j s) := by
  obtain ⟨ha0, ha1, ha2⟩ := vtxW_balanced k (ea j)
  obtain ⟨hb0, hb1, hb2⟩ := vtxW_balanced k (ea j + 2)
  obtain ⟨hs0, hs1⟩ := hs
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [edgeWt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := ha0 i; have := hb0 i; nlinarith
  · simp only [edgeWt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha1, hb1]; ring
  · simp only [edgeWt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, ← smul_smul]
    rw [sum_add_distrib, ← smul_sum, ← smul_sum, ha2, hb2]
    simp

theorem edgeWt_zero (k j : ℕ) (s : ℝ) : edgeWt k j s (.inl (ea j + 2)) = 0 := by
  simp [edgeWt, vtxW_self, vtxW_add_two]

theorem edgeWt_at_zero (k j : ℕ) : edgeWt k j 0 = vtxW k (ea j) := by simp [edgeWt]

theorem edgeWt_at_one (k j : ℕ) : edgeWt k j 1 = vtxW k (ea j + 2) := by simp [edgeWt]

theorem continuous_edgeWt (k j : ℕ) : Continuous fun s : ℝ => edgeWt k j s := by
  unfold edgeWt; fun_prop

end Vertices

/-! ## The boundary circle of the fibre -/

section Plane

variable (k : ℕ)

theorem isBal_of_balanced {ι : Type*} [Fintype ι] {m : ℕ} {x : ι → Eu m} {p : ι → ℝ}
    (h : Balanced x p) : IsBal x univ p :=
  ⟨h.1, fun i hi => absurd (mem_univ i) hi, h.2.1, h.2.2⟩

/-- **The affine dependences of `X^*_d` vanish on the apices.** -/
theorem plane_apex_eq_zero {v : CIdx k → ℝ} (hv : v ∈ plane (critM k)) (j : Fin k) :
    v (.inr j) = 0 := by
  rw [plane_critM_eq] at hv
  have h := (pentBasis k).sum_repr ⟨v, hv⟩
  have h2 := congrArg (fun u : pentDir k => (u : CIdx k → ℝ) (.inr j)) h
  simp only [Fin.sum_univ_two, pentBasis_apply, Submodule.coe_add, Submodule.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, pentVec] at h2
  simpa [ringVec] using h2.symm

theorem sub_ctr_mem {W : CIdx k → ℝ} (hW : Balanced (critM k) W) :
    W - ctr (critData k).inj ∈ plane (critM k) := by
  have hc := ctr_isBal (critData k).inj (critData k).intPt
  refine ⟨fun i hi => absurd (mem_univ i) hi, ?_, ?_⟩
  · simp only [Pi.sub_apply, sum_sub_distrib, hW.2.1, hc.2.2.1, sub_self]
  · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, hW.2.2, hc.2.2.2, sub_self]

/-- A balanced weight vector of `X^*_d` with a vanishing coordinate, as a point of the boundary
circle of the fibre `P_* - ctr` of `D_*`. -/
def bdPt {W : CIdx k → ℝ} (hW : Balanced (critM k) W) {e : CIdx k} (he : W e = 0) :
    sphereIn (pGauge (critData k).inj) :=
  ⟨⟨⟨W - ctr (critData k).inj, sub_ctr_mem k hW⟩,
    (mem_diskSet_pGauge_iff _ (critData k).intPt _).mpr (by
      simpa using isBal_of_balanced hW)⟩,
    (pGauge_eq_one_iff _ (critData k).intPt _ (by simpa using isBal_of_balanced hW)).mpr
      ⟨e, by simpa using he⟩⟩

theorem ctr_add_bdPt {W : CIdx k → ℝ} (hW : Balanced (critM k) W) {e : CIdx k}
    (he : W e = 0) :
    ctr (critData k).inj + (((bdPt k hW he : Disk (pGauge (critData k).inj)) :
      plane (critM k)) : CIdx k → ℝ) = W := by
  change ctr (critData k).inj + (W - ctr (critData k).inj) = W
  abel

/-- The point `(1 - s) V_{2j} + s V_{2j+2}` of the `j`-th edge of `∂P_*`. -/
def edgePt (j : ℕ) (s : unitInterval) : sphereIn (pGauge (critData k).inj) :=
  bdPt k (edgeWt_balanced k j s.2) (edgeWt_zero k j s)

theorem ctr_add_edgePt (j : ℕ) (s : unitInterval) :
    ctr (critData k).inj + (((edgePt k j s : Disk (pGauge (critData k).inj)) :
      plane (critM k)) : CIdx k → ℝ) = edgeWt k j s :=
  ctr_add_bdPt k _ _

/-- **The `j`-th edge of `∂P_*`**, a path in the boundary circle of the fibre. -/
def edgeP (j : ℕ) : Path (edgePt k j 0) (edgePt k j 1) where
  toFun := edgePt k j
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    exact ((continuous_edgeWt k j).comp continuous_subtype_val).sub continuous_const
  source' := rfl
  target' := rfl

theorem edgePt_junction (j : ℕ) : edgePt k j 1 = edgePt k (j + 1) 0 := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  change edgeWt k j 1 - _ = edgeWt k (j + 1) 0 - _
  rw [edgeWt_at_one, edgeWt_at_zero, ea_succ]

theorem edgePt_close : edgePt k 4 1 = edgePt k 0 0 := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  change edgeWt k 4 1 - _ = edgeWt k 0 0 - _
  rw [edgeWt_at_one, edgeWt_at_zero, ea_five]

/-- **The boundary loop of the fibre** `V₀ → V₂ → V₄ → V₁ → V₃ → V₀` of `∂P_*`. -/
def ydLoop : Path (edgePt k 0 0) (edgePt k 0 0) :=
  ((((edgeP k 0).trans ((edgeP k 1).cast (edgePt_junction k 0) rfl)).trans
    ((edgeP k 2).cast (edgePt_junction k 1) rfl)).trans
    ((edgeP k 3).cast (edgePt_junction k 2) rfl)).trans
    ((edgeP k 4).cast (edgePt_junction k 3) (edgePt_close k).symm)

end Plane

/-! ## The tuples along an edge -/

section Tuples

variable (k : ℕ)

/-- The labels `Fin (d + 3)` of the tuples, identified with the labels of `X^*_d`. -/
def εk : Fin (k + 5) ≃ CIdx k := (Fintype.equivFinOfCardEq (card_critIdx k)).symm

/-- The label `z` moved to its neighbour `z + 1`. -/
def rz (z : ZMod 5) (I : CIdx k) : CIdx k := if I = .inl z then .inl (z + 1) else I

/-- The points of `X^*_d` with the point of ring label `z` replaced by its neighbour. -/
def xz (z : ZMod 5) : Fin (k + 5) → Eu (k + 2) := fun i => critM k (rz k z (εk k i))

theorem xz_mem_bandTup (z : ZMod 5) : xz k z ∈ bandTup (k + 2) (Fin (k + 5)) (αs k) := by
  refine ⟨fun i => critM_unit k _, fun i j _ => ?_⟩
  by_cases h : rz k z (εk k i) = rz k z (εk k j)
  · simp only [xz, h, real_inner_self_eq_norm_sq]
    rw [critM_unit k]
    nlinarith [(bandParam_αs k).1]
  · exact critM_pairBound k _ _ h

theorem card_image_xz_le (z : ZMod 5) : (univ.image (xz k z)).card ≤ k + 4 := by
  classical
  have hsub : univ.image (xz k z) ⊆ (univ.erase (.inl z : CIdx k)).image (critM k) := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨rz k z (εk k i), mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩
    unfold rz; split_ifs with h
    · exact fun e => (zmod_ne z).2.2.2 (Sum.inl.inj e)
    · exact h
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem (mem_univ _), card_univ, card_critIdx]
  omega

theorem pentFree_xz (z : ZMod 5) : PentFreePts (univ.image (xz k z)) := by
  intro T hT hc
  have := (card_le_card hT).trans (card_image_xz_le k z)
  omega

theorem isBal_xz {W : CIdx k → ℝ} (hW : Balanced (critM k) W) {z : ZMod 5}
    (hz : W (.inl z) = 0) : IsBal (xz k z) univ fun i => W (εk k i) := by
  refine ⟨fun i => hW.1 _, fun i hi => absurd (mem_univ i) hi, ?_, ?_⟩
  · exact (Equiv.sum_comp (εk k) W).trans hW.2.1
  · refine (Equiv.sum_comp (εk k) fun I => W I • critM k (rz k z I)).trans ?_
    rw [← hW.2.2]
    refine sum_congr rfl fun I _ => ?_
    unfold rz; split_ifs with h
    · subst h; rw [hz, zero_smul, zero_smul]
    · rfl

theorem mem_balLab_xz {W : CIdx k → ℝ} (hW : Balanced (critM k) W) {z : ZMod 5}
    (hz : W (.inl z) = 0) :
    (xz k z, fun i => W (εk k i)) ∈ balLab (k + 2) (k + 5) (αs k) PentFreePts :=
  ⟨xz_mem_bandTup k z, pentFree_xz k z, isBal_xz k hW hz⟩

open scoped Classical in
/-- **The law of the tuple is the law of the weights on `X^*_d`.** -/
theorem mass_xz {W : CIdx k → ℝ} {z : ZMod 5} (hz : W (.inl z) = 0) (u : Eu (k + 2)) :
    mass (xz k z) (fun i => W (εk k i)) u = ∑ e, if critM k e = u then W e else 0 := by
  unfold mass
  refine (Equiv.sum_comp (εk k) fun I => if critM k (rz k z I) = u then W I else 0).trans ?_
  refine sum_congr rfl fun I _ => ?_
  by_cases h : I = .inl z
  · subst h; simp [hz]
  · simp [rz, h]

end Tuples

/-! ## Colourings of the edges -/

section Colors

/-- A label set of `m + 2` labels containing exactly two positive bases, which exchange two
labels `u₁, u₂`: a colouring giving `u₁, u₂` one colour and injective on both bases is a colouring
in the sense of Lemma `lem:colors`. -/
theorem isColoring_of_pair {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}
    (hN : NoSmall x S) (hS : S.card = m + 2) {u₁ u₂ : ι} (h₁ : u₁ ∈ S) (h₂ : u₂ ∈ S)
    (h12 : u₁ ≠ u₂) (hB₁ : IsPosBasis x (S.erase u₁)) (hB₂ : IsPosBasis x (S.erase u₂))
    {c : ι → Fin (m + 1)} (hc : c u₁ = c u₂) (hi₁ : Set.InjOn c (S.erase u₁))
    (hi₂ : Set.InjOn c (S.erase u₂)) : IsColoring x S c := by
  have hcard : ∀ u ∈ S, (S.erase u).card = m + 1 := fun u hu => by
    rw [card_erase_of_mem hu, hS]; rfl
  refine ⟨fun B hBS => ⟨fun hB => ?_, fun hT => ?_⟩, fun k => ?_⟩
  · by_cases e1 : B = S.erase u₁
    · subst e1; exact ⟨hcard u₁ h₁, hi₁⟩
    by_cases e2 : B = S.erase u₂
    · subst e2; exact ⟨hcard u₂ h₂, hi₂⟩
    exfalso
    have hne : S.erase u₁ ≠ S.erase u₂ := fun h => by
      have : u₁ ∈ S.erase u₂ := mem_erase.mpr ⟨h12, h₁⟩
      rw [← h] at this; exact notMem_erase u₁ S this
    exact basis_three hN subset_rfl hS hB hB₁ hB₂ hBS (erase_subset _ _) (erase_subset _ _) e1 e2
      hne
  · obtain ⟨u, hu, rfl⟩ := eq_erase_of_subset_card hBS (by rw [hT.1, hS])
    by_cases e1 : u = u₁
    · subst e1; exact hB₁
    by_cases e2 : u = u₂
    · subst e2; exact hB₂
    exfalso
    exact h12 (hT.2 (mem_coe.mpr (mem_erase.mpr ⟨Ne.symm e1, h₁⟩))
      (mem_coe.mpr (mem_erase.mpr ⟨Ne.symm e2, h₂⟩)) hc)
  · obtain ⟨i, hi, hik⟩ := (show IsTrans c (S.erase u₁) from ⟨hcard u₁ h₁, hi₁⟩).exists_mem k
    exact ⟨i, erase_subset _ _ hi, hik⟩

/-- The offsets of the ring colours relative to the first vertex `2j` of the edge. -/
def ringOff : ZMod 5 → ℕ := ![1, 2, 1, 0, 1]

/-- **The colour of a ring label on the `j`-th edge**: the groups `{2j+3}`, `{2j+4, 2j}`,
`{2j+1}` are coloured `j, j + 1, j + 2` mod `3`. -/
def ringCol (j : ℕ) (r : ZMod 5) : Fin 3 :=
  ⟨(j + ringOff (r - ea j)) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The three-cycle of the ring colours after one turn around `∂P_*`. -/
def ringShift : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2

theorem ringCol_inj : ∀ j : Fin 5, ∀ r s : ZMod 5, r ≠ ea j + 2 → r ≠ ea j → s ≠ ea j + 2 →
    s ≠ ea j → ringCol j r = ringCol j s → r = s := by decide

theorem ringCol_inj' : ∀ j : Fin 5, ∀ r s : ZMod 5, r ≠ ea j + 2 → r ≠ ea j + 4 →
    s ≠ ea j + 2 → s ≠ ea j + 4 → ringCol j r = ringCol j s → r = s := by decide

theorem ringCol_pair : ∀ j : Fin 5, ringCol j (ea j) = ringCol j (ea j + 4) := by decide

theorem ringCol_succ : ∀ j : Fin 4, ∀ r : ZMod 5, r ≠ ea j + 2 → r ≠ ea j + 4 →
    ringCol (j + 1) r = ringCol j r := by decide

theorem ringCol_close : ∀ r : ZMod 5, r ≠ 0 → r ≠ 2 → ringCol 4 r = ringShift (ringCol 0 r) := by
  decide

variable (k : ℕ)

/-- The colour of a ring group. -/
def ringC (c : Fin 3) : Fin (k + 3) := ⟨c, by omega⟩

/-- The colour of an apex. -/
def apexC (j : Fin k) : Fin (k + 3) := ⟨j + 3, by omega⟩

theorem ringC_injective : Function.Injective (ringC k) := fun a b h => by
  simp only [ringC, Fin.mk.injEq] at h; exact Fin.ext h

theorem apexC_injective : Function.Injective (apexC k) := fun a b h => by
  simp only [apexC, Fin.mk.injEq] at h; exact Fin.ext (by omega)

theorem ringC_ne_apexC (c : Fin 3) (j : Fin k) : ringC k c ≠ apexC k j := by
  simp only [ringC, apexC, ne_eq, Fin.mk.injEq]; omega

/-- The colouring of the labels of `X^*_d` on the `j`-th edge. -/
def edgeCol (j : ℕ) : CIdx k → Fin (k + 3) :=
  Sum.elim (fun r => ringC k (ringCol j r)) (apexC k)

theorem edgeCol_inj {j : ℕ} {A B : ZMod 5}
    (hT : ∀ r s, r ≠ A → r ≠ B → s ≠ A → s ≠ B → ringCol j r = ringCol j s → r = s)
    {I J : CIdx k} (hI : I ≠ .inl A ∧ I ≠ .inl B) (hJ : J ≠ .inl A ∧ J ≠ .inl B)
    (h : edgeCol k j I = edgeCol k j J) : I = J := by
  rcases I with r | a <;> rcases J with s | b <;>
    simp only [edgeCol, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hT r s (fun e => hI.1 (e ▸ rfl)) (fun e => hI.2 (e ▸ rfl)) (fun e => hJ.1 (e ▸ rfl))
      (fun e => hJ.2 (e ▸ rfl)) (ringC_injective k h)]
  · exact absurd h (ringC_ne_apexC k _ _)
  · exact absurd h.symm (ringC_ne_apexC k _ _)
  · rw [apexC_injective k h]

/-- The colouring of the tuple labels on the `j`-th edge. -/
def tupCol (j : ℕ) : Fin (k + 5) → Fin (k + 3) := fun i => edgeCol k j (εk k i)

theorem mem_erase_erase_iff {A B : CIdx k} (i : Fin (k + 5)) :
    i ∈ (univ.erase ((εk k).symm A)).erase ((εk k).symm B) ↔ εk k i ≠ A ∧ εk k i ≠ B := by
  simp only [mem_erase, mem_univ, and_true, ne_eq, Equiv.eq_symm_apply]
  tauto

/-- The support of the vertex `V_b` on the tuple labels. -/
theorem spt_vtxW (b : ZMod 5) :
    spt univ (fun i => vtxW k b (εk k i)) =
      (univ.erase ((εk k).symm (.inl (b + 2)))).erase ((εk k).symm (.inl b)) := by
  ext i
  rw [mem_erase_erase_iff, mem_spt, vtxW_ne_zero_iff]
  simp only [mem_univ, true_and]
  tauto

/-- The labels carrying weight on the `j`-th edge. -/
abbrev edgeS (j : ℕ) : Finset (Fin (k + 5)) := univ.erase ((εk k).symm (.inl (ea j + 2)))

theorem card_edgeS (j : ℕ) : (edgeS k j).card = k + 2 + 2 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

theorem isPosBasis_vtx {b z : ZMod 5} (hz : vtxW k b (.inl z) = 0) :
    IsPosBasis (xz k z) (spt univ fun i => vtxW k b (εk k i)) := by
  have hb := vtxW_balanced k b
  refine isPosBasis_spt_of_isVert ((bandParam_αs k).noSmall (xz_mem_bandTup k z) univ)
    ⟨isBal_xz k hb hz, ?_⟩
  have hmem : (εk k).symm (.inl b) ∈ univ.erase ((εk k).symm (.inl (b + 2))) :=
    mem_erase.mpr ⟨fun e => (zmod_ne b).1 (Sum.inl.inj ((εk k).symm.injective e)), mem_univ _⟩
  rw [spt_vtxW, card_erase_of_mem hmem, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  omega

/-- **The colouring of the `j`-th edge** (`j < 5`) is a colouring of its labels. -/
theorem isColoring_edge {j : ℕ} (hj : j < 5) :
    IsColoring (xz k (ea j + 2)) (edgeS k j) (tupCol k j) := by
  have hne := zmod_ne (ea j)
  have hu₁ : (εk k).symm (.inl (ea j)) ∈ edgeS k j :=
    mem_erase.mpr ⟨fun e => hne.1 (Sum.inl.inj ((εk k).symm.injective e)), mem_univ _⟩
  have hu₂ : (εk k).symm (.inl (ea j + 4)) ∈ edgeS k j :=
    mem_erase.mpr ⟨fun e => hne.2.1 (Sum.inl.inj ((εk k).symm.injective e)), mem_univ _⟩
  have hB₁ : IsPosBasis (xz k (ea j + 2)) ((edgeS k j).erase ((εk k).symm (.inl (ea j)))) := by
    have := isPosBasis_vtx k (b := ea j) (z := ea j + 2) (vtxW_add_two k (ea j))
    rwa [spt_vtxW] at this
  have hB₂ : IsPosBasis (xz k (ea j + 2))
      ((edgeS k j).erase ((εk k).symm (.inl (ea j + 4)))) := by
    have := isPosBasis_vtx k (b := ea j + 2) (z := ea j + 2) (vtxW_self k (ea j + 2))
    rw [spt_vtxW, show ea j + 2 + 2 = ea j + 4 by ring] at this
    rwa [erase_right_comm]
  refine isColoring_of_pair ((bandParam_αs k).noSmall (xz_mem_bandTup k _) _) (card_edgeS k j)
    hu₁ hu₂ (fun e => hne.2.2.1 (Sum.inl.inj ((εk k).symm.injective e))) hB₁ hB₂ ?_ ?_ ?_
  · simp only [tupCol, Equiv.apply_symm_apply, edgeCol, Sum.elim_inl]
    rw [ringCol_pair ⟨j, hj⟩]
  · intro i hi i' hi' h
    rw [mem_coe, mem_erase_erase_iff] at hi hi'
    exact (εk k).injective (edgeCol_inj k (ringCol_inj ⟨j, hj⟩) hi hi' h)
  · intro i hi i' hi' h
    rw [mem_coe, mem_erase_erase_iff] at hi hi'
    exact (εk k).injective (edgeCol_inj k (ringCol_inj' ⟨j, hj⟩) hi hi' h)

/-- The weights on the tuple labels along the `j`-th edge. -/
def pw (j : ℕ) (s : ℝ) : Fin (k + 5) → ℝ := fun i => edgeWt k j s (εk k i)

theorem isBal_pw (j : ℕ) {s : ℝ} (hs : s ∈ unitInterval) :
    IsBal (xz k (ea j + 2)) univ (pw k j s) :=
  isBal_xz k (edgeWt_balanced k j hs) (edgeWt_zero k j s)

/-- **The colouring of the `j`-th edge colours every support along the edge.** -/
theorem sptCol_edge {j : ℕ} (hj : j < 5) {s : ℝ} (hs : s ∈ unitInterval) :
    SptCol (xz k (ea j + 2)) (pw k j s) (tupCol k j) := by
  refine (isColoring_edge k hj).restrict ((bandParam_αs k).noSmall (xz_mem_bandTup k _) _)
    (fun i hi => ?_) ⟨_, isBal_spt (isBal_pw k j hs)⟩
  refine mem_erase.mpr ⟨fun e => (mem_spt.mp hi).2 ?_, mem_univ _⟩
  rw [e]
  simp only [pw, Equiv.apply_symm_apply, edgeWt_zero]

end Colors

end SphericalRips.Yd
