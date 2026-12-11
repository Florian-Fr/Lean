module

public import TopComb.ColoredTverberg.Config
public import TopComb.ColoredTverberg.Special
public import TopComb.Obstruction.Chart

@[expose] public section

/-!
# The normalized BMZ intersection has sign one

In a special cell whose distinguished singleton is the last factor, every other factor has
its vertices ordered by ordinary color. Its edge derivatives are the standard coordinate
vectors. The sorted edge labels therefore identify the Jacobian with the identity matrix.
-/

noncomputable section

open Finset Matrix

namespace TopComb

variable {r d : ℕ}
variable {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}

/-- The unique vertex of an ordinary color in an ordinary factor of a special cell. -/
def bmzCellVertex (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j)
    (c : Fin (d + 1)) : Fin ((r - 1) * (d + 1) + 1) :=
  Classical.choose (h.colors_of_ne hj hi c)

theorem bmzCellVertex_mem (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j)
    (c : Fin (d + 1)) : bmzCellVertex h hj hi c ∈ μ i :=
  (Classical.choose_spec (h.colors_of_ne hj hi c)).1

@[simp]
theorem bmzCol_bmzCellVertex (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j)
    (c : Fin (d + 1)) : bmzCol r d (bmzCellVertex h hj hi c) = c.castSucc :=
  (Classical.choose_spec (h.colors_of_ne hj hi c)).2

theorem bmzCellVertex_ne_star (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j)
    (c : Fin (d + 1)) : bmzCellVertex h hj hi c ≠ Fin.last ((r - 1) * (d + 1)) := by
  intro he
  exact h.star_notMem_of_ne hj hi (he ▸ bmzCellVertex_mem h hj hi c)

theorem bmzCellVertex_strictMono (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j) :
    StrictMono (bmzCellVertex h hj hi) := by
  intro c e hce
  apply bmzCol_lt_imp_lt
  simpa only [bmzCol_bmzCellVertex, Fin.castSucc_lt_castSucc_iff] using hce

theorem exists_bmzCellVertex_eq (hr : 2 ≤ r) (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j)
    {v : Fin ((r - 1) * (d + 1) + 1)} (hv : v ∈ μ i) :
    ∃ c, bmzCellVertex h hj hi c = v := by
  have hvstar : v ≠ Fin.last ((r - 1) * (d + 1)) :=
    fun he => h.star_notMem_of_ne hj hi (he ▸ hv)
  obtain ⟨c, hc⟩ := (Fin.eq_castSucc_or_eq_last (bmzCol r d v)).resolve_right
    (fun he => hvstar ((bmzCol_eq_last_iff hr).mp he))
  refine ⟨c, (h.1.1 i).2 (bmzCellVertex_mem h hj hi c) hv ?_⟩
  rw [bmzCol_bmzCellVertex, hc]

theorem minV_eq_bmzCellVertex_zero (hr : 2 ≤ r) (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j) :
    minV (μ i) = bmzCellVertex h hj hi 0 := by
  have hne := h.1.nonempty i
  simp only [minV, dite_eq_left hne]
  apply le_antisymm
  · exact min'_le _ _ (bmzCellVertex_mem h hj hi 0)
  · apply le_min'
    intro v hv
    obtain ⟨c, rfl⟩ := exists_bmzCellVertex_eq hr h hj hi hv
    exact (bmzCellVertex_strictMono h hj hi).monotone (Fin.zero_le _)

theorem bmzPt_bmzCellVertex (h : IsBMZSpecial r d μ) {j : Fin r}
    (hj : μ j = {Fin.last ((r - 1) * (d + 1))}) {i : Fin r} (hi : i ≠ j)
    (c : Fin (d + 1)) (k : Fin d) :
    bmzPt r d (bmzCellVertex h hj hi c) k = if c = k.succ then 1 else 0 := by
  simp only [bmzPt, bmzCellVertex_ne_star h hj hi c, ite_false,
    bmzCol_bmzCellVertex, Fin.castSucc_inj]

section Normalized

variable {m : ℕ}
variable {μ : Fin (m + 1) → Finset (Fin (m * (d + 1) + 1))}

/-- The edge label associated to a row and a nonzero ordinary color. -/
def bmzEdgeLabel (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))})
    (q : Fin (m * d)) : ColIdx (m + 1) :=
  let ik := finProdFinEquiv.symm q
  toLex ((ik.1.castSucc : WithTop (Fin (m + 1))),
    (bmzCellVertex h hlast (Fin.castSucc_ne_last ik.1) ik.2.succ : ℕ))

theorem bmzEdgeLabel_mem (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) (q : Fin (m * d)) :
    bmzEdgeLabel h hlast q ∈ Obstruction.edgeSet μ := by
  let ik := finProdFinEquiv.symm q
  refine Obstruction.mem_edgeSet.mpr ⟨ik.1.castSucc,
    bmzCellVertex h hlast (Fin.castSucc_ne_last ik.1) ik.2.succ, ?_, rfl⟩
  apply mem_erase.mpr
  refine ⟨?_, bmzCellVertex_mem h hlast (Fin.castSucc_ne_last ik.1) ik.2.succ⟩
  rw [minV_eq_bmzCellVertex_zero hr h hlast (Fin.castSucc_ne_last ik.1)]
  exact (bmzCellVertex_strictMono h hlast (Fin.castSucc_ne_last ik.1)).injective.ne
    (Fin.succ_ne_zero ik.2)

theorem bmzEdgeLabel_strictMono (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) :
    StrictMono (bmzEdgeLabel h hlast) := by
  intro q q' hqq'
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q'
  simp only [bmzEdgeLabel, Equiv.symm_apply_apply, Prod.Lex.toLex_lt_toLex]
  have hnum : (k : ℕ) + d * i < l + d * j := hqq'
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl (by simpa using hij)
  · refine Or.inr ⟨rfl, ?_⟩
    have hkl : k < l := by omega
    exact (bmzCellVertex_strictMono h hlast (Fin.castSucc_ne_last i))
      (Fin.succ_lt_succ_iff.mpr hkl)
  · exfalso
    have hji' : (j : ℕ) + 1 ≤ i := hji
    have hmul := Nat.mul_le_mul_left d hji'
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    have hl := l.isLt
    omega

theorem edgeSet_orderEmbOfFin_bmz (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))})
    (hE : (Obstruction.edgeSet μ).card = m * d) :
    (Obstruction.edgeSet μ).orderEmbOfFin hE = bmzEdgeLabel h hlast := by
  symm
  exact orderEmbOfFin_unique hE (bmzEdgeLabel_mem hr h hlast)
    (bmzEdgeLabel_strictMono h hlast)

theorem colVec_bmzEdgeLabel (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))})
    (x : Fin (m + 1) → Fin (m * (d + 1) + 1) → ℝ)
    (i : Fin m) (k : Fin d) (a : Fin (m + 1) × Fin d) :
    colVec (bmzMap (m + 1) d) μ x (bmzEdgeLabel h hlast (finProdFinEquiv (i, k))) a =
      if i.castSucc = a.1 ∧ k = a.2 then 1 else 0 := by
  simp only [bmzEdgeLabel, Equiv.symm_apply_apply, colVec, ofLex_toLex,
    WithTop.coe_ne_top, ite_false, WithTop.coe_inj]
  by_cases ha : i.castSucc = a.1
  · rw [ite_eq_left ha]
    rw [lineDeriv_affMap_edge]
    have hmin : minV (μ a.1) = bmzCellVertex h hlast (Fin.castSucc_ne_last i) 0 := by
      rw [← ha]
      exact minV_eq_bmzCellVertex_zero hr h hlast (Fin.castSucc_ne_last i)
    rw [hmin]
    simp [bmzPt_bmzCellVertex, ha, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero a.2)]
  · simp [ha]

/-- The normalized reference intersection has the identity Jacobian. -/
theorem jacMat_bmzMap_eq_one (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))})
    (x : Fin (m + 1) → Fin (m * (d + 1) + 1) → ℝ)
    (hE : (Obstruction.edgeSet μ).card = m * d) :
    Obstruction.jacMat (bmzMap (m + 1) d) μ x hE = 1 := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Obstruction.jacMat, Matrix.of_apply,
    edgeSet_orderEmbOfFin_bmz hr h hlast hE, Obstruction.rowOf, Equiv.symm_apply_apply]
  rw [colVec_bmzEdgeLabel hr h hlast, colVec_bmzEdgeLabel hr h hlast]
  simp [Matrix.one_apply, Fin.castSucc_ne_last, eq_comm, and_comm]

/-- The normalized local intersection sign is positive, independently of the evaluation point. -/
theorem localSign_bmzMap_of_special_last (hr : 2 ≤ m + 1)
    (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))})
    (x : Fin (m + 1) → Fin (m * (d + 1) + 1) → ℝ) :
    localSign (bmzMap (m + 1) d) μ x = 1 := by
  have hdim : prodDim μ = m * d := (h.isCell hr).2
  have hE : (Obstruction.edgeSet μ).card = m * d := (Obstruction.card_edgeSet μ).trans hdim
  have hC : (colSet d μ).card = (m + 1) * d := by
    rw [card_colSet, hdim]
    ring
  rw [localSign, dite_eq_left hC, Obstruction.det_interMatrix _ _ _ hC hE,
    jacMat_bmzMap_eq_one hr h hlast x hE]
  simp

end Normalized

end TopComb
