module

public import TopComb.Probability.RandomGraph.TorsionPatternJoin
public import TopComb.Probability.RandomGraph.TorsionPatternLimit

/-!
# Torsion of order two at slowly growing density, in all dimensions `d ≥ 3`

The pentagon pattern has the five triangles `{i, i+1, i+2}` and the five interior edges `{i, i+1}`
with `i` modulo `5`; its triangles form a Möbius band. In dimension `d` it is joined with a simplex
on `d - 2` further vertices.

* `pentagon`: the pattern; `pentagon_integralKernelTrivial`, `pentagonChain_isModularKernel`: the
  block of the boundary matrix is invertible over the rational numbers and singular modulo two;
* `card_support_pentagon_boundary_le`: the boundary of the pattern in dimension `d` has at most
  `5 (d - 1)` ridges in its support;
* `tendsto_hasOrder_two`: for `d ≥ 3`, `0 < a < (d - 2) / 5`, `n p → ∞` and `n p ≤ a log n`, the
  group `H_{d-1}(Y_d(n, p); ℤ)` has an element of order two with probability tending to one;
* `sq_le_liminf_hasOrder_two`: for `d ≥ 3` and `p = c / n` with fixed `c > 5 (d² - 1)`, the lower
  limit of this probability is at least `(1 - 5 (d² - 1) / c)²`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology TopComb.SetChain TopComb.Expansion

namespace TopComb.LinialMeshulam

/-- The triangles of the pentagon pattern. -/
def pentagonTriangle (i : Fin 5) : Finset (Fin 5) := {i, i + 1, i + 2}

/-- The interior edges of the pentagon pattern. -/
def pentagonEdge (i : Fin 5) : Finset (Fin 5) := {i, i + 1}

theorem pentagonTriangle_injective : Function.Injective pentagonTriangle := by decide

theorem pentagonEdge_injective : Function.Injective pentagonEdge := by decide

/-- The pentagon pattern in dimension two: the triangles `{i, i+1, i+2}` of a Möbius band with five
vertices, and its interior edges `{i, i+1}`. -/
def pentagon : RidgePattern (Fin 5) 2 where
  facets := univ.image pentagonTriangle
  ridges := univ.image pentagonEdge
  card_facets := by decide
  card_ridges := by decide
  exists_ridge := by decide

theorem card_pentagon_facets : #pentagon.facets = 5 := by decide

theorem card_pentagon_ridges : #pentagon.ridges = 5 := by decide

/-- The block of the boundary matrix with the interior edges as rows and the triangles as
columns. -/
theorem bdFace_pentagon (i j : Fin 5) :
    bdFace ℤ (pentagonTriangle j) (pentagonEdge i) =
      if i = 4 ∧ (j = 4 ∨ j = 3) then -1 else if i = j ∨ i = j + 1 then 1 else 0 := by
  rw [bdFace_apply]
  revert i j
  decide

theorem pentagon_integralKernelTrivial : pentagon.IntegralKernelTrivial := by
  intro x hx hr
  have hsupp (s : Finset (Fin 5)) (hs : x s ≠ 0) : ∃ i, pentagonTriangle i = s := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (hx s hs)
    exact ⟨i, hi⟩
  have h (i : Fin 5) := hr (pentagonEdge i) (Finset.mem_image_of_mem _ (mem_univ i))
  simp only [bd_apply_of_supported pentagonTriangle_injective x hsupp, bdFace_pentagon,
    Fin.sum_univ_five] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp +decide at h0 h1 h2 h3 h4
  have hzero (i : Fin 5) : x (pentagonTriangle i) = 0 := by
    fin_cases i <;> simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;> omega
  ext s
  by_contra hs
  obtain ⟨i, rfl⟩ := hsupp s hs
  exact hs (hzero i)

/-- The sum of the five triangles, modulo two. -/
def pentagonChain : Finset (Fin 5) →₀ ZMod 2 :=
  Finsupp.indicator pentagon.facets fun _ _ => 1

theorem pentagonChain_apply (s : Finset (Fin 5)) :
    pentagonChain s = if s ∈ pentagon.facets then 1 else 0 := by
  rw [pentagonChain, Finsupp.indicator_apply]
  split_ifs <;> rfl

theorem bd_pentagonChain (t : Finset (Fin 5)) :
    bd (ZMod 2) pentagonChain t = ∑ i, bdFace (ZMod 2) (pentagonTriangle i) t := by
  rw [bd_apply_of_supported pentagonTriangle_injective]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pentagonChain_apply, ite_eq_left, one_mul]
    exact Finset.mem_image_of_mem _ (mem_univ i)
  · intro s hs
    rw [pentagonChain_apply] at hs
    by_contra h
    refine hs (ite_eq_right fun h' => h ?_)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h'
    exact ⟨i, hi⟩

theorem pentagonChain_isModularKernel : pentagon.IsModularKernel pentagonChain where
  supported := by
    intro s hs
    rw [pentagonChain_apply] at hs
    by_contra h
    exact hs (ite_eq_right h)
  ne_zero := by
    intro h
    have h1 := DFunLike.congr_fun h (pentagonTriangle 0)
    rw [pentagonChain_apply, ite_eq_left (by decide)] at h1
    exact one_ne_zero h1
  bd_eq_zero := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hr
    rw [bd_pentagonChain]
    simp only [← intCast_bdFace, bdFace_pentagon]
    revert i
    decide

theorem card_support_pentagonChain : #pentagonChain.support ≤ 5 := by
  have h : pentagonChain.support ⊆ pentagon.facets := fun s hs =>
    pentagonChain_isModularKernel.supported s (Finsupp.mem_support_iff.1 hs)
  exact (Finset.card_le_card h).trans card_pentagon_facets.le

theorem card_support_bd_pentagonChain : #(bd (ZMod 2) pentagonChain).support ≤ 5 := by
  have hsub : (bd (ZMod 2) pentagonChain).support ⊆
      (univ : Finset (Fin 5)).image fun i => ({i, i + 2} : Finset (Fin 5)) := by
    intro t ht
    have h1 := Finsupp.mem_support_iff.1 ht
    have h2 := h1
    rw [bd_pentagonChain] at h2
    obtain ⟨i, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    rw [bdFace_apply] at h3
    obtain ⟨v, hv, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    have h5 : (pentagonTriangle i).erase v = t := by
      by_contra h
      exact h4 (ite_eq_right h)
    have h6 : ∀ i v : Fin 5, v ∈ pentagonTriangle i →
        (pentagonTriangle i).erase v ∈ pentagon.ridges ∨
          (pentagonTriangle i).erase v = {i, i + 2} := by decide
    rcases h6 i v hv with h7 | h7
    · exact (h1 (pentagonChain_isModularKernel.bd_eq_zero t (h5 ▸ h7))).elim
    · exact Finset.mem_image.2 ⟨i, mem_univ i, h7.symm.trans h5⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem pentagon_cover : ∀ K ⊆ pentagon.facets, K.Nonempty → #K ≤ #(K.biUnion id) := by
  intro K hK _
  have h : ∀ I : Finset (Fin 5), #I ≤ #(I.biUnion pentagonTriangle) := by decide
  obtain ⟨I, _, rfl⟩ := Finset.subset_image_iff.1 hK
  rw [Finset.card_image_of_injective _ pentagonTriangle_injective, Finset.image_biUnion]
  exact h I

/-- The boundary of the pentagon pattern in dimension `d = c + 2` has at most `5 (d - 1)` ridges in
its support. -/
theorem card_support_pentagon_boundary_le (c : ℕ) :
    #(bd (ZMod 2) (joinChain c pentagonChain)).support ≤ 5 * (c + 1) := by
  have h1 := card_support_bd_joinChain_le c pentagonChain
  have h2 := Nat.mul_le_mul_left c card_support_pentagonChain
  have h3 := card_support_bd_pentagonChain
  omega

/-- **Torsion of order two at slowly growing density.** Let `d ≥ 3` and `0 < a < (d - 2) / 5` be
fixed, and let `n p → ∞` and `n p ≤ a log n` for all large `n`. Then the group `H_{d-1}(Y; ℤ)` of
the random complex `Y = Y_d(n, p)` has an element of order two with probability tending to one. -/
theorem tendsto_hasOrder_two {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (had : a < (d - 2) / 5)
    (p : ℕ → unitInterval) (htop : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (hlog : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ a * Real.log n) :
    Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d 2))
      atTop (𝓝 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  refine (pentagon.join c).tendsto_hasOrder (by omega)
    (RidgePattern.join_integralKernelTrivial c pentagon_integralKernelTrivial)
    (RidgePattern.join_isModularKernel c pentagonChain_isModularKernel) (δ := c) (by omega)
    (RidgePattern.join_cover c pentagon_cover) ha ?_ p htop hlog
  rw [RidgePattern.card_join_ridges, card_pentagon_ridges]
  push_cast at had ⊢
  linarith

/-- **Torsion of order two at fixed large density.** Let `d ≥ 3` and `p = c / n` with a fixed number
`c > 5 (d² - 1)`. Then the lower limit of the probability that `H_{d-1}(Y; ℤ)` has an element of
order two, for the random complex `Y = Y_d(n, p)`, is at least `(1 - 5 (d² - 1) / c)²`. -/
theorem sq_le_liminf_hasOrder_two {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : 5 * ((d : ℝ) ^ 2 - 1) < c)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = c / n) :
    (1 - 5 * ((d : ℝ) ^ 2 - 1) / c) ^ 2 ≤ liminf (fun n : ℕ =>
      (linialMeshulam (Fin n) d (p n)).real (hasOrder (Fin n) d 2)) atTop := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have he : 5 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1) = 5 * (m + 1) * (((m + 2 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [he] at hc ⊢
  exact (pentagon.join m).sq_le_liminf_hasOrder (by omega)
    (RidgePattern.join_integralKernelTrivial m pentagon_integralKernelTrivial)
    (RidgePattern.join_isModularKernel m pentagonChain_isModularKernel) (δ := m) (by omega)
    (by omega) (RidgePattern.join_cover m pentagon_cover)
    (by exact_mod_cast card_support_pentagon_boundary_le m) (lt_trans (by positivity) hc) hc p hp

end TopComb.LinialMeshulam
