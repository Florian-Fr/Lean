module

public import TopComb.ColoredTverberg.Jacobian
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# General position of the BMZ reference map

The map is affine on the ambient coordinate space. Its only coincidences are the explicitly
classified barycenters of special cells; these lie in the open faces and have nonzero local
intersection sign. This establishes the library's general-position predicate without adding
a genericity hypothesis.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d N : ℕ}

theorem isPLOn_affMap (K : Cx N) (p : Fin (N + 1) → Fin d → ℝ) : IsPLOn K (affMap p) :=
  isPLOn_of_isPiecewiseAffineOn
    (isPiecewiseAffineOn_affineMap (affMapLinear p).toAffineMap K.space)

theorem bmzCenter_mem_openFace (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZSpecial r d μ) (i : Fin r) : bmzCenter r d μ i ∈ openFace (μ i) := by
  classical
  have hden : (d + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
  · unfold bmzCenter
    split_ifs <;> positivity
  · obtain ⟨j, hj, _⟩ := h.2
    by_cases hij : i = j
    · subst i
      simp [bmzCenter, hj]
    · have hs := h.star_notMem_of_ne hj hij
      have heq (v : Fin ((r - 1) * (d + 1) + 1)) :
          bmzCenter r d μ i v = if v ∈ μ i then (d + 1 : ℝ)⁻¹ else 0 := by
        by_cases hv : v ∈ μ i
        · have hvstar : v ≠ Fin.last ((r - 1) * (d + 1)) := fun he => hs (he ▸ hv)
          simp [bmzCenter, hv, hvstar]
        · simp [bmzCenter, hv]
      simp_rw [heq]
      simp [h.card_of_ne hr hj hij, hden]
  · ext v
    by_cases hv : v ∈ μ i
    · simp only [mem_supp, bmzCenter, hv, ite_true, iff_true]
      split_ifs
      · norm_num
      · exact inv_ne_zero hden
    · simp [mem_supp, bmzCenter, hv]

theorem bmzCenter_mem_face (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZSpecial r d μ) (i : Fin r) : bmzCenter r d μ i ∈ face (μ i) := by
  have hi := bmzCenter_mem_openFace hr h i
  exact ⟨hi.1, hi.2.le⟩

theorem bmzMass_bmzCenter (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZSpecial r d μ) (i : Fin r) (c : Fin (d + 1)) :
    bmzMass r d (bmzCenter r d μ i) c = (d + 1 : ℝ)⁻¹ := by
  classical
  obtain ⟨j, hj, _⟩ := h.2
  by_cases hij : i = j
  · subst i
    rw [bmzMass, colorMass_eq_zero_of_absent _ (bmzCenter_mem_face hr h j)]
    · simp [bmzCenter, hj]
    · intro v hv
      have hv' : v = Fin.last ((r - 1) * (d + 1)) := by simpa [hj] using hv
      subst v
      simpa only [bmzCol_last] using ne_of_gt (Fin.castSucc_lt_last c)
  · obtain ⟨v, hv, hvc⟩ := h.colors_of_ne hj hij c
    have hs := h.star_notMem_of_ne hj hij
    have hvstar : v ≠ Fin.last ((r - 1) * (d + 1)) := fun he => hs (he ▸ hv)
    rw [bmzMass, ← hvc, colorMass_eq_coordinate_of_face _ (h.1.1 i).2
      (bmzCenter_mem_face hr h i) hv]
    simp [bmzCenter, hv, hvstar, hs]

theorem bmzCenter_mem_interPts (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZSpecial r d μ) : bmzCenter r d μ ∈ interPts (bmzMap r d) μ := by
  refine ⟨fun i => bmzCenter_mem_face hr h i, fun i j => ?_⟩
  ext k
  rw [bmzMap_apply, bmzMap_apply, bmzMass_bmzCenter hr h, bmzMass_bmzCenter hr h]

theorem interPts_bmzMap_of_special (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZSpecial r d μ) : interPts (bmzMap r d) μ = {bmzCenter r d μ} := by
  ext x
  constructor
  · exact fun hx => Set.mem_singleton_iff.mpr (interPts_bmzMap_eq_center hr h.1 hx)
  · rintro rfl
    exact bmzCenter_mem_interPts hr h

theorem localSign_bmzMap_ne_zero (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZSpecial r d μ)
    (x : Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) :
    localSign (bmzMap r d) μ x ≠ 0 := by
  cases r with
  | zero => omega
  | succ m =>
    obtain ⟨j, hj, _⟩ := h.2
    let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
    have hlast : tupAct π μ (Fin.last m) = {Fin.last (m * (d + 1))} := by
      simpa [π, tupAct] using hj
    have hs := localSign_bmzMap_of_special_last hr (h.tupAct π) hlast (tupAct π x)
    rw [localSign_tupAct] at hs
    intro hz
    rw [hz, mul_zero] at hs
    norm_num at hs

/-- BMZ's explicit affine map is in general position on the full rainbow deleted product. -/
theorem isGP_bmzMap (hr : 2 ≤ r) (_hd : 1 ≤ d) :
    IsGP (bmzCx r d) (fun _ : Fin r => (r - 1) * (d + 1)) (bmzMap r d) := by
  refine ⟨isPLOn_affMap _ _, ?_, ?_, ?_⟩
  · exact (affMapLinear (bmzPt r d)).continuous_of_finiteDimensional.continuousOn
  · intro μ hμ hdim
    apply interPts_bmzMap_eq_empty_of_not_special hr hμ
    intro hspecial
    exact (ne_of_lt hdim) (hspecial.isCell hr).2
  · intro μ hμ
    refine ⟨interPts_bmzMap_finite hr hμ.1, fun x hx => ?_⟩
    have hspecial := isBMZSpecial_of_interPts_bmzMap hr hμ.1 hx
    refine ⟨fun i => ⟨?_, isAffineNear_affMap _ _ _⟩,
      localSign_bmzMap_ne_zero hr hspecial x⟩
    rw [interPts_bmzMap_eq_center hr hμ.1 hx]
    exact bmzCenter_mem_openFace hr hspecial i

/-- In the normalization with the distinguished singleton last, the obstruction coefficient
of every special cell is exactly one. -/
theorem phi_bmzMap_of_special_last {m : ℕ} (hr : 2 ≤ m + 1)
    {μ : Fin (m + 1) → Finset (Fin (m * (d + 1) + 1))}
    (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) :
    phi (bmzCx (m + 1) d) (fun _ => m * (d + 1)) (bmzMap (m + 1) d) μ = 1 := by
  have hc : IsCell (bmzCx (m + 1) d) (fun _ => m * (d + 1)) (m * d) μ := h.isCell hr
  simp only [phi, Nat.add_sub_cancel, hc, ite_true]
  rw [interNum, interPts_bmzMap_of_special hr h]
  simpa using localSign_bmzMap_of_special_last hr h hlast (bmzCenter (m + 1) d μ)

end TopComb
