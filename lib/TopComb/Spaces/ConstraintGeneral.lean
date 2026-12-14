module

public import TopComb.Spaces.Constraint

@[expose] public section

/-!
# Constraint maps with zero lower thresholds

The superlevel construction used in Lemma 4.2 of arXiv:1809.03268 detects tuples
whose support sizes are at most `a + 1`, with at most `b` maximal entries.
The lower threshold `a` may be zero. The formulas are continuous on the ambient
vector space and positively homogeneous, so they also apply to restrictions to
blocks of vertices without normalization.
-/

noncomputable section

open Finset

namespace TopComb.ConstraintGeneral

open Constraint

variable {r N : ℕ}

/-- The two support bounds in Lemma 4.2 of arXiv:1809.03268. -/
def SupportBounds (a b : ℕ) (s : Fin r → ℕ) : Prop :=
  (∀ i, s i ≤ a + 1) ∧ #{i | s i = a + 1} ≤ b

theorem supportBounds_zero (a b : ℕ) : SupportBounds (r := r) a b 0 := by
  simp [SupportBounds]

theorem SupportBounds.mono {a b : ℕ} {s t : Fin r → ℕ}
    (hs : SupportBounds a b s) (ht : ∀ i, t i ≤ s i) : SupportBounds a b t := by
  classical
  refine ⟨fun i => (ht i).trans (hs.1 i), (card_le_card ?_).trans hs.2⟩
  intro i hi
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have := (mem_filter.1 hi).2
  have := ht i
  have := hs.1 i
  omega

theorem supportBounds_tupAct_iff (π : Equiv.Perm (Fin r)) {a b : ℕ} {s : Fin r → ℕ} :
    SupportBounds a b (tupAct π s) ↔ SupportBounds a b s := by
  classical
  have hcard : #{i | tupAct π s i = a + 1} = #{i | s i = a + 1} := by
    change (univ.filter fun i => s (π.symm i) = a + 1).card =
      (univ.filter fun i => s i = a + 1).card
    simp only [card_filter]
    exact Equiv.sum_comp π.symm (fun i => if s i = a + 1 then (1 : ℕ) else 0)
  unfold SupportBounds
  rw [hcard]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    simpa [tupAct] using h (π i)
  · intro h i
    exact h (π.symm i)

/-- The upper column containing the least vertex, as in Lemma 4.2 of arXiv:1809.03268. -/
def IsJ (a : ℕ) (S : Finset (Fin r × Fin (N + 1))) (ℓ : Fin r) : Prop :=
  col S ℓ = a + 1 ∧ ∃ v, (ℓ, v) ∈ S ∧ ∀ p ∈ S, col S p.1 = a + 1 → v ≤ p.2

/-- The nonzero coordinates of the vertex map in the superlevel construction. -/
def Active (a b : ℕ) (S : Finset (Fin r × Fin (N + 1))) (ℓ : Fin r) : Prop :=
  ¬ SupportBounds a b (col S) ∧
    ((∃ i, col S i ≤ a) ∧ col S ℓ ≤ a ∨ (∀ i, a + 1 ≤ col S i) ∧ IsJ a S ℓ)

open Classical in
/-- The vertex map used in Lemma 4.2 of arXiv:1809.03268. -/
def psi0 (a b : ℕ) (S : Finset (Fin r × Fin (N + 1))) : Fin r → ℝ :=
  fun ℓ => if Active a b S ℓ then 1 else 0

/-- The continuous superlevel extension of the vertex map. -/
def psi (a b : ℕ) (z : Fin r → Fin (N + 1) → ℝ) : Fin r → ℝ :=
  ∑ S : Finset (Fin r × Fin (N + 1)), lam (zhat z) S • psi0 a b S

/-- The projected constraint map in Lemma 4.2 of arXiv:1809.03268. -/
def phi (a b : ℕ) (z : Fin r → Fin (N + 1) → ℝ) : Fin r → Fin 1 → ℝ :=
  fun i _ => pr (psi a b z) i

theorem isJ_map {a : ℕ} (π : Equiv.Perm (Fin r))
    (S : Finset (Fin r × Fin (N + 1))) (ℓ : Fin r) :
    IsJ a (S.map (rel N π).toEmbedding) (π ℓ) ↔ IsJ a S ℓ := by
  unfold IsJ
  rw [col_map]
  refine and_congr_right fun _ => exists_congr fun v => and_congr ?_ ?_
  · rw [mem_map_equiv]
    simp
  · rw [forall_mem_map]
    simp [col_map]

theorem active_map {a b : ℕ} (π : Equiv.Perm (Fin r))
    (S : Finset (Fin r × Fin (N + 1))) (ℓ : Fin r) :
    Active a b (S.map (rel N π).toEmbedding) (π ℓ) ↔ Active a b S ℓ := by
  unfold Active
  rw [isJ_map, col_map', supportBounds_tupAct_iff]
  simp only [tupAct_apply, Equiv.symm_apply_apply]
  rw [← π.exists_congr_left (p := fun i => col S i ≤ a),
    ← π.forall_congr_left (p := fun i => a + 1 ≤ col S i)]

theorem psi0_map {a b : ℕ} (π : Equiv.Perm (Fin r))
    (S : Finset (Fin r × Fin (N + 1))) :
    psi0 a b (S.map (rel N π).toEmbedding) = tupAct π (psi0 a b S) := by
  funext ℓ
  have h := active_map (a := a) (b := b) π S (π.symm ℓ)
  rw [Equiv.apply_symm_apply] at h
  simp only [psi0, tupAct_apply]
  by_cases h' : Active a b S (π.symm ℓ)
  · rw [ite_eq_left h', ite_eq_left (h.2 h')]
  · rw [ite_eq_right h', ite_eq_right (mt h.1 h')]

theorem psi_tupAct {a b : ℕ} (π : Equiv.Perm (Fin r))
    (z : Fin r → Fin (N + 1) → ℝ) :
    psi a b (tupAct π z) = tupAct π (psi a b z) := by
  unfold psi
  rw [zhat_tupAct, ← (Equiv.finsetCongr (rel N π)).sum_comp]
  simp only [Equiv.finsetCongr_apply, lam_relabel, psi0_map]
  funext ℓ
  simp only [Finset.sum_apply, Pi.smul_apply, tupAct_apply]

theorem continuous_psi (a b : ℕ) : Continuous (psi (r := r) (N := N) a b) := by
  have hz : Continuous (zhat : (Fin r → Fin (N + 1) → ℝ) → Fin r × Fin (N + 1) → ℝ) :=
    continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  exact continuous_finsetSum _ fun S _ => ((continuous_lam S).comp hz).smul continuous_const

theorem psi_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℕ)
    (z : Fin r → Fin (N + 1) → ℝ) : psi a b (c • z) = c • psi a b z := by
  change ∑ S, lam (c • zhat z) S • psi0 a b S =
    c • ∑ S, lam (zhat z) S • psi0 a b S
  simp_rw [lam_smul hc, mul_smul]
  rw [smul_sum]

theorem continuous_phi (a b : ℕ) : Continuous (phi (r := r) (N := N) a b) :=
  continuous_pi fun i => continuous_pi fun _ =>
    (continuous_apply i).comp (continuous_pr.comp (continuous_psi a b))

theorem phi_tupAct (a b : ℕ) (π : Equiv.Perm (Fin r))
    (z : Fin r → Fin (N + 1) → ℝ) :
    phi a b (tupAct π z) = tupAct π (phi a b z) := by
  funext i j
  simp only [phi, psi_tupAct, pr_tupAct, tupAct_apply]

theorem phi_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℕ)
    (z : Fin r → Fin (N + 1) → ℝ) : phi a b (c • z) = c • phi a b z := by
  funext i j
  simp [phi, psi_smul hc, pr_smul]

/-- The superlevel map is equivariant and continuous; Lemma 4.2 of arXiv:1809.03268. -/
theorem isSrMap_phi (a b : ℕ) :
    IsSrMap tupAct tupAct (J r N) (W r 1) (phi a b) := by
  refine ⟨(continuous_phi a b).continuousOn, fun z _ => ?_, fun π z _ => phi_tupAct a b π z⟩
  rw [mem_W_iff_forall]
  exact fun _ => sum_pr (psi a b z)

/-- The support bounds forced by a zero of the constraint map, including lower threshold zero;
the counting argument in Lemma 4.2 of arXiv:1809.03268. -/
theorem supportBounds_of_pr_psi_eq_zero {a b : ℕ} (hb : b ≤ r)
    {z : Fin r → Fin (N + 1) → ℝ}
    (hz : ∀ i v, 0 ≤ z i v)
    (hd : ∀ i j, i ≠ j → Disjoint (supp (z i)) (supp (z j)))
    (hN : #(supp (zhat z)) + 1 ≤ r * (a + 1) + b)
    (h0 : pr (psi a b z) = 0) : SupportBounds a b (suppCard z) := by
  classical
  by_cases hyne : zhat z = 0
  · have hs : suppCard z = 0 := by
      rw [← col_supp_zhat z, hyne]
      funext i
      simp [col, supp]
    rw [hs]
    exact supportBounds_zero a b
  by_contra hfit
  have hy0 : ∀ p, 0 ≤ zhat z p := fun p => hz p.1 p.2
  have hcolU := col_supp_zhat z
  have hinj : ∀ p ∈ supp (zhat z), ∀ q ∈ supp (zhat z), p.2 = q.2 → p = q := by
    intro p hp q hq h
    rw [mem_supp] at hp hq
    by_contra hne
    have h1 : p.1 ≠ q.1 := fun h1 => hne (Prod.ext h1 h)
    have hd := hd p.1 q.1 h1
    rw [Finset.disjoint_left] at hd
    refine hd (mem_supp.2 hp) ?_
    rw [h]
    exact mem_supp.2 hq
  have hcardS : ∀ S ⊆ supp (zhat z), #S ≤ #(supp (zhat z)) :=
    fun S hS => card_le_card hS
  have hsumcol : ∀ S : Finset (Fin r × Fin (N + 1)), #S = ∑ i, col S i := fun S =>
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
  have hmono : ∀ S T : Finset (Fin r × Fin (N + 1)), S ⊆ T → ∀ i, col S i ≤ col T i :=
    fun S T h i => card_le_card (filter_subset_filter _ h)
  have hpsi : ∀ ℓ, psi a b z ℓ = ∑ S, lam (zhat z) S * psi0 a b S ℓ := by
    intro ℓ
    simp only [psi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hm_le : b ≤ r := hb
  have hlamU : 0 < lam (zhat z) (supp (zhat z)) := lam_supp_pos hy0 hyne
  have hfitU : ¬ SupportBounds a b (col (supp (zhat z))) := by
    rw [hcolU]
    exact hfit
  -- A nonadmissible support activates a coordinate.
  have hF4 : ∃ ℓ, Active a b (supp (zhat z)) ℓ := by
    by_cases hI : ∃ i, col (supp (zhat z)) i ≤ a
    · obtain ⟨i, hi⟩ := hI
      exact ⟨i, hfitU, Or.inl ⟨⟨i, hi⟩, hi⟩⟩
    · push Not at hI
      have hI' : ∀ i, a + 1 ≤ col (supp (zhat z)) i := fun i => hI i
      by_cases hB : ((supp (zhat z)).filter fun p => col (supp (zhat z)) p.1 = a + 1).Nonempty
      · obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image _ Prod.snd hB
        rw [mem_filter] at hp₀
        exact ⟨p₀.1, hfitU, Or.inr ⟨hI', hp₀.2, p₀.2, hp₀.1,
          fun p hp hpc => hmin p (mem_filter.2 ⟨hp, hpc⟩)⟩⟩
      · exfalso
        have h3 : ∀ i, a + 2 ≤ col (supp (zhat z)) i := by
          intro i
          by_contra h
          have hci : col (supp (zhat z)) i = a + 1 := by
            have := hI' i
            omega
          obtain ⟨p, hp⟩ : ((supp (zhat z)).filter fun p => p.1 = i).Nonempty := by
            rw [← card_pos]
            unfold col at hci
            omega
          rw [mem_filter] at hp
          exact hB ⟨p, mem_filter.2 ⟨hp.1, by rw [hp.2]; exact hci⟩⟩
        have h4 : r * (a + 2) ≤ #(supp (zhat z)) := by
          rw [hsumcol]
          calc r * (a + 2) = ∑ _i : Fin r, (a + 2) := by simp
            _ ≤ ∑ i, col (supp (zhat z)) i := sum_le_sum fun i _ => h3 i
        have h5 := hcardS _ subset_rfl
        have h6 : r * (a + 2) = r * (a + 1) + r := by ring
        omega
  -- all coordinates of `Ψ(z)` are positive
  have hnn : ∀ S ℓ, 0 ≤ lam (zhat z) S * psi0 a b S ℓ := fun S ℓ =>
    mul_nonneg lam_nonneg (by unfold psi0; split_ifs <;> norm_num)
  have hpos : ∀ ℓ, 0 < psi a b z ℓ := by
    have hall : ∀ i j, psi a b z i = psi a b z j := pr_eq_zero_iff.1 h0
    obtain ⟨ℓ₀, hℓ₀⟩ := hF4
    have hpos0 : 0 < psi a b z ℓ₀ := by
      rw [hpsi]
      calc 0 < lam (zhat z) (supp (zhat z)) * psi0 a b (supp (zhat z)) ℓ₀ := by
            rw [psi0, ite_eq_left hℓ₀, mul_one]
            exact hlamU
        _ ≤ _ := single_le_sum (fun S _ => hnn S ℓ₀) (mem_univ _)
    intro ℓ
    rw [hall ℓ ℓ₀]
    exact hpos0
  -- every coordinate is witnessed by a set of positive weight
  have hwit : ∀ ℓ, ∃ S, 0 < lam (zhat z) S ∧ Active a b S ℓ := by
    intro ℓ
    by_contra hno
    push Not at hno
    have : psi a b z ℓ = 0 := by
      rw [hpsi]
      refine sum_eq_zero fun S _ => ?_
      by_cases hS : 0 < lam (zhat z) S
      · rw [psi0, ite_eq_right (hno S hS), mul_zero]
      · rw [le_antisymm (not_lt.1 hS) lam_nonneg, zero_mul]
    exact (hpos ℓ).ne' this
  -- the chain `𝒞'` of non-`Σ`-faces of positive weight, and its smallest member `S¹`
  have hchain : ∀ S T, 0 < lam (zhat z) S → 0 < lam (zhat z) T → S ⊆ T ∨ T ⊆ S := by
    intro S T hS hT
    by_cases hST : S = T
    · exact Or.inl (subset_of_eq hST)
    · exact isChain_lam_pos (zhat z) hS hT hST
  set C : Finset (Finset (Fin r × Fin (N + 1))) :=
    univ.filter fun S => 0 < lam (zhat z) S ∧ ¬ SupportBounds a b (col S) with hC
  have hUC : supp (zhat z) ∈ C := mem_filter.2 ⟨mem_univ _, hlamU, hfitU⟩
  obtain ⟨S₁, hS₁C, hS₁min⟩ := exists_min_image C card ⟨_, hUC⟩
  have hS₁C' := (mem_filter.1 hS₁C).2
  have hS₁sub : ∀ S ∈ C, S₁ ⊆ S := by
    intro S hS
    rcases hchain S₁ S hS₁C'.1 (mem_filter.1 hS).2.1 with h | h
    · exact h
    · exact subset_of_eq (eq_of_subset_of_card_le h (hS₁min S hS)).symm
  -- An active coordinate has size at most the upper threshold.
  have hF5 : ∀ (S : Finset (Fin r × Fin (N + 1))) ℓ, Active a b S ℓ → col S ℓ ≤ a + 1 := by
    rintro S ℓ ⟨-, ⟨-, h⟩ | ⟨-, h, -⟩⟩ <;> omega
  have hstep1 : ∀ ℓ, col S₁ ℓ ≤ a + 1 := by
    intro ℓ
    obtain ⟨S, hS, hact⟩ := hwit ℓ
    have hSC : S ∈ C := mem_filter.2 ⟨mem_univ _, hS, hact.1⟩
    exact (hmono _ _ (hS₁sub S hSC) ℓ).trans (hF5 S ℓ hact)
  -- A nonadmissible smallest support has too many maximal columns.
  have hstep2 : b + 1 ≤ #{i | col S₁ i = a + 1} := by
    by_contra h
    exact hS₁C'.2 (show SupportBounds a b (col S₁) from ⟨hstep1, by omega⟩)
  -- Every maximal column of the smallest support is distinguished in a set of `A`.
  set A := C.filter fun S => ∀ i, a + 1 ≤ col S i with hA
  have hjle : ∀ S ∈ C, #(univ.filter fun ℓ => IsJ a S ℓ) ≤ 1 := by
    intro S hS
    have hSU : S ⊆ supp (zhat z) := subset_supp_of_lam_pos (mem_filter.1 hS).2.1
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨ha1, v, hav, hv⟩ := (mem_filter.1 ha).2
    obtain ⟨hb1, w, hbw, hw⟩ := (mem_filter.1 hb).2
    have hvw : v = w := le_antisymm (hv _ hbw hb1) (hw _ hav ha1)
    subst hvw
    exact congrArg Prod.fst (hinj _ (hSU hav) _ (hSU hbw) rfl)
  have hstep3 : #{i | col S₁ i = a + 1} ≤ #A := by
    calc #{i | col S₁ i = a + 1}
        ≤ #(A.biUnion fun S => univ.filter fun ℓ => IsJ a S ℓ) := by
          refine card_le_card fun ℓ hℓ => ?_
          have hℓ' := (mem_filter.1 hℓ).2
          obtain ⟨S, hS, hact⟩ := hwit ℓ
          have hSC : S ∈ C := mem_filter.2 ⟨mem_univ _, hS, hact.1⟩
          have hge := hmono _ _ (hS₁sub S hSC) ℓ
          rcases hact.2 with ⟨-, h⟩ | ⟨hall, hj⟩
          · omega
          · exact mem_biUnion.2 ⟨S, mem_filter.2 ⟨hSC, hall⟩, mem_filter.2 ⟨mem_univ _, hj⟩⟩
      _ ≤ ∑ S ∈ A, #(univ.filter fun ℓ => IsJ a S ℓ) := card_biUnion_le
      _ ≤ ∑ _S ∈ A, 1 := sum_le_sum fun S hS => hjle S (mem_filter.1 hS).1
      _ = #A := by simp
  -- The sizes of the sets in `A` are distinct integers between `r * (a + 1)` and `|supp ẑ|`.
  have hstep4 : #A ≤ (#(supp (zhat z))) + 1 - r * (a + 1) := by
    have hinjA : Set.InjOn card (A : Set (Finset (Fin r × Fin (N + 1)))) := by
      intro S hS T hT h
      have hS' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hS)).1).2.1
      have hT' := (mem_filter.1 (mem_filter.1 (mem_coe.1 hT)).1).2.1
      rcases hchain S T hS' hT' with h' | h'
      · exact eq_of_subset_of_card_le h' h.ge
      · exact (eq_of_subset_of_card_le h' h.le).symm
    rw [← card_image_of_injOn hinjA, ← Nat.card_Icc]
    refine card_le_card fun n hn => ?_
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hn
    have hSA := mem_filter.1 hS
    have hSC := mem_filter.1 hSA.1
    rw [mem_Icc]
    constructor
    · rw [hsumcol S]
      calc r * (a + 1) = ∑ _i : Fin r, (a + 1) := by simp
        _ ≤ ∑ i, col S i := sum_le_sum fun i _ => hSA.2 i
    · exact hcardS S (subset_supp_of_lam_pos hSC.2.1)
  omega

/-- The constraint map vanishes on tuples satisfying the support bounds of
Lemma 4.2 of arXiv:1809.03268. -/
theorem psi_eq_zero_of_supportBounds {a b : ℕ} {z : Fin r → Fin (N + 1) → ℝ}
    (hfit : SupportBounds a b (suppCard z)) : psi a b z = 0 := by
  classical
  refine Finset.sum_eq_zero fun S _ => ?_
  rcases (lam_nonneg (z := zhat z) (S := S)).eq_or_lt with h | h
  · rw [← h, zero_smul]
  · have hS := subset_supp_of_lam_pos h
    have hfitS : SupportBounds a b (col S) := by
      refine hfit.mono (fun i => ?_)
      rw [← col_supp_zhat z]
      exact card_le_card (filter_subset_filter _ hS)
    have h0 : psi0 a b S = 0 := by
      funext ℓ
      simp only [psi0, Pi.zero_apply]
      split_ifs with hA
      · exact absurd hfitS hA.1
      · rfl
    rw [h0, smul_zero]

theorem phi_eq_zero_of_supportBounds {a b : ℕ} {z : Fin r → Fin (N + 1) → ℝ}
    (hfit : SupportBounds a b (suppCard z)) : phi a b z = 0 := by
  have h := psi_eq_zero_of_supportBounds (a := a) hfit
  funext i j
  simp [phi, h, pr_apply]

end TopComb.ConstraintGeneral

end

