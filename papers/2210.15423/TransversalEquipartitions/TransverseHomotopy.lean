module

public import TransversalEquipartitions.TransverseHomotopySmoothing
public import TransversalEquipartitions.NonfreeHomotopy
public import TopComb.Index.Dihedral.Theta0
public import TopComb.Index.Dihedral.TransversePerturb
public import TopComb.Manifold.RegularZeroCobordism
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Transverse homotopies on the dihedral join

Proposition 6.7 uses a transverse homotopy with fixed initial map and zero set disjoint from
the non-free part and the final time slice. The join is represented as the ambient level
`jn = 1`, so transversality is surjectivity of the derivative of `(jn - 1, H)`.
-/

noncomputable section

open Set Function Metric Filter Topology Module
open scoped ContDiff Manifold

namespace TransversalEquipartitions

open TopComb.Dihedral

variable {n m e : ℕ}

/-- The spatial open set where both normalized coordinates of the join are defined smoothly. -/
def joinFactorDomain (n : ℕ) : Set (Amb n) := {z | z 0 ≠ 0 ∧ z 1 ≠ 0}

theorem isOpen_joinFactorDomain : IsOpen (joinFactorDomain n) := by
  exact (isClosed_eq (continuous_apply 0) continuous_const).isOpen_compl.inter
    (isClosed_eq (continuous_apply 1) continuous_const).isOpen_compl

private theorem contDiff_jn : ContDiff ℝ ∞ (jn (n := n)) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun z : Amb n => ‖z i‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ _ i)
  exact (h 0).add (h 1)

/-- The equation of the join sphere, with the time coordinate left unrestricted. -/
def joinConstraint (n : ℕ) (p : ℝ × Amb n) : ℝ := jn p.2 - 1

private theorem contDiff_joinConstraint : ContDiff ℝ ∞ (joinConstraint n) :=
  (contDiff_jn.comp contDiff_snd).sub contDiff_const

private theorem surjective_fderiv_joinConstraint {p : ℝ × Amb n} (hp : jn p.2 = 1) :
    Surjective (fderiv ℝ (joinConstraint n) p) := by
  let g : ℝ → ℝ × Amb n := fun s => (p.1, s • p.2)
  have hg₁ : g 1 = p := by simp [g]
  have hg : HasDerivAt g (0, p.2) 1 := by
    simpa only [g, id_eq, one_smul] using HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) (c := p.1))
      ((hasDerivAt_id (1 : ℝ)).smul_const p.2)
  have hc : HasFDerivAt (joinConstraint n) (fderiv ℝ (joinConstraint n) p) (g 1) := by
    rw [hg₁]
    exact (contDiff_joinConstraint.differentiable (by simp) p).hasFDerivAt
  have hd := hc.comp_hasDerivAt 1 hg
  have hsq : HasDerivAt ((joinConstraint n) ∘ g) 2 1 := by
    have hg' : (joinConstraint n) ∘ g = fun s : ℝ => s ^ 2 - 1 := by
      funext s
      simp [g, joinConstraint, jn_smul, hp]
    rw [hg']
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).sub_const 1 using 1 <;> norm_num
  have hradial := hd.unique hsq
  intro r
  refine ⟨(r / 2) • (0, p.2), ?_⟩
  rw [map_smul, hradial, smul_eq_mul]
  ring

/-- The constraint map defining the zero set inside the join sphere. -/
def transverseJoinLevel (H : ℝ × Amb n → Tgt m e) (p : ℝ × Amb n) : ℝ × Tgt m e :=
  (joinConstraint n p, H p)

/-- Smoothness and transversality of a join homotopy on the region that can contain zeros. -/
structure IsTransverseJoinHomotopy (A : Amb n → Tgt m e) (H : ℝ × Amb n → Tgt m e) : Prop where
  continuous : Continuous H
  equivariant : (dihedralAct n m e).Equivariant H
  smooth : ContDiffOn ℝ ∞ H (Prod.snd ⁻¹' joinFactorDomain n)
  initial : ∀ z, H (0, z) = A z
  terminal : ∀ z, jn z = 1 → H (1, z) ≠ 0
  nonfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart n, H (t, z) ≠ 0
  regular : ∀ p : ℝ × Amb n, p.1 ∈ Icc (0 : ℝ) 1 → jn p.2 = 1 → H p = 0 →
    Surjective (fderiv ℝ (transverseJoinLevel H) p)
  initial_regular : ∀ z, jn z = 1 → H (0, z) = 0 →
    Surjective (fun v : Amb n => fderiv ℝ (transverseJoinLevel H) (0, z) (0, v))

private theorem isClosed_joinNonFreePart : IsClosed (joinNonFreePart n) := by
  change IsClosed ({z : Amb n | jn z = 1} ∩
    ({z | z 0 = 0} ∪ ({z | z 1 = 0} ∪ ({z | z 1 = z 0} ∪ {z | z 1 = -z 0}))))
  exact (isClosed_eq continuous_jn continuous_const).inter
    ((isClosed_eq (continuous_apply 0) continuous_const).union
      ((isClosed_eq (continuous_apply 1) continuous_const).union
        ((isClosed_eq (continuous_apply 1) (continuous_apply 0)).union
          (isClosed_eq (continuous_apply 1) (continuous_apply 0).neg))))

private theorem isCompact_joinNonFreePart : IsCompact (joinNonFreePart n) :=
  isCompact_join.of_isClosed_subset isClosed_joinNonFreePart fun _ hz => hz.1

private theorem free_of_not_mem_joinNonFreePart {z : Amb n} (hz : jn z = 1)
    (hfree : z ∉ joinNonFreePart n) : (dihedralAct n m e).Free z := by
  have hne : ¬ (z 0 = 0 ∨ z 1 = 0 ∨ z 1 = z 0 ∨ z 1 = -z 0) :=
    fun h => hfree ⟨hz, h⟩
  push Not at hne
  exact free_of_ne hne.1 hne.2.1 hne.2.2.1 hne.2.2.2

private theorem joinFactorDomain_of_not_mem_joinNonFreePart {z : Amb n} (hz : jn z = 1)
    (hfree : z ∉ joinNonFreePart n) : z ∈ joinFactorDomain n :=
  ⟨fun h => hfree ⟨hz, Or.inl h⟩, fun h => hfree ⟨hz, Or.inr (Or.inl h)⟩⟩

private theorem initial_regular_of_agree {A : Amb n → Tgt m e} {H : ℝ × Amb n → Tgt m e}
    (hinit : ∀ z, H (0, z) = A z) {z : Amb n}
    (hH : DifferentiableAt ℝ H (0, z))
    (hA : Surjective (fderiv ℝ (fun x => (jn x - 1, A x)) z)) :
    Surjective (fun v : Amb n => fderiv ℝ (transverseJoinLevel H) (0, z) (0, v)) := by
  let ι := ContinuousLinearMap.inr ℝ ℝ (Amb n)
  have hD : DifferentiableAt ℝ (transverseJoinLevel H) (ι z) := by
    change DifferentiableAt ℝ (fun p : ℝ × Amb n => (joinConstraint n p, H p)) (0, z)
    exact (contDiff_joinConstraint.differentiable (by simp) _).prodMk hH
  have hcomp := hD.hasFDerivAt.comp z ι.hasFDerivAt
  have heq : transverseJoinLevel H ∘ ι = fun x => (jn x - 1, A x) := by
    funext x
    exact Prod.ext rfl (hinit x)
  rw [heq] at hcomp
  rw [hcomp.fderiv] at hA
  exact hA

set_option maxHeartbeats 900000 in
/-- A continuous dihedral join homotopy that starts at a transverse map and avoids zero on the
non-free part and the final slice admits a transverse replacement with the same initial map. -/
theorem exists_transverse_join_homotopy_on {G : ℝ × Amb n → Tgt m e} {V : Set (Amb n)}
    (hG : Continuous G) (he : (dihedralAct n m e).Equivariant G)
    (hV : joinFactorDomain n ⊆ V)
    (hinit : ∀ z ∈ V, ContDiffAt ℝ ∞ (fun x => G (0, x)) z)
    (hregular : ∀ z, jn z = 1 → G (0, z) = 0 →
      Surjective (fderiv ℝ (fun x => (jn x - 1, G (0, x))) z))
    (hterminal : ∀ z, jn z = 1 → G (1, z) ≠ 0)
    (hnonfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart n, G (t, z) ≠ 0) :
    ∃ H : ℝ × Amb n → Tgt m e, IsTransverseJoinHomotopy (fun z => G (0, z)) H ∧
      ∀ p : ℝ × Amb n, p.2 ∈ V → ContDiffAt ℝ ∞ H p := by
  let D := dihedralAct n m e
  let J : Set (Amb n) := {z | jn z = 1}
  let P : Set (ℝ × Amb n) := (Icc 0 1 ×ˢ joinNonFreePart n) ∪ ({1} ×ˢ J)
  have hP : IsCompact P :=
    (isCompact_Icc.prod isCompact_joinNonFreePart).union (isCompact_singleton.prod isCompact_join)
  let G₁ : ℝ × Amb n → Tgt m e := fun p => G (homotopyTime p.1, p.2)
  have hG₁ : Continuous G₁ :=
    hG.comp ((continuous_homotopyTime.comp continuous_fst).prodMk continuous_snd)
  have hPnz (p : ℝ × Amb n) (hp : p ∈ P) : G₁ p ≠ 0 := by
    rcases hp with hp | hp
    · exact hnonfree _ (homotopyTime_mem _) _ hp.2
    · have ht₁ : p.1 = 1 := hp.1
      simpa [G₁, ht₁] using hterminal _ hp.2
  obtain ⟨μ, hμ, hmargin⟩ := exists_margin hP hG₁.continuousOn hPnz
  obtain ⟨K, hK, heK, hsK, hK0, hnear⟩ := exists_collared_equivariant_approx D hG he hinit
    (show 0 < μ / 4 from by positivity)
  have hKmargin (p : ℝ × Amb n) (hp : p ∈ P) : μ / 2 < ‖K p‖ := by
    have hle : ‖G₁ p‖ ≤ ‖K p‖ + ‖K p - G₁ p‖ := by
      convert norm_sub_le (K p) (K p - G₁ p) using 2
      abel
    have := hmargin p hp
    have := hnear p
    change ‖K p - G₁ p‖ < μ / 4 at this
    linarith
  let R : Set (ℝ × Amb n) := (Icc 0 1 ×ˢ J) ∩ {p | ‖K p‖ ≤ μ / 2}
  let S : Set (Amb n) := Prod.snd '' R
  have hS : IsCompact S :=
    ((isCompact_Icc.prod isCompact_join).inter_right
      (isClosed_le hK.norm continuous_const)).image continuous_snd
  have hfree : ∀ z ∈ S, D.Free z := by
    rintro z ⟨p, hp, rfl⟩
    refine free_of_not_mem_joinNonFreePart hp.1.2 fun h => ?_
    exact (not_lt_of_ge hp.2) (hKmargin p (Or.inl ⟨hp.1.1, h⟩))
  obtain ⟨k, L, C, hC, hsL, heL, honto, hbound⟩ := D.exists_transversePerturbationFamily hS hfree
  let B : (ℝ × Amb n) → (Fin k → Tgt m e) →L[ℝ] Tgt m e :=
    fun p => Real.smoothTransition p.1 • L p.2
  have hsB : ContDiff ℝ ∞ (fun q : (ℝ × Amb n) × (Fin k → Tgt m e) => B q.1 q.2) :=
    (Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).smul
      (hsL.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  let U : Set (ℝ × Amb n) :=
    {p | jn p.2 = 1 ∧ p.2 ∈ S ∧ p.2 ∈ joinFactorDomain n ∧ 0 < p.1}
  obtain ⟨v, hv, htrans⟩ := TopComb.exists_small_transverseParameter
    (U := U) (c := joinConstraint n) (f := K) (B := B)
    (fun _ _ => contDiff_joinConstraint.contDiffAt) (fun p hp => hsK p (hV hp.2.2.1))
    (fun _ _ _ => hsB.contDiffAt) (fun _ hp => surjective_fderiv_joinConstraint hp.1)
    (fun p hp => by
      intro y
      have hη := (Real.smoothTransition.pos_of_pos hp.2.2.2).ne'
      obtain ⟨a, ha⟩ := honto p.2 hp.2.1 ((Real.smoothTransition p.1)⁻¹ • y)
      refine ⟨a, ?_⟩
      simp [B, ha, smul_smul, mul_inv_cancel₀ hη])
    (ε := μ / (2 * C)) (by positivity)
  let H : ℝ × Amb n → Tgt m e := fun p => K p + B p v
  have hsBv : ContDiff ℝ ∞ (fun p => B p v) := hsB.comp (contDiff_id.prodMk contDiff_const)
  have hsmall (p : ℝ × Amb n) : ‖B p v‖ < μ / 2 := by
    have hCe : C * (μ / (2 * C)) = μ / 2 := by field_simp
    calc
      ‖B p v‖ = Real.smoothTransition p.1 * ‖L p.2 v‖ := by
        change ‖Real.smoothTransition p.1 • L p.2 v‖ = _
        rw [norm_smul,
          Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      _ ≤ ‖L p.2 v‖ := mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      _ ≤ C * ‖v‖ := hbound _ _
      _ < μ / 2 := hCe ▸ mul_lt_mul_of_pos_left hv hC
  have hprotect (p : ℝ × Amb n) (hp : p ∈ P) : H p ≠ 0 := by
    intro hz
    have heq : K p = -(B p v) := eq_neg_of_add_eq_zero_left hz
    have := hKmargin p hp
    rw [heq, norm_neg] at this
    exact (not_lt_of_ge this.le) (hsmall p)
  have hzero {p : ℝ × Amb n} (hp : p.1 ∈ Icc 0 1) (hj : jn p.2 = 1) (hz : H p = 0) :
      p.2 ∈ S ∧ p.2 ∈ joinFactorDomain n := by
    have hnot : p.2 ∉ joinNonFreePart n := fun h => hprotect p (Or.inl ⟨hp, h⟩) hz
    refine ⟨⟨p, ⟨⟨hp, hj⟩, ?_⟩, rfl⟩, joinFactorDomain_of_not_mem_joinNonFreePart hj hnot⟩
    have hEq : K p = -(B p v) := eq_neg_of_add_eq_zero_left hz
    change ‖K p‖ ≤ μ / 2
    rw [hEq, norm_neg]
    exact (hsmall p).le
  have hH0 (z : Amb n) : H (0, z) = G (0, z) := by
    change K (0, z) + Real.smoothTransition 0 • L z v = G (0, z)
    rw [Real.smoothTransition.zero, zero_smul, add_zero, hK0 0 (by norm_num)]
  have hHsm (p : ℝ × Amb n) (hp : p.2 ∈ V) : ContDiffAt ℝ ∞ H p :=
    (hsK p hp).add hsBv.contDiffAt
  have hH0reg (z : Amb n) (hj : jn z = 1) (hz : H (0, z) = 0) :
      Surjective (fun w : Amb n => fderiv ℝ (transverseJoinLevel H) (0, z) (0, w)) := by
    have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hzfactor : z ∈ joinFactorDomain n := (hzero (p := (0, z)) ht hj hz).2
    have hd : DifferentiableAt ℝ H (0, z) :=
      (hHsm (0, z) (hV hzfactor)).differentiableAt (by simp)
    have hG0 : G (0, z) = 0 := (hH0 z).symm.trans hz
    exact initial_regular_of_agree (H := H) hH0 hd (hregular z hj hG0)
  refine ⟨H, ⟨hK.add hsBv.continuous, D.equivariant_add heK ⟨?_, ?_, ?_⟩,
    fun p hp => (hHsm p (hV hp)).contDiffWithinAt, hH0,
    fun z hz => hprotect (1, z) (Or.inr ⟨rfl, hz⟩),
    fun t ht z hz => hprotect (t, z) (Or.inl ⟨ht, hz⟩), ?_, hH0reg⟩, hHsm⟩
  · intro t z
    have hL : L (D.A₀ z) v = D.T₀ (L z v) := (heL v).map_A₀ t z
    simp only [B, smul_apply, hL, map_smul]
  · intro t z
    have hL : L (D.A₁ z) v = D.T₁ (L z v) := (heL v).map_A₁ t z
    simp only [B, smul_apply, hL, map_smul]
  · intro t z
    have hL : L (D.Aτ z) v = D.Tτ (L z v) := (heL v).map_Aτ t z
    simp only [B, smul_apply, hL, map_smul]
  · rintro ⟨t, z⟩ ht hz hH
    by_cases h : t = 0
    · subst t
      intro w
      obtain ⟨u, hu⟩ := hH0reg z hz hH w
      exact ⟨(0, u), hu⟩
    · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
      obtain ⟨hzS, hzU⟩ := hzero (p := (t, z)) ht hz hH
      exact htrans (t, z) ⟨hz, hzS, hzU, hpos⟩ (sub_eq_zero.mpr hz) hH

/-- A transverse replacement, smooth where both join factors are nonzero. -/
theorem exists_transverse_join_homotopy {G : ℝ × Amb n → Tgt m e}
    (hG : Continuous G) (he : (dihedralAct n m e).Equivariant G)
    (hinit : ∀ z ∈ joinFactorDomain n, ContDiffAt ℝ ∞ (fun x => G (0, x)) z)
    (hregular : ∀ z, jn z = 1 → G (0, z) = 0 →
      Surjective (fderiv ℝ (fun x => (jn x - 1, G (0, x))) z))
    (hterminal : ∀ z, jn z = 1 → G (1, z) ≠ 0)
    (hnonfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart n, G (t, z) ≠ 0) :
    ∃ H : ℝ × Amb n → Tgt m e, IsTransverseJoinHomotopy (fun z => G (0, z)) H := by
  obtain ⟨H, hH, _⟩ := exists_transverse_join_homotopy_on hG he (Subset.rfl) hinit
    hregular hterminal hnonfree
  exact ⟨H, hH⟩

/-- When the initial map is smooth everywhere, the relative transverse replacement is smooth
everywhere as well. -/
theorem exists_transverse_join_homotopy_smooth {G : ℝ × Amb n → Tgt m e}
    (hG : Continuous G) (he : (dihedralAct n m e).Equivariant G)
    (hinit : ContDiff ℝ ∞ (fun x => G (0, x)))
    (hregular : ∀ z, jn z = 1 → G (0, z) = 0 →
      Surjective (fderiv ℝ (fun x => (jn x - 1, G (0, x))) z))
    (hterminal : ∀ z, jn z = 1 → G (1, z) ≠ 0)
    (hnonfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ joinNonFreePart n, G (t, z) ≠ 0) :
    ∃ H : ℝ × Amb n → Tgt m e, IsTransverseJoinHomotopy (fun z => G (0, z)) H ∧
      ContDiff ℝ ∞ H := by
  obtain ⟨H, hH, hs⟩ := exists_transverse_join_homotopy_on hG he (subset_univ _)
    (fun _ _ => hinit.contDiffAt) hregular hterminal hnonfree
  exact ⟨H, hH, contDiff_iff_contDiffAt.mpr (fun p => hs p (mem_univ _))⟩

/-- The transverse replacement of a continuous homotopy of joined maps. -/
theorem exists_transverse_of_isJoinHomotopy
    {f₁ f₂ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {g₁ g₂ : Pt n → Fin 2 → Fin e → ℝ} {G : ℝ × Amb n → Tgt m e}
    (hG : IsJoinHomotopy f₁ f₂ g₁ g₂ G)
    (h₂ : IsD4Map f₂ g₂) (h₂nz : ∀ x, x ∉ zeroSet f₂ g₂)
    (hsm : ∀ z ∈ joinFactorDomain n, ContDiffAt ℝ ∞ (joinMap f₁ g₁) z)
    (hreg : ∀ z, jn z = 1 → joinMap f₁ g₁ z = 0 →
      Surjective (fderiv ℝ (fun x => (jn x - 1, joinMap f₁ g₁ x)) z)) :
    ∃ H : ℝ × Amb n → Tgt m e, IsTransverseJoinHomotopy (joinMap f₁ g₁) H := by
  have hinitial : (fun z => G (0, z)) = joinMap f₁ g₁ := funext hG.at_zero
  obtain ⟨H, hH⟩ := exists_transverse_join_homotopy hG.continuous hG.equivariant
    (by rw [hinitial]; exact hsm)
    (fun z hz h₀ => by simpa only [hG.at_zero] using hreg z hz (hG.at_zero z ▸ h₀))
    (fun z hz h₀ => h₂nz _ ((joinMap_eq_zero_iff h₂.sum_eq_zero hz).1 (hG.at_one z ▸ h₀)).2)
    (fun _ ht _ hz => hG.nonfree ht hz.1 hz.2)
  exact ⟨H, hinitial ▸ hH⟩

/-- **Proposition 6.7**, in the range `m ≥ 4` of `proposition_6_2_b`. The initial joined map is
smooth on the open set where both join factors are nonzero and transverse at its zeros there.
Its transverse replacement agrees with it on the whole initial slice. -/
theorem proposition_6_7 (hm : 4 ≤ m) (hn : n = (3 * m + 1) / 2 + e)
    {f₁ f₂ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {g₁ g₂ : Pt n → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂)
    (h₁nz : ∀ x, NonFree x → x ∉ zeroSet f₁ g₁) (h₂nz : ∀ x, x ∉ zeroSet f₂ g₂)
    (hsm : ∀ z ∈ joinFactorDomain n, ContDiffAt ℝ ∞ (joinMap f₁ g₁) z)
    (hreg : ∀ z, jn z = 1 → joinMap f₁ g₁ z = 0 →
      Surjective (fderiv ℝ (fun x => (jn x - 1, joinMap f₁ g₁ x)) z)) :
    ∃ H : ℝ × Amb n → Tgt m e, IsTransverseJoinHomotopy (joinMap f₁ g₁) H := by
  obtain ⟨G, hG⟩ := proposition_6_2_b hm hn h₁ h₂ h₁nz (fun x _ => h₂nz x)
  exact exists_transverse_of_isJoinHomotopy hG h₂ h₂nz hsm hreg

/-- **Proposition 6.7 for shielded maps.** The shield gives an explicit non-free-avoiding join
homotopy, including when `m = 2`. -/
theorem proposition_6_7_shielded (hm : 0 < m)
    {f₁ f₂ : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {g₁ g₂ : Pt n → Fin 2 → Fin e → ℝ}
    (h₁ : IsD4Map f₁ g₁) (h₂ : IsD4Map f₂ g₂) (h₁s : IsShielded f₁) (h₂s : IsShielded f₂)
    (h₁nz : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet f₁ g₁) (h₂nz : ∀ x, x ∉ zeroSet f₂ g₂)
    (hsm : ∀ z ∈ joinFactorDomain n, ContDiffAt ℝ ∞ (joinMap f₁ g₁) z)
    (hreg : ∀ z, jn z = 1 → joinMap f₁ g₁ z = 0 →
      Surjective (fderiv ℝ (fun x => (jn x - 1, joinMap f₁ g₁ x)) z)) :
    ∃ H : ℝ × Amb n → Tgt m e, IsTransverseJoinHomotopy (joinMap f₁ g₁) H :=
  exists_transverse_of_isJoinHomotopy
    (isJoinHomotopy_shielded hm h₁ h₂ h₁s h₂s h₁nz (fun x _ => h₂nz x)) h₂ h₂nz hsm hreg

private theorem transverseJoinLevel_eq_zero {H : ℝ × Amb n → Tgt m e} {p : ℝ × Amb n} :
    transverseJoinLevel H p = 0 ↔ jn p.2 = 1 ∧ H p = 0 := by
  change (jn p.2 - 1, H p) = (0, 0) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]

/-- Zeros of the transverse join homotopy over the closed time interval form a compact set. -/
theorem IsTransverseJoinHomotopy.isCompact_zeroBand {A : Amb n → Tgt m e}
    {H : ℝ × Amb n → Tgt m e} (h : IsTransverseJoinHomotopy A H) :
    IsCompact {p : ℝ × Amb n | p.1 ∈ Icc (0 : ℝ) 1 ∧ transverseJoinLevel H p = 0} := by
  have hset : {p : ℝ × Amb n | p.1 ∈ Icc (0 : ℝ) 1 ∧ transverseJoinLevel H p = 0} =
      (Icc 0 1 ×ˢ {z | jn z = 1}) ∩ {p | H p = 0} := by
    ext p
    simp [transverseJoinLevel_eq_zero, and_assoc]
  rw [hset]
  exact (isCompact_Icc.prod isCompact_join).inter_right (isClosed_eq h.continuous continuous_const)

/-- In the dimension of the equipartition test map, the compact zero set is a smooth
one-manifold with boundary at the initial time slice. -/
theorem IsTransverseJoinHomotopy.exists_zeroManifold {A : Amb n → Tgt m e}
    {H : ℝ × Amb n → Tgt m e} (h : IsTransverseJoinHomotopy A H)
    (hdim : 2 * n = 3 * m + 2 * e) :
    let Z := {p : ℝ × Amb n | p.1 ∈ Icc (0 : ℝ) 1 ∧ transverseJoinLevel H p = 0}
    ∃ atlas : ChartedSpace (EuclideanHalfSpace 1) Z,
      letI := atlas
      IsManifold (𝓡∂ 1) ∞ Z ∧
        ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × Amb n) ∞ (Subtype.val : Z → ℝ × Amb n) ∧
        (𝓡∂ 1).boundary Z = {p : Z | p.1.1 = 0} := by
  dsimp only
  have hdim' : finrank ℝ (Amb n) = finrank ℝ (ℝ × Tgt m e) := by
    rw [finrank_amb, finrank_prod, finrank_self, finrank_tgt]
    omega
  have hU := (isOpen_joinFactorDomain (n := n)).preimage
    (continuous_snd : Continuous (Prod.snd : ℝ × Amb n → Amb n))
  have hs : ContDiffOn ℝ ∞ (transverseJoinLevel H) (Prod.snd ⁻¹' joinFactorDomain n) :=
    contDiff_joinConstraint.contDiffOn.prodMk h.smooth
  have hreg (p : ℝ × Amb n) (hp : p.1 ∈ Icc (0 : ℝ) 1) (hz : transverseJoinLevel H p = 0) :
      p.2 ∈ joinFactorDomain n ∧ Surjective (fderiv ℝ (transverseJoinLevel H) p) := by
    obtain ⟨hj, hH⟩ := transverseJoinLevel_eq_zero.1 hz
    exact ⟨joinFactorDomain_of_not_mem_joinNonFreePart hj (fun hz => h.nonfree _ hp _ hz hH),
      h.regular p hp hj hH⟩
  have hface (p : ℝ × Amb n) (hp : p.1 = 0 ∨ p.1 = 1) (hz : transverseJoinLevel H p = 0) :
      Surjective (fun v : Amb n => fderiv ℝ (transverseJoinLevel H) p (0, v)) := by
    obtain ⟨hj, hH⟩ := transverseJoinLevel_eq_zero.1 hz
    rcases p with ⟨t, z⟩
    rcases hp with ht | ht
    · change t = 0 at ht
      subst t
      exact h.initial_regular z hj hH
    · change t = 1 at ht
      subst t
      exact (h.terminal z hj hH).elim
  obtain ⟨atlas, hm, hi, hb⟩ := TopComb.Manifold.exists_manifold_regularZeroBand
    (transverseJoinLevel H) (show (0 : ℝ) < 1 from zero_lt_one) hdim' hU hs hreg hface
  refine ⟨atlas, hm, hi, hb.trans ?_⟩
  ext p
  refine ⟨fun hp => hp.elim id (fun h₁ => ?_), Or.inl⟩
  obtain ⟨hj, hH⟩ := transverseJoinLevel_eq_zero.1 p.2.2
  have hp : p.1 = (1, p.1.2) := Prod.ext h₁ rfl
  rw [hp] at hH
  exact (h.terminal p.1.2 hj hH).elim

end TransversalEquipartitions
