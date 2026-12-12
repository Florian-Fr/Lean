module

public import TopComb.Obstruction.Homotopy
public import TopComb.Obstruction.SubgroupGeneric
public import TopComb.Obstruction.SubgroupDegree

@[expose] public section

/-!
# Obstruction homotopies equivariant for permutation subgroups

The straight-line homotopy from the reference map to a sphere map is approximated by
subgroup-equivariant generic lattice values. The collar degree identity then gives an
equivariant coboundary. This applies to the cyclic action of Lemma 4.3 of arXiv:1806.02484.
-/

noncomputable section

open Finset Topology Filter
open scoped Classical

namespace TopComb.Obstruction

variable {N m d q : ℕ}

namespace SubgroupData

variable (G : Subgroup (Equiv.Perm (Fin (m + 1))))
variable {K : Cx N} {dd : Fin (m + 1) → ℕ}
  {Φ : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ}

theorem sample_lact
    (hΦ : ∀ π ∈ G, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd,
      Φ t (tupAct π y) = actE π (Φ t y))
    (π : Equiv.Perm (Fin (m + 1))) (hπ : π ∈ G) (c : Fin ((m + 1) * N + 1) → ℤ) :
    sample K dd Φ q (lact π c) = actE π (sample K dd Φ q c) := by
  have hiff : tupAct π (lpt q c).2 ∈ PiK K dd ↔ (lpt q c).2 ∈ PiK K dd := by
    refine ⟨fun h => ?_, tupAct_mem_PiK π⟩
    have := tupAct_mem_PiK π⁻¹ h
    rwa [tupAct_tupAct, inv_mul_cancel, show tupAct (1 : Equiv.Perm (Fin (m + 1))) (lpt q c).2 =
      (lpt q c).2 from funext fun i => rfl] at this
  unfold sample
  rw [lpt_lact]
  by_cases h : lpt q c ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd
  · have h' : ((lpt q c).1, tupAct π (lpt q c).2) ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd :=
      ⟨h.1, hiff.2 h.2⟩
    simp only [h, h', ↓reduceIte]
    exact hΦ π hπ _ h.1 _ h.2
  · have h' : ((lpt q c).1, tupAct π (lpt q c).2) ∉ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd :=
      fun h'' => h ⟨h''.1, hiff.1 h''.2⟩
    simp only [h, h', ↓reduceIte, map_zero]

/-- The symmetrization fixes the equivariant samples. -/
theorem symL_sample
    (hΦ : ∀ π ∈ G, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd,
      Φ t (tupAct π y) = actE π (Φ t y)) :
    symL G (((Fintype.card G : ℝ)⁻¹) • sample K dd Φ q) = sample K dd Φ q := by
  funext c
  rw [symL_apply]
  have h : ∀ π : G,
      actE (π : Equiv.Perm (Fin (m + 1)))
        (((Fintype.card G : ℝ)⁻¹ • sample K dd Φ q)
          (lact (π : Equiv.Perm (Fin (m + 1)))⁻¹ c)) =
        ((Fintype.card G : ℝ)⁻¹) • sample K dd Φ q c := by
    intro π
    rw [Pi.smul_apply, map_smul,
      sample_lact G hΦ (π : Equiv.Perm (Fin (m + 1)))⁻¹ (G.inv_mem π.property),
      ← LinearMap.comp_apply, ← actE_mul,
      mul_inv_cancel, actE_one, LinearMap.id_apply]
  rw [sum_congr rfl fun π _ => h π, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- Generic equivariant PL approximation of a homotopy. A homotopy `Φ`, continuous on
`[0,1] × Π` and equivariant there, is uniformly approximated on `[0,1] × Π` by the interpolation of
symmetrized values `symL G Z` (equivariant: `symL_lact`) that are independent on every orbit-free
set of lattice points; so the regularity lemmas `isRegZ_G0`, `isRegZ_G1`, `isRegZ_Gt` and
`Hint_ne_zero_low` apply to it. This approximation is used in Lemma 4.3 of arXiv:1806.02484. -/
theorem exists_genericApprox
    (hcont : ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => Φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd))
    (hΦ : ∀ π ∈ G, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd,
      Φ t (tupAct π y) = actE π (Φ t y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q > 0, ∃ Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ,
      (∀ S ⊆ PLat (m + 1) N q, OrbitFree S → GenOK (symL G Z) S) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd, ‖Hint q (symL G Z) t y - Φ t y‖ < ε := by
  classical
  have hX : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) := isCompact_Icc.prod (isCompact_PiK K dd)
  obtain ⟨δ, hδ, hδX⟩ := Metric.uniformContinuousOn_iff.1
    (hX.uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  set q := ⌈2 / δ⌉₊ + 1 with hqdef
  have hq : 0 < q := Nat.succ_pos _
  have h2q : 2 / (q : ℝ) < δ := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : 2 / δ < q := by
      rw [hqdef, Nat.cast_add, Nat.cast_one]
      exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    rw [div_lt_iff₀ hq']
    rw [div_lt_iff₀ hδ] at h1
    linarith
  obtain ⟨Z, hZ, hZgen⟩ := exists_generic G (d := d)
    ((PLat (m + 1) N q).powerset.filter OrbitFree) (fun S hS => (mem_filter.1 hS).2)
    (((Fintype.card G : ℝ)⁻¹) • sample K dd Φ q) (PLat (m + 1) N q) (half_pos hε)
  rw [symL_sample G hΦ] at hZ
  refine ⟨q, hq, Z, fun S hS hof => hZgen S (mem_filter.2 ⟨mem_powerset.2 hS, hof⟩), ?_⟩
  intro t ht y hy
  have hd : InDom t y := ⟨ht, fun i => hy.1.1 i⟩
  refine norm_Hint_sub_lt (W := sample K dd Φ q) hd fun c hc => ?_
  have hcX : lpt q c ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd :=
    ⟨ltime_mem_Icc hq (mem_carrier.1 hc).1, lpt_mem_PiK hq hy ht hc⟩
  have h1 := hZ c (mem_carrier.1 hc).1
  have h2 := hδX _ hcX (t, y) ⟨ht, hy⟩ ((dist_lpt_lt_prod hq hd hc).trans h2q)
  rw [dist_eq_norm] at h2
  rw [sample_eq hcX] at h1 ⊢
  linarith

end SubgroupData

variable {G : Subgroup (Equiv.Perm (Fin (m + 1)))}

/-- A subgroup-equivariant sphere map yields a regular homotopy separating the endpoint from
zero, as used for Lemma 4.3 of arXiv:1806.02484. -/
theorem exists_isGoodHSubgroup {K : Cx N} {dd : Fin (m + 1) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {g : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m + 1) → Fin d → ℝ}
    (hg : IsSubgroupMap G tupAct tupAct (PiK K dd) (SW (m + 1) d) g) :
    ∃ H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ, IsGoodHSubgroup G K dd f H := by
  have hX := isCompact_PiK K dd
  -- lower bounds for `‖tgt f‖` on the cells of dimension `< md` and for `‖tgtL ∘ g‖` on `Π`
  obtain ⟨η₀, hη₀, hη₀C, -⟩ := exists_eta_delta hX (isCompact_lowPart K dd (m * d))
    (lowPart_subset K dd (m * d)) (continuousOn_tgt (m := m) hf.2.1)
    fun y hy => tgt_ne_zero_of_mem_lowPart hf hy
  obtain ⟨η₁, hη₁, hη₁C, -⟩ := exists_eta_delta hX hX subset_rfl
    ((LinearMap.continuous_of_finiteDimensional (tgtL m d)).comp_continuousOn hg.1)
    fun y hy => tgtL_ne_zero_of_mem_SW (hg.2.1 hy)
  -- a generic approximation of the straight-line homotopy
  obtain ⟨q, hq, Z, hgen, hclose⟩ := SubgroupData.exists_genericApprox G (Φ := Kh f g)
    (continuousOn_Kh hf.2.1 hg.1) (fun π hπ t _ y hy => by
      rw [Kh, Kh, tgt_tupAct, hg.2.2 π hπ y hy, tgtL_tupAct,
        map_add, map_smul, map_smul]) (lt_min hη₀ hη₁)
  refine ⟨fun t y => Hint q (SubgroupData.symL G Z) t y, ?_⟩
  refine
    { cont := continuous_Hint q (SubgroupData.symL G Z)
      equiv := fun π hπ t y => Hint_tupAct q π (actE π)
        (fun c => SubgroupData.symL_lact G Z ⟨π, hπ⟩ c) t y
      one_ne := ?_
      low_ne := fun t ht y hy hdim => Hint_ne_zero_low hq hgen ⟨ht.1, ht.2⟩ hy hdim
      close := ?_
      reg0 := fun μ hμ hE => isRegZ_G0 hq hgen hμ hE
      regt := fun τ hτ hk => isRegZ_Gt hq hgen hτ hk }
  · intro y hy h0
    have h0' : Hint q (SubgroupData.symL G Z) 1 y = 0 := h0
    have h := hclose 1 ⟨zero_le_one, le_rfl⟩ y hy
    rw [Kh_one, h0', zero_sub, norm_neg] at h
    exact absurd (hη₁C y hy) (not_le.2 (h.trans_le (min_le_right _ _)))
  · intro y hy hdim
    have h := hclose 0 ⟨le_rfl, zero_le_one⟩ y hy
    rw [Kh_zero] at h
    exact h.trans_le ((min_le_left _ _).trans (hη₀C y (mem_lowPart hy hdim)))

/-- A subgroup-equivariant sphere map makes the obstruction cocycle a subgroup-equivariant
coboundary, as used for Lemma 4.3 of arXiv:1806.02484. -/
theorem isEqCoboundarySubgroup_phi_of_map {K : Cx N} {dd : Fin (m + 1) → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hmd : 1 ≤ m * d) (hf : IsGP K dd f)
    {g : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m + 1) → Fin d → ℝ}
    (hg : IsSubgroupMap G tupAct tupAct (PiK K dd) (SW (m + 1) d) g) :
    IsEqCoboundarySubgroup G K dd d (m * d - 1) (phi K dd f) := by
  obtain ⟨H, hH⟩ := exists_isGoodHSubgroup hf hg
  exact isEqCoboundarySubgroup_phi_of_isGoodH hmd hf hH

end TopComb.Obstruction
