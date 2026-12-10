module

public import AdmissiblePrescribable.AKS.SphereMap
public import AdmissiblePrescribable.AKS.Extension
public import AdmissiblePrescribable.AKS.Model

@[expose] public section

/-!
# Assembly: `AKSInput` from a signed binomial identity

Suppose a finite set `S` of steps carries sizes `kk s ∈ [1, r - 1]`, distinct angles
`θ s ∈ (0, π)`, and flags `tw s` with `1 + ∑ₛ ±C(r, kk s) = 0` (`+` iff `tw s`). Then the
push map on `V = W_r ⊕ W_r` with the points `y_{s,A}` gives an equivariant self-map of `S(V)` of
degree `0`, which is null-homotopic (Hopf), and [AKS, Lemma 3.1] (`Extension.lean`) gives the
`𝔖_r`-map required by `AKSInput r`.

* `aks_of_steps`: the conclusion of `AKSInput r` from such step data.
-/

noncomputable section

open Finset Metric

namespace AdmissiblePrescribable.AKS

variable {r : ℕ}

/-- The unit sphere of `V`. -/
abbrev Sph (r : ℕ) := sphere (0 : VV r) 1

theorem actV_mem_Sph (σ : Equiv.Perm (Fin r)) (x : Sph r) : actV σ x ∈ Sph r := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.1 x.2

instance : SMul (Equiv.Perm (Fin r)) (Sph r) := ⟨fun σ x => ⟨actV σ x, actV_mem_Sph σ x⟩⟩

theorem coe_smul_Sph (σ : Equiv.Perm (Fin r)) (x : Sph r) :
    ((σ • x : Sph r) : VV r) = actV σ x := rfl

instance : MulAction (Equiv.Perm (Fin r)) (Sph r) where
  one_smul x := Subtype.ext (by rw [coe_smul_Sph]; exact actV_one _)
  mul_smul σ τ x := Subtype.ext (by rw [coe_smul_Sph, coe_smul_Sph, coe_smul_Sph]; exact actV_mul _ _ _)

instance : ContinuousConstSMul (Equiv.Perm (Fin r)) (Sph r) :=
  ⟨fun σ => ((actV σ).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- `V → (ℝ²)^r`. -/
def emb (x : VV r) : Fin r → Fin 2 → ℝ := fun i k => (x : EE r) (i, k)

theorem continuous_emb : Continuous (emb (r := r)) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  exact (PiLp.continuous_apply 2 _ (i, k)).comp continuous_subtype_val

theorem emb_actV (σ : Equiv.Perm (Fin r)) (x : VV r) : emb (actV σ x) = tupAct σ (emb x) := rfl

theorem emb_not_diag (hr : 1 ≤ r) {x : VV r} (hx : x ≠ 0) : ¬ ∀ i j, emb x i = emb x j := by
  intro h
  apply hx
  refine VV_ext fun ik => ?_
  have hsum := x.2 ik.2
  have hconst : ∀ i, (x : EE r) (i, ik.2) = (x : EE r) (ik.1, ik.2) := fun i =>
    congrFun (h i ik.1) ik.2
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  simpa using (mul_eq_zero.1 hsum).resolve_left hr'

/-- `2 ≤ dim V`, from an orthonormal pair `y, J y`. -/
theorem two_le_finrank (y : VV r) (hy : ‖y‖ = 1) : 2 ≤ Module.finrank ℝ (VV r) := by
  have ho : Orthonormal ℝ ![y, JV r y] := by
    rw [orthonormal_iff_ite]
    intro i j
    have h01 : @inner ℝ _ _ y (JV r y) = 0 := by rw [real_inner_comm]; exact inner_JV_self y
    have h00 : @inner ℝ _ _ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
    have h11 : @inner ℝ _ _ (JV r y) (JV r y) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_JV, hy]; norm_num
    have h10 : @inner ℝ _ _ (JV r y) y = 0 := inner_JV_self y
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  simpa using ho.linearIndependent.fintype_card_le_finrank

theorem sum_const_choose (r k : ℕ) (c : ℤ) :
    (∑ _x : {A : Finset (Fin r) // A.card = k}, c) = c * (r.choose k : ℤ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul,
    mul_comm]

/-- **`AKSInput` from step data.** -/
theorem aks_of_steps (hr : 2 ≤ r) {S : Type} [Fintype S] (kk : S → ℕ) (θ : S → ℝ) (tw : S → Bool)
    (hk : ∀ s, 1 ≤ kk s ∧ kk s < r) (hθ : ∀ s, 0 < θ s ∧ θ s < Real.pi) (hinj : Function.Injective θ)
    (hsum : 1 + ∑ s, (if tw s then 1 else -1) * (r.choose (kk s) : ℤ) = 0)
    (U : Type) [Fintype U] [MulAction (Equiv.Perm (Fin r)) U] (K : Set (Finset U))
    (h1 : ∀ c ∈ K, c.Nonempty)
    (h2 : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K)
    (h3 : ∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K, c.map ⟨(π • ·), MulAction.injective π⟩ ∈ K)
    (h4 : ∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K,
      c.map ⟨(π • ·), MulAction.injective π⟩ = c → π = 1) :
    ∃ f : (U → ℝ) → (Fin r → Fin 2 → ℝ),
      IsSrMap (fun π p u => p (π⁻¹ • u)) tupAct (Realization K) {y | ¬ ∀ i j, y i = y j} f := by
  -- the points and the push map
  let pts : Idx kk r → VV r := pt (θ := θ)
  let tws : Idx kk r → Bool := fun p => tw p.1
  have hpinj : Function.Injective pts := pt_injective hk hθ hinj
  obtain ⟨δ, hδ0, hδ1, hsep⟩ := exists_sep pts hpinj
  have hyp : PushHyp (JV r) δ pts :=
    { inner_J_self := inner_JV_self
      norm_J := norm_JV
      norm_pt := norm_pt hk
      delta_pos := hδ0
      delta_lt := hδ1
      sep := fun i j hij => by rw [← dist_eq_norm]; exact hsep i j hij }
  -- the degree sum vanishes
  have hsum' : 1 + ∑ p : Idx kk r, (if tws p then 1 else -1 : ℤ) = 0 := by
    rw [← hsum, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    convert sum_const_choose r (kk s) (if tw s then 1 else -1) using 1
  -- a point, hence `2 ≤ dim V`
  obtain ⟨s₀⟩ : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    simp at hsum
  obtain ⟨A₀, -, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin r)))
    (n := kk s₀) (by simpa using (hk s₀).2.le)
  have hV : 2 ≤ Module.finrank ℝ (VV r) :=
    two_le_finrank (pts ⟨s₀, A₀, hA₀⟩) (norm_pt hk _)
  have : Nontrivial (VV r) := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hV)
  -- the null-homotopic equivariant self-map of the sphere
  let g : C(Sph r, Sph r) :=
    BrouwerDegree.sphereMapOfMapsTo (phi (JV r) δ pts tws) hyp.continuousOn_phi hyp.phi_mapsTo
  have hnull : g.Nullhomotopic := PushHyp.nullhomotopic_phi hV hyp hsum'
  have hg : ∀ (π : Equiv.Perm (Fin r)) (x : Sph r), g (π • x) = π • g x := by
    intro π x
    apply Subtype.ext
    exact phi_map (JV r) δ pts tws (actV π) (permIdx π) (JV_actV π) (pt_perm π)
      (fun _ => rfl) x
  -- Lemma 3.1
  have hK : FreeCx (Equiv.Perm (Fin r)) K := ⟨h1, h2, h3, h4⟩
  obtain ⟨F, hF, hFe⟩ := exists_equivariant_of_nullhomotopic hK g hg hnull
  refine ⟨fun p => emb (F p : VV r), ?_, ?_, ?_⟩
  · exact continuous_emb.comp_continuousOn (continuous_subtype_val.comp_continuousOn hF)
  · intro p _
    refine emb_not_diag (by omega) fun h0 => ?_
    have := mem_sphere_zero_iff_norm.1 (F p).2
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · intro π p hp
    change emb (F (pAct π p) : VV r) = _
    rw [hFe π p hp, coe_smul_Sph, emb_actV]

end AdmissiblePrescribable.AKS
