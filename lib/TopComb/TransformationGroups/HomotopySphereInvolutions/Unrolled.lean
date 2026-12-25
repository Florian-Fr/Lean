module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Flattening
public import TopComb.TransformationGroups.SphereInvolutions.Unrolled

/-!
# The involution of `M × ℝ` given by an involution of `M × [0, 1]`

* `TopComb.SmoothInvolution.tangent_ext`: tangent vectors of `M × [0, 1]` are given by their
  component in `M` and the derivative of the height;
* `TopComb.SmoothInvolution.Flattening J`: coordinates of `M × [0, 1]` in which the involution `J`
  preserves the height near the ends;
* `TopComb.SmoothInvolution.Flattening.lift`: the smooth involution of `M × ℝ` that is given by `J`
  in these coordinates.

The statements extend those of `TopComb.TransformationGroups.SphereInvolutions.Unrolled` from `Sⁿ`
to manifolds `M`; for `M = Sⁿ` they are the statements on `TopComb.SphereInvolution.Flattening` with
the same names.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]

/-! ### Tangent vectors of `M × [0, 1]` -/

omit [IsManifold (𝓡 n) ∞ M] in
theorem heightDeriv_eq (p : M × Icc (0 : ℝ) 1) (v : TangentSpace (modelC n) p) :
    heightDeriv p v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) p.2 (v.2 : Euc 1) := by
  refine (mfderiv_comp_apply p (g := fun t : Icc (0 : ℝ) 1 => (t : ℝ)) (f := Prod.snd)
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable (by simp) _) mdifferentiableAt_snd
      v).trans ?_
  rw [mfderiv_snd]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- A tangent vector of `M × [0, 1]` is given by its component in `M` and the derivative of the
height. -/
theorem tangent_ext {p : M × Icc (0 : ℝ) 1} {v w : Euc n × Euc 1} (h₁ : v.1 = w.1)
    (h₂ : heightDeriv p v = heightDeriv p w) : v = w := by
  refine Prod.ext h₁ ?_
  have h₂ := (heightDeriv_eq p v).symm.trans (h₂.trans (heightDeriv_eq p w))
  let L : Euc 1 →ₗ[ℝ] ℝ :=
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) p.2).toLinearMap
  have hL : Function.Surjective L := LinearMap.surjective fun h => by
    have h1 : L (1 : TangentSpace (𝓡∂ 1) p.2) = (1 : ℝ) := mfderiv_subtypeVal_Icc_one p.2
    rw [h] at h1
    exact zero_ne_one h1
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hL h₂

/-! ### Coordinates -/

/-- **Coordinates of `M × [0, 1]` for an involution**: maps `(x, t) ↦ (x, S(x, t))` of `M × ℝ`
onto `M × [0, 1]` as in `TopComb.exists_flattening`, for a smooth involution `J` that preserves the
ends. -/
structure Flattening (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1) where
  contMDiff : ContMDiff (modelC n) (modelC n) ∞ J
  involutive : Function.Involutive J
  map_zero : ∀ x, (J (x, 0)).2 = 0
  map_one : ∀ x, (J (x, 1)).2 = 1
  /-- The height. -/
  S : M × ℝ → Icc (0 : ℝ) 1
  /-- The width of the parts near the ends. -/
  ε : ℝ
  contMDiff_S : ContMDiff (modelQ n) (𝓡∂ 1) ∞ S
  ε_pos : 0 < ε
  ε_lt : ε < 1 / 3
  S_of_nonpos : ∀ x, ∀ t ≤ 0, S (x, t) = 0
  S_of_one_le : ∀ x t, 1 ≤ t → S (x, t) = 1
  exists_hasDerivAt : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d, 0 < d ∧
    HasDerivAt (fun t => (S (x, t) : ℝ)) d t
  snd_eq : ∀ x t, t < ε ∨ 1 - ε < t → (J (x, S (x, t))).2 = S ((J (x, S (x, t))).1, t)

theorem nonempty_flattening [T2Space M] [CompactSpace M] [Nonempty M]
    {J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1} (hJ : ContMDiff (modelC n) (modelC n) ∞ J)
    (hi : Function.Involutive J)
    (h₀ : ∀ x, (J (x, 0)).2 = 0) (h₁ : ∀ x, (J (x, 1)).2 = 1) : Nonempty (Flattening n J) :=
  let ⟨S, ε, h⟩ := exists_flattening hJ hi h₀ h₁
  ⟨⟨hJ, hi, h₀, h₁, S, ε, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2⟩⟩

namespace Flattening

variable {J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1} (F : Flattening n J)

/-- The map `(x, t) ↦ (x, S(x, t))`. -/
def D (z : M × ℝ) : M × Icc (0 : ℝ) 1 := (z.1, F.S z)

omit [IsManifold (𝓡 n) ∞ M] in
theorem contMDiff_D : ContMDiff (modelQ n) (modelC n) ∞ F.D := contMDiff_fst.prodMk F.contMDiff_S

omit [IsManifold (𝓡 n) ∞ M] in
theorem strictMonoOn_S (x : M) : StrictMonoOn (fun t => (F.S (x, t) : ℝ)) (Icc 0 1) :=
  strictMonoOn_of_hasDerivAt_pos (continuous_subtype_val.comp
    (F.contMDiff_S.continuous.comp (Continuous.prodMk_right x))) (convex_Icc 0 1)
    fun t ht => F.exists_hasDerivAt x t (by rwa [interior_Icc] at ht)

omit [IsManifold (𝓡 n) ∞ M] in
theorem S_mem_Ioo {z : M × ℝ} : (F.S z : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ z.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, t⟩ := z
  constructor
  · intro h
    refine ⟨not_le.1 fun h' => ?_, not_le.1 fun h' => ?_⟩
    · rw [F.S_of_nonpos x t h'] at h
      exact lt_irrefl _ h.1
    · rw [F.S_of_one_le x t h'] at h
      exact lt_irrefl _ h.2
  · intro h
    have h1 := F.strictMonoOn_S x (left_mem_Icc.2 zero_le_one) ⟨h.1.le, h.2.le⟩ h.1
    have h2 := F.strictMonoOn_S x ⟨h.1.le, h.2.le⟩ (right_mem_Icc.2 zero_le_one) h.2
    simp only [F.S_of_nonpos x 0 le_rfl, F.S_of_one_le x 1 le_rfl] at h1 h2
    exact ⟨h1, h2⟩

omit [IsManifold (𝓡 n) ∞ M] in
theorem D_injOn : InjOn F.D {z | z.2 ∈ Ioo (0 : ℝ) 1} := by
  rintro ⟨x, t⟩ ht ⟨y, s⟩ hs h
  obtain rfl : x = y := congrArg Prod.fst h
  exact Prod.ext rfl ((F.strictMonoOn_S x).injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
    (congrArg (fun p : M × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h))

omit [IsManifold (𝓡 n) ∞ M] in
theorem exists_D_eq {y : M × Icc (0 : ℝ) 1} (hy : (y.2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F.D (y.1, t) = y := by
  obtain ⟨t, ht, h⟩ := intermediate_value_Ioo zero_le_one ((continuous_subtype_val.comp
    (F.contMDiff_S.continuous.comp (Continuous.prodMk_right y.1))).continuousOn (s := Icc 0 1))
    (show (y.2 : ℝ) ∈ Ioo _ _ by
      simp only [Function.comp_apply, F.S_of_nonpos _ 0 le_rfl, F.S_of_one_le _ 1 le_rfl]
      exact hy)
  exact ⟨t, ht, Prod.ext rfl (Subtype.ext h)⟩

include F in
omit [IsManifold (𝓡 n) ∞ M] in
theorem J_mem_Ioo {y : M × Icc (0 : ℝ) 1} (hy : (y.2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ((J y).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨snd_pos_of_involutive F.involutive F.map_zero hy.1, (J y).2.2.2.lt_of_ne fun h => ?_⟩
  have h1 : J y = ((J y).1, 1) := Prod.ext rfl (Subtype.ext h)
  have h2 := F.map_one (J y).1
  rw [← h1, F.involutive] at h2
  exact hy.2.ne (congrArg Subtype.val h2)

omit [IsManifold (𝓡 n) ∞ M] in
theorem exists_height (z : M × ℝ) : ∃ t, F.D ((J (F.D z)).1, t) = J (F.D z) ∧
    (z.2 ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1) ∧ (z.2 ∉ Ioo (0 : ℝ) 1 → t = z.2) := by
  by_cases h : z.2 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨t, ht, h1⟩ := F.exists_D_eq (F.J_mem_Ioo (y := F.D z) (F.S_mem_Ioo.2 h))
    exact ⟨t, h1, fun _ => ht, fun h' => absurd h h'⟩
  · refine ⟨z.2, Prod.ext rfl ?_, fun h' => absurd h' h, fun _ => rfl⟩
    refine (F.snd_eq z.1 z.2 ?_).symm
    by_contra h'
    push Not at h'
    exact h ⟨F.ε_pos.trans_le h'.1, h'.2.trans_lt (by linarith [F.ε_pos])⟩

/-- **The involution of `M × ℝ`** that is given by `J` in the coordinates `(x, t)`. -/
def lift (z : M × ℝ) : M × ℝ := ((J (F.D z)).1, (F.exists_height z).choose)

omit [IsManifold (𝓡 n) ∞ M] in
theorem D_lift (z : M × ℝ) : F.D (F.lift z) = J (F.D z) := (F.exists_height z).choose_spec.1

omit [IsManifold (𝓡 n) ∞ M] in
theorem lift_mem {z : M × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) : (F.lift z).2 ∈ Ioo (0 : ℝ) 1 :=
  (F.exists_height z).choose_spec.2.1 hz

omit [IsManifold (𝓡 n) ∞ M] in
/-- The height is preserved near the ends. -/
theorem lift_eq {z : M × ℝ} (hz : z.2 < F.ε ∨ 1 - F.ε < z.2) :
    F.lift z = ((J (F.D z)).1, z.2) := by
  by_cases h : z.2 ∈ Ioo (0 : ℝ) 1
  · exact F.D_injOn (F.lift_mem h) h ((F.D_lift z).trans (Prod.ext rfl (F.snd_eq z.1 z.2 hz)))
  · exact Prod.ext rfl ((F.exists_height z).choose_spec.2.2 h)

omit [IsManifold (𝓡 n) ∞ M] in
theorem not_mem_Ioo {z : M × ℝ} (hz : z.2 ∉ Ioo (0 : ℝ) 1) :
    z.2 < F.ε ∨ 1 - F.ε < z.2 := by
  by_contra h
  push Not at h
  exact hz ⟨F.ε_pos.trans_le h.1, h.2.trans_lt (by linarith [F.ε_pos])⟩

omit [IsManifold (𝓡 n) ∞ M] in
theorem lift_lift (z : M × ℝ) : F.lift (F.lift z) = z := by
  by_cases h : z.2 ∈ Ioo (0 : ℝ) 1
  · refine F.D_injOn (F.lift_mem (F.lift_mem h)) h ?_
    rw [D_lift, D_lift, F.involutive]
  · have h1 := F.lift_eq (F.not_mem_Ioo h)
    have h2 : (F.lift z).2 = z.2 := by rw [h1]
    rw [F.lift_eq (by rw [h2]; exact F.not_mem_Ioo h), D_lift, F.involutive, h2]
    rfl

/-- The differential of the height `S`. -/
def dS (z : M × ℝ) : Euc n × ℝ →L[ℝ] ℝ :=
  mfderiv (modelQ n) 𝓘(ℝ, ℝ) (fun z => (F.S z : ℝ)) z

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of `(x, t) ↦ (x, S(x, t))`. -/
theorem fst_mfderiv_D (z : M × ℝ) (v : Euc n × ℝ) :
    (mfderiv (modelQ n) (modelC n) F.D z v : Euc n × Euc 1).1 = v.1 := by
  have h := mfderiv_comp_apply z (g := Prod.fst) (f := F.D) (I' := modelC n) (I'' := 𝓡 n)
    mdifferentiableAt_fst (F.contMDiff_D.mdifferentiable (by simp) z) v
  rw [mfderiv_fst] at h
  refine Eq.trans h.symm ?_
  change (mfderiv (modelQ n) (𝓡 n) (Prod.fst : M × ℝ → M) z v : Euc n) = v.1
  rw [mfderiv_fst]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
theorem heightDeriv_mfderiv_D (z : M × ℝ) (v : Euc n × ℝ) :
    heightDeriv (F.D z) (mfderiv (modelQ n) (modelC n) F.D z v) = F.dS z v :=
  (mfderiv_comp_apply z (g := fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) (f := F.D)
    (((contMDiff_subtypeVal_Icc (n := 1)).comp contMDiff_snd).mdifferentiable (by simp) _)
    (F.contMDiff_D.mdifferentiable (by simp) z) v).symm

omit [IsManifold (𝓡 n) ∞ M] in
theorem contMDiff_coe_S : ContMDiff (modelQ n) 𝓘(ℝ, ℝ) ∞ fun z => (F.S z : ℝ) :=
  contMDiff_subtypeVal_Icc.comp F.contMDiff_S

omit [IsManifold (𝓡 n) ∞ M] in
theorem dS_pos {z : M × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    0 < F.dS z (0, 1) := by
  obtain ⟨x, t⟩ := z
  obtain ⟨d, hd, hd'⟩ := F.exists_hasDerivAt x t hz
  have h := mfderiv_comp_apply t (g := fun z => (F.S z : ℝ)) (f := fun t : ℝ => (x, t))
    (F.contMDiff_coe_S.mdifferentiable (by simp) _)
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
  rw [mfderiv_prod_right] at h
  refine hd.trans_eq (Eq.trans ?_ h)
  rw [mfderiv_eq_fderiv]
  exact (hd'.hasFDerivAt.fderiv ▸ (one_mul d).symm :
    d = fderiv ℝ (fun t => (F.S (x, t) : ℝ)) t 1)

theorem isLocalDiffeomorphAt_D {z : M × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (modelQ n) (modelC n) ∞ F.D z := by
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv F.contMDiff_D.contMDiffOn isOpen_univ
    (mem_univ z) (BoundarylessManifold.isInteriorPoint' z) (by simp) ?_ (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : (v : Euc n × ℝ).1 = 0 := (F.fst_mfderiv_D z v).symm.trans (congrArg Prod.fst hv)
  have h2 := F.heightDeriv_mfderiv_D z v
  have h3 : (v : Euc n × ℝ) = (v : Euc n × ℝ).2 • ((0, 1) : Euc n × ℝ) :=
    Prod.ext (by simp [h1]) (by simp)
  have h4 : F.dS z v = (v : Euc n × ℝ).2 * F.dS z (0, 1) :=
    (congrArg (F.dS z) h3).trans (map_smul _ _ _)
  rw [hv] at h2
  have h5 := (h4.symm.trans h2.symm).trans (_root_.map_zero _)
  exact Prod.ext h1 ((mul_eq_zero.1 h5).resolve_right (F.dS_pos hz).ne')

/-- **The involution of `M × ℝ` is smooth.** -/
theorem contMDiff_lift : ContMDiff (modelQ n) (modelQ n) ∞ F.lift := fun z => by
  by_cases h : z.2 ∈ Ioo (0 : ℝ) 1
  · have hz := F.isLocalDiffeomorphAt_D (F.lift_mem h)
    have h1 : ContMDiffAt (modelC n) (modelQ n) ∞ hz.localInverse (J (F.D z)) :=
      F.D_lift z ▸ hz.contMDiffAt_localInverse
    have h2 : hz.localInverse (J (F.D z)) = F.lift z := by
      rw [← F.D_lift z]
      exact hz.localInverse_eventuallyEq_left.self_of_nhds
    have h3 : ContMDiffAt (modelQ n) (modelC n) ∞ (fun q => J (F.D q)) z :=
      (F.contMDiff.comp F.contMDiff_D) z
    refine (h1.comp z h3).congr_of_eventuallyEq ?_
    have h4 : IsOpen {q : M × ℝ | q.2 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_snd
    have h5 : ∀ᶠ q in 𝓝 z, hz.localInverse (J (F.D q)) ∈ {q : M × ℝ | q.2 ∈ Ioo (0 : ℝ) 1} :=
      (h1.continuousAt.comp (f := fun q => J (F.D q)) h3.continuousAt).eventually_mem
        (h4.mem_nhds (by
        have h6 := F.lift_mem h
        rw [← h2] at h6
        exact h6))
    have h6 : ∀ᶠ q in 𝓝 z, F.D (hz.localInverse (J (F.D q))) = J (F.D q) :=
      h3.continuousAt.eventually (F.D_lift z ▸ hz.localInverse_eventuallyEq_right)
    filter_upwards [h4.mem_nhds h, h5, h6] with q hq hq5 hq6
    exact F.D_injOn (F.lift_mem hq) hq5 ((F.D_lift q).trans hq6.symm)
  · have h1 : IsOpen {q : M × ℝ | q.2 < F.ε ∨ 1 - F.ε < q.2} :=
      (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
    have h2 : ContMDiffAt (modelQ n) (modelQ n) ∞ (fun q => ((J (F.D q)).1, q.2)) z :=
      ((contMDiff_fst.comp (F.contMDiff.comp F.contMDiff_D)).prodMk contMDiff_snd) z
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [h1.mem_nhds (F.not_mem_Ioo h)] with q hq using F.lift_eq hq

end Flattening

end TopComb.SmoothInvolution
