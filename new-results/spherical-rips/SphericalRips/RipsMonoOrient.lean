import SphericalRips.RipsSymCrit
import SphericalRips.RipsPentagon
import SphericalRips.RipsAttHomGauge

/-!
# The orientation character of `G⁺` on the balancing pentagon

The balancing polytope `P_* = P(X^*_d)` of the critical configuration `X^*_d` (indexed by
`ZMod 5 ⊕ Fin k`, ring ⊕ apices, `d = k + 2`; `critM`) is a pentagon. Its direction plane is

  `F = {v | ∑ vᵢ xᵢ = 0, ∑ vᵢ = 0}`  (`pentDir`),

the kernel of the affine-dependence map `critDep`, of dimension two (`finrank_pentDir`). A
symmetry `g` of `X^*_d` permutes the labels by `σ = symmPerm g` and acts on weight vectors by
`v ↦ v ∘ σ⁻¹`; it preserves `F` (`pentPerm`). The ring vectors `(cos(4πa/5))ₐ` and
`(sin(4πa/5))ₐ` (extended by zero on the apices) form a basis of `F` (`pentBasis`); an apex
permutation fixes both, and the ring reflection `a ↦ -a` fixes the first and negates the
second. Hence (`det_pentPerm_critSymmEquiv`)

  `det (g, π)|_F = sign g`  (`+1` for ring rotations, `-1` for ring reflections),

and, with `G⁺ = {(g, π) | sign g = sign π}` (`critSymmEquiv_mem_plus_iff`), this gives the
orientation character of `G⁺` on the pentagon fibre used for `eq:relH2`:

* `d = 3`: every element of `G⁺` preserves the orientation of `P_*` (`det_pentPlus_pos`);
* `d ≥ 4`: a ring reflection composed with an apex transposition lies in `G⁺` and reverses it
  (`exists_pentPlus_det_neg`).

This character is proved separately from the relative homology of attachments (modules
`RipsAttHom*`, `RipsMonoYhom`), which takes the orientation hypotheses `hor`/`hnor` for an
arbitrary fibre representation; the two are not combined in Lean.

The barycentre of `P_*` (equal ring weights, equal apex weights; `pentBary`) is fixed by every
symmetry (`relabelL_pentBary`, `pentBary_symmPerm_inv`), so the pentagon centred at its
barycentre, `pentDisk`, is preserved by `pentPerm` (`pentPerm_mem_pentDisk`); it is a convex
neighbourhood of `0` in `F` (`convex_pentDisk`, `pentDisk_mem_nhds`) and bounded
(`isBounded_pentDisk`), the input of the Minkowski gauge of `RipsAttHomGauge`.
-/

noncomputable section

open Real Finset Module DihedralGroup
open scoped RealInnerProductSpace

namespace SphericalRips.Mono

/-- The labels of `X^*_d`: ring ⊕ apices. -/
abbrev CIdx (k : ℕ) : Type := ZMod 5 ⊕ Fin k

/-- The affine-dependence map `v ↦ (∑ vᵢ xᵢ, ∑ vᵢ)` of `X^*_d`. -/
def critDep (k : ℕ) : (CIdx k → ℝ) →ₗ[ℝ] Eu (k + 2) × ℝ :=
  (Fintype.linearCombination ℝ (critM k)).prod (Fintype.linearCombination ℝ fun _ => (1 : ℝ))

theorem critDep_apply (k : ℕ) (v : CIdx k → ℝ) :
    critDep k v = (∑ I, v I • critM k I, ∑ I, v I) := by
  simp [critDep, Fintype.linearCombination_apply]

/-- The direction plane of the balancing pentagon `P_*`. -/
def pentDir (k : ℕ) : Submodule ℝ (CIdx k → ℝ) := LinearMap.ker (critDep k)

theorem mem_pentDir {k : ℕ} {v : CIdx k → ℝ} :
    v ∈ pentDir k ↔ ∑ I, v I • critM k I = 0 ∧ ∑ I, v I = 0 := by
  rw [pentDir, LinearMap.mem_ker, critDep_apply, Prod.mk_eq_zero]

/-! ### The regular pentagon -/

theorem sum_zmod_five {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    ∑ a, f a = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

theorem polyM5_0 : polyM 5 0 = !₂[1, 0] := by
  rw [polyM, show ((0 : ZMod 5).val : ℤ) = 0 from rfl, polyZ5_0]
theorem polyM5_1 : polyM 5 1 = !₂[c1, s1] := by
  rw [polyM, show ((1 : ZMod 5).val : ℤ) = 1 from rfl, polyZ5_1]
theorem polyM5_2 : polyM 5 2 = !₂[c2, s2] := by
  rw [polyM, show ((2 : ZMod 5).val : ℤ) = 2 from rfl, polyZ5_2]
theorem polyM5_3 : polyM 5 3 = !₂[c2, -s2] := by
  rw [polyM, show ((3 : ZMod 5).val : ℤ) = 3 from rfl, polyZ5_3]
theorem polyM5_4 : polyM 5 4 = !₂[c1, -s1] := by
  rw [polyM, show ((4 : ZMod 5).val : ℤ) = 4 from rfl, polyZ5_4]

theorem s2_pos : 0 < s2 := by
  unfold s2
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  linarith [pi_pos]

/-- The ring weight vector `(cos(4πa/5))ₐ`. -/
def wc : ZMod 5 → ℝ := ![1, c2, c1, c1, c2]

/-- The ring weight vector `(sin(4πa/5))ₐ`. -/
def ws : ZMod 5 → ℝ := ![0, s2, -s1, s1, -s2]

theorem neg_zmod_five (a : ZMod 5) :
    a = 0 ∧ -a = 0 ∨ a = 1 ∧ -a = 4 ∨ a = 2 ∧ -a = 3 ∨ a = 3 ∧ -a = 2 ∨ a = 4 ∧ -a = 1 := by
  revert a; decide

theorem wc_neg (a : ZMod 5) : wc (-a) = wc a := by
  rcases neg_zmod_five a with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h', h] <;> rfl

theorem ws_neg (a : ZMod 5) : ws (-a) = -ws a := by
  rcases neg_zmod_five a with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h', h] <;> simp [ws]

theorem sum_polyM_five : ∑ a, polyM 5 a = 0 := by
  rw [sum_zmod_five, polyM5_0, polyM5_1, polyM5_2, polyM5_3, polyM5_4]
  have hc := c1_add_c2
  ext i; fin_cases i
  · simp; linarith
  · simp

theorem sum_wc : ∑ a, wc a = 0 := by
  rw [sum_zmod_five]; simp only [wc]
  have hc := c1_add_c2
  change 1 + c2 + c1 + c1 + c2 = 0; linarith

theorem sum_ws : ∑ a, ws a = 0 := by
  rw [sum_zmod_five]; simp only [ws]
  change 0 + s2 + -s1 + s1 + -s2 = 0; ring

theorem sum_wc_polyM : ∑ a, wc a • polyM 5 a = 0 := by
  rw [sum_zmod_five, polyM5_0, polyM5_1, polyM5_2, polyM5_3, polyM5_4]
  have hm := c1_mul_c2
  change (1 : ℝ) • !₂[1, 0] + c2 • !₂[c1, s1] + c1 • !₂[c2, s2] + c1 • !₂[c2, -s2] +
    c2 • !₂[c1, -s1] = (0 : Eu 2)
  ext i; fin_cases i
  · simp; linarith
  · simp

theorem sum_ws_polyM : ∑ a, ws a • polyM 5 a = 0 := by
  rw [sum_zmod_five, polyM5_0, polyM5_1, polyM5_2, polyM5_3, polyM5_4]
  change (0 : ℝ) • !₂[1, 0] + s2 • !₂[c1, s1] + (-s1) • !₂[c2, s2] + s1 • !₂[c2, -s2] +
    (-s2) • !₂[c1, -s1] = (0 : Eu 2)
  ext i; fin_cases i
  · simp
  · simp; ring

/-! ### Ring-supported vectors -/

/-- Ring points of `X^*_d` are lifts of the pentagon: a ring weight vector that balances the
pentagon (total weight and first moment zero) balances the ring of `X^*_d`. -/
theorem sum_smul_critM_inl (w : ZMod 5 → ℝ) (h0 : ∑ a, w a = 0)
    (h1 : ∑ a, w a • polyM 5 a = 0) : ∀ k, ∑ a, w a • critM k (.inl a) = 0
  | 0 => h1
  | k + 1 => by
    have ih := sum_smul_critM_inl w h0 h1 k
    simp only [critM_succ_inl, lift_some, smul_app]
    rw [sum_app, ← Finset.sum_mul, h0, zero_mul]
    simp_rw [smul_comm (w _) (√(1 - critA (k + 1) ^ 2))]
    rw [← Finset.smul_sum, ih, smul_zero, app_zero]

/-- The weight vector equal to `w` on the ring and to zero on the apices. -/
def ringVec (k : ℕ) (w : ZMod 5 → ℝ) : CIdx k → ℝ := Sum.elim w 0

theorem ringVec_mem (k : ℕ) (w : ZMod 5 → ℝ) (h0 : ∑ a, w a = 0)
    (h1 : ∑ a, w a • polyM 5 a = 0) : ringVec k w ∈ pentDir k := by
  rw [mem_pentDir, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ringVec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, sum_const_zero,
    add_zero]
  exact ⟨sum_smul_critM_inl w h0 h1 k, h0⟩

/-- The two ring vectors, as elements of the direction plane. -/
def pentVec (k : ℕ) : Fin 2 → pentDir k :=
  ![⟨ringVec k wc, ringVec_mem k wc sum_wc sum_wc_polyM⟩,
    ⟨ringVec k ws, ringVec_mem k ws sum_ws sum_ws_polyM⟩]

theorem linearIndependent_pentVec (k : ℕ) : LinearIndependent ℝ (pentVec k) := by
  rw [pentVec, LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun v : pentDir k => (v : CIdx k → ℝ) (.inl 0)) hst
  have h1 := congrArg (fun v : pentDir k => (v : CIdx k → ℝ) (.inl 1)) hst
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, ringVec, Sum.elim_inl] at h0 h1
  have e0 : wc 0 = 1 := rfl
  have e0' : ws 0 = 0 := rfl
  have e1 : wc 1 = c2 := rfl
  have e1' : ws 1 = s2 := rfl
  rw [e0, e0'] at h0
  rw [e1, e1'] at h1
  have hs : s = 0 := by linarith
  subst hs
  have := s2_pos
  exact ⟨rfl, by nlinarith⟩

/-! ### Dimension two -/

/-- The uniform weights on the ring balance the regular pentagon. -/
theorem balanced_critM_zero :
    Balanced (critM 0) (Sum.elim (fun _ => 1 / 5) (fun j => j.elim0)) := by
  refine ⟨fun I => ?_, ?_, ?_⟩
  · rcases I with a | j
    · norm_num
    · exact j.elim0
  · rw [Fintype.sum_sum_type]; simp
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [← Finset.smul_sum]
    change (1 / 5 : ℝ) • ∑ a, polyM 5 a = 0
    rw [sum_polyM_five, smul_zero]

theorem critIdxSucc_bijective (k : ℕ) : Function.Bijective (critIdxSucc k) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨critIdxSucc_surjective k, ?_⟩
  simp only [Fintype.card_sum, Fintype.card_option, ZMod.card, Fintype.card_fin]
  ring

theorem balanced_comp_bijective {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    {e : ι → κ} (he : Function.Bijective e) {x : κ → Eu m} {p : κ → ℝ} (hp : Balanced x p) :
    Balanced (x ∘ e) (p ∘ e) := by
  obtain ⟨h0, h1, h2⟩ := hp
  refine ⟨fun i => h0 _, ?_, ?_⟩
  · rw [← h1]; exact he.sum_comp p
  · rw [← h2]; exact he.sum_comp fun j => p j • x j

/-- `X^*_d` has a balanced probability vector with positive weights. -/
theorem exists_balanced_pos_critM : ∀ k, ∃ p, Balanced (critM k) p ∧ ∀ I, 0 < p I
  | 0 => ⟨_, balanced_critM_zero, fun I => by
      rcases I with a | j
      · norm_num
      · exact j.elim0⟩
  | k + 1 => by
    obtain ⟨p, hp, hpos⟩ := exists_balanced_pos_critM k
    have hl := (balanced_lift_iff (critM k) (critA_pos (k + 1)) (critA_lt_one k) _).mpr
      ⟨p, hp, rfl⟩
    have h0 := critA_pos (k + 1)
    refine ⟨_, balanced_comp_bijective (critIdxSucc_bijective k) hl, fun I => ?_⟩
    change 0 < liftWeights (critA (k + 1)) p (critIdxSucc k I)
    rcases critIdxSucc k I with _ | J
    · exact div_pos h0 (by linarith)
    · exact div_pos (hpos J) (by linarith)

theorem exists_balanced_critM (k : ℕ) : ∃ p, Balanced (critM k) p :=
  (exists_balanced_pos_critM k).imp fun _ h => h.1

theorem critDep_surjective (k : ℕ) : Function.Surjective (critDep k) := by
  rintro ⟨u, s⟩
  obtain ⟨p, -, hp1, hp0⟩ := exists_balanced_critM k
  have hu : u ∈ Submodule.span ℝ (Set.range (critM k)) := by rw [span_critM]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  refine ⟨c + (s - ∑ I, c I) • p, ?_⟩
  rw [critDep_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
    ← smul_smul, ← Finset.smul_sum, ← Finset.mul_sum, hc, hp0, hp1, smul_zero, add_zero,
    mul_one]
  congr 1; ring

/-- **The balancing pentagon is two-dimensional.** -/
theorem finrank_pentDir (k : ℕ) : finrank ℝ (pentDir k) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (critDep k)
  rw [LinearMap.range_eq_top.mpr (critDep_surjective k), finrank_top, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, ZMod.card, Fintype.card_fin] at h
  change finrank ℝ (LinearMap.ker (critDep k)) = 2
  omega

/-- The basis `(cos(4πa/5), sin(4πa/5))` of the direction plane of `P_*`. -/
def pentBasis (k : ℕ) : Basis (Fin 2) ℝ (pentDir k) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pentVec k)
    (by rw [finrank_pentDir, Fintype.card_fin])

theorem pentBasis_apply (k : ℕ) (i : Fin 2) : pentBasis k i = pentVec k i := by
  simp [pentBasis]

/-! ### The action of the symmetries -/

/-- Relabelling of weight vectors, `(σ · v) i = v (σ⁻¹ i)`. -/
def relabelL {ι : Type*} (σ : Equiv.Perm ι) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ σ.symm

@[simp] theorem relabelL_apply {ι : Type*} (σ : Equiv.Perm ι) (v : ι → ℝ) (i : ι) :
    relabelL σ v i = v (σ⁻¹ i) := rfl

theorem relabelL_mem_pentDir {k : ℕ} (g : symmGroup (critM k)) {v : CIdx k → ℝ}
    (hv : v ∈ pentDir k) : relabelL (symmPerm (critM_injective k) g) v ∈ pentDir k := by
  rw [mem_pentDir] at hv ⊢
  set σ := symmPerm (critM_injective k) g
  obtain ⟨h1, h2⟩ := hv
  constructor
  · have e : ∑ I, relabelL σ v I • critM k I = ∑ J, v J • critM k (σ J) := by
      rw [← Equiv.sum_comp σ]; simp
    rw [e]
    simp_rw [σ, symmPerm_spec, ← LinearIsometryEquiv.map_smul]
    rw [← map_sum, h1, map_zero]
  · rw [← h2, ← Equiv.sum_comp σ]; simp

theorem map_permL_pentDir {k : ℕ} (g : symmGroup (critM k)) :
    (pentDir k).map (relabelL (symmPerm (critM_injective k) g) : (CIdx k → ℝ) →ₗ[ℝ] _) =
      pentDir k := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact relabelL_mem_pentDir g hv
  · intro v hv
    refine ⟨relabelL (symmPerm (critM_injective k) g⁻¹) v, relabelL_mem_pentDir g⁻¹ hv, ?_⟩
    ext I
    simp [map_inv]

/-- **The action of a symmetry of `X^*_d` on the direction plane of `P_*`** by permuting
coordinates. -/
def pentPerm (k : ℕ) : symmGroup (critM k) →* (pentDir k ≃L[ℝ] pentDir k) where
  toFun g := ((relabelL (symmPerm (critM_injective k) g)).ofSubmodules (pentDir k) (pentDir k)
    (map_permL_pentDir g)).toContinuousLinearEquiv
  map_one' := by
    ext v I
    change (v : CIdx k → ℝ) ((symmPerm (critM_injective k) 1)⁻¹ I) = (v : CIdx k → ℝ) I
    rw [map_one]; rfl
  map_mul' g h := by
    ext v I
    change (v : CIdx k → ℝ) ((symmPerm (critM_injective k) (g * h))⁻¹ I) =
      (v : CIdx k → ℝ) ((symmPerm (critM_injective k) h)⁻¹ ((symmPerm (critM_injective k) g)⁻¹ I))
    rw [map_mul, mul_inv_rev]; rfl

@[simp] theorem pentPerm_apply {k : ℕ} (g : symmGroup (critM k)) (v : pentDir k) (I : CIdx k) :
    ((pentPerm k g v : pentDir k) : CIdx k → ℝ) I =
      (v : CIdx k → ℝ) ((symmPerm (critM_injective k) g)⁻¹ I) := rfl

theorem symmPerm_critSymmEquiv (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) :
    symmPerm (critM_injective k) (critSymmEquiv k g) = critPerm k g :=
  symmPerm_symmEquivOf _ _ _ _ _ g

/-- The determinant of a continuous linear automorphism, as a homomorphism. -/
def detHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E ≃L[ℝ] E) →* ℝ where
  toFun A := ((A : E →L[ℝ] E)).det
  map_one' := LinearMap.det_id
  map_mul' A B := by
    change LinearMap.det ((A : E →ₗ[ℝ] E) ∘ₗ (B : E →ₗ[ℝ] E)) = _
    exact LinearMap.det_comp _ _

/-- The determinant on the pentagon as a homomorphism on `D₅ × S_k`. -/
def pentDet (k : ℕ) : DihedralGroup 5 × Equiv.Perm (Fin k) →* ℝ :=
  (detHom (pentDir k)).comp ((pentPerm k).comp (critSymmEquiv k).toMonoidHom)

theorem pentPerm_critSymmEquiv_vec (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) (i : Fin 2)
    (w : ZMod 5 → ℝ) (hw : (pentVec k i : CIdx k → ℝ) = ringVec k w) :
    ((pentPerm k (critSymmEquiv k g) (pentVec k i) : pentDir k) : CIdx k → ℝ) =
      ringVec k (fun a => w (dihedralFun g.1⁻¹ a)) := by
  ext I
  rw [pentPerm_apply, symmPerm_critSymmEquiv, ← map_inv, hw]
  rcases I with a | j
  · rfl
  · rfl

/-- An apex permutation acts trivially on the pentagon. -/
theorem pentPerm_apex (k : ℕ) (pe : Equiv.Perm (Fin k)) :
    pentPerm k (critSymmEquiv k (1, pe)) = 1 := by
  apply ContinuousLinearEquiv.toLinearEquiv_injective
  refine (pentBasis k).ext' (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> apply Subtype.ext
  · show ((pentPerm k (critSymmEquiv k (1, pe)) (pentBasis k 0) : pentDir k) : CIdx k → ℝ) =
      (pentBasis k 0 : CIdx k → ℝ)
    rw [pentBasis_apply, pentPerm_critSymmEquiv_vec k _ 0 wc rfl]
    simp only [inv_one, dihedralFun_one]; rfl
  · show ((pentPerm k (critSymmEquiv k (1, pe)) (pentBasis k 1) : pentDir k) : CIdx k → ℝ) =
      (pentBasis k 1 : CIdx k → ℝ)
    rw [pentBasis_apply, pentPerm_critSymmEquiv_vec k _ 1 ws rfl]
    simp only [inv_one, dihedralFun_one]; rfl

/-- A ring reflection acts on the pentagon as a reflection: determinant `-1`. -/
theorem pentDet_sr (k : ℕ) : pentDet k (sr 0, 1) = -1 := by
  have sr_inv : (sr (0 : ZMod 5))⁻¹ = sr 0 := inv_eq_of_mul_eq_one_right (sr_mul_self 0)
  have hT0 : pentPerm k (critSymmEquiv k (sr 0, 1)) (pentBasis k 0) = pentBasis k 0 := by
    apply Subtype.ext
    rw [pentBasis_apply, pentPerm_critSymmEquiv_vec k _ 0 wc rfl]
    change ringVec k (fun a => wc (dihedralFun (sr 0)⁻¹ a)) = ringVec k wc
    congr 1; funext a
    rw [sr_inv, dihedralFun_sr, neg_zero, zero_sub, wc_neg]
  have hT1 : pentPerm k (critSymmEquiv k (sr 0, 1)) (pentBasis k 1) = -pentBasis k 1 := by
    apply Subtype.ext
    rw [pentBasis_apply, pentPerm_critSymmEquiv_vec k _ 1 ws rfl]
    change ringVec k (fun a => ws (dihedralFun (sr 0)⁻¹ a)) = -ringVec k ws
    funext I
    rcases I with a | j
    · change ws (dihedralFun (sr 0)⁻¹ a) = -ws a
      rw [sr_inv, dihedralFun_sr, neg_zero, zero_sub, ws_neg]
    · change (0 : ℝ) = -0; simp
  set T := pentPerm k (critSymmEquiv k (sr 0, 1))
  change LinearMap.det (T : pentDir k →ₗ[ℝ] pentDir k) = -1
  rw [← LinearMap.det_toMatrix (pentBasis k), Matrix.det_fin_two]
  have e0 : (pentBasis k).repr ((T : pentDir k →ₗ[ℝ] pentDir k) (pentBasis k 0)) =
      Finsupp.single 0 1 := by
    rw [show (T : pentDir k →ₗ[ℝ] pentDir k) (pentBasis k 0) = T (pentBasis k 0) from rfl, hT0,
      Basis.repr_self]
  have e1 : (pentBasis k).repr ((T : pentDir k →ₗ[ℝ] pentDir k) (pentBasis k 1)) =
      -Finsupp.single 1 1 := by
    rw [show (T : pentDir k →ₗ[ℝ] pentDir k) (pentBasis k 1) = T (pentBasis k 1) from rfl, hT1,
      map_neg, Basis.repr_self]
  simp only [LinearMap.toMatrix_apply, e0, e1]
  simp

/-- **The orientation character of the symmetries of `X^*_d` on `P_*`**: `(g, π)` acts on the
direction plane of the pentagon with determinant `sign g`. -/
theorem det_pentPerm_critSymmEquiv (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) :
    ((pentPerm k (critSymmEquiv k g) : pentDir k ≃L[ℝ] pentDir k) :
        pentDir k →L[ℝ] pentDir k).det = ((dihedralSign 5 g.1 : ℤ) : ℝ) := by
  obtain ⟨d, pe⟩ := g
  change pentDet k (d, pe) = _
  have hsplit : pentDet k (d, pe) = pentDet k (d, 1) * pentDet k (1, pe) := by
    rw [← map_mul]; simp
  have hapex : pentDet k (1, pe) = 1 := by
    change detHom (pentDir k) (pentPerm k (critSymmEquiv k (1, pe))) = 1
    rw [pentPerm_apex, map_one]
  rw [hsplit, hapex, mul_one]
  exact dihedral_hom_eq_sign (by decide) ((pentDet k).comp (MonoidHom.inl _ _))
    (by simpa using pentDet_sr k) d

/-- The action of `G⁺ = symmGroupPlus` on the pentagon. -/
def pentPlus (k : ℕ) : symmGroupPlus (critM k) →* (pentDir k ≃L[ℝ] pentDir k) :=
  (pentPerm k).comp (Subgroup.inclusion inf_le_left)

/-- **`d = 3`: `G⁺` preserves the orientation of `P_*`** (`eq:relH2`). -/
theorem det_pentPlus_pos (h : symmGroupPlus (critM 1)) :
    0 < ((pentPlus 1 h : pentDir 1 ≃L[ℝ] pentDir 1) : pentDir 1 →L[ℝ] pentDir 1).det := by
  have hs : (h : OrthEu 3) ∈ symmGroup (critM 1) := (mem_symmGroupPlus.mp h.2).1
  set g := (critSymmEquiv 1).symm ⟨h, hs⟩
  have hg : critSymmEquiv 1 g = ⟨h, hs⟩ := (critSymmEquiv 1).apply_symm_apply _
  have hplus : (critSymmEquiv 1 g : OrthEu 3) ∈ symmGroupPlus (critM 1) := by rw [hg]; exact h.2
  obtain ⟨a, ha⟩ := (critSymmPlus_one g).mp hplus
  have e : pentPlus 1 h = pentPerm 1 (critSymmEquiv 1 g) := by rw [hg]; rfl
  rw [e, det_pentPerm_critSymmEquiv, ha, dihedralSign_r]
  norm_num

/-- **`d ≥ 4`: some element of `G⁺` reverses the orientation of `P_*`** (`eq:relH2`): a ring
reflection composed with a transposition of two apices. -/
theorem exists_pentPlus_det_neg (k : ℕ) (hk : 2 ≤ k) :
    ∃ h : symmGroupPlus (critM k),
      ((pentPlus k h : pentDir k ≃L[ℝ] pentDir k) : pentDir k →L[ℝ] pentDir k).det < 0 := by
  have hab : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨⟨_, critSymm_refl_swap_mem_plus k hab 0⟩, ?_⟩
  change ((pentPerm k (critSymmEquiv k (sr 0, Equiv.swap _ _)) : pentDir k ≃L[ℝ] pentDir k) :
    pentDir k →L[ℝ] pentDir k).det < 0
  rw [det_pentPerm_critSymmEquiv, dihedralSign_sr]
  norm_num

/-! ### The barycentre and the centred pentagon -/

instance (k : ℕ) : Finite (symmGroup (critM k)) := Finite.of_equiv _ (critSymmEquiv k).toEquiv

theorem relabelL_mul {ι : Type*} (σ τ : Equiv.Perm ι) (v : ι → ℝ) :
    relabelL (σ * τ) v = relabelL σ (relabelL τ v) := by
  ext i; simp [mul_inv_rev]

theorem critDep_relabelL {k : ℕ} (g : symmGroup (critM k)) (v : CIdx k → ℝ) :
    critDep k (relabelL (symmPerm (critM_injective k) g) v) =
      ((g : OrthEu (k + 2)) (critDep k v).1, (critDep k v).2) := by
  set σ := symmPerm (critM_injective k) g
  rw [critDep_apply, critDep_apply]
  congr 1
  · have e : ∑ I, relabelL σ v I • critM k I = ∑ J, v J • critM k (σ J) := by
      rw [← Equiv.sum_comp σ]; simp
    rw [e]
    simp_rw [σ, symmPerm_spec, ← LinearIsometryEquiv.map_smul]
    rw [← map_sum]
  · rw [← Equiv.sum_comp σ]; simp

/-- A positive balanced vector of `X^*_d`. -/
def pentBase (k : ℕ) : CIdx k → ℝ := (exists_balanced_pos_critM k).choose

/-- **The barycentre of `P_*`**, the average of a positive balanced vector over the symmetry group
of `X^*_d`. -/
def pentBary (k : ℕ) : CIdx k → ℝ :=
  letI := Fintype.ofFinite (symmGroup (critM k))
  (Fintype.card (symmGroup (critM k)) : ℝ)⁻¹ •
    ∑ g, relabelL (symmPerm (critM_injective k) g) (pentBase k)

theorem pentBary_pos (k : ℕ) (I : CIdx k) : 0 < pentBary k I := by
  let _ := Fintype.ofFinite (symmGroup (critM k))
  have hpos := (exists_balanced_pos_critM k).choose_spec.2
  rw [pentBary]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  apply mul_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos))
  exact Finset.sum_pos (fun g _ => hpos _) Finset.univ_nonempty

theorem critDep_pentBary (k : ℕ) : critDep k (pentBary k) = (0, 1) := by
  let _ := Fintype.ofFinite (symmGroup (critM k))
  obtain ⟨-, h1, h0⟩ := (exists_balanced_pos_critM k).choose_spec.1
  have hb : critDep k (pentBase k) = (0, 1) := by
    rw [critDep_apply]; exact Prod.ext h0 h1
  rw [pentBary, map_smul, map_sum]
  simp_rw [critDep_relabelL, hb, map_zero]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

theorem sum_pentBary (k : ℕ) : ∑ I, pentBary k I = 1 := by
  have := congrArg Prod.snd (critDep_pentBary k)
  rwa [critDep_apply] at this

/-- The barycentre is fixed by every symmetry. -/
theorem relabelL_pentBary {k : ℕ} (h : symmGroup (critM k)) :
    relabelL (symmPerm (critM_injective k) h) (pentBary k) = pentBary k := by
  let _ := Fintype.ofFinite (symmGroup (critM k))
  rw [pentBary, map_smul, map_sum]
  congr 1
  simp_rw [← relabelL_mul, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl

theorem pentBary_symmPerm_inv {k : ℕ} (h : symmGroup (critM k)) (I : CIdx k) :
    pentBary k ((symmPerm (critM_injective k) h)⁻¹ I) = pentBary k I := by
  conv_rhs => rw [← relabelL_pentBary h]
  rfl

/-- **The balancing pentagon centred at its barycentre**, in its direction plane:
`P_* = pentBary + pentDisk`. -/
def pentDisk (k : ℕ) : Set (pentDir k) := {v | ∀ I, 0 ≤ pentBary k I + (v : CIdx k → ℝ) I}

theorem mem_pentDisk {k : ℕ} {v : pentDir k} :
    v ∈ pentDisk k ↔ ∀ I, 0 ≤ pentBary k I + (v : CIdx k → ℝ) I := Iff.rfl

theorem convex_pentDisk (k : ℕ) : Convex ℝ (pentDisk k) := by
  intro v hv w hw a b ha hb hab I
  have e : pentBary k I + ((a • v + b • w : pentDir k) : CIdx k → ℝ) I =
      a * (pentBary k I + (v : CIdx k → ℝ) I) + b * (pentBary k I + (w : CIdx k → ℝ) I) := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-pentBary k I) * hab
  rw [e]
  exact add_nonneg (mul_nonneg ha (hv I)) (mul_nonneg hb (hw I))

theorem isClosed_pentDisk (k : ℕ) : IsClosed (pentDisk k) := by
  have : pentDisk k = ⋂ I, {v : pentDir k | 0 ≤ pentBary k I + (v : CIdx k → ℝ) I} := by
    ext v; simp [mem_pentDisk]
  rw [this]
  exact isClosed_iInter fun I => isClosed_le continuous_const
    (continuous_const.add ((continuous_apply I).comp continuous_subtype_val))

theorem pentDisk_mem_nhds (k : ℕ) : pentDisk k ∈ nhds (0 : pentDir k) := by
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_min_image Finset.univ (pentBary k) Finset.univ_nonempty
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (pentBary_pos k I₀)) fun v hv I => ?_
  rw [Metric.mem_ball, dist_zero_right] at hv
  have h1 : ‖(v : CIdx k → ℝ) I‖ ≤ ‖v‖ := norm_le_pi_norm (v : CIdx k → ℝ) I
  have h2 := hI₀ I (Finset.mem_univ _)
  rw [Real.norm_eq_abs] at h1
  linarith [neg_abs_le ((v : CIdx k → ℝ) I)]

theorem norm_le_one_of_mem_pentDisk {k : ℕ} {v : pentDir k} (hv : v ∈ pentDisk k) : ‖v‖ ≤ 1 := by
  have hsum : ∑ I, (pentBary k I + (v : CIdx k → ℝ) I) = 1 := by
    rw [Finset.sum_add_distrib, sum_pentBary, (mem_pentDir.mp v.2).2, add_zero]
  have hb1 : ∀ I, pentBary k I ≤ 1 := fun I => by
    rw [← sum_pentBary k]
    exact Finset.single_le_sum (fun J _ => (pentBary_pos k J).le) (Finset.mem_univ I)
  change ‖(v : CIdx k → ℝ)‖ ≤ 1
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun I => ?_
  have hup : pentBary k I + (v : CIdx k → ℝ) I ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun J => pentBary k J + (v : CIdx k → ℝ) J)
      (fun J _ => hv J) (Finset.mem_univ I)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hv I, hb1 I, pentBary_pos k I]

theorem isBounded_pentDisk (k : ℕ) : Bornology.IsBounded (pentDisk k) :=
  (Metric.isBounded_closedBall (x := (0 : pentDir k)) (r := 1)).subset fun v hv => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_one_of_mem_pentDisk hv

/-- The symmetries of `X^*_d` preserve the centred pentagon. -/
theorem pentPerm_mem_pentDisk {k : ℕ} (g : symmGroup (critM k)) (v : pentDir k) :
    pentPerm k g v ∈ pentDisk k ↔ v ∈ pentDisk k := by
  set σ := symmPerm (critM_injective k) g
  simp only [mem_pentDisk, pentPerm_apply]
  constructor
  · intro h I
    have := h (σ I)
    rwa [← pentBary_symmPerm_inv g, show σ⁻¹ (σ I) = I from σ.symm_apply_apply I] at this
  · intro h I
    rw [← pentBary_symmPerm_inv g]
    exact h _

/-- **The gauge of the centred pentagon is a disk gauge** (its disk is `P_* - pentBary`). -/
theorem isDiskGauge_pentGauge (k : ℕ) : AttHom.IsDiskGauge (gauge (pentDisk k)) :=
  AttHom.isDiskGauge_gauge (convex_pentDisk k) (pentDisk_mem_nhds k) (isBounded_pentDisk k)

theorem diskSet_pentGauge (k : ℕ) : AttHom.diskSet (gauge (pentDisk k)) = pentDisk k :=
  AttHom.diskSet_gauge (convex_pentDisk k) (pentDisk_mem_nhds k) (isClosed_pentDisk k)

/-- **The symmetries of `X^*_d` preserve the gauge of the centred pentagon.** -/
theorem pentGauge_pentPerm {k : ℕ} (g : symmGroup (critM k)) (v : pentDir k) :
    gauge (pentDisk k) (pentPerm k g v) = gauge (pentDisk k) v :=
  AttHom.gauge_apply_eq (pentPerm k g) (pentPerm_mem_pentDisk g) v

end SphericalRips.Mono
