module

public import AdmissiblePrescribable.PLTop.DisjGeom

@[expose] public section

/-!
# Local analysis at `X` and `Y` (Thm 6.1)

For a step set-up `S : StepPre D i hi g δ wX wY AX AY`, write `F = g ∘ Tp` (on the cube of the
next face `σ' = σ_{i+1}`) and `G = δ ∘ Tm` (on `I^{qᵢ}`). Near `X` both are affine, with linear
parts `J^X_{i+1} ∘ R⁺_X` and `A_X ∘ R⁻_X`.

`Loc S` fixes two radii `ρ₁ < ρ₂` (`2 ρ₂ < |X - Y|`) such that, over the `ρ₂`-balls around `X`
and `Y`: `F` and `G` are affine near every point of their cubes; every point of `|K|` lies in a
cone `upCone σⱼ`; every point of a face `σⱼ` maps into the sheet `X + range J^Xⱼ`. The thinness
properties are applied with `ρ₁`.

`Probe S L` (steps `i + 2 < r`): affine probes `g_X, g_Y : I^{q_{i+1}} → ℝ^d` onto small boxes of
`X + L` (`L = range J^X_{i+1} ⊓ range A_X`) and of `Y + L'`, covering the `ρ₁`-ball of the plane,
meeting the disk only at their centres, and covered by `F` and `G`. The radii of a middle step
are chosen with the probes (`exists_loc_probe`); the last step uses `exists_loc`.
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

/-! ### Auxiliary affine and metric facts -/

section Aux

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The affine map with linear part `L` sending `p` to `q`. -/
private def affAt (L : E →ₗ[ℝ] F) (p : E) (q : F) : E →ᵃ[ℝ] F where
  toFun u := q + L (u - p)
  linear := L
  map_vadd' u v := by
    simp only [vadd_eq_add]
    rw [add_sub_assoc, map_add]
    abel

private theorem affAt_apply (L : E →ₗ[ℝ] F) (p : E) (q : F) (u : E) :
    affAt L p q u = q + L (u - p) := rfl

private theorem affAt_self (L : E →ₗ[ℝ] F) (p : E) (q : F) : affAt L p q p = q := by
  rw [affAt_apply, sub_self, map_zero, add_zero]

private theorem aff_add (A : E →ᵃ[ℝ] F) (p v : E) : A (p + v) = A p + A.linear v := by
  rw [add_comm p v, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, add_comm]

end Aux

/-- A common positive lower bound of finitely many positive reals. -/
private theorem exists_pos_le {ι : Type*} [Finite ι] (ε : ι → ℝ) (hε : ∀ l, 0 < ε l) :
    ∃ η > 0, ∀ l, η ≤ ε l := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun l => (IsEmpty.false l).elim⟩
  · obtain ⟨l₀, hl₀⟩ := Finite.exists_min ε
    exact ⟨ε l₀, hε l₀, hl₀⟩

/-- If `Φ` is continuous and injective on the compact `s` and agrees with `A` near `u₀ ∈ s`,
then `Φ` agrees with `A` near every point of `s` mapped close enough to `Φ u₀`. -/
private theorem exists_radius_eventually {E F : Type*} [TopologicalSpace E] [MetricSpace F]
    {Φ A : E → F} {s : Set E} (hs : IsCompact s) (hc : ContinuousOn Φ s) (hinj : InjOn Φ s)
    {u₀ : E} (hu₀ : u₀ ∈ s) (hA : ∀ᶠ u in 𝓝 u₀, Φ u = A u) :
    ∃ m > 0, ∀ u ∈ s, dist (Φ u) (Φ u₀) < m → ∀ᶠ u' in 𝓝 u, Φ u' = A u' := by
  obtain ⟨O, hO, hOo, hu₀O⟩ := eventually_nhds_iff.1 hA
  have hK : IsCompact (Φ '' (s \ O)) :=
    (hs.diff hOo).image_of_continuousOn (hc.mono Set.sdiff_subset)
  have hX : Φ u₀ ∉ Φ '' (s \ O) := by
    rintro ⟨u, ⟨hu, huO⟩, he⟩
    exact huO (hinj hu hu₀ he ▸ hu₀O)
  obtain ⟨m, hm, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hX
  refine ⟨m, hm, fun u hu hd => eventually_nhds_iff.2 ⟨O, hO, hOo, ?_⟩⟩
  by_contra huO
  exact hball (Metric.mem_ball.2 hd) ⟨u, ⟨hu, huO⟩, rfl⟩

/-- Let `Φ` agree near an interior point `u₀` of the cube with an affine map `A`, `A u₀ = X`,
whose linear part `J ∘ R` is injective (`J` injective, `R` invertible). Then `Φ` covers a ball
around `X` of `X + V` for every subspace `V ≤ range J`. -/
private theorem exists_cover {m n d : ℕ} {Φ : (Fin m → ℝ) → Fin d → ℝ}
    {A : (Fin m → ℝ) →ᵃ[ℝ] Fin d → ℝ} {u₀ : Fin m → ℝ} {X : Fin d → ℝ}
    (hu₀ : u₀ ∈ interior (unitCube m)) (hΦ : ∀ᶠ u in 𝓝 u₀, Φ u = A u) (hX : A u₀ = X)
    {J : (Fin n → ℝ) →ₗ[ℝ] Fin d → ℝ} {R : (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hlin : A.linear = J ∘ₗ R) (hJ : Function.Injective J) (hR : Function.Bijective R)
    {V : Submodule ℝ (Fin d → ℝ)} (hV : V ≤ LinearMap.range J) :
    ∃ ε > 0, ∀ z ∈ AffineSubspace.mk' X V, dist z X < ε → ∃ u ∈ unitCube m, Φ u = z := by
  subst hX
  have hA : Function.Injective A.linear := by
    rw [hlin, LinearMap.coe_comp]
    exact hJ.comp hR.1
  have hV' : V ≤ LinearMap.range A.linear := by
    rwa [hlin, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hR.2)]
  have hcube : ∀ᶠ u in 𝓝 u₀, u ∈ unitCube m := mem_interior_iff_mem_nhds.1 hu₀
  obtain ⟨η, hη, hηΦ⟩ := Metric.eventually_nhds_iff.1 (hcube.and hΦ)
  obtain ⟨Ψ, hΨ⟩ :=
    LinearMap.exists_leftInverse_of_injective A.linear (LinearMap.ker_eq_bot.2 hA)
  obtain ⟨ε, hε, hΨε⟩ := Metric.continuousAt_iff.1
    (Ψ.continuous_of_finiteDimensional.continuousAt (x := 0)) η hη
  refine ⟨ε, hε, fun z hz hzd => ?_⟩
  rw [AffineSubspace.mem_mk', vsub_eq_sub] at hz
  obtain ⟨t, ht⟩ := LinearMap.mem_range.1 (hV' hz)
  have hΨt : Ψ (A.linear t) = t := LinearMap.congr_fun hΨ t
  have hd : dist (u₀ + Ψ (z - A u₀)) u₀ < η := by
    have h := hΨε (x := z - A u₀) (by rwa [dist_zero_right, ← dist_eq_norm])
    rwa [map_zero, dist_zero_right, ← add_sub_cancel_left u₀ (Ψ _), ← dist_eq_norm] at h
  obtain ⟨hu, hΦu⟩ := hηΦ hd
  refine ⟨_, hu, ?_⟩
  rw [hΦu, aff_add, ← ht, hΨt, ht, add_sub_cancel]

/-- A frame of a subspace `V` of dimension `k`, small on the ball of radius `1/2`. -/
private theorem exists_frame {d k : ℕ} {V : Submodule ℝ (Fin d → ℝ)} (hk : finrank ℝ V = k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : (Fin k → ℝ) →ₗ[ℝ] Fin d → ℝ, Function.Injective B ∧ (∀ v, B v ∈ V) ∧
      (∀ z ∈ V, ∃ t, B t = z) ∧ ∀ v : Fin k → ℝ, ‖v‖ ≤ 1 / 2 → ‖B v‖ < ε := by
  have hfr : finrank ℝ (Fin k → ℝ) = finrank ℝ V := by rw [Module.finrank_fin_fun, hk]
  obtain ⟨B₀⟩ : Nonempty ((Fin k → ℝ) ≃ₗ[ℝ] V) := ⟨LinearEquiv.ofFinrankEq _ _ hfr⟩
  obtain ⟨β, hβ, hBβ⟩ := Metric.continuousAt_iff.1
    ((V.subtype ∘ₗ B₀.toLinearMap).continuous_of_finiteDimensional.continuousAt (x := 0)) ε hε
  refine ⟨V.subtype ∘ₗ B₀.toLinearMap ∘ₗ (β • LinearMap.id), fun v₁ v₂ h => ?_, fun v => ?_,
    fun z hz => ⟨β⁻¹ • B₀.symm ⟨z, hz⟩, ?_⟩, fun v hv => ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at h
    exact smul_right_injective _ hβ.ne' (B₀.injective (Subtype.ext h))
  · simpa using V.smul_mem β (B₀ v).2
  · simp [smul_smul, inv_mul_cancel₀ hβ.ne']
  · have h := hBβ (x := β • v) (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hβ.le]
      nlinarith [norm_nonneg v])
    simpa using h

/-- An affine probe of a subspace `V` of dimension `k` at `X`: an affine map of `I^k` with
injective linear part onto a small box of `X + V` centred at `X`, covering a ball of `X + V`. -/
private theorem exists_probe {d k : ℕ} (X : Fin d → ℝ) {V : Submodule ℝ (Fin d → ℝ)}
    (hk : finrank ℝ V = k) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ, Function.Injective G.linear ∧
      (∀ w, G w ∈ AffineSubspace.mk' X V) ∧ (∀ w ∈ unitCube k, dist (G w) X < ε) ∧
      (∀ w, G w = X ↔ w = fun _ => 1 / 2) ∧
      ∃ ρ > 0, ∀ z ∈ AffineSubspace.mk' X V, dist z X < ρ →
        z ∈ (fun w => G w) '' interior (unitCube k) := by
  obtain ⟨B, hBi, hBV, hBs, hBε⟩ := exists_frame hk hε
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective B (LinearMap.ker_eq_bot.2 hBi)
  obtain ⟨ρ, hρ, hΨρ⟩ := Metric.continuousAt_iff.1
    (Ψ.continuous_of_finiteDimensional.continuousAt (x := 0)) (1 / 2) (by norm_num)
  refine ⟨affAt B (fun _ => 1 / 2) X, hBi, fun w => ?_, fun w hw => ?_, fun w => ?_, ρ, hρ,
    fun z hz hzd => ?_⟩
  · rw [AffineSubspace.mem_mk', vsub_eq_sub, affAt_apply, add_sub_cancel_left]
    exact hBV _
  · rw [dist_eq_norm, affAt_apply, add_sub_cancel_left]
    refine hBε _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun l => ?_)
    have h0 : 0 ≤ w l := hw.1 l
    have h1 : w l ≤ 1 := hw.2 l
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [affAt_apply, add_eq_left, ← map_zero B, hBi.eq_iff, sub_eq_zero]
  · rw [AffineSubspace.mem_mk', vsub_eq_sub] at hz
    obtain ⟨t, ht⟩ := hBs _ hz
    have htΨ : Ψ (z - X) = t := by rw [← ht]; exact LinearMap.congr_fun hΨ t
    have htn : ‖t‖ < 1 / 2 := by
      have h := hΨρ (x := z - X) (by rwa [dist_zero_right, ← dist_eq_norm])
      rwa [map_zero, dist_zero_right, htΨ] at h
    refine ⟨(fun _ => 1 / 2) + t, mem_interior_unitCube.2 fun l => ?_, ?_⟩
    · have h := abs_lt.1 (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm t l)).trans_lt htn)
      simp only [Pi.add_apply]
      constructor <;> linarith [h.1, h.2]
    · change affAt B (fun _ => 1 / 2) X ((fun _ => 1 / 2) + t) = z
      rw [affAt_apply, add_sub_cancel_left, ht, add_sub_cancel]

/-- A probe through `X ∈ Dk` that maps the cube close to `X`, inside a plane meeting `Dk` near
`X` only in `X`, meets `Dk` only at the centre of the cube. -/
private theorem probe_disk {d k : ℕ} {G : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ} {X : Fin d → ℝ}
    {V : Submodule ℝ (Fin d → ℝ)} {Dk : Set (Fin d → ℝ)} {ρ : ℝ} (hX : X ∈ Dk)
    (hmem : ∀ w, G w ∈ AffineSubspace.mk' X V) (hnear : ∀ w ∈ unitCube k, dist (G w) X < ρ)
    (heq : ∀ w, G w = X ↔ w = fun _ => 1 / 2)
    (hplane : ∀ z ∈ Dk, z ∈ AffineSubspace.mk' X V → dist z X < ρ → z = X) :
    (fun w => G w) ⁻¹' Dk ∩ unitCube k ⊆ interior (unitCube k) ∧
      IsPLBallIn 0 ((fun w => G w) ⁻¹' Dk ∩ unitCube k) := by
  have hc : (fun _ => 1 / 2 : Fin k → ℝ) ∈ interior (unitCube k) :=
    mem_interior_unitCube.2 fun _ => ⟨by norm_num, by norm_num⟩
  have hset : (fun w => G w) ⁻¹' Dk ∩ unitCube k = {fun _ => 1 / 2} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw, hwc⟩
      exact (heq w).1 (hplane _ hw (hmem w) (hnear w hwc))
    · rintro rfl
      exact ⟨((heq _).2 rfl) ▸ hX, interior_subset hc⟩
  rw [hset]
  refine ⟨Set.singleton_subset_iff.2 hc, fun _ => fun _ => 1 / 2,
    isPiecewiseAffineOn_affineMap (AffineMap.const ℝ (Fin 0 → ℝ) (fun _ => 1 / 2 : Fin k → ℝ))
      _, fun a _ b _ _ => Subsingleton.elim a b, Set.Nonempty.image_const ?_ _⟩
  exact ⟨0, le_rfl, fun l => l.elim0⟩

namespace DisjData

variable {r d : ℕ} {D : DisjData r d}

/-- `V_X(j) = ⋂_{l ≠ j} range J^X_l`. -/
def VX (D : DisjData r d) (j : Fin r) : Submodule ℝ (Fin d → ℝ) :=
  ⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JX l).2

/-- `V_Y(j) = ⋂_{l ≠ j} range J^Y_l`. -/
def VY (D : DisjData r d) (j : Fin r) : Submodule ℝ (Fin d → ℝ) :=
  ⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (D.JY l).2

private theorem JX_injective (j : Fin r) : Function.Injective (D.JX j).2 := by
  obtain ⟨c, hc, hX, -⟩ := D.exists_sheetSign
  refine sheetSign_ne_zero_injective (l := List.ofFn D.JX) ?_ (List.mem_ofFn.2 ⟨j, rfl⟩)
  rcases hc with rfl | rfl <;> simp [hX]

private theorem JY_injective (j : Fin r) : Function.Injective (D.JY j).2 := by
  obtain ⟨c, hc, -, hY⟩ := D.exists_sheetSign
  refine sheetSign_ne_zero_injective (l := List.ofFn D.JY) ?_ (List.mem_ofFn.2 ⟨j, rfl⟩)
  rcases hc with rfl | rfl <;> simp [hY]

private theorem finrank_range_JX (j : Fin r) :
    finrank ℝ (LinearMap.range (D.JX j).2) = D.dd j := by
  rw [LinearMap.finrank_range_of_inj (JX_injective j), Module.finrank_fin_fun]
  change #(D.σ j) - 1 = D.dd j
  rw [D.card_σ j, Nat.add_sub_cancel]

private theorem finrank_range_JY (j : Fin r) :
    finrank ℝ (LinearMap.range (D.JY j).2) = D.dd j := by
  rw [LinearMap.finrank_range_of_inj (JY_injective j), Module.finrank_fin_fun]
  change #(D.σ j) - 1 = D.dd j
  rw [D.card_σ j, Nat.add_sub_cancel]

/-- If the ranges of all the blocks meet only in `0`, the intersection of the ranges of the
blocks `l ≠ j` meets the range of the block `j` only in `0`. -/
private theorem iInf_inf_eq_bot {J : Fin r → Block d}
    (hJ : ∀ v, (∀ l, v ∈ LinearMap.range (J l).2) → v = 0) (j : Fin r) :
    (⨅ (l : Fin r) (_ : l ≠ j), LinearMap.range (J l).2) ⊓ LinearMap.range (J j).2 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
  refine hJ v fun l => ?_
  by_cases hl : l = j
  · exact hl ▸ h2
  · exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h1 l) hl

/-- Subspaces of `ℝ^d` meeting only in `0` have dimensions adding up to at most `d`. -/
private theorem finrank_add_le_of_inf_eq_bot {V W : Submodule ℝ (Fin d → ℝ)} (h : V ⊓ W = ⊥) :
    finrank ℝ V + finrank ℝ W ≤ d := by
  have h' := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [h, finrank_bot, add_zero] at h'
  have h'' := Submodule.finrank_le (V ⊔ W)
  rw [Module.finrank_fin_fun] at h''
  omega

theorem VX_inf (j : Fin r) : D.VX j ⊓ LinearMap.range (D.JX j).2 = ⊥ :=
  iInf_inf_eq_bot (fun _ hv => D.range_JX_inter hv) j

theorem VY_inf (j : Fin r) : D.VY j ⊓ LinearMap.range (D.JY j).2 = ⊥ :=
  iInf_inf_eq_bot (fun _ hv => D.range_JY_inter hv) j

/-- `dim V_X(j) ≤ d - d_j`. -/
theorem finrank_VX (j : Fin r) : finrank ℝ (D.VX j) + D.dd j ≤ d := by
  have h := finrank_add_le_of_inf_eq_bot (VX_inf (D := D) j)
  rwa [finrank_range_JX] at h

theorem finrank_VY (j : Fin r) : finrank ℝ (D.VY j) + D.dd j ≤ d := by
  have h := finrank_add_le_of_inf_eq_bot (VY_inf (D := D) j)
  rwa [finrank_range_JY] at h

/-- Radii at a coincidence `x` over `X` with sheets `A`: points of `|K|` mapped near `X` lie in a
cone `upCone σⱼ`, and points of `σⱼ` mapped near `X` lie on the sheet `A j`. -/
private theorem exists_rad {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    {x : Fin r → Fin (D.N + 1) → ℝ} {X : Fin d → ℝ}
    {A : Fin r → (Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hx : ∀ l, x l ∈ openFace (D.σ l))
    (hAx : ∀ l, A l (x l) = X)
    (hsheet : ∀ l, ∃ ε > 0, ∀ p ∈ face (D.σ l), dist p (x l) < ε → g p = A l p)
    (hnear : ∀ ε > 0, ∃ ρ > 0, ∀ p ∈ D.K.space, dist (g p) X < ρ → ∃ l, dist p (x l) < ε) :
    ∃ ρ > 0, (∀ p ∈ D.K.space, dist (g p) X < ρ → ∃ l, p ∈ upCone (D.σ l)) ∧
      ∀ l, ∀ p ∈ face (D.σ l), dist (g p) X < ρ →
        g p ∈ AffineSubspace.mk' X (LinearMap.range ((A l).linear ∘ₗ edgeMap (D.σ l))) := by
  have hloc : ∀ l, ∃ ε > 0,
      (∀ p : Fin (D.N + 1) → ℝ, dist p (x l) < ε → ∀ v ∈ D.σ l, 0 < p v) ∧
        ∀ p ∈ face (D.σ l), dist p (x l) < ε → g p = A l p := by
    intro l
    have hev : ∀ᶠ p in 𝓝 (x l), ∀ v ∈ D.σ l, 0 < p v :=
      (Filter.eventually_all_finset _).2 fun v hv =>
        ((continuous_apply v).tendsto (x l)).eventually
          (lt_mem_nhds (pos_of_mem_openFace (hx l) hv))
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨ε₂, hε₂, h₂⟩ := hsheet l
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => h₁ (hp.trans_le (min_le_left _ _)),
      fun p hp hd => h₂ p hp (hd.trans_le (min_le_right _ _))⟩
  choose ε hε hcone hsh using hloc
  obtain ⟨η, hη, hηε⟩ := exists_pos_le ε hε
  obtain ⟨ρ, hρ, hnρ⟩ := hnear η hη
  have hcone' : ∀ p ∈ D.K.space, dist (g p) X < ρ →
      ∃ l, D.σ l ⊆ supp p ∧ dist p (x l) < ε l := by
    intro p hp hgp
    obtain ⟨l, hl⟩ := hnρ p hp hgp
    have hl' := hl.trans_le (hηε l)
    exact ⟨l, fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcone l p hl' v hv).ne'⟩,
      hl'⟩
  refine ⟨ρ, hρ, fun p hp hgp => ?_, fun l p hp hgp => ?_⟩
  · obtain ⟨l, hl, -⟩ := hcone' p hp hgp
    exact ⟨l, ⟨hp.1, hp.2.1⟩, hl⟩
  · obtain ⟨l', hl', hd⟩ := hcone' p (face_subset_space (D.exact.1 l) hp) hgp
    have hll : l' = l := by
      by_contra hne
      obtain ⟨v, hv⟩ := D.K.nonempty_of_mem _ (D.exact.1 l')
      exact Finset.disjoint_left.1 (D.exact.2.1 l' l hne) hv (hp.2 (hl' hv))
    rw [hll] at hd
    have hdir : p - x l ∈ faceDir (D.σ l) := by
      rw [mem_faceDir]
      refine ⟨?_, fun u hu => ?_⟩
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.1.2, (hx l).1.2, sub_self]
      · have h1 : p u = 0 := by
          by_contra h
          exact hu (hp.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        rw [Pi.sub_apply, h1, eq_zero_of_mem_openFace (hx l) hu, sub_self]
    rw [← range_edgeMap (D.K.nonempty_of_mem _ (D.exact.1 l))] at hdir
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hdir
    rw [AffineSubspace.mem_mk', ← hAx l, hsh l p hp hd, ← AffineMap.linear_apply_vsub,
      vsub_eq_sub, ← hw]
    exact LinearMap.mem_range.2 ⟨w, rfl⟩

namespace StepPre

variable {i : ℕ} {hi : i + 1 < r} {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
  {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
  {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (S : D.StepPre i hi g δ wX wY AX AY)

/-- `F = g ∘ Tp`. -/
def F : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) → Fin d → ℝ :=
  fun u => g (S.Tp u)

/-- `G = δ ∘ Tm`. -/
def G : (Fin (D.qq i) → ℝ) → Fin d → ℝ :=
  fun v => δ (S.Tm v)

theorem Tp_mem_space (u : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) (hu : u ∈ unitCube _) :
    S.Tp u ∈ D.K.space :=
  face_subset_space (D.exact.1 _) (openFace_subset_face _ (S.Tp_sub ⟨u, hu, rfl⟩))

theorem F_pl (hg : D.StepInv i g) : TauCeti.IsPiecewiseAffineOn S.F (unitCube _) :=
  hg.gp.1.isPiecewiseAffineOn.comp (S.Tp_pl.mono (Set.subset_univ _)) fun u hu =>
    S.Tp_mem_space u hu

theorem G_pl (hδ : D.BallInv i g δ wX wY AX AY) :
    TauCeti.IsPiecewiseAffineOn S.G (unitCube (D.qq i)) :=
  hδ.pl.comp (S.Tm_pl.mono (Set.subset_univ _)) fun v hv =>
    interior_subset (S.Tm_sub ⟨v, hv, rfl⟩)

theorem F_injOn : InjOn S.F (unitCube _) := fun u hu u' hu' h => by
  have h' : S.Tp u = S.Tp u' := S.g_injOn ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ h
  rw [← S.Tpinv_Tp u, h', S.Tpinv_Tp]

theorem G_injOn (hδ : D.BallInv i g δ wX wY AX AY) : InjOn S.G (unitCube (D.qq i)) :=
  fun v hv v' hv' h => by
  have h' : S.Tm v = S.Tm v' := hδ.inj (interior_subset (S.Tm_sub ⟨v, hv, rfl⟩))
    (interior_subset (S.Tm_sub ⟨v', hv', rfl⟩)) h
  rw [← S.Tminv_Tm v, h', S.Tminv_Tm]

theorem F_uXp (hg : D.StepInv i g) : S.F S.uXp = D.X := by
  change g (S.Tp S.uXp) = D.X
  rw [S.Tp_uXp, hg.g_x]

theorem F_uYp (hg : D.StepInv i g) : S.F S.uYp = D.Y := by
  change g (S.Tp S.uYp) = D.Y
  rw [S.Tp_uYp, hg.g_y]

theorem G_uXm (hδ : D.BallInv i g δ wX wY AX AY) : S.G S.uXm = D.X := by
  change δ (S.Tm S.uXm) = D.X
  rw [S.Tm_uXm, hδ.δ_wX]

theorem G_uYm (hδ : D.BallInv i g δ wX wY AX AY) : S.G S.uYm = D.Y := by
  change δ (S.Tm S.uYm) = D.Y
  rw [S.Tm_uYm, hδ.δ_wY]

/-- The radii and affine sheets at `X` and `Y` (see the module docstring). -/
structure Loc where
  ρ₁ : ℝ
  ρ₂ : ℝ
  ρ₁_pos : 0 < ρ₁
  ρ₁_lt : ρ₁ < ρ₂
  ρ₂_lt : 2 * ρ₂ < dist D.X D.Y
  AFX : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AFY : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AGX : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AGY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AFX_lin : AFX.linear = (D.JX ⟨i + 1, hi⟩).2 ∘ₗ S.RXp
  AFY_lin : AFY.linear = (D.JY ⟨i + 1, hi⟩).2 ∘ₗ S.RYp
  AGX_lin : AGX.linear = AX.linear ∘ₗ S.RXm
  AGY_lin : AGY.linear = AY.linear ∘ₗ S.RYm
  AFX_uXp : AFX S.uXp = D.X
  AFY_uYp : AFY S.uYp = D.Y
  AGX_uXm : AGX S.uXm = D.X
  AGY_uYm : AGY S.uYm = D.Y
  F_affX : ∀ u ∈ unitCube _, dist (S.F u) D.X < ρ₂ → ∀ᶠ u' in 𝓝 u, S.F u' = AFX u'
  F_affY : ∀ u ∈ unitCube _, dist (S.F u) D.Y < ρ₂ → ∀ᶠ u' in 𝓝 u, S.F u' = AFY u'
  G_affX : ∀ v ∈ unitCube (D.qq i), dist (S.G v) D.X < ρ₂ → ∀ᶠ v' in 𝓝 v, S.G v' = AGX v'
  G_affY : ∀ v ∈ unitCube (D.qq i), dist (S.G v) D.Y < ρ₂ → ∀ᶠ v' in 𝓝 v, S.G v' = AGY v'
  cone_X : ∀ p ∈ D.K.space, dist (g p) D.X < ρ₂ → ∃ j, p ∈ upCone (D.σ j)
  cone_Y : ∀ p ∈ D.K.space, dist (g p) D.Y < ρ₂ → ∃ j, p ∈ upCone (D.σ j)
  sheet_X : ∀ j, ∀ p ∈ face (D.σ j), dist (g p) D.X < ρ₂ →
    g p ∈ AffineSubspace.mk' D.X (LinearMap.range (D.JX j).2)
  sheet_Y : ∀ j, ∀ p ∈ face (D.σ j), dist (g p) D.Y < ρ₂ →
    g p ∈ AffineSubspace.mk' D.Y (LinearMap.range (D.JY j).2)

/-- Near a point `u₀` where the tube `Tp` is affine onto a neighbourhood of `x₀` in `σ_{i+1}`,
and `g` is the affine map `A` near `x₀` on `σ_{i+1}`, `F` is affine. -/
private theorem F_eventually {u₀ : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ}
    (hu₀ : u₀ ∈ interior (unitCube _)) {x₀ : Fin (D.N + 1) → ℝ}
    {R : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ₗ[ℝ] (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ)}
    (hT : ∀ᶠ u in 𝓝 u₀, S.Tp u = x₀ + edgeMap (D.σ ⟨i + 1, hi⟩) (R (u - u₀)))
    {A : (Fin (D.N + 1) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    (hA : ∃ ε > 0, ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), dist p x₀ < ε → g p = A p) :
    ∀ᶠ u in 𝓝 u₀, S.F u = A x₀ + (A.linear ∘ₗ edgeMap (D.σ ⟨i + 1, hi⟩) ∘ₗ R) (u - u₀) := by
  obtain ⟨ε, hε, hεA⟩ := hA
  have hx₀ : S.Tp u₀ = x₀ := by simpa using hT.self_of_nhds
  have hcont : Continuous S.Tp := continuousOn_univ.1 S.Tp_pl.continuousOn
  have hclose : ∀ᶠ u in 𝓝 u₀, dist (S.Tp u) x₀ < ε := by
    have h := Metric.tendsto_nhds.1 (hcont.tendsto u₀) ε hε
    rwa [hx₀] at h
  filter_upwards [hT, hclose, mem_interior_iff_mem_nhds.1 hu₀] with u h1 h2 h3
  have hface : S.Tp u ∈ face (D.σ ⟨i + 1, hi⟩) :=
    openFace_subset_face _ (S.Tp_sub ⟨u, h3, rfl⟩)
  change g (S.Tp u) = _
  rw [hεA _ hface h2, h1, aff_add]
  rfl

/-- Near a point `u₀` where the tube `Tm` is affine onto a neighbourhood of `w₀`, and `δ` is the
affine map `A` near `w₀`, `G` is affine. -/
private theorem G_eventually {u₀ w₀ : Fin (D.qq i) → ℝ}
    {R : (Fin (D.qq i) → ℝ) →ₗ[ℝ] (Fin (D.qq i) → ℝ)}
    (hT : ∀ᶠ v in 𝓝 u₀, S.Tm v = w₀ + R (v - u₀))
    {A : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hA : ∀ᶠ w in 𝓝 w₀, δ w = A w) :
    ∀ᶠ v in 𝓝 u₀, S.G v = δ w₀ + (A.linear ∘ₗ R) (v - u₀) := by
  have hw₀ : S.Tm u₀ = w₀ := by simpa using hT.self_of_nhds
  have hcont : Continuous S.Tm := continuousOn_univ.1 S.Tm_pl.continuousOn
  have hA' : ∀ᶠ v in 𝓝 u₀, δ (S.Tm v) = A (S.Tm v) := by
    have h := hcont.tendsto u₀
    rw [hw₀] at h
    exact h.eventually hA
  filter_upwards [hT, hA'] with v h1 h2
  change δ (S.Tm v) = _
  rw [h2, h1, aff_add, hA.self_of_nhds]
  rfl

theorem exists_loc (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    Nonempty S.Loc := by
  obtain ⟨ρX, hρX, hconeX, hsheetX⟩ := exists_rad (g := g) D.x_mem_openFace D.AX_x
    hg.sheet_x fun _ hε => hg.near_X hε
  obtain ⟨ρY, hρY, hconeY, hsheetY⟩ := exists_rad (g := g) D.y_mem_openFace D.AY_y
    hg.sheet_y fun _ hε => hg.near_Y hε
  have hFX : ∀ᶠ u in 𝓝 S.uXp,
      S.F u = affAt ((D.JX ⟨i + 1, hi⟩).2 ∘ₗ S.RXp) S.uXp D.X u := by
    filter_upwards [S.F_eventually S.uXp_mem S.Tp_affX (hg.sheet_x _)] with u hu
    rw [hu, D.AX_x]
    rfl
  have hFY : ∀ᶠ u in 𝓝 S.uYp,
      S.F u = affAt ((D.JY ⟨i + 1, hi⟩).2 ∘ₗ S.RYp) S.uYp D.Y u := by
    filter_upwards [S.F_eventually S.uYp_mem S.Tp_affY (hg.sheet_y _)] with u hu
    rw [hu, D.AY_y]
    rfl
  have hGX : ∀ᶠ v in 𝓝 S.uXm, S.G v = affAt (AX.linear ∘ₗ S.RXm) S.uXm D.X v := by
    filter_upwards [S.G_eventually S.Tm_affX hδ.aff_wX] with v hv
    rw [hv, hδ.δ_wX]
    rfl
  have hGY : ∀ᶠ v in 𝓝 S.uYm, S.G v = affAt (AY.linear ∘ₗ S.RYm) S.uYm D.Y v := by
    filter_upwards [S.G_eventually S.Tm_affY hδ.aff_wY] with v hv
    rw [hv, hδ.δ_wY]
    rfl
  have hFc := (S.F_pl hg).continuousOn
  have hGc := (S.G_pl hδ).continuousOn
  obtain ⟨mFX, hmFX, hFX'⟩ := exists_radius_eventually (isCompact_unitCube _) hFc S.F_injOn
    (interior_subset S.uXp_mem) hFX
  obtain ⟨mFY, hmFY, hFY'⟩ := exists_radius_eventually (isCompact_unitCube _) hFc S.F_injOn
    (interior_subset S.uYp_mem) hFY
  obtain ⟨mGX, hmGX, hGX'⟩ := exists_radius_eventually (isCompact_unitCube _) hGc
    (S.G_injOn hδ) (interior_subset S.uXm_mem) hGX
  obtain ⟨mGY, hmGY, hGY'⟩ := exists_radius_eventually (isCompact_unitCube _) hGc
    (S.G_injOn hδ) (interior_subset S.uYm_mem) hGY
  rw [S.F_uXp hg] at hFX'
  rw [S.F_uYp hg] at hFY'
  rw [S.G_uXm hδ] at hGX'
  rw [S.G_uYm hδ] at hGY'
  have hXY : 0 < dist D.X D.Y := dist_pos.2 D.X_ne_Y
  set ρ := min mFX (min mFY (min mGX (min mGY (min ρX (min ρY (dist D.X D.Y / 3))))))
  have hρ0 : 0 < ρ := by positivity
  have h1 : ρ ≤ mFX := min_le_left _ _
  have h2 : ρ ≤ mFY := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ mGX := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : ρ ≤ mGY := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 : ρ ≤ ρX := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h6 : ρ ≤ ρY := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have h7 : ρ ≤ dist D.X D.Y / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  exact ⟨{
    ρ₁ := ρ / 2
    ρ₂ := ρ
    ρ₁_pos := by positivity
    ρ₁_lt := by linarith
    ρ₂_lt := by linarith
    AFX := affAt ((D.JX ⟨i + 1, hi⟩).2 ∘ₗ S.RXp) S.uXp D.X
    AFY := affAt ((D.JY ⟨i + 1, hi⟩).2 ∘ₗ S.RYp) S.uYp D.Y
    AGX := affAt (AX.linear ∘ₗ S.RXm) S.uXm D.X
    AGY := affAt (AY.linear ∘ₗ S.RYm) S.uYm D.Y
    AFX_lin := rfl
    AFY_lin := rfl
    AGX_lin := rfl
    AGY_lin := rfl
    AFX_uXp := affAt_self _ _ _
    AFY_uYp := affAt_self _ _ _
    AGX_uXm := affAt_self _ _ _
    AGY_uYm := affAt_self _ _ _
    F_affX := fun u hu hd => hFX' u hu (hd.trans_le h1)
    F_affY := fun u hu hd => hFY' u hu (hd.trans_le h2)
    G_affX := fun v hv hd => hGX' v hv (hd.trans_le h3)
    G_affY := fun v hv hd => hGY' v hv (hd.trans_le h4)
    cone_X := fun p hp hd => hconeX p hp (hd.trans_le h5)
    cone_Y := fun p hp hd => hconeY p hp (hd.trans_le h6)
    sheet_X := fun j p hp hd => hsheetX j p hp (hd.trans_le h5)
    sheet_Y := fun j p hp hd => hsheetY j p hp (hd.trans_le h6) }⟩

/-- The probes at `X` and `Y` (see the module docstring); for steps with `i + 2 < r`. -/
structure Probe (L : S.Loc) where
  gX : (Fin (D.qq (i + 1)) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  gY : (Fin (D.qq (i + 1)) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  gX_inj : Function.Injective gX.linear
  gY_inj : Function.Injective gY.linear
  gX_mem : ∀ w, gX w ∈ AffineSubspace.mk' D.X
    (LinearMap.range (D.JX ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AX.linear)
  gY_mem : ∀ w, gY w ∈ AffineSubspace.mk' D.Y
    (LinearMap.range (D.JY ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AY.linear)
  gX_disk : (fun w => gX w) ⁻¹' S.disk ∩ unitCube _ ⊆ interior (unitCube _) ∧
    IsPLBallIn 0 ((fun w => gX w) ⁻¹' S.disk ∩ unitCube _)
  gY_disk : (fun w => gY w) ⁻¹' S.disk ∩ unitCube _ ⊆ interior (unitCube _) ∧
    IsPLBallIn 0 ((fun w => gY w) ⁻¹' S.disk ∩ unitCube _)
  gX_cover : ∀ z ∈ AffineSubspace.mk' D.X
      (LinearMap.range (D.JX ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AX.linear),
    dist z D.X < L.ρ₁ → z ∈ (fun w => gX w) '' interior (unitCube _)
  gY_cover : ∀ z ∈ AffineSubspace.mk' D.Y
      (LinearMap.range (D.JY ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AY.linear),
    dist z D.Y < L.ρ₁ → z ∈ (fun w => gY w) '' interior (unitCube _)
  gX_F : ∀ w ∈ unitCube _, ∃ u ∈ unitCube _, S.F u = gX w
  gY_F : ∀ w ∈ unitCube _, ∃ u ∈ unitCube _, S.F u = gY w
  gX_G : ∀ w ∈ unitCube _, ∃ v ∈ unitCube (D.qq i), S.G v = gX w
  gY_G : ∀ w ∈ unitCube _, ∃ v ∈ unitCube (D.qq i), S.G v = gY w
  gX_near : ∀ w ∈ unitCube _, dist (gX w) D.X < L.ρ₂
  gY_near : ∀ w ∈ unitCube _, dist (gY w) D.Y < L.ρ₂
  /-- `G` covers the closed `ρ₁`-balls of the planes `X + range A_X`, `Y + range A_Y`. -/
  G_cover_X : ∀ z ∈ AffineSubspace.mk' D.X (LinearMap.range AX.linear),
    dist z D.X ≤ L.ρ₁ → ∃ v ∈ unitCube (D.qq i), S.G v = z
  G_cover_Y : ∀ z ∈ AffineSubspace.mk' D.Y (LinearMap.range AY.linear),
    dist z D.Y ≤ L.ρ₁ → ∃ v ∈ unitCube (D.qq i), S.G v = z

/-- Radii and probes for a middle step. The probe boxes must lie in the regions where `F`, `G`
are affine and the disk meets the planes only at `X`, `Y`, and must cover the `ρ₁`-balls of the
planes; so the radii are chosen together with the probes. -/
theorem exists_loc_probe (hg : D.StepInv i g) (hδ : D.BallInv i g δ wX wY AX AY) :
    ∃ L : S.Loc, Nonempty (S.Probe L) := by
  obtain ⟨L₀⟩ := S.exists_loc hg hδ
  have hρ₂ : 0 < L₀.ρ₂ := L₀.ρ₁_pos.trans L₀.ρ₁_lt
  have hRXp : Function.Bijective S.RXp :=
    (LinearMap.equivOfDetNeZero S.RXp S.det_RXp.ne').bijective
  have hRYp : Function.Bijective S.RYp :=
    (LinearMap.equivOfDetNeZero S.RYp S.det_RYp.ne').bijective
  have hRXm : Function.Bijective S.RXm :=
    (LinearMap.equivOfDetNeZero S.RXm S.det_RXm.ne').bijective
  have hRYm : Function.Bijective S.RYm :=
    (LinearMap.equivOfDetNeZero S.RYm S.det_RYm.ne').bijective
  -- the dimensions of the planes
  have hkX : finrank ℝ ↥(LinearMap.range (D.JX ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AX.linear) =
      D.qq (i + 1) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (D.JX ⟨i + 1, hi⟩).2) (LinearMap.range AX.linear)
    rw [sup_comm, hδ.sup_X hi, finrank_top, Module.finrank_fin_fun, finrank_range_JX,
      LinearMap.finrank_range_of_inj hδ.injective_X, Module.finrank_fin_fun] at h
    have := D.qq_succ i hi
    omega
  have hkY : finrank ℝ ↥(LinearMap.range (D.JY ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AY.linear) =
      D.qq (i + 1) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (D.JY ⟨i + 1, hi⟩).2) (LinearMap.range AY.linear)
    rw [sup_comm, hδ.sup_Y hi, finrank_top, Module.finrank_fin_fun, finrank_range_JY,
      LinearMap.finrank_range_of_inj hδ.injective_Y, Module.finrank_fin_fun] at h
    have := D.qq_succ i hi
    omega
  -- `F` and `G` cover small balls of the planes
  obtain ⟨εFX, hεFX, hFX⟩ := exists_cover S.uXp_mem
    (L₀.F_affX S.uXp (interior_subset S.uXp_mem) (by rw [S.F_uXp hg, dist_self]; exact hρ₂))
    L₀.AFX_uXp L₀.AFX_lin (JX_injective _) hRXp
    (V := LinearMap.range (D.JX ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AX.linear) inf_le_left
  obtain ⟨εFY, hεFY, hFY⟩ := exists_cover S.uYp_mem
    (L₀.F_affY S.uYp (interior_subset S.uYp_mem) (by rw [S.F_uYp hg, dist_self]; exact hρ₂))
    L₀.AFY_uYp L₀.AFY_lin (JY_injective _) hRYp
    (V := LinearMap.range (D.JY ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AY.linear) inf_le_left
  obtain ⟨εGX, hεGX, hGX⟩ := exists_cover S.uXm_mem
    (L₀.G_affX S.uXm (interior_subset S.uXm_mem) (by rw [S.G_uXm hδ, dist_self]; exact hρ₂))
    L₀.AGX_uXm L₀.AGX_lin hδ.injective_X hRXm
    (V := LinearMap.range (D.JX ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AX.linear) inf_le_right
  obtain ⟨εGY, hεGY, hGY⟩ := exists_cover S.uYm_mem
    (L₀.G_affY S.uYm (interior_subset S.uYm_mem) (by rw [S.G_uYm hδ, dist_self]; exact hρ₂))
    L₀.AGY_uYm L₀.AGY_lin hδ.injective_Y hRYm
    (V := LinearMap.range (D.JY ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AY.linear) inf_le_right
  obtain ⟨εAX, hεAX, hAX⟩ := exists_cover S.uXm_mem
    (L₀.G_affX S.uXm (interior_subset S.uXm_mem) (by rw [S.G_uXm hδ, dist_self]; exact hρ₂))
    L₀.AGX_uXm L₀.AGX_lin hδ.injective_X hRXm (V := LinearMap.range AX.linear) le_rfl
  obtain ⟨εAY, hεAY, hAY⟩ := exists_cover S.uYm_mem
    (L₀.G_affY S.uYm (interior_subset S.uYm_mem) (by rw [S.G_uYm hδ, dist_self]; exact hρ₂))
    L₀.AGY_uYm L₀.AGY_lin hδ.injective_Y hRYm (V := LinearMap.range AY.linear) le_rfl
  -- the probes
  obtain ⟨ρPX, hρPX, hPX⟩ := S.plane_X
  obtain ⟨ρPY, hρPY, hPY⟩ := S.plane_Y
  obtain ⟨gX, hgXi, hgXm, hgXn, hgXe, ρcX, hρcX, hgXc⟩ :=
    exists_probe D.X hkX (ε := min (min L₀.ρ₂ εFX) (min εGX ρPX)) (by positivity)
  obtain ⟨gY, hgYi, hgYm, hgYn, hgYe, ρcY, hρcY, hgYc⟩ :=
    exists_probe D.Y hkY (ε := min (min L₀.ρ₂ εFY) (min εGY ρPY)) (by positivity)
  refine ⟨{ L₀ with
    ρ₁ := min L₀.ρ₁ (min (min ρcX ρcY) (min (εAX / 2) (εAY / 2)))
    ρ₁_pos := lt_min L₀.ρ₁_pos (lt_min (lt_min hρcX hρcY) (by positivity))
    ρ₁_lt := (min_le_left _ _).trans_lt L₀.ρ₁_lt }, ⟨{
    gX := gX
    gY := gY
    gX_inj := hgXi
    gY_inj := hgYi
    gX_mem := hgXm
    gY_mem := hgYm
    gX_disk := probe_disk S.X_mem hgXm
      (fun w hw => (hgXn w hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))) hgXe hPX
    gY_disk := probe_disk S.Y_mem hgYm
      (fun w hw => (hgYn w hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))) hgYe hPY
    gX_cover := fun z hz hd => hgXc z hz (hd.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    gY_cover := fun z hz hd => hgYc z hz (hd.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    gX_F := fun w hw => hFX _ (hgXm w)
      ((hgXn w hw).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    gY_F := fun w hw => hFY _ (hgYm w)
      ((hgYn w hw).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    gX_G := fun w hw => hGX _ (hgXm w)
      ((hgXn w hw).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    gY_G := fun w hw => hGY _ (hgYm w)
      ((hgYn w hw).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    gX_near := fun w hw => (hgXn w hw).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    gY_near := fun w hw => (hgYn w hw).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    G_cover_X := fun z hz hd => hAX z hz (hd.trans_lt (by
      have h1 : min L₀.ρ₁ (min (min ρcX ρcY) (min (εAX / 2) (εAY / 2))) ≤ εAX / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith))
    G_cover_Y := fun z hz hd => hAY z hz (hd.trans_lt (by
      have h1 : min L₀.ρ₁ (min (min ρcX ρcY) (min (εAX / 2) (εAY / 2))) ≤ εAY / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith)) }⟩⟩

end StepPre

end DisjData

end AdmissiblePrescribable
