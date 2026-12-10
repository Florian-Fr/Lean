module

public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# Steering the U-turn off `Q` near `X` (C1♭)

Near `X` the sheet `G` is the affine space `X + L` (`L = range AGX`). The `M`-directions are the
range `R` of an injective `B : ℝ^k → L`. The U-turn of the new ball consists of the points
`X + s • g + c • B m`, with:
* `s > 0`, along the `G`-curve, `g ∈ L`;
* `c > 0`, the `M`-box scale;
* `m` in the support of the depth bump `τ`.

`Q ∩ G(b_G)` is covered by finitely many affine subspaces `P i` of dimension `≤ dim L - 2`
(`DimLE`). For `g` off finitely many proper subspaces of `L`, this file chooses a direction `m₀` and
a radius `η` such that, near `X`, the U-turn points with `m ∈ B(m₀, η)` miss every `P i`
(`eventually_steer`, `DimLE.eventually_steer`).

*The count.* Fix `P i ∋ X` and let `V = dir (P i) ⊓ L`.
* If `V ⊔ R ≠ L`, take `g ∉ V ⊔ R`. Then `s • g + c • B m ∈ V` forces `s = 0`.
* If `V ⊔ R = L`, then `dim (V ⊓ R) = dim V + k - dim L ≤ k - 2`. So the `m` with
  `B m ∈ V ⊔ ℝ g` form a subspace `W` of dimension `≤ k - 1`. A generic `m₀ ∉ W`, with a ball
  around it, avoids `W`. And `s • g + c • B m ∈ V` with `c ≠ 0` puts `m` in `W`.

The `P i ∌ X` are at positive distance from `X`.

No genericity in the ambient space is used beyond `g`: the hypothesis `F(b_F) ∩ Q ⊆ {X, Y}` is not
needed for the points with `s > 0`.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

namespace Steer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem finrank_sup_span_singleton_le (V : Submodule ℝ E) (g : E) :
    finrank ℝ ↥(V ⊔ Submodule.span ℝ {g}) ≤ finrank ℝ V + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {g})
  have h1 : finrank ℝ (Submodule.span ℝ {g}) ≤ 1 := (finrank_span_le_card ({g} : Set E)).trans (by simp)
  omega

/-- In the case `V ⊔ R = L`, the `M`-directions `m` with `B m ∈ V ⊔ ℝ g` form a proper subspace. -/
theorem finrank_comap_sup_span_lt {k : ℕ} {L V : Submodule ℝ E}
    (B : (Fin k → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B)
    (hVL : (finrank ℝ V : ℤ) ≤ (finrank ℝ L : ℤ) - 2)
    (hsup : V ⊔ LinearMap.range B = L) (g : E) :
    finrank ℝ ((V ⊔ Submodule.span ℝ {g}).comap B) < k := by
  have hR : finrank ℝ (LinearMap.range B) = k := by
    rw [LinearMap.finrank_range_of_inj hB, Module.finrank_fin_fun]
  set U := V ⊔ Submodule.span ℝ {g}
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range B)
  have h2 : finrank ℝ L ≤ finrank ℝ ↥(U ⊔ LinearMap.range B) := by
    rw [← hsup]
    exact Submodule.finrank_mono (sup_le_sup_right le_sup_left _)
  have h3 : finrank ℝ U ≤ finrank ℝ V + 1 := finrank_sup_span_singleton_le V g
  have h4 : finrank ℝ (U.comap B) = finrank ℝ ↥(U ⊓ LinearMap.range B) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective B hB (U.comap B)),
      Submodule.map_comap_eq, inf_comm]
  rw [hR] at h1
  omega

/-- **The steering lemma.** Let `P i` be finitely many affine subspaces of
dimension `≤ dim L - 2`, `B : ℝ^k → L` injective, `R = range B`. Let `g ∈ L` avoid
`(dir (P i) ⊓ L) ⊔ R` whenever `X ∈ P i` and that subspace is proper in `L`. Then for a generic
direction `m₀` there are radii `η, r > 0` such that the points `X + (s • g + c • B m)` with
`s, c > 0`, `‖m - m₀‖ < η` and `‖s • g + c • B m‖ < r` lie in no `P i`. (Generic in `m₀`, so the
conditions at `X` and at `Y` can be met by one `m₀`.) -/
theorem eventually_steer {k : ℕ} {L : Submodule ℝ E} (B : (Fin k → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hBL : LinearMap.range B ≤ L) {n : ℕ}
    (P : Fin n → AffineSubspace ℝ E)
    (hP : ∀ i, (finrank ℝ (P i).direction : ℤ) ≤ (finrank ℝ L : ℤ) - 2) (X : E) {g : E}
    (hgL : g ∈ L)
    (hg : ∀ i, X ∈ P i → ((P i).direction ⊓ L) ⊔ LinearMap.range B ≠ L →
      g ∉ ((P i).direction ⊓ L) ⊔ LinearMap.range B) :
    ∀ᶠ m₀ in genericFilter (Fin k → ℝ), ∃ η > 0, ∃ r > 0, ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c →
      ∀ m : Fin k → ℝ, dist m m₀ < η → ‖s • g + c • B m‖ < r →
        ∀ i, X + (s • g + c • B m) ∉ P i := by
  classical
  set V : Fin n → Submodule ℝ E := fun i => (P i).direction ⊓ L with hVdef
  set W : Fin n → Submodule ℝ (Fin k → ℝ) := fun i => (V i ⊔ Submodule.span ℝ {g}).comap B
  set I0 : Fin n → Prop := fun i => X ∈ P i ∧ V i ⊔ LinearMap.range B = L
  -- the direction `m₀`
  have hgen : ∀ᶠ m in genericFilter (Fin k → ℝ), ∀ i, I0 i → m ∉ W i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : I0 i
    · have hlt := finrank_comap_sup_span_lt B hB
        (le_trans (by exact_mod_cast Submodule.finrank_mono inf_le_left) (hP i)) hi.2 g
      have hne : (W i).toAffineSubspace.direction ≠ ⊤ := by
        rw [Submodule.toAffineSubspace_direction]
        intro htop
        change finrank ℝ (W i) < k at hlt
        rw [htop, finrank_top, Module.finrank_fin_fun] at hlt
        exact lt_irrefl _ hlt
      filter_upwards [eventually_genericFilter_not_mem _ hne] with m hm _ hmW
      exact hm ((Submodule.mem_toAffineSubspace).2 hmW)
    · exact Filter.Eventually.of_forall fun _ h => absurd h hi
  filter_upwards [hgen] with m₀ hm₀
  -- the radius `η`
  have hnear : ∀ᶠ m in 𝓝 m₀, ∀ i, I0 i → m ∉ W i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : I0 i
    · exact Filter.eventually_of_mem
        ((W i).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds (hm₀ i hi)) fun m hm _ => hm
    · exact Filter.Eventually.of_forall fun _ h => absurd h hi
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hnear
  -- the radius `r`
  have hfar : ∀ᶠ y in 𝓝 X, ∀ i, X ∉ P i → y ∉ P i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : X ∈ P i
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · exact Filter.eventually_of_mem
        ((P i).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hi) fun y hy _ => hy
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hfar
  refine ⟨η, hη, r, hr, fun s hs c hc m hm hv i hmem => ?_⟩
  set v := s • g + c • B m with hvdef
  by_cases hXi : X ∈ P i
  · have hvdir : v ∈ (P i).direction := by
      have := AffineSubspace.vsub_mem_direction hmem hXi
      simpa using this
    have hBmL : B m ∈ L := hBL (LinearMap.mem_range_self B m)
    have hvL : v ∈ L := L.add_mem (L.smul_mem s hgL) (L.smul_mem c hBmL)
    have hvV : v ∈ V i := Submodule.mem_inf.2 ⟨hvdir, hvL⟩
    by_cases hsup : V i ⊔ LinearMap.range B = L
    · refine hη' hm i ⟨hXi, hsup⟩ ?_
      change B m ∈ V i ⊔ Submodule.span ℝ {g}
      have hBm : B m = c⁻¹ • (v - s • g) := by
        rw [hvdef, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rw [hBm]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hvV)
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g))))
    · refine hg i hXi hsup ?_
      have hg' : g = s⁻¹ • (v - c • B m) := by
        rw [hvdef, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [hg']
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hvV)
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right (LinearMap.mem_range_self B m))))
  · exact hr' (by simpa [dist_eq_norm] using hv) i hXi hmem

/-- **The steering lemma for a `DimLE` set**, with the `G`-curve direction `g = A v` for a generic
`v` (`A : ℝ^q → E` with range `L`, e.g. `AGX.linear`). For such `v` and a generic `m₀` there are
`η > 0` and `r > 0` such that the U-turn points `X + (s • A v + c • B m)`, `s, c > 0`,
`‖m - m₀‖ < η`, within `r` of `X`, miss `S`. Apply it to `S = Q ∩ G(b_G)` (`DimLE (q - 2)`). -/
theorem _root_.AdmissiblePrescribable.DimLE.eventually_steer {k q : ℕ} {L : Submodule ℝ E}
    {S : Set E} (hS : DimLE S ((finrank ℝ L : ℤ) - 2)) (B : (Fin k → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hBL : LinearMap.range B ≤ L) (X : E)
    (A : (Fin q → ℝ) →ₗ[ℝ] E) (hA : LinearMap.range A = L) :
    ∀ᶠ v in genericFilter (Fin q → ℝ), ∀ᶠ m₀ in genericFilter (Fin k → ℝ), ∃ η > 0, ∃ r > 0,
      ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m m₀ < η →
        ‖s • A v + c • B m‖ < r → X + (s • A v + c • B m) ∉ S := by
  classical
  obtain ⟨n, P, hSP, hP⟩ := hS
  set U : Fin n → Submodule ℝ E := fun i => ((P i).direction ⊓ L) ⊔ LinearMap.range B
  have hgen : ∀ᶠ v in genericFilter (Fin q → ℝ), ∀ i, X ∈ P i → U i ≠ L → A v ∉ U i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : X ∈ P i ∧ U i ≠ L
    · have hne : ((U i).comap A).toAffineSubspace.direction ≠ ⊤ := by
        rw [Submodule.toAffineSubspace_direction]
        intro htop
        refine hi.2 (le_antisymm (sup_le inf_le_right hBL) ?_)
        rw [← hA]
        rintro _ ⟨w, rfl⟩
        have hw : w ∈ (U i).comap A := htop ▸ Submodule.mem_top
        exact hw
      filter_upwards [eventually_genericFilter_not_mem _ hne] with v hv _ _ hAv
      exact hv ((Submodule.mem_toAffineSubspace).2 hAv)
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hi
  filter_upwards [hgen] with v hv
  have hAvL : A v ∈ L := hA ▸ LinearMap.mem_range_self A v
  filter_upwards [Steer.eventually_steer B hB hBL P hP X hAvL hv] with m₀ ⟨η, hη, r, hr, h⟩
  refine ⟨η, hη, r, hr, fun s hs c hc m hm hsr hmem => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSP hmem)
  exact h s hs c hc m hm hsr i hi

omit [FiniteDimensional ℝ E] in
/-- **One `m₀` for both ends.** The steering statements at `X` and at `Y` (each "for generic
`m₀`") hold for a common `m₀` in any nonempty open set `O` (e.g. a small ball around the push
centre `Pi.single i₀ (1/4)`), with common radii `η` and `r`. -/
theorem exists_steer_both {k : ℕ} {SX SY : Set E} {X Y gX gY : E}
    {BX BY : (Fin k → ℝ) →ₗ[ℝ] E} {O : Set (Fin k → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (hX : ∀ᶠ m₀ in genericFilter (Fin k → ℝ), ∃ η > 0, ∃ r > 0, ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c →
      ∀ m : Fin k → ℝ, dist m m₀ < η → ‖s • gX + c • BX m‖ < r → X + (s • gX + c • BX m) ∉ SX)
    (hY : ∀ᶠ m₀ in genericFilter (Fin k → ℝ), ∃ η > 0, ∃ r > 0, ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c →
      ∀ m : Fin k → ℝ, dist m m₀ < η → ‖s • gY + c • BY m‖ < r → Y + (s • gY + c • BY m) ∉ SY) :
    ∃ m₀ ∈ O, ∃ η > 0, ∃ r > 0, ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ,
      dist m m₀ < η →
        (‖s • gX + c • BX m‖ < r → X + (s • gX + c • BX m) ∉ SX) ∧
        (‖s • gY + c • BY m‖ < r → Y + (s • gY + c • BY m) ∉ SY) := by
  obtain ⟨m₀, hm₀O, ⟨ηX, hηX, rX, hrX, hX'⟩, ⟨ηY, hηY, rY, hrY, hY'⟩⟩ :=
    genericFilter.exists_mem hO hne (hX.and hY)
  refine ⟨m₀, hm₀O, min ηX ηY, lt_min hηX hηY, min rX rY, lt_min hrX hrY,
    fun s hs c hc m hm => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · exact hX' s hs c hc m (hm.trans_le (min_le_left _ _)) (hr.trans_le (min_le_left _ _))
  · exact hY' s hs c hc m (hm.trans_le (min_le_right _ _)) (hr.trans_le (min_le_right _ _))

omit [FiniteDimensional ℝ E] in
/-- **Steering is conical in `m`.** If the U-turn points around `m₀` (radius `η`) miss `S`, so do
those around `a • m₀` (radius `a η`), `a > 0`: the factor goes into the scale `c`. Use it when the
box's `m`-coordinate is rescaled (`R = s • R₀`, `R m₀` a positive multiple of the steering
direction). -/
theorem steer_smul {k : ℕ} {S : Set E} {X g : E} {B : (Fin k → ℝ) →ₗ[ℝ] E}
    {m₀ : Fin k → ℝ} {η r a : ℝ} (ha : 0 < a)
    (h : ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m m₀ < η →
      ‖s • g + c • B m‖ < r → X + (s • g + c • B m) ∉ S) :
    ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m (a • m₀) < a * η →
      ‖s • g + c • B m‖ < r → X + (s • g + c • B m) ∉ S := by
  intro s hs c hc m hm hr
  have hm' : dist (a⁻¹ • m) m₀ < η := by
    have : dist (a⁻¹ • m) m₀ = a⁻¹ * dist m (a • m₀) := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_smul_of_nonneg (inv_nonneg.2 ha.le), smul_sub,
        smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [this, inv_mul_lt_iff₀ ha]; exact hm
  have he : c • B m = (c * a) • B (a⁻¹ • m) := by
    rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  rw [he] at hr ⊢
  exact h s hs (c * a) (mul_pos hc ha) _ hm' hr

/-! ### Stability in the `G`-curve direction

The steering survives small changes of the direction `g` (as when `g = AGX(σ g₀ + v)` with a
small shift `v` chosen later), provided the base direction `g₀` also avoids each `V i` itself
(`eventually_steer_stable`). -/

/-- One subspace `V ∌ g₀`, with `B u ∉ V ⊔ ℝ g₀`: near `(g₀, u)`, no positive combination
`s • g + c • B m` lies in `V`. -/
theorem eventually_not_mem_of_pos {k : ℕ} (B : (Fin k → ℝ) →ₗ[ℝ] E) {V : Submodule ℝ E}
    {g₀ : E} {u : Fin k → ℝ} (hg : g₀ ∉ V) (hu : u ∉ (V ⊔ Submodule.span ℝ {g₀}).comap B) :
    ∀ᶠ p : E × (Fin k → ℝ) in 𝓝 (g₀, u), ∀ s c : ℝ, 0 < s → 0 < c → s • p.1 + c • B p.2 ∉ V := by
  have hBc : Continuous B := LinearMap.continuous_of_finiteDimensional B
  have hVc : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  -- the convex combinations, uniformly in `a ∈ [0, 1]`
  have hev : ∀ᶠ p : E × (Fin k → ℝ) in 𝓝 (g₀, u), ∀ a ∈ Icc (0 : ℝ) 1,
      a • p.1 + (1 - a) • B p.2 ∉ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
    have hF : Continuous fun z : (E × (Fin k → ℝ)) × ℝ => z.2 • z.1.1 + (1 - z.2) • B z.1.2 := by
      fun_prop
    have h0 : a • g₀ + (1 - a) • B u ∉ V := by
      intro hmem
      rcases eq_or_lt_of_le ha.2 with rfl | hlt
      · exact hg (by simpa using hmem)
      · refine hu ?_
        change B u ∈ V ⊔ Submodule.span ℝ {g₀}
        have h1 : (1 - a) ≠ 0 := by linarith
        have : B u = (1 - a)⁻¹ • ((a • g₀ + (1 - a) • B u) - a • g₀) := by
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h1, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hmem)
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    exact hF.continuousAt.eventually (hVc.isOpen_compl.mem_nhds h0)
  filter_upwards [hev] with p hp s c hs hc hmem
  have hsc : 0 < s + c := add_pos hs hc
  refine hp (s / (s + c)) ⟨div_nonneg hs.le hsc.le, (div_le_one hsc).2 (by linarith)⟩ ?_
  have h1 : 1 - s / (s + c) = c / (s + c) := by field_simp; ring
  rw [h1, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add]
  exact Submodule.smul_mem _ _ hmem

/-- **The steering lemma, stable in the direction.** As `eventually_steer`, with base direction
`g₀`, which must also avoid each `dir (P i) ⊓ L` (for `P i ∋ X` with `(dir (P i) ⊓ L) ⊔ R = L`).
Then for a generic `m₀` there are `η, δ, r > 0` such that the conclusion holds for every direction
`g ∈ L` with `‖g - g₀‖ < δ`. -/
theorem eventually_steer_stable {k : ℕ} {L : Submodule ℝ E} (B : (Fin k → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hBL : LinearMap.range B ≤ L) {n : ℕ}
    (P : Fin n → AffineSubspace ℝ E)
    (hP : ∀ i, (finrank ℝ (P i).direction : ℤ) ≤ (finrank ℝ L : ℤ) - 2) (X : E) {g₀ : E}
    (hg : ∀ i, X ∈ P i → ((P i).direction ⊓ L) ⊔ LinearMap.range B ≠ L →
      g₀ ∉ ((P i).direction ⊓ L) ⊔ LinearMap.range B)
    (hg' : ∀ i, X ∈ P i → ((P i).direction ⊓ L) ⊔ LinearMap.range B = L →
      g₀ ∉ (P i).direction ⊓ L) :
    ∀ᶠ m₀ in genericFilter (Fin k → ℝ), ∃ η > 0, ∃ δ > 0, ∃ r > 0, ∀ g ∈ L, dist g g₀ < δ →
      ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m m₀ < η →
        ‖s • g + c • B m‖ < r → ∀ i, X + (s • g + c • B m) ∉ P i := by
  classical
  set V : Fin n → Submodule ℝ E := fun i => (P i).direction ⊓ L with hVdef
  set W : Fin n → Submodule ℝ (Fin k → ℝ) := fun i => (V i ⊔ Submodule.span ℝ {g₀}).comap B
  set I0 : Fin n → Prop := fun i => X ∈ P i ∧ V i ⊔ LinearMap.range B = L
  have hgen : ∀ᶠ m in genericFilter (Fin k → ℝ), ∀ i, I0 i → m ∉ W i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : I0 i
    · have hlt := finrank_comap_sup_span_lt B hB
        (le_trans (by exact_mod_cast Submodule.finrank_mono inf_le_left) (hP i)) hi.2 g₀
      have hne : (W i).toAffineSubspace.direction ≠ ⊤ := by
        rw [Submodule.toAffineSubspace_direction]
        intro htop
        change finrank ℝ (W i) < k at hlt
        rw [htop, finrank_top, Module.finrank_fin_fun] at hlt
        exact lt_irrefl _ hlt
      filter_upwards [eventually_genericFilter_not_mem _ hne] with m hm _ hmW
      exact hm ((Submodule.mem_toAffineSubspace).2 hmW)
    · exact Filter.Eventually.of_forall fun _ h => absurd h hi
  filter_upwards [hgen] with m₀ hm₀
  -- near `(g₀, m₀)`: the case `V ⊔ R = L` by `eventually_not_mem_of_pos`, the other case since
  -- `(V ⊔ R)ᶜ` is open
  have hnear : ∀ᶠ p : E × (Fin k → ℝ) in 𝓝 (g₀, m₀), ∀ i, X ∈ P i →
      ∀ s c : ℝ, 0 < s → 0 < c → s • p.1 + c • B p.2 ∉ V i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hXi : X ∈ P i
    · by_cases hsup : V i ⊔ LinearMap.range B = L
      · exact (eventually_not_mem_of_pos B (hg' i hXi hsup) (hm₀ i ⟨hXi, hsup⟩)).mono
          fun p hp _ => hp
      · have hopen : ∀ᶠ p : E × (Fin k → ℝ) in 𝓝 (g₀, m₀), p.1 ∉ V i ⊔ LinearMap.range B :=
          continuous_fst.continuousAt.eventually
            ((V i ⊔ LinearMap.range B).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds
              (hg i hXi hsup))
        filter_upwards [hopen] with p hp _ s c hs _ hmem
        refine hp ?_
        have : p.1 = s⁻¹ • ((s • p.1 + c • B p.2) - c • B p.2) := by
          rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hmem)
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right (LinearMap.mem_range_self B _))))
    · exact Filter.Eventually.of_forall fun _ h => absurd h hXi
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hnear
  have hfar : ∀ᶠ y in 𝓝 X, ∀ i, X ∉ P i → y ∉ P i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : X ∈ P i
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · exact Filter.eventually_of_mem
        ((P i).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hi) fun y hy _ => hy
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hfar
  refine ⟨ε, hε, ε, hε, r, hr, fun g hgL hgd s hs c hc m hm hv i hmem => ?_⟩
  by_cases hXi : X ∈ P i
  · have hvdir : s • g + c • B m ∈ (P i).direction := by
      have := AffineSubspace.vsub_mem_direction hmem hXi
      simpa using this
    have hvL : s • g + c • B m ∈ L :=
      L.add_mem (L.smul_mem s hgL) (L.smul_mem c (hBL (LinearMap.mem_range_self B m)))
    have hd : dist (g, m) (g₀, m₀) < ε := by
      rw [Prod.dist_eq]; exact max_lt hgd hm
    exact hε' hd i hXi s c hs hc (Submodule.mem_inf.2 ⟨hvdir, hvL⟩)
  · exact hr' (by simpa [dist_eq_norm] using hv) i hXi hmem

/-- **The stable steering lemma for a `DimLE` set.** For a generic `v₀` (base direction `A v₀`) and
a generic `m₀`, there are `η, δ, r > 0` such that for every direction `g ∈ L` within `δ` of `A v₀`,
the U-turn points `X + (s • g + c • B m)` (`s, c > 0`, `‖m − m₀‖ < η`, size `< r`) miss `S`. -/
theorem _root_.AdmissiblePrescribable.DimLE.eventually_steer_stable {k q : ℕ}
    {L : Submodule ℝ E} {S : Set E} (hS : DimLE S ((finrank ℝ L : ℤ) - 2))
    (B : (Fin k → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B) (hBL : LinearMap.range B ≤ L) (X : E)
    (A : (Fin q → ℝ) →ₗ[ℝ] E) (hA : LinearMap.range A = L) :
    ∀ᶠ v₀ in genericFilter (Fin q → ℝ), ∀ᶠ m₀ in genericFilter (Fin k → ℝ), ∃ η > 0, ∃ δ > 0,
      ∃ r > 0, ∀ g ∈ L, dist g (A v₀) < δ → ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c →
        ∀ m : Fin k → ℝ, dist m m₀ < η → ‖s • g + c • B m‖ < r → X + (s • g + c • B m) ∉ S := by
  classical
  obtain ⟨n, P, hSP, hP⟩ := hS
  set V : Fin n → Submodule ℝ E := fun i => (P i).direction ⊓ L
  set U : Fin n → Submodule ℝ E := fun i => V i ⊔ LinearMap.range B
  -- a proper subspace of `L` pulls back to a proper subspace of `ℝ^q`
  have hproper : ∀ T : Submodule ℝ E, T ≤ L → T ≠ L →
      ∀ᶠ v in genericFilter (Fin q → ℝ), A v ∉ T := by
    intro T hTL hT
    have hne : (T.comap A).toAffineSubspace.direction ≠ ⊤ := by
      rw [Submodule.toAffineSubspace_direction]
      intro htop
      refine hT (le_antisymm hTL ?_)
      rw [← hA]
      rintro _ ⟨w, rfl⟩
      have hw : w ∈ T.comap A := htop ▸ Submodule.mem_top
      exact hw
    filter_upwards [eventually_genericFilter_not_mem _ hne] with v hv hAv
    exact hv ((Submodule.mem_toAffineSubspace).2 hAv)
  have hgen1 : ∀ᶠ v in genericFilter (Fin q → ℝ), ∀ i, X ∈ P i → U i ≠ L → A v ∉ U i := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : X ∈ P i ∧ U i ≠ L
    · exact (hproper (U i) (sup_le inf_le_right hBL) hi.2).mono fun v hv _ _ => hv
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hi
  have hgen2 : ∀ᶠ v in genericFilter (Fin q → ℝ), ∀ i, X ∈ P i → U i = L → A v ∉ V i := by
    refine Filter.eventually_all.2 fun i => ?_
    have hVL : V i ≠ L := by
      intro h
      have h1 := hP i
      have h2 : finrank ℝ L ≤ finrank ℝ (P i).direction := by
        rw [← h]; exact Submodule.finrank_mono inf_le_left
      omega
    exact (hproper (V i) inf_le_right hVL).mono fun v hv _ _ => hv
  filter_upwards [hgen1, hgen2] with v hv1 hv2
  filter_upwards [Steer.eventually_steer_stable B hB hBL P hP X hv1 hv2] with m₀
    ⟨η, hη, δ, hδ, r, hr, h⟩
  refine ⟨η, hη, δ, hδ, r, hr, fun g hgL hgd s hs c hc m hm hsr hmem => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSP hmem)
  exact h g hgL hgd s hs c hc m hm hsr i hi

end Steer

end AdmissiblePrescribable
