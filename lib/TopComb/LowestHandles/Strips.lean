module

public import DifferentialGeometry.Topology.Cobordism.HCobordism
public import TopComb.LowestHandles.PairSequences

/-!
# Strips, substrips and their relative homology

Let `f` be a Morse function on the strip `f⁻¹[a, b]`. The file collects what is used about the
passage to a shorter strip `f⁻¹[a, d]`, and the homology of `f⁻¹[a, b]` relative to `f⁻¹[a, d]`.

* `TopComb.LowestHandles.exists_gradientLike`: a gradient-like field with a uniform small scale;
* `TopComb.LowestHandles.exists_scale`: a scale that separates finitely many critical values from
  given regular levels;
* `TopComb.LowestHandles.leftDisc_spec`, `leftDiscMap_eq_leftSphereMap`: the descending disc of a
  critical point and its boundary;
* `TopComb.LowestHandles.isZero_relativeHomologyPair`: `H_j(f⁻¹[a, b], f⁻¹[a, d]) = 0` if no
  critical point above `d` has index `j`;
* `TopComb.LowestHandles.exists_basis_of_single`: the relative group of a strip with one critical
  point, of index `μ`, is infinite cyclic in degree `μ`;
* `TopComb.LowestHandles.morseStrip_extend`: a modification of a shorter strip is a modification of
  the strip.
-/

@[expose] public section

noncomputable section

open Set Filter CategoryTheory Limits DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Homology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.Morse.Handle.Middle.Homology

open scoped Manifold ContDiff

namespace TopComb.LowestHandles

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M]
  {f g : M → ℝ} {a b d : ℝ}

/-- **Extension of a modification**: a modification of a shorter strip `f⁻¹[a, d]` is a modification
of the strip `f⁻¹[a, b]`, with the same critical points and the same indices. -/
theorem morseStrip_extend (hf : MorseStrip I f a b) (hd : d ∈ Ioo a b)
    (hreg : ∀ x, f x = d → ¬ IsCriticalPointAt I f x) (hmod : ModifiedWithin f a d g)
    (hg : MorseStrip I g a d) (hsame : sameCritIn I f g a d) :
    ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b := by
  have hreg' : ∀ x, f x = a ∨ f x = d → ¬ IsCriticalPointAt I f x := by
    rintro x (h | h)
    · exact hf.regular x (Or.inl h)
    · exact hreg x h
  obtain ⟨h1, h2⟩ := hmod.morseStrip_of_substrip hf le_rfl hd.2.le hreg' hg
  refine ⟨hmod.mono le_rfl hd.2.le, h1, fun x hx => ?_, fun x hx hc => ?_⟩
  · by_cases h : f x ∈ Ioo a d
    · exact hsame.1 x h
    · exact (h2 x h).2.1
  · by_cases h : f x ∈ Ioo a d
    · exact hsame.2 x h hc
    · exact ((h2 x h).2.2 hc).2

omit [IsManifold I ∞ M] in
/-- The critical points of the modified function are those of the function. -/
theorem crit_iff_of_modified (hmod : ModifiedWithin f a b g) (hsame : sameCritIn I f g a b)
    (x : M) :
    (g x ∈ Ioo a b ∧ IsCriticalPointAt I g x) ↔ (f x ∈ Ioo a b ∧ IsCriticalPointAt I f x) := by
  have h : g x ∈ Ioo a b ↔ f x ∈ Ioo a b := Set.ext_iff.1 hmod.preimage_Ioo x
  rw [h]
  exact and_congr_right fun hx => hsame.1 x hx

/-- **The critical set of a tame strip is finite.** -/
theorem exists_crit [I.Boundaryless] (hf : MorseStrip I f a b) :
    ∃ crit : Finset M, ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ IsCriticalPointAt I f x := by
  have hfin : {x | f x ∈ Ioo a b ∧ IsCriticalPointAt I f x}.Finite :=
    (hf.finite_critical).subset fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  exact ⟨hfin.toFinset, fun x => by simp⟩

/-- **A small scale**: finitely many numbers `v x`, each different from the levels in `L`, have a
common positive distance from these levels. -/
theorem exists_scale {ι : Type*} (s : Finset ι) (v : ι → ℝ) (t : ℝ) (h : ∀ x ∈ s, v x ≠ t) :
    ∃ δ > 0, ∀ x ∈ s, δ ≤ |v x - t| :=
  Finset.exists_pos_forall_le_of_pos s (fun x => |v x - t|)
    fun x hx => abs_pos.2 (sub_ne_zero.2 (h x hx))

variable [T2Space M] [I.Boundaryless]

/-- **Gradient-like fields with a small scale**: there is a gradient-like field whose charts are
adapted to a scale `ε` below a given bound. -/
theorem exists_gradientLike [SigmaCompactSpace M] (hf : MorseStrip I f a b) {crit : Finset M}
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ IsCriticalPointAt I f x) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D : GradientLikeStrip I f a b crit, ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧
      ∀ x hx, (D.chart x hx).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm x hx ^ 2 := by
  obtain ⟨D, -, -, -⟩ := exists_gradientLikeStrip hf le_rfl le_rfl hf.regular crit hcrit one_pos
  obtain ⟨m, hm, hmle⟩ := Finset.exists_pos_forall_le_of_pos crit.attach
    (fun p => D.rm p.1 p.2 ^ 2) fun p _ => pow_pos (D.rm_pos p.1 p.2) 2
  have hε : 0 < min ε₀ (m / 16) := lt_min hε₀ (by linarith)
  obtain ⟨D', -, -, h, -⟩ := GradientLikeStrip.exists_shrink_field hf.smooth D hε
    (ρ := 8 * min ε₀ (m / 16) + 1) (by linarith) (by nlinarith)
  refine ⟨D', _, hε, min_le_left _ _, fun x hx => ⟨(h x hx).1, ?_⟩⟩
  rw [(h x hx).2]
  rcases min_choice (8 * min ε₀ (m / 16) + 1) (D.rm x hx) with h' | h' <;> rw [h']
  · nlinarith
  · have h1 := hmle ⟨x, hx⟩ (Finset.mem_attach _ _)
    have h2 := min_le_right ε₀ (m / 16)
    linarith

omit [T2Space M] [I.Boundaryless] in
/-- The points close to a critical point have values close to the critical value. -/
theorem abs_sub_lt_of_mem_smallBall {crit : Finset M} (D : GradientLikeStrip I f a b crit) {ε : ℝ}
    (hεr : ∀ x hx, (D.chart x hx).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm x hx ^ 2) {w : M} (hw : w ∈ crit)
    {y : M} (hy : y ∈ D.smallBall w hw) : |f y - f w| < ε := by
  have h1 := GradientLikeStrip.abs_f_sub_lt_of_mem_smallBall (D := D) hw hy
  linarith [(hεr w hw).1]

/-- **A strip above a level with one critical value.** For a level `t` below the only critical
value `τ` in `[t, b]` there are a gradient-like field and a scale for which all conditions of the
computation of the homology of `f⁻¹[a, b]` relative to `f⁻¹[a, t]` hold. -/
theorem exists_slab [SigmaCompactSpace M] (hf : MorseStrip I f a b) {crit : Finset M}
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ IsCriticalPointAt I f x) {t τ : ℝ}
    (htτ : t < τ) (hτb : τ < b) (hone : ∀ x ∈ crit, f x < t ∨ f x = τ) :
    ∃ D : GradientLikeStrip I f a b crit, ∃ ε, 0 < ε ∧
      (∀ x hx, (D.chart x hx).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm x hx ^ 2) ∧
      t < τ - ε ∧ τ + ε < b ∧
      ∀ y, f y ∈ Icc t (τ - ε) ∪ Icc (τ + ε) b → ∀ w hw, y ∉ D.smallBall w hw := by
  obtain ⟨δ, hδ, hδle⟩ := exists_scale crit f t fun x hx h => by
    rcases hone x hx with h' | h' <;> linarith
  obtain ⟨D, ε, hε, hεle, hεr⟩ := exists_gradientLike hf hcrit
    (ε₀ := min δ (min ((τ - t) / 2) ((b - τ) / 2)))
    (lt_min hδ (lt_min (by linarith) (by linarith)))
  have h1 : ε ≤ δ := hεle.trans (min_le_left _ _)
  have h2 : ε ≤ (τ - t) / 2 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ε ≤ (b - τ) / 2 := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨D, ε, hε, hεr, by linarith, by linarith, fun y hy w hw hmem => ?_⟩
  have h4 := abs_lt.1 (abs_sub_lt_of_mem_smallBall D hεr hw hmem)
  rcases hone w hw with h | h
  · have h5 := hδle w hw
    rw [abs_of_neg (by linarith)] at h5
    rcases hy with hy | hy <;> linarith [hy.1]
  · rcases hy with hy | hy
    · linarith [hy.2]
    · linarith [hy.1]

section Discs

variable {crit : Finset M}

/-- **The boundary of the descending disc** is the attaching sphere. -/
theorem leftDiscMap_eq_leftSphereMap (D : GradientLikeStrip I f a b crit) (q : M) {μ : ℕ} (ε t : ℝ)
    (y : EuclideanSpace ℝ (Fin μ)) (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin μ)) 1) :
    D.leftDiscMap q μ ε t y = D.leftSphereMap q μ ε t y := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  unfold GradientLikeStrip.leftDiscMap GradientLikeStrip.leftSphereMap
  split_ifs with h h'
  · rw [hy1] at h'
    norm_num at h'
  · rw [hy1]
    congr 1
    ring
  · rfl

/-- **The descending disc** of a critical point `q` at the only critical level `τ` between `t` and
`t'` is a continuous disc in `f⁻¹[a, t']` with its boundary in `f⁻¹[a, t]`. -/
theorem leftDisc_spec (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {ε : ℝ} (hε : 0 < ε)
    (hεr : ∀ x hx, (D.chart x hx).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm x hx ^ 2) {t τ t' : ℝ}
    (ht : a ≤ t) (htτ : t < τ - ε) (hτt' : τ + ε < t') (ht' : t' ≤ b)
    (hslab : ∀ x ∈ crit, f x ∈ Icc t t' → f x = τ)
    (hU : ∀ y, f y ∈ Icc t (τ - ε) ∪ Icc (τ + ε) t' → ∀ w hw, y ∉ D.smallBall w hw) {μ : ℕ}
    (hμ : ∀ x (hx : x ∈ crit), f x = τ → (D.chart x hx).k = μ) (hμ1 : 2 ≤ μ) {q : M}
    (hq : q ∈ crit) (hqτ : f q = τ) :
    ContinuousOn (D.leftDiscMap q μ ε t) (Metric.closedBall 0 1) ∧
      MapsTo (D.leftDiscMap q μ ε t) (Metric.closedBall 0 1) (f ⁻¹' Icc a t') ∧
      MapsTo (D.leftDiscMap q μ ε t) (Metric.sphere 0 1) (f ⁻¹' Icc a t) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
  obtain ⟨gD, hgD, -⟩ := exists_disc_generator k (by omega)
  by_contra hcon
  have hzero : discClass (f ⁻¹' Icc a t') (f ⁻¹' Icc a t) (D.leftDiscMap q (k + 1) ε t) gD = 0 := by
    unfold discClass
    exact dite_eq_right hcon
  have hqf : q ∈ crit.filter fun x => f x = τ := Finset.mem_filter.2 ⟨hq, hqτ⟩
  have h1 := (D.slab_discClass_basis hf hε hεr ht htτ hτt' ht' hslab hU hμ (by omega) gD hgD).2
    (fun x => if x = q then 1 else 0) (by
      rw [Finset.sum_eq_single_of_mem q hqf fun x _ hxq => by simp [hxq]]
      simp [hzero]) q hqf
  simp at h1

end Discs

omit [T2Space M] [I.Boundaryless] in
/-- **Rescaling is transitive.** -/
theorem isRescaleOf_trans {f₁ f₂ f₃ : M → ℝ} {crit : Finset M}
    {D₁ : GradientLikeStrip I f₁ a b crit} {D₂ : GradientLikeStrip I f₂ a b crit}
    {D₃ : GradientLikeStrip I f₃ a b crit} (h₁ : D₂.isRescaleOf D₁) (h₂ : D₃.isRescaleOf D₂) :
    D₃.isRescaleOf D₁ := by
  obtain ⟨φ₁, hφ₁c, ⟨m₁, M₁, hm₁, hφ₁b⟩, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂c, ⟨m₂, M₂, hm₂, hφ₂b⟩, hφ₂⟩ := h₂
  refine ⟨fun x => φ₂ x * φ₁ x, hφ₂c.mul hφ₁c, ⟨m₂ * m₁, M₂ * M₁, mul_pos hm₂ hm₁,
    fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := hφ₁b x
    obtain ⟨h3, h4⟩ := hφ₂b x
    exact ⟨mul_le_mul h3 h1 hm₁.le (hm₂.le.trans h3),
      mul_le_mul h4 h2 (hm₁.le.trans h1) ((hm₂.le.trans h3).trans h4)⟩
  · rw [hφ₁ x, hφ₂ x, smul_smul, mul_comm]

variable [SigmaCompactSpace M]

/-- The vanishing over a part of the strip with at most one critical value. -/
theorem isZero_relativeHomologyPair_slab (hf : MorseStrip I f a b) {crit : Finset M}
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ IsCriticalPointAt I f x) {t τ : ℝ} (hat : a ≤ t)
    (htτ : t < τ) (hτb : τ < b) (hone : ∀ x ∈ crit, f x < t ∨ f x = τ) (j : ℕ)
    (hidx : ∀ x ∈ crit, f x = τ → 1 ≤ morseIndex I f x ∧ morseIndex I f x ≠ j) :
    IsZero (relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' Icc a t) j) := by
  obtain ⟨D, ε, hε, hεr, h1, h2, h3⟩ := exists_slab hf hcrit htτ hτb hone
  refine GradientLikeStrip.slab_hpair_vanishes hf.smooth D hε hεr hat h1 h2 le_rfl
    (fun x hx hx' => ?_) h3 (fun x hx h => ?_) j fun x hx h => ?_
  · rcases hone x hx with h | h
    · exact absurd h (not_lt.2 hx'.1)
    · exact h
  · rw [← (D.chart x hx).hkidx]
    exact (hidx x hx h).1
  · rw [← (D.chart x hx).hkidx]
    exact (hidx x hx h).2

/-- **Vanishing above a level**: if the critical points above the regular level `d` have positive
indices different from `j`, then `H_j(f⁻¹[a, b], f⁻¹[a, d]) = 0`. -/
theorem isZero_relativeHomologyPair (hf : MorseStrip I f a b) (had : a ≤ d) (hdb : d < b)
    (hreg : ∀ x, f x = d → ¬ IsCriticalPointAt I f x) (j : ℕ)
    (hidx : ∀ x, f x ∈ Ioo d b → IsCriticalPointAt I f x →
      1 ≤ morseIndex I f x ∧ morseIndex I f x ≠ j) :
    IsZero (relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' Icc a d) j) := by
  classical
  obtain ⟨crit₀, hcrit₀⟩ := exists_crit hf
  suffices key : ∀ N : ℕ, ∀ s, d < s → s ≤ b → (∀ x, f x = s → ¬ IsCriticalPointAt I f x) →
      ((crit₀.image f).filter fun v => v ∈ Ioo d s).card = N →
      IsZero (relativeHomologyPair (f ⁻¹' Icc a s) (f ⁻¹' Icc a d) j) from
    key _ b hdb le_rfl (fun x h => hf.regular x (Or.inr h)) rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro s hds hsb hregs hN
  have has : a < s := had.trans_lt hds
  have hfs : MorseStrip I f a s := hf.substrip le_rfl has hsb fun x hx => by
    rcases hx with h | h
    · exact hf.regular x (Or.inl h)
    · exact hregs x h
  obtain ⟨crit, hcrit⟩ := exists_crit hfs
  have hcc : ∀ x ∈ crit, d < f x → f x ∈ (crit₀.image f).filter fun v => v ∈ Ioo d s := by
    intro x hx hdx
    obtain ⟨h1, h2⟩ := (hcrit x).1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f
      ((hcrit₀ x).2 ⟨⟨h1.1, h1.2.trans_le hsb⟩, h2⟩), hdx, h1.2⟩
  by_cases hne : (crit.filter fun x => d < f x).Nonempty
  · -- `x₀` is a highest critical point.
    obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image _ f hne
    obtain ⟨hx₀c, hdx₀⟩ := Finset.mem_filter.1 hx₀
    have hx₀s : f x₀ < s := ((hcrit x₀).1 hx₀c).1.2
    obtain ⟨m, hm1, hm2⟩ : ∃ m, max d ((insert d ((crit.image f).filter fun v => v < f x₀)).max'
        (Finset.insert_nonempty _ _)) < m ∧ m < f x₀ := by
      refine exists_between (max_lt hdx₀ ((Finset.max'_lt_iff _ _).2 fun y hy => ?_))
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hdx₀
      · exact (Finset.mem_filter.1 hy).2
    have hdm : d < m := (le_max_left _ _).trans_lt hm1
    have hone : ∀ x ∈ crit, f x < m ∨ f x = f x₀ := by
      intro x hx
      rcases lt_or_ge (f x) (f x₀) with h | h
      · refine Or.inl (lt_of_le_of_lt (le_trans (Finset.le_max' _ _ ?_) (le_max_right _ _)) hm1)
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f hx, h⟩)
      · refine Or.inr (le_antisymm (hmax x (Finset.mem_filter.2 ⟨hx, hdx₀.trans_le h⟩)) h)
    have hregm : ∀ x, f x = m → ¬ IsCriticalPointAt I f x := by
      intro x hx hc
      have hxc : x ∈ crit := (hcrit x).2 ⟨by rw [hx]; exact ⟨had.trans_lt hdm, hm2.trans hx₀s⟩, hc⟩
      rcases hone x hxc with h | h <;> linarith
    have hlow : IsZero (relativeHomologyPair (f ⁻¹' Icc a m) (f ⁻¹' Icc a d) j) := by
      refine ih _ ?_ m hdm (hm2.trans hx₀s |>.le.trans hsb) hregm rfl
      rw [← hN]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun v hv => ?_, fun h => ?_⟩)
      · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨h1, h2, h3.trans (hm2.trans hx₀s)⟩
      · have h1 := hcc x₀ hx₀c hdx₀
        rw [← h] at h1
        exact absurd (Finset.mem_filter.1 h1).2.2 (not_lt.2 hm2.le)
    have htop : IsZero (relativeHomologyPair (f ⁻¹' Icc a s) (f ⁻¹' Icc a m) j) :=
      isZero_relativeHomologyPair_slab hfs hcrit (had.trans hdm.le) hm2 hx₀s hone j
        fun x hx h => hidx x ⟨h ▸ hdx₀, h ▸ hx₀s.trans_le hsb⟩ ((hcrit x).1 hx).2
    rw [ModuleCat.isZero_iff_subsingleton] at hlow htop ⊢
    have h0 : ∀ z : relativeHomologyPair (f ⁻¹' Icc a s) (f ⁻¹' Icc a d) j, z = 0 := by
      intro z
      obtain ⟨y, hy⟩ := triple_exact_mid (preimage_mono (Icc_subset_Icc_right hdm.le))
        (preimage_mono (Icc_subset_Icc_right (hm2.trans hx₀s).le)) j z (Subsingleton.elim _ _)
      rw [← hy, Subsingleton.elim y 0, map_zero]
    exact ⟨fun x y => by rw [h0 x, h0 y]⟩
  · -- There is no critical point above `d`.
    have hno : ∀ x ∈ crit, f x < d := by
      intro x hx
      rcases lt_trichotomy (f x) d with h | h | h
      · exact h
      · exact absurd ((hcrit x).1 hx).2 (hreg x h)
      · exact absurd ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩ hne
    refine isZero_relativeHomologyPair_slab hfs hcrit (τ := (d + s) / 2) had (by linarith)
      (by linarith) (fun x hx => Or.inl (hno x hx)) j fun x hx h => ?_
    linarith [hno x hx]

/-- **The homology of a single handle**: if the strip has exactly one critical point `q`, of index
`μ ≥ 1`, then the homology of `f⁻¹[a, b]` relative to `f⁻¹(a)` is infinite cyclic in degree `μ`. -/
theorem exists_basis_of_single (hf : MorseStrip I f a b) {q : M}
    (hq : ∀ x, f x ∈ Ioo a b ∧ IsCriticalPointAt I f x ↔ x = q) {μ : ℕ}
    (hμ : morseIndex I f q = μ) (hμ1 : 2 ≤ μ) :
    ∃ e : relativeHomologyPair (f ⁻¹' Icc a b) (f ⁻¹' {a}) μ,
      (∀ y, ∃ m : ℤ, y = m • e) ∧ ∀ m : ℤ, m • e = 0 → m = 0 := by
  classical
  have hcrit : ∀ x, x ∈ ({q} : Finset M) ↔ f x ∈ Ioo a b ∧ IsCriticalPointAt I f x := fun x => by
    rw [Finset.mem_singleton, hq x]
  have hqI := ((hq q).2 rfl).1
  obtain ⟨D, ε, hε, hεr, h1, h2, h3⟩ := exists_slab hf hcrit hqI.1 hqI.2
    fun x hx => Or.inr (by rw [Finset.mem_singleton.1 hx])
  obtain ⟨k, rfl⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
  obtain ⟨gD, hgD, -⟩ := exists_disc_generator k (by omega)
  have hb := GradientLikeStrip.slab_discClass_basis hf.smooth D hε hεr le_rfl h1 h2 le_rfl
    (fun x hx _ => by rw [Finset.mem_singleton.1 hx]) h3 (μ := k + 1)
    (fun x hx _ => by
      rw [← (D.chart x hx).hkidx, Finset.mem_singleton.1 hx]; exact hμ) (by omega) gD hgD
  have hfil : ({q} : Finset M).filter (fun x => f x = f q) = {q} :=
    Finset.filter_true_of_mem fun x hx => by rw [Finset.mem_singleton.1 hx]
  rw [Set.Icc_self, hfil] at hb
  simp only [Finset.sum_singleton] at hb
  exact ⟨_, fun y => (hb.1 y).elim fun v hv => ⟨v q, hv⟩,
    fun m hm => hb.2 (fun _ => m) hm q (Finset.mem_singleton_self q)⟩

end TopComb.LowestHandles
