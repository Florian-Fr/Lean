module

public import TopComb.Manifold.StrongWhitney.KinkGlue
public import TopComb.Manifold.StrongWhitney.Projection
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Configuration

@[expose] public section

/-!
# Whitney pairs

`exists_isWhitneyPaired`: a compact connected smooth manifold `M` of dimension `p ≥ 3` has a
self-transverse immersion into `ℝ^{2p}` whose double points are paired for the Whitney trick
(`IsWhitneyPaired`), all in one chart.

The route:
* a self-transverse immersion `f₀` (`exists_isSelfTransverseImmersion`); its `n` double points are
  `(x i, y i)` and their swaps (`exists_enum_doublePoints`);
* a diffeomorphism `Ψ` (TauCeti's homogeneity of configurations in a connected manifold of
  dimension at least two) carries the `2n` points `x i`, `y i` to points of a moment curve
  `γ t = c + ε (t, t², t³, 0, …)` in a chart ball; `f₀ ∘ Ψ⁻¹` is again a self-transverse immersion
  (`IsSelfTransverseImmersion.comp_diffeomorph_symm`);
* for each old double point, a kink (`exists_kink`) adds a new double point at two further points
  of the moment curve, with the opposite chart sign;
* the Whitney arcs are chords of the moment curve: chords with four distinct endpoints are
  disjoint, and no chord passes through a third point of the curve (`disjoint_segment_moment`,
  `moment_not_mem_segment`).
-/

noncomputable section

open Set Function Metric Module Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-! ### The moment curve -/

section Moment

variable {p : ℕ} (hp : 3 ≤ p)

/-- The first three unit vectors of `ℝ^p`. -/
def unitVec (k : Fin 3) : E p := EuclideanSpace.single (Fin.castLE hp k) 1

/-- The moment curve `t ↦ c + ε (t e₀ + t² e₁ + t³ e₂)`. -/
def moment (c : E p) (ε t : ℝ) : E p :=
  c + ε • (t • unitVec hp 0 + t ^ 2 • unitVec hp 1 + t ^ 3 • unitVec hp 2)

theorem inner_unitVec (j k : Fin 3) :
    ⟪unitVec hp j, unitVec hp k⟫ = if j = k then 1 else 0 := by
  have := orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p))
    (Fin.castLE hp j) (Fin.castLE hp k)
  simp only [(Fin.castLE_injective hp).eq_iff] at this
  exact this

theorem inner_moment (c : E p) (ε t : ℝ) (k : Fin 3) :
    ⟪unitVec hp k, moment hp c ε t⟫ = ⟪unitVec hp k, c⟫ + ε * t ^ (k.val + 1) := by
  simp only [moment, inner_add_right, inner_smul_right, inner_unitVec]
  fin_cases k <;> simp

variable {hp}

theorem moment_injective {c : E p} {ε : ℝ} (hε : ε ≠ 0) : Injective (moment hp c ε) := by
  intro t t' h
  have := congrArg (fun x => ⟪unitVec hp 0, x⟫) h
  simp only [inner_moment] at this
  simpa [hε] using this

/-- The coordinate equations of an affine relation between points of the moment curve. -/
theorem moment_coord {c : E p} {ε : ℝ} (hε : ε ≠ 0) {α β α' β' t₁ t₂ t₃ t₄ : ℝ}
    (hs : α + β = α' + β')
    (h : α • moment hp c ε t₁ + β • moment hp c ε t₂ = α' • moment hp c ε t₃ +
      β' • moment hp c ε t₄) (k : Fin 3) :
    α * t₁ ^ (k.val + 1) + β * t₂ ^ (k.val + 1) =
      α' * t₃ ^ (k.val + 1) + β' * t₄ ^ (k.val + 1) := by
  have := congrArg (fun x => ⟪unitVec hp k, x⟫) h
  simp only [inner_add_right, inner_smul_right, inner_moment] at this
  have h2 : ε * (α * t₁ ^ (k.val + 1) + β * t₂ ^ (k.val + 1)) =
      ε * (α' * t₃ ^ (k.val + 1) + β' * t₄ ^ (k.val + 1)) := by
    linear_combination this - ⟪unitVec hp k, c⟫ * hs
  exact mul_left_cancel₀ hε h2

/-- **Chords of the moment curve with four distinct endpoints are disjoint.** -/
theorem disjoint_segment_moment {c : E p} {ε : ℝ} (hε : ε ≠ 0) {t₁ t₂ t₃ t₄ : ℝ}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄) (h23 : t₂ ≠ t₃) (h24 : t₂ ≠ t₄) :
    Disjoint (segment ℝ (moment hp c ε t₁) (moment hp c ε t₂))
      (segment ℝ (moment hp c ε t₃) (moment hp c ε t₄)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨α, β, -, -, hαβ, rfl⟩ ⟨α', β', -, -, hαβ', h⟩
  have hs : α + β = α' + β' := by rw [hαβ, hαβ']
  have e1 := moment_coord hε hs h.symm 0
  have e2 := moment_coord hε hs h.symm 1
  have e3 := moment_coord hε hs h.symm 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at e1 e2 e3
  have hα : α * ((t₁ - t₂) * (t₁ - t₃) * (t₁ - t₄)) = 0 := by
    linear_combination e3 - (t₂ + t₃ + t₄) * e2 + (t₂ * t₃ + t₂ * t₄ + t₃ * t₄) * e1 -
      t₂ * t₃ * t₄ * hs
  have hβ : β * ((t₂ - t₁) * (t₂ - t₃) * (t₂ - t₄)) = 0 := by
    linear_combination e3 - (t₁ + t₃ + t₄) * e2 + (t₁ * t₃ + t₁ * t₄ + t₃ * t₄) * e1 -
      t₁ * t₃ * t₄ * hs
  have h1 : (t₁ - t₂) * (t₁ - t₃) * (t₁ - t₄) ≠ 0 := by
    simp [sub_ne_zero, h12, h13, h14]
  have h2 : (t₂ - t₁) * (t₂ - t₃) * (t₂ - t₄) ≠ 0 := by
    simp [sub_ne_zero, h12.symm, h23, h24]
  have hα0 : α = 0 := (mul_eq_zero.1 hα).resolve_right h1
  have hβ0 : β = 0 := (mul_eq_zero.1 hβ).resolve_right h2
  rw [hα0, hβ0] at hαβ
  norm_num at hαβ

/-- **No chord of the moment curve passes through a third point of it.** -/
theorem moment_not_mem_segment {c : E p} {ε : ℝ} (hε : ε ≠ 0) {t₁ t₂ t₃ : ℝ}
    (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    moment hp c ε t₃ ∉ segment ℝ (moment hp c ε t₁) (moment hp c ε t₂) := by
  rintro ⟨α, β, -, -, hαβ, h⟩
  have hs : α + β = (1 : ℝ) + 0 := by rw [hαβ]; ring
  have h' : α • moment hp c ε t₁ + β • moment hp c ε t₂ =
      (1 : ℝ) • moment hp c ε t₃ + (0 : ℝ) • moment hp c ε t₃ := by
    rw [h, one_smul, zero_smul, add_zero]
  have e1 := moment_coord hε hs h' 0
  have e2 := moment_coord hε hs h' 1
  simp only [Fin.val_zero, Fin.val_one, zero_add] at e1 e2
  have h3 : (t₃ - t₁) * (t₃ - t₂) = 0 := by
    linear_combination -(e2 - (t₁ + t₂) * e1 + t₁ * t₂ * hs)
  rcases mul_eq_zero.1 h3 with h | h
  · exact h13 (sub_eq_zero.1 h).symm
  · exact h23 (sub_eq_zero.1 h).symm

theorem norm_moment_sub_le {c : E p} {ε t : ℝ} (hε : 0 ≤ ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖moment hp c ε t - c‖ ≤ 3 * ε := by
  have hu : ∀ k, ‖unitVec hp k‖ = 1 := fun k => by simp [unitVec]
  rw [moment, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  have h1 : ‖t • unitVec hp 0 + t ^ 2 • unitVec hp 1 + t ^ 3 • unitVec hp 2‖ ≤ 3 := by
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, hu, hu, hu, Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    nlinarith [pow_le_one₀ ht0 ht1 (n := 2), pow_le_one₀ ht0 ht1 (n := 3)]
  nlinarith

end Moment

/-! ### Moving the double points -/

section Diffeo

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]

theorem bijective_mfderiv_diffeomorph_symm (Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E p), 𝓘(ℝ, E p)⟯ M) (x : M) :
    Bijective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ.symm x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ.symm x :=
    Ψ.symm.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ (Ψ.symm x) :=
    Ψ.contMDiff.mdifferentiableAt (by simp)
  have e1 : (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ (Ψ.symm x)).comp
      (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ.symm x) = ContinuousLinearMap.id ℝ _ := by
    rw [← mfderiv_comp x h2 h1]
    have : (Ψ ∘ Ψ.symm) = id := funext Ψ.apply_symm_apply
    rw [this, mfderiv_id]
  have hl : ∀ v, mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ (Ψ.symm x)
      (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ.symm x v) = v := fun v => DFunLike.congr_fun e1 v
  have hinj : Injective (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ.symm x) := fun v w h => by
    rw [← hl v, ← hl w, h]
  let D : E p →ₗ[ℝ] E p := (mfderiv 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ.symm x).toLinearMap
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D)).1 hinj⟩

/-- **Self-transverse immersions are invariant under diffeomorphisms of the source.** -/
theorem IsSelfTransverseImmersion.comp_diffeomorph_symm {f : M → E (2 * p)}
    (hf : IsSelfTransverseImmersion p f) (Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E p), 𝓘(ℝ, E p)⟯ M) :
    IsSelfTransverseImmersion p (f ∘ Ψ.symm) := by
  have hmf : ∀ x, MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f x :=
    fun x => hf.contMDiff.mdifferentiableAt (by simp)
  have hmΨ : ∀ x, MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E p) Ψ.symm x :=
    fun x => Ψ.symm.contMDiff.mdifferentiableAt (by simp)
  refine ⟨hf.contMDiff.comp Ψ.symm.contMDiff, fun x => ?_, ?_,
    fun x y hxy hfe v => ?_, fun x y z hxy hxz hyz h1 h2 => ?_⟩
  · rw [mfderiv_comp x (hmf _) (hmΨ x), ContinuousLinearMap.coe_comp]
    exact (hf.injective_mfderiv _).comp (bijective_mfderiv_diffeomorph_symm Ψ x).1
  · have : {q : M × M | q.1 ≠ q.2 ∧ (f ∘ Ψ.symm) q.1 = (f ∘ Ψ.symm) q.2} =
        Prod.map Ψ.symm Ψ.symm ⁻¹' {q | q.1 ≠ q.2 ∧ f q.1 = f q.2} := by
      ext ⟨x, y⟩
      simp
    rw [this]
    exact hf.finite_doublePoints.preimage (Ψ.symm.injective.prodMap Ψ.symm.injective).injOn
  · obtain ⟨a, b, hab⟩ := hf.transverse (Ψ.symm x) (Ψ.symm y) (Ψ.symm.injective.ne hxy) hfe v
    obtain ⟨a', ha'⟩ := (bijective_mfderiv_diffeomorph_symm Ψ x).2 a
    obtain ⟨b', hb'⟩ := (bijective_mfderiv_diffeomorph_symm Ψ y).2 b
    refine ⟨a', b', ?_⟩
    rw [mvfderiv_comp x (hmf _) (hmΨ x), mvfderiv_comp y (hmf _) (hmΨ y)]
    simp only [ContinuousLinearMap.comp_apply, ha', hb']
    exact hab
  · exact hf.no_triplePoints (Ψ.symm x) (Ψ.symm y) (Ψ.symm z) (Ψ.symm.injective.ne hxy)
      (Ψ.symm.injective.ne hxz) (Ψ.symm.injective.ne hyz) h1 h2

/-- **The double points, listed.** The double points of a self-transverse immersion are
`(x i, y i)` and `(y i, x i)` for `i < n`, with the `2n` points `x i`, `y i` distinct. -/
theorem exists_enum_doublePoints {f : M → E (2 * p)} (hf : IsSelfTransverseImmersion p f) :
    ∃ (n : ℕ) (x y : Fin n → M), Injective (Sum.elim x y) ∧
      doublePoints f = ⋃ i, {(x i, y i), (y i, x i)} := by
  classical
  set D := doublePoints f
  have hD : D.Finite := hf.finite_doublePoints
  set Z := (fun q : M × M => f q.1) '' D
  have hZ : Z.Finite := hD.image _
  have := hZ.to_subtype
  let e : Fin (Nat.card Z) ≃ Z := (Finite.equivFin Z).symm
  have hq : ∀ i, ∃ q ∈ D, f q.1 = e i := fun i => (e i).2
  choose q hqD hqf using hq
  set x : Fin (Nat.card Z) → M := fun i => (q i).1
  set y : Fin (Nat.card Z) → M := fun i => (q i).2
  have hfx : ∀ i, f (x i) = e i := hqf
  have hfy : ∀ i, f (y i) = e i := fun i => ((hqD i).2).symm.trans (hqf i)
  have hxy : ∀ i, x i ≠ y i := fun i => (hqD i).1
  have hfib : ∀ i u, f u = e i → u = x i ∨ u = y i := by
    intro i u hu
    by_contra h
    push Not at h
    exact hf.no_triplePoints (x i) (y i) u (hxy i) (Ne.symm h.1) (Ne.symm h.2)
      ((hfx i).trans (hfy i).symm) ((hfx i).trans hu.symm)
  have hidx : ∀ i j, (e i : E (2 * p)) = e j → i = j := fun i j h => e.injective (Subtype.ext h)
  refine ⟨Nat.card Z, x, y, ?_, ?_⟩
  · rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [hidx i j (by rw [← hfx, ← hfx, h])]
    · exact absurd (by rw [← hidx i j (by rw [← hfx, ← hfy, h])] at h; exact h) (hxy i)
    · exact absurd (by rw [← hidx i j (by rw [← hfy, ← hfx, h])] at h; exact h.symm) (hxy i)
    · rw [hidx i j (by rw [← hfy, ← hfy, h])]
  · ext ⟨u, v⟩
    simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hd
      obtain ⟨i, hi⟩ : ∃ i, (e i : E (2 * p)) = f u :=
        ⟨e.symm ⟨f u, ⟨(u, v), hd, rfl⟩⟩, by rw [Equiv.apply_symm_apply]⟩
      refine ⟨i, ?_⟩
      rcases hfib i u hi.symm with rfl | rfl <;>
        rcases hfib i v ((hd.2.symm).trans hi.symm) with h | h
      · exact absurd h.symm hd.1
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact absurd h.symm hd.1
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hqD i
      · exact swap_mem_doublePoints (hqD i)

end Diffeo

/-! ### The parameters on the moment curve -/

/-- The parameters of the `i`-th pair, in units of `1 / (4n + 4)`: the old double point at `4i`,
`4i + 1`, the kink paired with it at `4i + 2`, `4i + 2 + η i`. -/
def kinkParam {n : ℕ} (η : Fin n → ℝ) (i : Fin n) : Fin 4 → ℝ :=
  ![4 * (i : ℝ), 4 * (i : ℝ) + 1, 4 * (i : ℝ) + 2, 4 * (i : ℝ) + 2 + η i]

theorem kinkParam_bounds {n : ℕ} {η : Fin n → ℝ} (hη : ∀ i, 0 < η i ∧ η i < 1) (i : Fin n)
    (j : Fin 4) : 4 * (i : ℝ) ≤ kinkParam η i j ∧ kinkParam η i j < 4 * (i : ℝ) + 3 := by
  have := hη i
  fin_cases j <;> simp [kinkParam] <;> (try constructor) <;> linarith

theorem kinkParam_injective {n : ℕ} {η : Fin n → ℝ} (hη : ∀ i, 0 < η i ∧ η i < 1) :
    Injective (fun ij : Fin n × Fin 4 => kinkParam η ij.1 ij.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only at h
  have hlt : ∀ {i i' : Fin n} {j j' : Fin 4}, (i : ℕ) < i' →
      kinkParam η i j < kinkParam η i' j' := by
    intro i i' j j' hii'
    have h1 := (kinkParam_bounds hη i j).2
    have h2 := (kinkParam_bounds hη i' j').1
    have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hii'
    linarith
  rcases lt_trichotomy (i : ℕ) i' with hii | hii | hii
  · exact absurd h (hlt hii).ne
  · have hi : i = i' := Fin.ext hii
    subst hi
    have := hη i
    fin_cases j <;> fin_cases j' <;> simp [kinkParam] at h ⊢ <;> linarith
  · exact absurd h (hlt hii).ne'

theorem kinkParam_le {n : ℕ} {η : Fin n → ℝ} (hη : ∀ i, 0 < η i ∧ η i < 1) (i : Fin n)
    (j : Fin 4) : 0 ≤ kinkParam η i j ∧ kinkParam η i j ≤ 4 * n + 4 := by
  have h := kinkParam_bounds hη i j
  have : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  constructor <;> nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

theorem kinkParam_update_of_ne {n : ℕ} {η : Fin n → ℝ} {i₀ : Fin n} {v : ℝ} {i : Fin n}
    {j : Fin 4} (h : (i, j) ≠ (i₀, 3)) :
    kinkParam (Function.update η i₀ v) i j = kinkParam η i j := by
  by_cases hi : i = i₀
  · subst hi
    have hj : j ≠ 3 := fun hj => h (by rw [hj])
    fin_cases j <;> simp_all [kinkParam]
  · fin_cases j <;> simp [kinkParam, Function.update_of_ne hi]

/-! ### The main theorem -/

section Main

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
  [IsManifold 𝓘(ℝ, E p) ∞ M]

/-- **Whitney pairs.** A compact connected smooth manifold of dimension `p ≥ 3` has a
self-transverse immersion into `ℝ^{2p}` whose double points are paired for the Whitney trick:
in one chart, by disjoint Whitney arcs, with opposite signs relative to the arcs. -/
theorem exists_isWhitneyPaired [T2Space M] [CompactSpace M] [ConnectedSpace M] (hp : 3 ≤ p) :
    ∃ f : M → E (2 * p), IsSelfTransverseImmersion p f ∧ IsWhitneyPaired p f := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_isSelfTransverseImmersion (M := M) (p := p) (by omega)
  obtain ⟨n, x, y, hxy, hD₀⟩ := exists_enum_doublePoints hf₀
  -- the chart and the moment curve
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  set φ := extChartAt 𝓘(ℝ, E p) x₀ with hφ
  have hΩ : IsOpen φ.target := isOpen_extChartAt_target x₀
  set c₀ := φ x₀
  have hc₀ : c₀ ∈ φ.target := mem_extChartAt_target x₀
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩ c₀ hc₀
  set ε := ρ / 4 with hεdef
  have hε : 0 < ε := by positivity
  set N : ℝ := 4 * n + 4 with hNdef
  have hN : 0 < N := by positivity
  set γ : ℝ → E p := fun s => moment hp c₀ ε (s / N) with hγdef
  have hγc : Continuous γ := by
    simp only [hγdef, moment]
    fun_prop
  have hdivN : ∀ s s' : ℝ, s ≠ s' → s / N ≠ s' / N := fun s s' h h' =>
    h (by field_simp at h'; linarith)
  set pt : (Fin n → ℝ) → Fin n → Fin 4 → E p := fun η i j => γ (kinkParam η i j) with hptdef
  have hpt_ball : ∀ η : Fin n → ℝ, (∀ i, 0 < η i ∧ η i < 1) → ∀ i j, pt η i j ∈ ball c₀ ρ := by
    intro η hη i j
    obtain ⟨h0, h1⟩ := kinkParam_le hη i j
    rw [mem_ball, dist_eq_norm]
    have := norm_moment_sub_le (hp := hp) (c := c₀) hε.le (div_nonneg h0 hN.le)
      ((div_le_one hN).2 h1)
    calc _ ≤ 3 * ε := this
      _ < ρ := by rw [hεdef]; linarith
  have hpt_t : ∀ η : Fin n → ℝ, (∀ i, 0 < η i ∧ η i < 1) → ∀ i j, pt η i j ∈ φ.target :=
    fun η hη i j => hρΩ (hpt_ball η hη i j)
  have hpt_ne : ∀ η : Fin n → ℝ, (∀ i, 0 < η i ∧ η i < 1) → ∀ i j i' j', (i, j) ≠ (i', j') →
      kinkParam η i j / N ≠ kinkParam η i' j' / N := fun η hη i j i' j' h =>
    hdivN _ _ fun h' => h (kinkParam_injective hη h')
  have hpt_inj : ∀ η : Fin n → ℝ, (∀ i, 0 < η i ∧ η i < 1) → ∀ i j i' j',
      pt η i j = pt η i' j' → (i, j) = (i', j') := fun η hη i j i' j' h => by
    by_contra hne
    exact hpt_ne η hη i j i' j' hne (moment_injective hε.ne' h)
  have hsymm_inj : ∀ η : Fin n → ℝ, (∀ i, 0 < η i ∧ η i < 1) → ∀ u ∈ φ.target, ∀ i j,
      φ.symm u = φ.symm (pt η i j) → u = pt η i j := fun η hη u hu i j h =>
    φ.symm.injOn hu (hpt_t η hη i j) h
  set η₀ : Fin n → ℝ := fun _ => 1 / 2
  have hη₀ : ∀ i, 0 < η₀ i ∧ η₀ i < 1 := fun _ => ⟨by norm_num, by norm_num⟩
  -- moving the double points onto the moment curve
  have hrank : 1 < Module.rank ℝ (E p) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < p)
  have hg : Injective (Sum.elim (fun i => φ.symm (pt η₀ i 0)) (fun i => φ.symm (pt η₀ i 1))) := by
    rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have := hpt_inj η₀ hη₀ _ _ _ _ (hsymm_inj η₀ hη₀ _ (hpt_t η₀ hη₀ i 0) _ _ h)
      simp only [Prod.mk.injEq] at this
      rw [this.1]
    · have := hpt_inj η₀ hη₀ _ _ _ _ (hsymm_inj η₀ hη₀ _ (hpt_t η₀ hη₀ i 0) _ _ h)
      simp at this
    · have := hpt_inj η₀ hη₀ _ _ _ _ (hsymm_inj η₀ hη₀ _ (hpt_t η₀ hη₀ i 1) _ _ h)
      simp at this
    · have := hpt_inj η₀ hη₀ _ _ _ _ (hsymm_inj η₀ hη₀ _ (hpt_t η₀ hη₀ i 1) _ _ h)
      simp only [Prod.mk.injEq] at this
      rw [this.1]
  obtain ⟨Φ, -, -, -, -, hΦ⟩ := TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected
    (n := ∞) (m := ⊤) hrank le_top (by simp) isOpen_univ
    isPreconnected_univ hxy hg (fun _ => trivial) (fun _ => trivial)
  set Ψ := Φ.final
  have hf₁ := hf₀.comp_diffeomorph_symm Ψ
  set f₁ := f₀ ∘ Ψ.symm
  have hΨx : ∀ i, Ψ (x i) = φ.symm (pt η₀ i 0) := fun i => congrFun hΦ (Sum.inl i)
  have hΨy : ∀ i, Ψ (y i) = φ.symm (pt η₀ i 1) := fun i => congrFun hΦ (Sum.inr i)
  have hΨs : ∀ u w, Ψ.symm u = w ↔ u = Ψ w := fun u w =>
    ⟨fun h => by rw [← h, Ψ.apply_symm_apply], fun h => by rw [h, Ψ.symm_apply_apply]⟩
  have hD₁ : doublePoints f₁ = ⋃ i, {(φ.symm (pt η₀ i 0), φ.symm (pt η₀ i 1)),
      (φ.symm (pt η₀ i 1), φ.symm (pt η₀ i 0))} := by
    ext ⟨u, v⟩
    have h1 : (u, v) ∈ doublePoints f₁ ↔ (Ψ.symm u, Ψ.symm v) ∈ doublePoints f₀ := by
      simp only [doublePoints, mem_ofPred_eq, f₁, Function.comp_apply]
      exact and_congr_left' (Ψ.symm.injective.ne_iff).symm
    rw [h1, hD₀]
    simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, hΨs, hΨx, hΨy]
  -- the signs of the old double points
  set σ : Fin n → ℝ := fun i => chartDet f₁ x₀ (pt η₀ i 0) (pt η₀ i 1)
  have hσ : ∀ i, σ i ≠ 0 := fun i => chartDet_ne_zero hf₁ (hpt_t η₀ hη₀ i 0) (hpt_t η₀ hη₀ i 1)
    (by rw [hD₁]; exact mem_iUnion.2 ⟨i, Or.inl rfl⟩)
  have hση : ∀ η : Fin n → ℝ, ∀ i, σ i = chartDet f₁ x₀ (pt η i 0) (pt η i 1) := fun η i => rfl
  -- adding the kinks one by one
  have key : ∀ k, k ≤ n → ∃ (f : M → E (2 * p)) (η : Fin n → ℝ), (∀ i, 0 < η i ∧ η i < 1) ∧
      IsSelfTransverseImmersion p f ∧
      doublePoints f = ⋃ i : Fin n, ({(φ.symm (pt η i 0), φ.symm (pt η i 1)),
        (φ.symm (pt η i 1), φ.symm (pt η i 0))} ∪ {q | (i : ℕ) < k ∧
          (q = (φ.symm (pt η i 2), φ.symm (pt η i 3)) ∨
            q = (φ.symm (pt η i 3), φ.symm (pt η i 2)))}) ∧
      (∀ i, chartDet f x₀ (pt η i 0) (pt η i 1) = σ i) ∧
      (∀ i : Fin n, (i : ℕ) < k → σ i * chartDet f x₀ (pt η i 2) (pt η i 3) < 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨f₁, η₀, hη₀, hf₁, ?_, fun i => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      rw [hD₁]
      ext q
      simp only [mem_iUnion, mem_union, mem_ofPred_eq, Nat.not_lt_zero, false_and, or_false]
    | succ k ih =>
      intro hk
      obtain ⟨f, η, hη, hf, hD, hold, hkink⟩ := ih (by omega)
      set i₀ : Fin n := ⟨k, by omega⟩
      have hi₀ : (i₀ : ℕ) = k := rfl
      set q := pt η i₀ 2
      -- the points to avoid
      set F : Set (E p) := {w | ∃ i j, w = pt η i j ∧ (i, j) ≠ (i₀, 2) ∧ (i, j) ≠ (i₀, 3)}
      have hF : F.Finite := (Set.finite_range fun ij : Fin n × Fin 4 => pt η ij.1 ij.2).subset
        (by rintro _ ⟨i, j, rfl, -⟩; exact ⟨(i, j), rfl⟩)
      have hqF : q ∉ F := by
        rintro ⟨i, j, h, h2, -⟩
        exact h2 (hpt_inj η hη _ _ _ _ h).symm
      obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter hF.isClosed.isOpen_compl) q
        ⟨hpt_ball η hη i₀ 2, hqF⟩
      set r := r₀ / 2
      have hr : 0 < r := by positivity
      have hrW : closedBall q r ⊆ ball c₀ ρ ∩ Fᶜ :=
        (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀W
      have hball : closedBall q r ⊆ φ.target := fun u hu => hρΩ (hrW hu).1
      -- double points of `f` come from the listed points
      have hDpt : ∀ u v, (u, v) ∈ doublePoints f → ∃ i j, u = φ.symm (pt η i j) ∧
          ((i, j) ≠ (i₀, 2) ∧ (i, j) ≠ (i₀, 3)) := by
        intro u v huv
        rw [hD] at huv
        obtain ⟨i, hi⟩ := mem_iUnion.1 huv
        rcases hi with hi | ⟨hik, hi | hi⟩
        · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hi
          rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact ⟨i, 0, rfl, by simp, by simp⟩
          · exact ⟨i, 1, rfl, by simp, by simp⟩
        · have hne : i ≠ i₀ := fun h => by rw [h, hi₀] at hik; exact lt_irrefl _ hik
          simp only [Prod.mk.injEq] at hi
          exact ⟨i, 2, hi.1, by simp [hne], by simp [hne]⟩
        · have hne : i ≠ i₀ := fun h => by rw [h, hi₀] at hik; exact lt_irrefl _ hik
          simp only [Prod.mk.injEq] at hi
          exact ⟨i, 3, hi.1, by simp [hne], by simp [hne]⟩
      have hnd : ∀ u ∈ closedBall q r, ∀ y, φ.symm u ≠ y → f (φ.symm u) ≠ f y := by
        intro u hu y' hne hfe
        obtain ⟨i, j, h1, h2, h3⟩ := hDpt _ _ ⟨hne, hfe⟩
        have hu' := hsymm_inj η hη u (hball hu) i j h1
        exact (hrW hu).2 ⟨i, j, hu', h2, h3⟩
      obtain ⟨δ, hδ, hkinkδ⟩ := exists_kink hf x₀ hr hball hnd
      -- the second point of the new kink
      obtain ⟨θ, hθ, hθγ⟩ := Metric.continuous_iff.1 hγc (kinkParam η i₀ 2) δ hδ
      set v₀ := min θ 1 / 2
      have hv₀ : 0 < v₀ := by positivity
      have hv₀1 : v₀ < 1 := by
        have := min_le_right θ 1; simp only [v₀]; linarith
      have hv₀θ : v₀ < θ := by
        have := min_le_left θ 1; simp only [v₀]; linarith
      set η' := Function.update η i₀ v₀
      have hη' : ∀ i, 0 < η' i ∧ η' i < 1 := by
        intro i
        by_cases hi : i = i₀
        · rw [hi]; simp only [η', Function.update_self]; exact ⟨hv₀, hv₀1⟩
        · simp only [η', Function.update_of_ne hi]; exact hη i
      have hpt' : ∀ i j, (i, j) ≠ (i₀, 3) → pt η' i j = pt η i j := fun i j h =>
        congrArg γ (kinkParam_update_of_ne h)
      have ha : pt η' i₀ 2 = q := hpt' i₀ 2 (by simp)
      set b := pt η' i₀ 3
      have hab : q ≠ b := fun h => by
        have := hpt_inj η' hη' i₀ 2 i₀ 3 (ha.trans h)
        simp at this
      have hbδ : b ∈ ball q δ := by
        have h1 : kinkParam η' i₀ 3 = kinkParam η i₀ 2 + v₀ := by
          simp [kinkParam, η', i₀]
        rw [mem_ball]
        show dist (γ (kinkParam η' i₀ 3)) (γ (kinkParam η i₀ 2)) < δ
        refine hθγ _ ?_
        rw [h1, Real.dist_eq, add_sub_cancel_left, abs_of_pos hv₀]
        exact hv₀θ
      obtain ⟨f', hf', ⟨K, hK, hKsub, hKeq⟩, hD', hsign⟩ :=
        hkinkδ q (mem_ball_self hδ) b hbδ hab (-σ i₀) (neg_ne_zero.2 (hσ i₀))
      -- `f'` agrees with `f` near the other listed points
      have hout : ∀ w ∈ F, f' =ᶠ[𝓝 (φ.symm w)] f := by
        intro w hw
        have hwt : w ∈ φ.target := by
          obtain ⟨i, j, rfl, -⟩ := hw; exact hpt_t η hη i j
        have hwK : φ.symm w ∉ K := by
          intro h
          obtain ⟨u, hu, hu'⟩ := hKsub h
          have : u = w := φ.symm.injOn (hball (ball_subset_closedBall hu)) hwt hu'
          exact (hrW (ball_subset_closedBall (this ▸ hu))).2 hw
        exact Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hwK) hKeq
      have hF' : ∀ i j, (i, j) ≠ (i₀, 2) → (i, j) ≠ (i₀, 3) → pt η i j ∈ F :=
        fun i j h2 h3 => ⟨i, j, rfl, h2, h3⟩
      refine ⟨f', η', hη', hf', ?_, ?_, ?_⟩
      · -- the double points
        rw [hD', hD]
        ext ⟨u, v⟩
        simp only [mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
        constructor
        · rintro (⟨i, hi | ⟨hik, hi⟩⟩ | hi)
          · refine ⟨i, Or.inl ?_⟩
            rw [hpt' i 0 (by simp), hpt' i 1 (by simp)]
            exact hi
          · have hne : i ≠ i₀ := fun h => by rw [h, hi₀] at hik; exact lt_irrefl _ hik
            refine ⟨i, Or.inr ⟨by omega, ?_⟩⟩
            rw [hpt' i 2 (by simp), hpt' i 3 (by simp [hne])]
            exact hi
          · refine ⟨i₀, Or.inr ⟨by omega, ?_⟩⟩
            rw [ha]
            exact hi
        · rintro ⟨i, hi | ⟨hik, hi⟩⟩
          · refine Or.inl ⟨i, Or.inl ?_⟩
            rw [← hpt' i 0 (by simp), ← hpt' i 1 (by simp)]
            exact hi
          · by_cases hne : i = i₀
            · subst hne
              refine Or.inr ?_
              rw [← ha]
              exact hi
            · refine Or.inl ⟨i, Or.inr ⟨?_, ?_⟩⟩
              · have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
                omega
              · rw [← hpt' i 2 (by simp), ← hpt' i 3 (by simp [hne])]
                exact hi
      · -- the old signs
        intro i
        rw [hpt' i 0 (by simp), hpt' i 1 (by simp), ← hold i]
        exact chartDet_congr (hpt_t η hη i 0) (hpt_t η hη i 1)
          (hout _ (hF' i 0 (by simp) (by simp))) (hout _ (hF' i 1 (by simp) (by simp)))
      · -- the kinks
        intro i hik
        by_cases hne : i = i₀
        · subst hne
          rw [ha]
          linarith [neg_mul (σ i₀) (chartDet f' x₀ q b)]
        · have hik' : (i : ℕ) < k := by
            have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
            omega
          rw [hpt' i 2 (by simp), hpt' i 3 (by simp [hne])]
          rw [chartDet_congr (hpt_t η hη i 2) (hpt_t η hη i 3)
            (hout _ (hF' i 2 (by simp [hne]) (by simp)))
            (hout _ (hF' i 3 (by simp) (by simp [hne])))]
          exact hkink i hik'
  obtain ⟨f, η, hη, hf, hD, hold, hkink⟩ := key n le_rfl
  have hDfin : ∀ u v, (u, v) ∈ doublePoints f → ∃ i j, u = φ.symm (pt η i j) := by
    intro u v huv
    rw [hD] at huv
    obtain ⟨i, hi⟩ := mem_iUnion.1 huv
    rcases hi with hi | ⟨-, hi | hi⟩
    · simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨i, 0, rfl⟩
      · exact ⟨i, 1, rfl⟩
    · simp only [Prod.mk.injEq] at hi; exact ⟨i, 2, hi.1⟩
    · simp only [Prod.mk.injEq] at hi; exact ⟨i, 3, hi.1⟩
  refine ⟨f, hf, x₀, n, fun i => pt η i 0, fun i => pt η i 1, fun i => pt η i 2,
    fun i => pt η i 3, fun i => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · exact ((convex_ball c₀ ρ).segment_subset (hpt_ball η hη i 0) (hpt_ball η hη i 2)).trans hρΩ
  · exact ((convex_ball c₀ ρ).segment_subset (hpt_ball η hη i 1) (hpt_ball η hη i 3)).trans hρΩ
  · intro h; have := hpt_inj η hη _ _ _ _ h; simp at this
  · intro h; have := hpt_inj η hη _ _ _ _ h; simp at this
  · -- the double points
    show doublePoints f = _
    rw [hD]
    ext q
    simp only [mem_iUnion, mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
      Fin.is_lt, true_and]
    constructor
    · rintro ⟨i, (h | h) | (h | h)⟩ <;> exact ⟨i, by tauto⟩
    · rintro ⟨i, h | h | h | h⟩ <;> exact ⟨i, by tauto⟩
  · -- disjoint arcs
    have hD4 : ∀ (i₁ i₂ i₃ i₄ : Fin n) (j₁ j₂ j₃ j₄ : Fin 4), (i₁, j₁) ≠ (i₂, j₂) →
        (i₁, j₁) ≠ (i₃, j₃) → (i₁, j₁) ≠ (i₄, j₄) → (i₂, j₂) ≠ (i₃, j₃) →
        (i₂, j₂) ≠ (i₄, j₄) → Disjoint (segment ℝ (pt η i₁ j₁) (pt η i₂ j₂))
          (segment ℝ (pt η i₃ j₃) (pt η i₄ j₄)) :=
      fun i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ h12 h13 h14 h23 h24 =>
        disjoint_segment_moment hε.ne' (hpt_ne η hη _ _ _ _ h12) (hpt_ne η hη _ _ _ _ h13)
          (hpt_ne η hη _ _ _ _ h14) (hpt_ne η hη _ _ _ _ h23) (hpt_ne η hη _ _ _ _ h24)
    rintro (i | i) (i' | i') hne <;>
      simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
    · have hii : i ≠ i' := fun h => hne (by rw [h])
      exact hD4 _ _ _ _ _ _ _ _ (by simp) (by simp [hii]) (by simp [hii]) (by simp [hii])
        (by simp [hii])
    · exact hD4 _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
    · exact hD4 _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
    · have hii : i ≠ i' := fun h => hne (by rw [h])
      exact hD4 _ _ _ _ _ _ _ _ (by simp) (by simp [hii]) (by simp [hii]) (by simp [hii])
        (by simp [hii])
  · -- the arcs meet the double points only at their ends
    rintro i u hu ⟨y', hne, hfe⟩
    obtain ⟨i', j', h1⟩ := hDfin _ _ ⟨hne, hfe⟩
    have hut : u ∈ φ.target :=
      ((convex_ball c₀ ρ).segment_subset (hpt_ball η hη i 0) (hpt_ball η hη i 2)).trans hρΩ hu
    have hu' := hsymm_inj η hη u hut i' j' h1
    by_cases h0 : (i', j') = (i, 0)
    · simp only [Prod.mk.injEq] at h0; rw [hu', h0.1, h0.2]; exact Or.inl rfl
    by_cases h2 : (i', j') = (i, 2)
    · simp only [Prod.mk.injEq] at h2; rw [hu', h2.1, h2.2]; exact Or.inr rfl
    exfalso
    rw [hu'] at hu
    exact moment_not_mem_segment hε.ne' (hpt_ne η hη _ _ _ _ (Ne.symm h0))
      (hpt_ne η hη _ _ _ _ (Ne.symm h2)) hu
  · rintro i u hu ⟨y', hne, hfe⟩
    obtain ⟨i', j', h1⟩ := hDfin _ _ ⟨hne, hfe⟩
    have hut : u ∈ φ.target :=
      ((convex_ball c₀ ρ).segment_subset (hpt_ball η hη i 1) (hpt_ball η hη i 3)).trans hρΩ hu
    have hu' := hsymm_inj η hη u hut i' j' h1
    by_cases h0 : (i', j') = (i, 1)
    · simp only [Prod.mk.injEq] at h0; rw [hu', h0.1, h0.2]; exact Or.inl rfl
    by_cases h2 : (i', j') = (i, 3)
    · simp only [Prod.mk.injEq] at h2; rw [hu', h2.1, h2.2]; exact Or.inr rfl
    exfalso
    rw [hu'] at hu
    exact moment_not_mem_segment hε.ne' (hpt_ne η hη _ _ _ _ (Ne.symm h0))
      (hpt_ne η hη _ _ _ _ (Ne.symm h2)) hu
  · -- opposite signs
    exact exists_det_neg_of_chartDet (f := f) (x₀ := x₀) (a := pt η i 0) (b := pt η i 1)
      (c := pt η i 2) (d := pt η i 3) (by rw [hold i]; exact hkink i i.isLt)

end Main

end TopComb.StrongWhitney
