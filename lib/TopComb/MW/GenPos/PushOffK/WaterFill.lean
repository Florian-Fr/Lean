module

public import TopComb.MW.GenPos.PushOffK.DualCell
public import TopComb.Unknot.CrossShell
public import TopComb.Unknot.ExpansionTools
public import TopComb.MW.LinearFrame.Cap.PLTools

@[expose] public section

/-!
# The water-filling split and the collar map

Let `z` be a point of the coordinate realization `Dom F W` and `0 < t < 1`. There is a unique
*water level* `θ` with `∑ₓ max (zₓ - θ) 0 = 1 - t`, namely
`θ = max_S (∑_{x ∈ S} zₓ - (1 - t)) / #S` (`TopComb.MW.PushOffK.theta`). It splits `z` as
`z = (1 - t) a + t d` with `(1 - t) a = max (z - θ) 0` and `t d = min z θ`:
* `a` and `d` are points of `Dom F W`;
* the support of `a` lies in `amax d`, so `d ∈ dual (supp a)`.

Given `Ψ` on `Dom F W`, the **collar map** is
`collarMap Ψ (z, t) = max (z - θ) 0 + t Ψ (t⁻¹ min z θ)` (`TopComb.MW.PushOffK.collarMap`). It is
`z` at `t = 0` and `Ψ z` at `t = 1`. It is PL when `Ψ` is (`TopComb.MW.PushOffK.isPLOn_collarMap`):
the second term is TauCeti's radial extension `coneMap Ψ`, and `θ` is a maximum of affine
functions.

This is the parametrization of the annulus `⋃_σ σ * Ψ (dual σ)` by `Dom F W × [0, 1]` used by
the collar theorem of the general push-off (`TopComb.MW.GenPos.PushOffAll`, step 2).
-/

noncomputable section

open Set Module TopComb Finset TauCeti

namespace TopComb.MW.PushOffK

variable {V : Type*} [Fintype V]

/-- The water level. -/
def theta (z : V → ℝ) (t : ℝ) : ℝ :=
  (univ : Finset V).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩
    fun S => (∑ x ∈ S, z x - (1 - t)) / S.card

/-- The part of `z` above the water level, `(1 - t) a`. -/
def wfA (z : V → ℝ) (t : ℝ) : V → ℝ := fun x => max (z x - theta z t) 0

/-- The part of `z` below the water level, `t d`. -/
def wfD (z : V → ℝ) (t : ℝ) : V → ℝ := fun x => min (z x) (theta z t)

/-- The collar map. -/
def collarMap (Ψ : (V → ℝ) → V → ℝ) (p : (V → ℝ) × ℝ) : V → ℝ :=
  wfA p.1 p.2 + p.2 • Ψ (p.2⁻¹ • wfD p.1 p.2)

theorem wfA_add_wfD (z : V → ℝ) (t : ℝ) : wfA z t + wfD z t = z := by
  funext x
  simp only [Pi.add_apply, wfA, wfD]
  rcases le_total (z x) (theta z t) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h, zero_add]
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

theorem le_theta (z : V → ℝ) (t : ℝ) (S : Finset V) :
    (∑ x ∈ S, z x - (1 - t)) / S.card ≤ theta z t :=
  Finset.le_sup' (fun S => (∑ x ∈ S, z x - (1 - t)) / S.card) (Finset.mem_powerset.2
    (subset_univ S))

theorem theta_nonneg (z : V → ℝ) (t : ℝ) : 0 ≤ theta z t := by
  have := le_theta z t ∅
  simpa using this

theorem card_pos_of_sum {z : V → ℝ} (hz1 : ∑ x, z x = 1) : 0 < Fintype.card V := by
  rw [Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hz1

theorem le_theta_one (z : V → ℝ) (x : V) : z x ≤ theta z 1 := by
  classical
  have := le_theta z 1 {x}
  simpa using this

section Props

variable {z : V → ℝ} (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∑ x, z x = 1)
include hz0 hz1

omit hz0 in
theorem theta_pos {t : ℝ} (ht : 0 < t) : 0 < theta z t := by
  have h := le_theta z t univ
  rw [hz1, Finset.card_univ] at h
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_sum hz1
  have : 0 < (1 - (1 - t)) / (Fintype.card V : ℝ) := div_pos (by linarith) hc
  linarith

theorem theta_zero : theta z 0 = 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun S _ => ?_) (theta_nonneg z 0)
  have : ∑ x ∈ S, z x ≤ 1 := hz1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
    fun x _ _ => hz0 x
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)

/-- **The water level.** -/
theorem sum_wfA {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∑ x, wfA z t x = 1 - t := by
  classical
  set θ := theta z t
  set T := univ.filter fun x => θ < z x
  have hsplit : ∑ x, wfA z t x = ∑ x ∈ T, (z x - θ) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => θ < z x)]
    have h0 : ∑ x ∈ univ.filter (fun x => ¬ θ < z x), wfA z t x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have := not_lt.1 (Finset.mem_filter.1 hx).2
        simp only [wfA]; exact max_eq_right (by linarith)
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun x hx => by
      have := (Finset.mem_filter.1 hx).2
      simp only [wfA]; exact max_eq_left (by linarith)
  rw [hsplit]
  refine le_antisymm ?_ ?_
  · -- `≤`: the level is at least the value of `T`
    rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT, Finset.sum_empty]; linarith [ht.2]
    · have h := le_theta z t T
      have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
      rw [div_le_iff₀ hc] at h
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  · -- `≥`: a set attaining the maximum
    obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup' (⟨∅, Finset.empty_mem_powerset _⟩ :
      ((univ : Finset V).powerset).Nonempty) fun S => (∑ x ∈ S, z x - (1 - t)) / S.card
    have hθ : θ = (∑ x ∈ S, z x - (1 - t)) / S.card := hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · -- then `θ = 0`, which forces `t = 0`
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, div_zero] at hθ
      have h := le_theta z t univ
      rw [hz1, Finset.card_univ] at h
      have h' : (1 - (1 - t)) / (Fintype.card V : ℝ) ≤ 0 := by rw [← hθ]; exact h
      have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_sum hz1
      have ht0 : t ≤ 0 := by
        have := (div_le_iff₀ hc).1 h'
        linarith
      have hT : T = univ.filter fun x => 0 < z x := by simp [T, hθ]
      rw [hT, hθ]
      have := ht.1
      have : ∑ x ∈ univ.filter (fun x => 0 < z x), (z x - 0) = 1 := by
        simp only [sub_zero]
        rw [← hz1, ← Finset.sum_filter_add_sum_filter_not univ (fun x => 0 < z x)]
        have : ∑ x ∈ univ.filter (fun x => ¬ 0 < z x), z x = 0 :=
          Finset.sum_eq_zero fun x hx => by
            simp only [Finset.mem_filter, not_lt] at hx; exact le_antisymm hx.2 (hz0 x)
        rw [this, add_zero]
      linarith
    · have hc : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
      have hS' : ∑ x ∈ S, z x - S.card * θ = 1 - t := by rw [hθ]; field_simp; ring
      calc 1 - t = ∑ x ∈ S, (z x - θ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
        _ ≤ ∑ x ∈ S, max (z x - θ) 0 := Finset.sum_le_sum fun x _ => le_max_left _ _
        _ ≤ ∑ x, max (z x - θ) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => le_max_right _ _
        _ = ∑ x ∈ T, (z x - θ) := by rw [← hsplit]; rfl

theorem sum_wfD {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∑ x, wfD z t x = t := by
  have h := congrArg (fun w => ∑ x, w x) (wfA_add_wfD z t)
  simp only [Pi.add_apply, Finset.sum_add_distrib] at h
  rw [sum_wfA hz0 hz1 ht, hz1] at h
  linarith

theorem wfA_zero : wfA z 0 = z := by
  funext x; simp [wfA, theta_zero hz0 hz1, max_eq_left (hz0 x)]

theorem wfD_zero : wfD z 0 = 0 := by
  funext x; simp [wfD, theta_zero hz0 hz1, min_eq_right (hz0 x)]

omit hz0 hz1 in
theorem wfA_one : wfA z 1 = 0 := by
  funext x; simp [wfA, le_theta_one z x]

omit hz0 hz1 in
theorem wfD_one : wfD z 1 = z := by
  funext x; simp [wfD, min_eq_left (le_theta_one z x)]

theorem collarMap_zero (Ψ : (V → ℝ) → V → ℝ) : collarMap Ψ (z, 0) = z := by
  simp [collarMap, wfA_zero hz0 hz1]

omit hz0 hz1 in
theorem collarMap_one (Ψ : (V → ℝ) → V → ℝ) : collarMap Ψ (z, 1) = Ψ z := by
  simp [collarMap, wfA_one, wfD_one]

end Props

/-! ### The split on `Dom F W` -/

variable {F : Finset V → Prop} {W : Finset V}

/-- The lower part `d = t⁻¹ min z θ` is a point of `Dom`, with the same support as `z`. -/
theorem wfD_mem_dom {z : V → ℝ} (hz : z ∈ Dom F W) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : t⁻¹ • wfD z t ∈ Dom F W := by
  obtain ⟨⟨hz0, hz1, hzF⟩, hzW⟩ := hz
  have hθ := theta_pos hz1 ht.1
  have hsupp : supp (t⁻¹ • wfD z t) = supp z := by
    ext x
    simp only [mem_supp, Pi.smul_apply, smul_eq_mul, wfD, mul_ne_zero_iff]
    constructor
    · rintro ⟨-, h⟩ h0; apply h; rw [h0]; exact min_eq_left hθ.le
    · intro h
      refine ⟨inv_ne_zero ht.1.ne', fun h0 => ?_⟩
      rcases min_choice (z x) (theta z t) with h' | h'
      · exact h (h' ▸ h0)
      · exact hθ.ne' (h' ▸ h0)
  refine ⟨⟨fun x => ?_, ?_, hsupp ▸ hzF⟩, fun x hx => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, wfD]
    exact mul_nonneg (inv_nonneg.2 ht.1.le) (le_min (hz0 x) hθ.le)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [sum_wfD hz0 hz1 ⟨ht.1.le, ht.2⟩, inv_mul_cancel₀ ht.1.ne']
  · simp only [Pi.smul_apply, smul_eq_mul, wfD, hzW x hx, min_eq_left hθ.le, mul_zero]

/-- The upper part `a = (1 - t)⁻¹ max (z - θ) 0` is a point of `Dom`, for `t < 1`. -/
theorem wfA_mem_dom (hF : IsFaces F) {z : V → ℝ} (hz : z ∈ Dom F W) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : (1 - t)⁻¹ • wfA z t ∈ Dom F W := by
  obtain ⟨⟨hz0, hz1, hzF⟩, hzW⟩ := hz
  have hθ := theta_nonneg z t
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hsub : supp ((1 - t)⁻¹ • wfA z t) ⊆ supp z := by
    intro x hx
    rw [mem_supp] at hx ⊢
    intro h0; apply hx
    simp only [Pi.smul_apply, smul_eq_mul, wfA, h0, zero_sub]
    rw [max_eq_right (by linarith), mul_zero]
  have hsum : ∑ x, ((1 - t)⁻¹ • wfA z t) x = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [sum_wfA hz0 hz1 ⟨ht.1, ht.2.le⟩, inv_mul_cancel₀ h1t.ne']
  have hne : (supp ((1 - t)⁻¹ • wfA z t)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∀ x, ((1 - t)⁻¹ • wfA z t) x = 0 := fun x => by
      by_contra hx; have := mem_supp.2 hx; rw [h] at this; exact Finset.notMem_empty _ this
    simp [this] at hsum
  refine ⟨⟨fun x => ?_, hsum, hF _ _ hzF hsub hne⟩, fun x hx => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, wfA]
    exact mul_nonneg (inv_nonneg.2 h1t.le) (le_max_right _ _)
  · by_contra h
    exact hx (supp_subset_of_suppIn hzW (hsub (mem_supp.2 h)))

/-- The support of the upper part lies in the maximal set of the lower part. -/
theorem supp_wfA_subset_amax {z : V → ℝ} (hz : z ∈ Dom F W) {t : ℝ} (ht : 0 < t) :
    supp ((1 - t)⁻¹ • wfA z t) ⊆ amax (t⁻¹ • wfD z t) := by
  obtain ⟨⟨hz0, hz1, -⟩, -⟩ := hz
  have hθ := theta_pos hz1 ht
  intro x hx
  rw [mem_amax]
  intro y
  have hxθ : theta z t ≤ z x := by
    by_contra h
    push Not at h
    apply mem_supp.1 hx
    simp only [Pi.smul_apply, smul_eq_mul, wfA]
    rw [max_eq_right (by linarith), mul_zero]
  simp only [Pi.smul_apply, smul_eq_mul, wfD, min_eq_right hxθ]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.2 ht.le)

/-- The split: `z = (1 - t) a + t d`. -/
theorem wf_split (z : V → ℝ) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    z = (1 - t) • ((1 - t)⁻¹ • wfA z t) + t • (t⁻¹ • wfD z t) := by
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm ht1)),
    mul_inv_cancel₀ ht0, one_smul, one_smul, wfA_add_wfD]

/-- The collar map in terms of the split. -/
theorem collarMap_eq (Ψ : (V → ℝ) → V → ℝ) (z : V → ℝ) {t : ℝ} (ht1 : t ≠ 1) :
    collarMap Ψ (z, t) = (1 - t) • ((1 - t)⁻¹ • wfA z t) + t • Ψ (t⁻¹ • wfD z t) := by
  rw [collarMap, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm ht1)), one_smul]

/-! ### PL -/

section PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map into `ι → ℝ` is PL if its components are. -/
theorem isPLOn_pi' {ι : Type*} [Fintype ι] {f : E → ι → ℝ} {s : Set E}
    (h : ∀ j, TauCeti.IsPLOn (fun x => f x j) s) : TauCeti.IsPLOn f s := by
  let e := Fintype.equivFin ι
  let g : E → Fin (Fintype.card ι) → ℝ := fun x j => f x (e.symm j)
  have hg : TauCeti.IsPLOn g s := UKCollar.isPLOn_pi fun j => h (e.symm j)
  let L : (Fin (Fintype.card ι) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap
  refine ((LinearFrame.Cap.isPLOn_linearMap L univ).comp hg fun _ _ => mem_univ _).congr
    fun x _ => ?_
  funext j
  simp [L, g, LinearEquiv.funCongrLeft_apply]

omit [FiniteDimensional ℝ E] in
/-- A finite maximum of PL functions is PL. -/
theorem isPLOn_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} {U : Set E}
    (hf : ∀ i, TauCeti.IsPLOn (f i) U) : TauCeti.IsPLOn (fun x => s.sup' hs fun i => f i x) U := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s ha hs ih =>
    refine (TopComb.isPLOn_max (hf a) ih).congr fun x _ => ?_
    rw [Finset.sup'_cons hs]

omit [Fintype V] in
theorem isPLOn_theta [Fintype V] : TauCeti.IsPLOn (fun p : (V → ℝ) × ℝ => theta p.1 p.2) univ := by
  refine isPLOn_sup' _ fun S => ?_
  let A : ((V → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (S.card : ℝ)⁻¹ • ((∑ x ∈ S, (LinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x)).comp
      (LinearMap.fst ℝ (V → ℝ) ℝ) + LinearMap.snd ℝ (V → ℝ) ℝ)
  have hA := (LinearFrame.Cap.isPLOn_linearMap A univ)
  have hc := LinearFrame.Cap.isPLOn_const (E := (V → ℝ) × ℝ) (-(S.card : ℝ)⁻¹) univ
  refine (TopComb.isPLOn_add hA hc).congr fun p _ => ?_
  simp only [A, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    smul_eq_mul]
  ring

theorem isPLOn_wfA : TauCeti.IsPLOn (fun p : (V → ℝ) × ℝ => wfA p.1 p.2) univ := by
  refine isPLOn_pi' fun x => ?_
  have h1 : TauCeti.IsPLOn (fun p : (V → ℝ) × ℝ => p.1 x) univ :=
    LinearFrame.Cap.isPLOn_linearMap ((LinearMap.proj x).comp (LinearMap.fst ℝ (V → ℝ) ℝ)) univ
  exact TopComb.isPLOn_max (TopComb.isPLOn_add h1 (TopComb.isPLOn_neg isPLOn_theta))
    (LinearFrame.Cap.isPLOn_const 0 univ) |>.congr fun p _ => by simp [wfA, sub_eq_add_neg]

theorem isPLOn_wfD : TauCeti.IsPLOn (fun p : (V → ℝ) × ℝ => wfD p.1 p.2) univ := by
  refine isPLOn_pi' fun x => ?_
  have h1 : TauCeti.IsPLOn (fun p : (V → ℝ) × ℝ => p.1 x) univ :=
    LinearFrame.Cap.isPLOn_linearMap ((LinearMap.proj x).comp (LinearMap.fst ℝ (V → ℝ) ℝ)) univ
  exact TopComb.isPLOn_min h1 isPLOn_theta

end PL

/-- **The collar map is PL** on `Dom F W × [0, 1]` when `Ψ` is PL on `Dom F W`. -/
theorem isPLOn_collarMap (hF : IsFaces F) {Ψ : (V → ℝ) → V → ℝ} (hΨ : TauCeti.IsPLOn Ψ (Dom F W)) :
    TauCeti.IsPLOn (collarMap Ψ) (Dom F W ×ˢ Icc (0 : ℝ) 1) := by
  classical
  have hDc : IsCompact (Dom F W) := by
    have : dual F W ∅ = Dom F W := by ext z; exact ⟨fun h => h.1, fun h => ⟨h, empty_subset _⟩⟩
    exact this ▸ (isCompactPolyhedron_dual hF ∅).isCompact
  have hcone : TauCeti.IsPLOn (coneMap ℝ Ψ) ((Dom F W).cone ℝ) := hΨ.coneMap hDc
  have hmaps : MapsTo (fun p : (V → ℝ) × ℝ => (wfD p.1 p.2, p.2)) (Dom F W ×ˢ Icc (0 : ℝ) 1)
      ((Dom F W).cone ℝ) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    change (wfD z t, t) ∈ _
    change z ∈ Dom F W at hz
    change t ∈ Icc (0 : ℝ) 1 at ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [wfD_zero hz.1.1 hz.1.2.1]; exact Set.zero_mem_cone (𝕜 := ℝ) _
    · exact (Set.mem_cone (𝕜 := ℝ)).2 (Or.inr ⟨ht0, wfD_mem_dom hz ⟨ht0, ht.2⟩⟩)
  have h2 : TauCeti.IsPLOn (fun p : (V → ℝ) × ℝ => (wfD p.1 p.2, p.2)) (Dom F W ×ˢ Icc (0 : ℝ) 1) :=
    (isPLOn_wfD.prodMk (LinearFrame.Cap.isPLOn_linearMap (LinearMap.snd ℝ (V → ℝ) ℝ) univ)).mono
      (subset_univ _)
  have h3 := (LinearFrame.Cap.isPLOn_linearMap (LinearMap.fst ℝ (V → ℝ) ℝ) univ).comp
    (hcone.comp h2 hmaps) (fun _ _ => mem_univ _)
  refine (LinearFrame.Cap.isPLOn_add (isPLOn_wfA.mono (subset_univ _)) h3).congr fun p _ => ?_
  simp [collarMap, coneMap_fst]

end TopComb.MW.PushOffK
