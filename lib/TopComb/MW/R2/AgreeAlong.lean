module

public import TopComb.MW.R2.Basic

@[expose] public section

/-!
# Homotopy extension for balls, and the calculus of "agree along"

All homotopies here are unbundled: a function `G : ℝ → E → T` that is continuous on
`[0,1] × closedBall 0 1` and has values in a set `Z ⊆ T`. This is the form of the interfaces of
the globalization.

* `TopComb.MW.R2.exists_hep_ball`: the homotopy extension property of `(closedBall 0 1, sphere 0 1)` in
  a real normed space, in unbundled form, from TauCeti's
  `TauCeti.hasHomotopyExtensionProperty_sphere_closedBall`.
* `TopComb.MW.R2.AgreeAlong.of_homotopy`, `.trans`, `.mono`, `.map`: a homotopy agrees with its own
  boundary trace; concatenation; enlarging `Z`; pushing forward by a map `Z → Z'`.
-/

namespace TopComb.MW

namespace R2

open Set Metric unitInterval

/-- Concatenation of two homotopies, at speed two. -/
noncomputable def concat {α β : Type*} (β₁ γ₁ : ℝ → α → β) : ℝ → α → β :=
  fun t => if t ≤ 1 / 2 then β₁ (2 * t) else γ₁ (2 * t - 1)

theorem concat_of_le {α β : Type*} {β₁ γ₁ : ℝ → α → β} {t : ℝ} (ht : t ≤ 1 / 2) :
    concat β₁ γ₁ t = β₁ (2 * t) := by
  unfold concat
  split_ifs with h
  · rfl
  · exact absurd ht h

theorem concat_of_lt {α β : Type*} {β₁ γ₁ : ℝ → α → β} {t : ℝ} (ht : 1 / 2 < t) :
    concat β₁ γ₁ t = γ₁ (2 * t - 1) := by
  unfold concat
  split_ifs with h
  · exact absurd h (not_le.2 ht)
  · rfl

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]

/-- **Homotopy extension for the ball pair**, unbundled. A homotopy on the unit sphere with
values in `Z`, starting at the restriction of a map of the closed ball into `Z`, extends to a
homotopy of the closed ball with values in `Z`. -/
theorem exists_hep_ball {Z : Set T} {f : E → T} (hf : ContinuousOn f (closedBall 0 1))
    (hfZ : MapsTo f (closedBall 0 1) Z) {H : ℝ → E → T}
    (hH : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Icc 0 1 ×ˢ sphere 0 1))
    (hHZ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (sphere 0 1) Z)
    (h0 : EqOn (H 0) f (sphere 0 1)) :
    ∃ G : ℝ → E → T,
      ContinuousOn (fun p : ℝ × E => G p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (closedBall 0 1) Z) ∧
      EqOn (G 0) f (closedBall 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, EqOn (G t) (H t) (sphere 0 1) := by
  classical
  set X := closedBall (0 : E) 1
  set A : Set X := Subtype.val ⁻¹' sphere (0 : E) 1
  have hAc : IsClosed A := isClosed_sphere.preimage continuous_subtype_val
  let fb : C(X, Z) := ⟨fun x => ⟨f x, hfZ x.2⟩,
    (hf.domRestrict).subtype_mk _⟩
  have hHc : Continuous fun q : I × A => H (q.1 : ℝ) (q.2 : X) := by
    have hm : Continuous fun q : I × A => ((q.1 : ℝ), ((q.2 : X) : E)) := by fun_prop
    have hmem : ∀ q : I × A, ((q.1 : ℝ), ((q.2 : X) : E)) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1 :=
      fun q => ⟨q.1.2, q.2.2⟩
    exact hH.comp_continuous hm hmem
  let Hb : C(I × A, Z) := ⟨fun q => ⟨H q.1 q.2, hHZ q.1 q.1.2 q.2.2⟩, hHc.subtype_mk _⟩
  obtain ⟨Gb, hG0, hGA⟩ :=
    TauCeti.HasHomotopyExtensionProperty.exists_extension_of_isClosed hAc
      TauCeti.hasHomotopyExtensionProperty_sphere_closedBall fb Hb
      (fun a => Subtype.ext (h0 a.2))
  let G : ℝ → E → T := fun t x =>
    if hx : x ∈ X then (Gb (projIcc 0 1 zero_le_one t, ⟨x, hx⟩) : T) else f x
  have hGeq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ X), G t x = Gb (⟨t, ht⟩, ⟨x, hx⟩) := by
    intro t ht x hx
    simp [G, hx, projIcc_of_mem _ ht]
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0 : ℝ) 1 ×ˢ X).domRestrict (fun p : ℝ × E => G p.1 p.2) =
        fun p => (Gb ((⟨p.1.1, p.2.1⟩ : I), (⟨p.1.2, p.2.2⟩ : X)) : T) := by
      funext p
      exact hGeq _ p.2.1 _ p.2.2
    rw [this]
    exact continuous_subtype_val.comp (Gb.continuous.comp (by fun_prop))
  · intro t ht x hx
    rw [hGeq t ht x hx]
    exact (Gb _).2
  · intro x hx
    rw [hGeq 0 ⟨le_rfl, zero_le_one⟩ x hx]
    exact congrArg Subtype.val (hG0 ⟨x, hx⟩)
  · intro t ht x hx
    rw [hGeq t ht x (sphere_subset_closedBall hx)]
    exact congrArg Subtype.val (hGA ⟨t, ht⟩ ⟨⟨x, sphere_subset_closedBall hx⟩, hx⟩)

namespace AgreeAlong

variable {Z : Set T} {A B C : E → T} {β γ : ℝ → E → T}

/-- A homotopy agrees with its own boundary trace. -/
theorem of_homotopy {G : ℝ → E → T}
    (hG : ContinuousOn (fun p : ℝ × E => G p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1))
    (hGZ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (closedBall 0 1) Z) :
    AgreeAlong Z (G 0) (G 1) G :=
  ⟨G, hG, hGZ, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Enlarging the target set. -/
theorem mono {Z' : Set T} (h : AgreeAlong Z A B β) (hZ : Z ⊆ Z') : AgreeAlong Z' A B β := by
  obtain ⟨G, hG, hGZ, h0, h1, hb⟩ := h
  exact ⟨G, hG, fun t ht => (hGZ t ht).mono_right hZ, h0, h1, hb⟩

/-- **Transitivity**: if `A` and `B` agree along `β`, and `B` and `C` along `γ`, then `A` and `C`
agree along the concatenation. -/
theorem trans (h₁ : AgreeAlong Z A B β) (h₂ : AgreeAlong Z B C γ) :
    AgreeAlong Z A C (concat β γ) := by
  obtain ⟨G₁, hG₁, hZ₁, h₁0, h₁1, hb₁⟩ := h₁
  obtain ⟨G₂, hG₂, hZ₂, h₂0, h₂1, hb₂⟩ := h₂
  refine ⟨concat G₁ G₂, ?_, ?_, ?_, ?_, ?_⟩
  · -- paste the two halves on the closed sets `t ≤ 1/2` and `1/2 ≤ t`
    set S := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) 1
    have hS1 : ContinuousOn (fun p : ℝ × E => G₁ (2 * p.1) p.2)
        (S ∩ {p | p.1 ≤ 1 / 2}) := by
      refine hG₁.comp ((by fun_prop : Continuous fun p : ℝ × E => (2 * p.1, p.2)).continuousOn) ?_
      rintro ⟨t, x⟩ ⟨⟨⟨ht0, -⟩, hx⟩, ht⟩
      have h0 : 0 ≤ t := ht0
      have h1 : t ≤ 1 / 2 := ht
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, hx⟩
    have hS2 : ContinuousOn (fun p : ℝ × E => G₂ (2 * p.1 - 1) p.2)
        (S ∩ {p | 1 / 2 ≤ p.1}) := by
      refine hG₂.comp
        ((by fun_prop : Continuous fun p : ℝ × E => (2 * p.1 - 1, p.2)).continuousOn) ?_
      rintro ⟨t, x⟩ ⟨⟨⟨-, ht1⟩, hx⟩, ht⟩
      have h0 : 1 / 2 ≤ t := ht
      have h1 : t ≤ 1 := ht1
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, hx⟩
    have hcl1 : IsClosed {p : ℝ × E | p.1 ≤ 1 / 2} :=
      isClosed_le continuous_fst continuous_const
    have hcl2 : IsClosed {p : ℝ × E | 1 / 2 ≤ p.1} :=
      isClosed_le continuous_const continuous_fst
    have hunion : S = (S ∩ {p | p.1 ≤ 1 / 2}) ∪ (S ∩ {p | 1 / 2 ≤ p.1}) := by
      ext p
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hp
        rcases le_total p.1 (1 / 2) with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_
    · refine hS1.congr fun p hp => ?_
      exact concat_of_le hp.2 ▸ rfl
    · refine hS2.congr fun p hp => ?_
      rcases (show (1 / 2 : ℝ) ≤ p.1 from hp.2).lt_or_eq with h | h
      · exact concat_of_lt h ▸ rfl
      · -- at `t = 1/2` both halves give `B`
        have ht : p.1 = 1 / 2 := h.symm
        simp only [concat, ht, le_refl, ite_true]
        have hx : p.2 ∈ closedBall (0 : E) 1 := hp.1.2
        norm_num
        rw [h₁1 hx, h₂0 hx]
    · exact (isClosed_Icc.prod isClosed_closedBall).inter hcl1
    · exact (isClosed_Icc.prod isClosed_closedBall).inter hcl2
  · intro t ht x hx
    unfold concat
    split_ifs with h
    · exact hZ₁ _ ⟨by linarith [ht.1], by linarith⟩ hx
    · exact hZ₂ _ ⟨by linarith, by linarith [ht.2]⟩ hx
  · intro x hx
    simp only [concat, show (0 : ℝ) ≤ 1 / 2 by norm_num, ite_true, mul_zero]
    exact h₁0 hx
  · intro x hx
    simp only [concat, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ite_false]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact h₂1 hx
  · intro t ht x hx
    unfold concat
    split_ifs with h
    · exact hb₁ _ ⟨by linarith [ht.1], by linarith⟩ hx
    · exact hb₂ _ ⟨by linarith, by linarith [ht.2]⟩ hx


/-- Changing `A`, `B` on the ball and `β` on the sphere by equal functions. -/
theorem congr {A' B' : E → T} {β' : ℝ → E → T} (h : AgreeAlong Z A B β)
    (hA : EqOn A A' (closedBall 0 1)) (hB : EqOn B B' (closedBall 0 1))
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (β t) (β' t) (sphere 0 1)) : AgreeAlong Z A' B' β' := by
  obtain ⟨G, hG, hGZ, h0, h1, hb⟩ := h
  exact ⟨G, hG, hGZ, fun x hx => (h0 hx).trans (hA hx), fun x hx => (h1 hx).trans (hB hx),
    fun t ht x hx => (hb t ht hx).trans (hβ t ht hx)⟩

/-- The boundary homotopy starts at `A` and ends at `B`. -/
theorem bdry_zero (h : AgreeAlong Z A B β) : EqOn (β 0) A (sphere 0 1) := by
  obtain ⟨G, -, -, h0, -, hb⟩ := h
  intro x hx
  exact (hb 0 ⟨le_rfl, zero_le_one⟩ hx).symm.trans (h0 (sphere_subset_closedBall hx))

theorem bdry_one (h : AgreeAlong Z A B β) : EqOn (β 1) B (sphere 0 1) := by
  obtain ⟨G, -, -, -, h1, hb⟩ := h
  intro x hx
  exact (hb 1 ⟨zero_le_one, le_rfl⟩ hx).symm.trans (h1 (sphere_subset_closedBall hx))

/-- Pushing forward by a map `φ` continuous on `Z` with values in `Z'`. -/
theorem map {T' : Type*} [TopologicalSpace T'] {Z' : Set T'} {φ : T → T'}
    (hφ : ContinuousOn φ Z) (hφZ : MapsTo φ Z Z') (h : AgreeAlong Z A B β) :
    AgreeAlong Z' (φ ∘ A) (φ ∘ B) (fun t => φ ∘ β t) := by
  obtain ⟨G, hG, hGZ, h0, h1, hb⟩ := h
  refine ⟨fun t => φ ∘ G t, ?_, fun t ht => hφZ.comp (hGZ t ht), fun x hx => ?_,
    fun x hx => ?_, fun t ht x hx => ?_⟩
  · exact hφ.comp hG fun q hq => hGZ q.1 hq.1 hq.2
  · simp [h0 hx]
  · simp [h1 hx]
  · simp [hb t ht hx]

omit [NormedSpace ℝ E] in
/-- On the cylinder `ℝ × E` (max norm), the closed unit ball is `[-1,1] × closedBall 0 1`. -/
theorem mem_closedBall_prod {u : ℝ} {x : E} :
    ((u, x) : ℝ × E) ∈ closedBall (0 : ℝ × E) 1 ↔ |u| ≤ 1 ∧ ‖x‖ ≤ 1 := by
  simp [Prod.norm_def, Real.norm_eq_abs]

omit [NormedSpace ℝ E] in
theorem mem_sphere_prod {u : ℝ} {x : E} :
    ((u, x) : ℝ × E) ∈ sphere (0 : ℝ × E) 1 ↔
      (|u| ≤ 1 ∧ ‖x‖ ≤ 1) ∧ (|u| = 1 ∨ ‖x‖ = 1) := by
  simp only [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs]
  constructor
  · intro h
    refine ⟨⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _⟩, ?_⟩
    rcases le_total |u| ‖x‖ with hle | hle
    · exact Or.inr (by rw [max_eq_right hle] at h; exact h)
    · exact Or.inl (by rw [max_eq_left hle] at h; exact h)
  · rintro ⟨⟨hu, hx⟩, h | h⟩
    · exact le_antisymm (max_le hu hx) (h ▸ le_max_left _ _)
    · exact le_antisymm (max_le hu hx) (h ▸ le_max_right _ _)

/-- **Changing the boundary homotopy within its homotopy class rel endpoints.** If `A` and `B`
agree along `β`, and `S` is a homotopy (parameter `λ`) of boundary homotopies from `β` to `γ`,
fixed at the end points (`S λ 0 = A`, `S λ 1 = B` on the sphere), with values in `Z`, then `A` and
`B` agree along `γ`. Proof: homotopy extension on the cylinder `[0,1] × closedBall 0 1`, which is
the closed unit ball of `ℝ × E` after `t ↦ 2t − 1` ("agreement along `h` depends only on `h` up
to homotopy rel endpoints"). -/
theorem congr_bdry (h : AgreeAlong Z A B β) (S : ℝ → ℝ → E → T)
    (hS : ContinuousOn (fun q : ℝ × ℝ × E => S q.1 q.2.1 q.2.2)
      (Icc 0 1 ×ˢ Icc 0 1 ×ˢ sphere 0 1))
    (hSZ : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (S l t) (sphere 0 1) Z)
    (hS0 : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (S 0 t) (β t) (sphere 0 1))
    (hS1 : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (S 1 t) (γ t) (sphere 0 1))
    (hSA : ∀ l ∈ Icc (0 : ℝ) 1, EqOn (S l 0) A (sphere 0 1))
    (hSB : ∀ l ∈ Icc (0 : ℝ) 1, EqOn (S l 1) B (sphere 0 1)) :
    AgreeAlong Z A B γ := by
  classical
  obtain ⟨G, hG, hGZ, h0, h1, hb⟩ := h
  -- the cylinder coordinate `u = 2t − 1 ∈ [-1, 1]`
  set τ : ℝ → ℝ := fun u => (u + 1) / 2 with hτdef
  have hτc : Continuous τ := by rw [hτdef]; fun_prop
  have hτm : Continuous fun w : ℝ × E => (τ w.1, w.2) :=
    (hτc.comp continuous_fst).prodMk continuous_snd
  have hτ : ∀ {u : ℝ}, |u| ≤ 1 → τ u ∈ Icc (0 : ℝ) 1 := fun {u} hu => by
    rw [abs_le] at hu
    exact ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩
  let f : ℝ × E → T := fun w => G (τ w.1) w.2
  let H : ℝ → ℝ × E → T := fun l w =>
    if w.1 = -1 then A w.2 else if w.1 = 1 then B w.2 else S l (τ w.1) w.2
  -- on the lateral boundary, `H` is `S`
  have hHlat : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u x, |u| ≤ 1 → ‖x‖ = 1 → H l (u, x) = S l (τ u) x := by
    intro l hl u x hu hx
    have hxs : x ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hx
    simp only [H]
    split_ifs with h₁ h₂
    · rw [h₁, show τ (-1) = 0 by simp [τ]]
      exact (hSA l hl hxs).symm
    · rw [h₂, show τ 1 = 1 by norm_num [τ]]
      exact (hSB l hl hxs).symm
    · rfl
  have hHbot : ∀ l x, H l ((-1 : ℝ), x) = A x := fun l x => by simp [H]
  have hHtop : ∀ l x, H l ((1 : ℝ), x) = B x := fun l x => by
    simp [H, show (1 : ℝ) ≠ -1 by norm_num]
  have hf : ContinuousOn f (closedBall 0 1) := by
    refine hG.comp hτm.continuousOn fun w hw => ?_
    obtain ⟨u, x⟩ := w
    rw [mem_closedBall_prod] at hw
    exact ⟨hτ hw.1, mem_closedBall_zero_iff.2 hw.2⟩
  have hfZ : MapsTo f (closedBall 0 1) Z := fun w hw => by
    obtain ⟨u, x⟩ := w
    rw [mem_closedBall_prod] at hw
    exact hGZ _ (hτ hw.1) (mem_closedBall_zero_iff.2 hw.2)
  -- continuity of `H` on `[0,1] × ∂(cylinder)`, by pasting three closed pieces
  have hHc : ContinuousOn (fun q : ℝ × (ℝ × E) => H q.1 q.2) (Icc 0 1 ×ˢ sphere 0 1) := by
    set P₁ : Set (ℝ × (ℝ × E)) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2.1| ≤ 1 ∧ ‖q.2.2‖ = 1}
    set P₂ : Set (ℝ × (ℝ × E)) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 = -1 ∧ ‖q.2.2‖ ≤ 1}
    set P₃ : Set (ℝ × (ℝ × E)) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 = 1 ∧ ‖q.2.2‖ ≤ 1}
    have hcover : Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℝ × E) 1 = P₁ ∪ P₂ ∪ P₃ := by
      ext ⟨l, u, x⟩
      simp only [mem_prod, mem_sphere_prod, mem_union, P₁, P₂, P₃, mem_ofPred_eq]
      constructor
      · rintro ⟨hl, ⟨hu, hx⟩, h | h⟩
        · rcases abs_eq (zero_le_one' ℝ) |>.1 h with h' | h'
          · exact Or.inr ⟨hl, h', hx⟩
          · exact Or.inl (Or.inr ⟨hl, h', hx⟩)
        · exact Or.inl (Or.inl ⟨hl, hu, h⟩)
      · rintro ((⟨hl, hu, hx⟩ | ⟨hl, hu, hx⟩) | ⟨hl, hu, hx⟩)
        · exact ⟨hl, ⟨hu, hx.le⟩, Or.inr hx⟩
        · exact ⟨hl, ⟨by rw [hu]; norm_num, hx⟩, Or.inl (by rw [hu]; norm_num)⟩
        · exact ⟨hl, ⟨by rw [hu]; norm_num, hx⟩, Or.inl (by rw [hu]; norm_num)⟩
    have hu : Continuous fun q : ℝ × (ℝ × E) => q.2.1 := continuous_fst.comp continuous_snd
    have hx : Continuous fun q : ℝ × (ℝ × E) => ‖q.2.2‖ :=
      continuous_norm.comp (continuous_snd.comp continuous_snd)
    have hc1 : IsClosed P₁ :=
      ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le (continuous_abs.comp hu) continuous_const).inter
          (isClosed_eq hx continuous_const)))
    have hc2 : IsClosed P₂ :=
      ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_eq hu continuous_const).inter (isClosed_le hx continuous_const)))
    have hc3 : IsClosed P₃ :=
      ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_eq hu continuous_const).inter (isClosed_le hx continuous_const)))
    rw [hcover]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hc1 hc2) ?_
      (hc1.union hc2) hc3
    · -- lateral piece: `S`
      have : ContinuousOn (fun q : ℝ × (ℝ × E) => S q.1 (τ q.2.1) q.2.2) P₁ := by
        refine hS.comp (continuous_fst.prodMk ((hτc.comp hu).prodMk
          (continuous_snd.comp continuous_snd))).continuousOn fun q hq => ?_
        exact ⟨hq.1, hτ hq.2.1, mem_sphere_zero_iff_norm.2 hq.2.2⟩
      exact this.congr fun q hq => hHlat q.1 hq.1 q.2.1 q.2.2 hq.2.1 hq.2.2
    · -- bottom: `A`
      have hA : ContinuousOn A (closedBall 0 1) := by
        have := hG.comp (Continuous.continuousOn (f := fun x : E => ((0 : ℝ), x))
          (by fun_prop)) (fun x hx => ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
        exact this.congr fun x hx => (h0 hx).symm
      refine (hA.comp (f := fun q : ℝ × (ℝ × E) => q.2.2) (s := P₂)
        (continuous_snd.comp continuous_snd).continuousOn
        fun q hq => mem_closedBall_zero_iff.2 hq.2.2).congr ?_
      rintro ⟨l, u, x⟩ ⟨-, hu, -⟩
      have hu' : u = -1 := hu
      simp only [Function.comp_apply]
      rw [hu', hHbot]
    · -- top: `B`
      have hB : ContinuousOn B (closedBall 0 1) := by
        have := hG.comp (Continuous.continuousOn (f := fun x : E => ((1 : ℝ), x))
          (by fun_prop)) (fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
        exact this.congr fun x hx => (h1 hx).symm
      refine (hB.comp (f := fun q : ℝ × (ℝ × E) => q.2.2) (s := P₃)
        (continuous_snd.comp continuous_snd).continuousOn
        fun q hq => mem_closedBall_zero_iff.2 hq.2.2).congr ?_
      rintro ⟨l, u, x⟩ ⟨-, hu, -⟩
      have hu' : u = 1 := hu
      simp only [Function.comp_apply]
      rw [hu', hHtop]
  have hHZ : ∀ l ∈ Icc (0 : ℝ) 1, MapsTo (H l) (sphere 0 1) Z := by
    intro l hl w hw
    obtain ⟨u, x⟩ := w
    rw [mem_sphere_prod] at hw
    obtain ⟨⟨hu, hx⟩, h | h⟩ := hw
    · rcases abs_eq (zero_le_one' ℝ) |>.1 h with h' | h'
      · have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hx
        rw [h', hHtop, ← h1 hx']
        exact hGZ 1 ⟨zero_le_one, le_rfl⟩ hx'
      · have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hx
        rw [h', hHbot, ← h0 hx']
        exact hGZ 0 ⟨le_rfl, zero_le_one⟩ hx'
    · rw [hHlat l hl u x hu h]
      exact hSZ l hl _ (hτ hu) (mem_sphere_zero_iff_norm.2 h)
  have hH0 : EqOn (H 0) f (sphere 0 1) := by
    intro w hw
    obtain ⟨u, x⟩ := w
    rw [mem_sphere_prod] at hw
    obtain ⟨⟨hu, hx⟩, h | h⟩ := hw
    · rcases abs_eq (zero_le_one' ℝ) |>.1 h with h' | h'
      · rw [h', hHtop]
        simp only [f, show τ 1 = 1 by norm_num [τ]]
        exact (h1 (mem_closedBall_zero_iff.2 hx)).symm
      · rw [h', hHbot]
        simp only [f, show τ (-1) = 0 by simp [τ]]
        exact (h0 (mem_closedBall_zero_iff.2 hx)).symm
    · rw [hHlat 0 ⟨le_rfl, zero_le_one⟩ u x hu h]
      simp only [f]
      exact (hS0 _ (hτ hu) (mem_sphere_zero_iff_norm.2 h)).trans
        (hb _ (hτ hu) (mem_sphere_zero_iff_norm.2 h)).symm
  obtain ⟨G', hG', hG'Z, -, hG'b⟩ := exists_hep_ball hf hfZ hHc hHZ hH0
  -- the new homotopy is the top of the extension, read in the cylinder coordinate
  have hmem : ∀ {t : ℝ} {x : E}, t ∈ Icc (0 : ℝ) 1 → x ∈ closedBall (0 : E) 1 →
      ((2 * t - 1, x) : ℝ × E) ∈ closedBall (0 : ℝ × E) 1 := fun {t x} ht hx => by
    rw [mem_closedBall_prod, abs_le]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_closedBall_zero_iff.1 hx⟩
  have hmemS : ∀ {t : ℝ} {x : E}, t ∈ Icc (0 : ℝ) 1 → x ∈ sphere (0 : E) 1 →
      ((2 * t - 1, x) : ℝ × E) ∈ sphere (0 : ℝ × E) 1 := fun {t x} ht hx => by
    rw [mem_sphere_prod, abs_le]
    exact ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (mem_sphere_zero_iff_norm.1 hx).le⟩, Or.inr (mem_sphere_zero_iff_norm.1 hx)⟩
  have hτ' : ∀ t : ℝ, τ (2 * t - 1) = t := fun t => by simp only [τ]; ring
  refine ⟨fun t x => G' 1 (2 * t - 1, x), ?_, fun t ht x hx => hG'Z 1 ⟨zero_le_one, le_rfl⟩
    (hmem ht hx), fun x hx => ?_, fun x hx => ?_, fun t ht x hx => ?_⟩
  · exact hG'.comp (f := fun q : ℝ × E => ((1 : ℝ), (2 * q.1 - 1, q.2)))
      (by fun_prop : Continuous fun q : ℝ × E => ((1 : ℝ), (2 * q.1 - 1, q.2))).continuousOn
      fun q hq => ⟨⟨zero_le_one, le_rfl⟩, hmem hq.1 hq.2⟩
  · have hs : (((2 : ℝ) * 0 - 1, x) : ℝ × E) ∈ sphere (0 : ℝ × E) 1 := by
      rw [mem_sphere_prod]
      exact ⟨⟨by norm_num, mem_closedBall_zero_iff.1 hx⟩, Or.inl (by norm_num)⟩
    simp only
    rw [hG'b 1 ⟨zero_le_one, le_rfl⟩ hs, show (2 : ℝ) * 0 - 1 = -1 by norm_num, hHbot]
  · have hs : (((2 : ℝ) * 1 - 1, x) : ℝ × E) ∈ sphere (0 : ℝ × E) 1 := by
      rw [mem_sphere_prod]
      exact ⟨⟨by norm_num, mem_closedBall_zero_iff.1 hx⟩, Or.inl (by norm_num)⟩
    simp only
    rw [hG'b 1 ⟨zero_le_one, le_rfl⟩ hs, show (2 : ℝ) * 1 - 1 = 1 by norm_num, hHtop]
  · simp only
    rw [hG'b 1 ⟨zero_le_one, le_rfl⟩ (hmemS ht hx), hHlat 1 ⟨zero_le_one, le_rfl⟩ _ x
      (by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (mem_sphere_zero_iff_norm.1 hx), hτ']
    exact hS1 t ht hx

/-- **Changing the boundary path inside a convex parameter space.** Suppose the boundary
homotopies are `t ↦ Ω (γ t)` and `t ↦ Ω (γ' t)` for two paths `γ`, `γ'` in a convex set `P` of
parameters with the same end points, where `Ω v` maps the sphere into `Z` for every `v ∈ P`. If `A`
and `B` agree along the first, they agree along the second (straight-line homotopy of paths in
`P`, then `congr_bdry`). -/
theorem congr_path {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}
    (hP : Convex ℝ P) {Ω : V → E → T}
    (hΩ : ContinuousOn (fun q : V × E => Ω q.1 q.2) (P ×ˢ sphere 0 1))
    (hΩZ : ∀ v ∈ P, MapsTo (Ω v) (sphere 0 1) Z) {γ γ' : ℝ → V}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hγP : MapsTo γ (Icc 0 1) P) (hγ'P : MapsTo γ' (Icc 0 1) P)
    (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1) (h : AgreeAlong Z A B fun t => Ω (γ t)) :
    AgreeAlong Z A B fun t => Ω (γ' t) := by
  have hseg : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (1 - l) • γ t + l • γ' t ∈ P :=
    fun l hl t ht => hP (hγP ht) (hγ'P ht) (by linarith [hl.2]) hl.1 (by ring)
  refine congr_bdry h (fun l t => Ω ((1 - l) • γ t + l • γ' t)) ?_ ?_ ?_ ?_ ?_ ?_
  · refine hΩ.comp (f := fun q : ℝ × ℝ × E => ((1 - q.1) • γ q.2.1 + q.1 • γ' q.2.1, q.2.2))
      (s := Icc 0 1 ×ˢ Icc 0 1 ×ˢ sphere 0 1) ?_
      fun q hq => ⟨hseg q.1 hq.1 q.2.1 hq.2.1, hq.2.2⟩
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp continuous_snd).continuousOn
    refine ContinuousOn.add ?_ ?_
    · exact (continuous_const.sub continuous_fst).continuousOn.smul
        (hγ.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq => hq.2.1)
    · exact continuous_fst.continuousOn.smul
        (hγ'.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq => hq.2.1)
  · exact fun l hl t ht => hΩZ _ (hseg l hl t ht)
  · intro t ht x hx
    simp
  · intro t ht x hx
    simp
  · intro l hl x hx
    rw [← h0]
    simp only [← add_smul, sub_add_cancel, one_smul]
    exact h.bdry_zero hx
  · intro l hl x hx
    rw [← h1]
    simp only [← add_smul, sub_add_cancel, one_smul]
    exact h.bdry_one hx

end AgreeAlong

end R2

end TopComb.MW
