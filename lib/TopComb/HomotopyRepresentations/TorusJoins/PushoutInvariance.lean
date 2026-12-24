module

public import TopComb.AdditiveInvariant.Over.DoubleCylinder

/-!
# Homotopy invariance of pushouts along a cofibration

Let `k : Z₀ → Z₁` be a `G`-cofibration, `h : Z₂ → Z₂'` a `G`-homotopy equivalence and `l : Z₀ → Z₂`,
`l' : Z₀ → Z₂'` two `G`-maps such that `h ∘ l` is `G`-homotopic to `l'`. Then the pushouts
of `k` with `l` and with `l'` are `G`-homotopy equivalent. The pushouts are replaced by double
mapping cylinders.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

namespace TopComb.GSpaceCat

universe u

local notation "I" => unitInterval

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Homotopy equivalences -/

section Equivalences

variable {A B C D : GSpaceCat.{u} G}

theorem IsGHomotopyEquiv.comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsGHomotopyEquiv f)
    (hg : IsGHomotopyEquiv g) : IsGHomotopyEquiv (f ≫ g) := by
  obtain ⟨f', h₁, h₂⟩ := hf
  obtain ⟨g', h₃, h₄⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · have h : GHomotopic (f ≫ (g ≫ g') ≫ f') (f ≫ 𝟙 B ≫ f') :=
      (h₃.comp_right f').comp_left f
    rw [Category.id_comp] at h
    simpa only [Category.assoc] using h.trans h₁
  · have h : GHomotopic (g' ≫ (f' ≫ f) ≫ g) (g' ≫ 𝟙 B ≫ g) := (h₂.comp_right g).comp_left g'
    rw [Category.id_comp] at h
    simpa only [Category.assoc] using h.trans h₄

theorem IsGHomotopyEquiv.congr {f g : A ⟶ B} (hf : IsGHomotopyEquiv f) (h : GHomotopic f g) :
    IsGHomotopyEquiv g := by
  obtain ⟨f', h₁, h₂⟩ := hf
  exact ⟨f', (h.symm.comp_right f').trans h₁, (h.symm.comp_left f').trans h₂⟩

theorem IsGHomotopyEquiv.exists_symm {f : A ⟶ B} (hf : IsGHomotopyEquiv f) :
    ∃ g : B ⟶ A, IsGHomotopyEquiv g := by
  obtain ⟨g, h₁, h₂⟩ := hf
  exact ⟨g, f, h₂, h₁⟩

/-- If `g ∘ f` and `h ∘ g` are homotopy equivalences, then so is `f`. -/
theorem IsGHomotopyEquiv.of_comp_of_comp {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (hfg : IsGHomotopyEquiv (f ≫ g)) (hgh : IsGHomotopyEquiv (g ≫ h)) : IsGHomotopyEquiv f := by
  obtain ⟨s, h₁, h₂⟩ := hfg
  obtain ⟨r, h₃, -⟩ := hgh
  refine ⟨g ≫ s, by simpa only [Category.assoc] using h₁, ?_⟩
  have e₁ : GHomotopic ((g ≫ s ≫ f) ≫ (g ≫ h) ≫ r) ((g ≫ s ≫ f) ≫ 𝟙 B) := h₃.comp_left _
  have e₂ : GHomotopic (g ≫ (s ≫ f ≫ g) ≫ h ≫ r) (g ≫ 𝟙 C ≫ h ≫ r) :=
    (h₂.comp_right (h ≫ r)).comp_left g
  rw [Category.comp_id] at e₁
  rw [Category.id_comp] at e₂
  simp only [Category.assoc] at e₁ e₂ h₃ ⊢
  exact e₁.symm.trans (e₂.trans h₃)

end Equivalences

/-! ### Maps of double mapping cylinders -/

variable [LocallyCompactSpace G] {Z₀ Z₁ Z₂ Z₂' : GSpaceCat.{u} G} {k : Z₀ ⟶ Z₁}

/-- A path in the cylinder coordinate followed by a path in `Z₂`. -/
theorem exists_cylPath (l : Z₀ ⟶ Z₂) {W : Type*} [TopologicalSpace W] (c : C(W, ℝ)) (a : C(W, Z₀))
    (g : C(W, Z₂)) (h : ∀ w, c w = 1 → l.toFun (a w) = g w) :
    ∃ F : C(W, doubleCylinder k l),
      (∀ w, c w ≤ 1 → F w = cylPt k l (projIcc 0 1 zero_le_one (c w)) (a w)) ∧
      ∀ w, 1 ≤ c w → F w = (cylRight k l).toFun (g w) := by
  classical
  have hc : ∀ w, c w = 1 → cylPt k l (projIcc 0 1 zero_le_one (c w)) (a w) =
      (cylRight k l).toFun (g w) := fun w hw => by
    rw [hw, projIcc_right, ← h w hw]
    exact cylMid_one k l _
  refine ⟨⟨fun w => if c w ≤ 1 then cylPt k l (projIcc 0 1 zero_le_one (c w)) (a w) else
    (cylRight k l).toFun (g w), ?_⟩, fun w hw => ite_eq_left hw, fun w hw => ?_⟩
  · refine Continuous.if_le ?_ (by fun_prop) (by fun_prop) continuous_const hc
    exact (continuous_cylPt k l).comp
      (((continuous_projIcc (h := zero_le_one)).comp c.continuous).prodMk a.continuous)
  · rcases hw.eq_or_lt with hw | hw
    · exact (ite_eq_left hw.ge).trans (hc w hw.symm)
    · exact ite_eq_right hw.not_ge

theorem doubleCylinder_smul_eq {l : Z₀ ⟶ Z₂} {T : GSpaceCat.{u} G}
    {F : C(doubleCylinder k l, T)}
    (h₁ : ∀ (g : G) z, F ((cylLeft k l).toFun (g • z)) = g • F ((cylLeft k l).toFun z))
    (h₂ : ∀ (g : G) z, F ((cylRight k l).toFun (g • z)) = g • F ((cylRight k l).toFun z))
    (h₀ : ∀ (g : G) t a, F (cylPt k l t (g • a)) = g • F (cylPt k l t a)) (g : G) (m) :
    F (g • m) = g • F m := by
  induction m using doubleCylinder_cases with
  | h₁ z => rw [← (cylLeft k l).map_smul, h₁]
  | h₂ z => rw [← (cylRight k l).map_smul, h₂]
  | h₀ t a => rw [← cylPt_smul, h₀]

/-- The map of double cylinders given by a homotopy `Φ` from `l'` to `l`. -/
theorem exists_cylShift (l l' : Z₀ ⟶ Z₂) (Φ : C(I × Z₀, Z₂))
    (hG : ∀ t (g : G) a, Φ (t, g • a) = g • Φ (t, a)) (h0 : ∀ a, Φ (0, a) = l'.toFun a)
    (h1 : ∀ a, Φ (1, a) = l.toFun a) : ∃ f : doubleCylinder k l ⟶ doubleCylinder k l',
      (∀ z, f.toFun ((cylLeft k l).toFun z) = (cylLeft k l').toFun z) ∧
      (∀ z, f.toFun ((cylRight k l).toFun z) = (cylRight k l').toFun z) ∧
      (∀ (t : I) a, 2 * (t : ℝ) ≤ 1 → f.toFun (cylPt k l t a) =
        cylPt k l' (projIcc 0 1 zero_le_one (2 * t)) a) ∧
      ∀ (t : I) a, 1 ≤ 2 * (t : ℝ) → f.toFun (cylPt k l t a) =
        (cylRight k l').toFun (Φ (projIcc 0 1 zero_le_one (2 * t - 1), a)) := by
  obtain ⟨F, hF, hF'⟩ := exists_cylPath (k := k) l' (W := I × Z₀) ⟨fun p => 2 * p.1, by fun_prop⟩
    ⟨Prod.snd, continuous_snd⟩ (Φ.comp ⟨fun p => (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2),
      (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd⟩) (fun p hp => by
        change 2 * (p.1 : ℝ) = 1 at hp
        change _ = Φ (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2)
        rw [hp, sub_self, projIcc_left]
        exact (h0 _).symm)
  replace hF : ∀ (t : I) a, 2 * (t : ℝ) ≤ 1 → F (t, a) =
    cylPt k l' (projIcc 0 1 zero_le_one (2 * t)) a := fun t a h => hF (t, a) h
  replace hF' : ∀ (t : I) a, 1 ≤ 2 * (t : ℝ) → F (t, a) = (cylRight k l').toFun
    (Φ (projIcc 0 1 zero_le_one (2 * t - 1), a)) := fun t a h => hF' (t, a) h
  obtain ⟨f, hf₁, hf₂, hf₀⟩ := exists_cylDesc (k := k) (l := l) (cylLeft k l').toFun
    (cylRight k l').toFun F (fun a => by
      rw [hF _ _ (by simp), Icc.coe_zero, mul_zero, projIcc_left]
      exact cylMid_zero k l' a) (fun a => by
      rw [hF' _ _ (by norm_num), Icc.coe_one, show (2 * 1 - 1 : ℝ) = 1 by norm_num, projIcc_right]
      exact congrArg _ (h1 a))
  refine ⟨⟨f, doubleCylinder_smul_eq (fun g z => ?_) (fun g z => ?_) fun g t a => ?_⟩, hf₁, hf₂,
    fun t a h => (hf₀ t a).trans (hF t a h), fun t a h => (hf₀ t a).trans (hF' t a h)⟩
  · rw [hf₁, hf₁, (cylLeft k l').map_smul]
  · rw [hf₂, hf₂, (cylRight k l').map_smul]
  · rw [hf₀, hf₀]
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · rw [hF _ _ h, hF _ _ h, cylPt_smul]
    · rw [hF' _ _ h, hF' _ _ h, hG, (cylRight k l').map_smul]

/-- A homotopy between maps out of a double cylinder which is given on the cylinder by a path in
the cylinder coordinate followed by a path in `Z₂`. -/
theorem gHomotopic_of_cylPath {l : Z₀ ⟶ Z₂} {l' : Z₀ ⟶ Z₂'}
    {f₀ f₁ : doubleCylinder k l ⟶ doubleCylinder k l'} (R : C(I × Z₂, Z₂'))
    (hR : ∀ t (g : G) z, R (t, g • z) = g • R (t, z)) (c : C(I × I, ℝ)) (g : C((I × I) × Z₀, Z₂'))
    (hg : ∀ s t (x : G) a, g ((s, t), x • a) = x • g ((s, t), a))
    (hc : ∀ s t a, c (s, t) = 1 → l'.toFun a = g ((s, t), a)) (hc0 : ∀ s, c (s, 0) = 0)
    (hc1 : ∀ s, 1 ≤ c (s, 1)) (hgR : ∀ s a, g ((s, 1), a) = R (s, l.toFun a))
    (h₀ : ∀ z, f₀.toFun ((cylLeft k l).toFun z) = (cylLeft k l').toFun z)
    (h₀' : ∀ z, f₀.toFun ((cylRight k l).toFun z) = (cylRight k l').toFun (R (0, z)))
    (h₁ : ∀ z, f₁.toFun ((cylLeft k l).toFun z) = (cylLeft k l').toFun z)
    (h₁' : ∀ z, f₁.toFun ((cylRight k l).toFun z) = (cylRight k l').toFun (R (1, z)))
    (H₀ : ∀ t a, c (0, t) ≤ 1 → f₀.toFun (cylPt k l t a) =
      cylPt k l' (projIcc 0 1 zero_le_one (c (0, t))) a)
    (H₀' : ∀ t a, 1 ≤ c (0, t) → f₀.toFun (cylPt k l t a) =
      (cylRight k l').toFun (g ((0, t), a)))
    (H₁ : ∀ t a, c (1, t) ≤ 1 → f₁.toFun (cylPt k l t a) =
      cylPt k l' (projIcc 0 1 zero_le_one (c (1, t))) a)
    (H₁' : ∀ t a, 1 ≤ c (1, t) → f₁.toFun (cylPt k l t a) =
      (cylRight k l').toFun (g ((1, t), a))) : GHomotopic f₀ f₁ := by
  obtain ⟨F, hF, hF'⟩ := exists_cylPath (k := k) l' (c.comp ⟨Prod.fst, continuous_fst⟩)
    ⟨Prod.snd, continuous_snd⟩ g fun p => hc p.1.1 p.1.2 p.2
  replace hF : ∀ s t a, c (s, t) ≤ 1 → F ((s, t), a) =
    cylPt k l' (projIcc 0 1 zero_le_one (c (s, t))) a := fun s t a h => hF ((s, t), a) h
  replace hF' : ∀ s t a, 1 ≤ c (s, t) → F ((s, t), a) = (cylRight k l').toFun (g ((s, t), a)) :=
    fun s t a h => hF' ((s, t), a) h
  obtain ⟨H, hH₁, hH₂, hH₀⟩ := exists_cylDesc_homotopy (k := k) (l := l)
    ((cylLeft k l').toFun.comp ContinuousMap.snd) ((cylRight k l').toFun.comp R)
    (F.comp ⟨fun p => ((p.1, p.2.1), p.2.2), by fun_prop⟩) (fun s a => by
      change F ((s, 0), a) = (cylLeft k l').toFun (k.toFun a)
      rw [hF _ _ _ (by rw [hc0]; exact zero_le_one), hc0, projIcc_left]
      exact cylMid_zero k l' a) (fun s a => by
      change F ((s, 1), a) = (cylRight k l').toFun (R (s, l.toFun a))
      rw [hF' _ _ _ (hc1 s), hgR])
  replace hH₁ : ∀ s z, H (s, (cylLeft k l).toFun z) = (cylLeft k l').toFun z := hH₁
  replace hH₂ : ∀ s z, H (s, (cylRight k l).toFun z) = (cylRight k l').toFun (R (s, z)) := hH₂
  replace hH₀ : ∀ s t a, H (s, cylPt k l t a) = F ((s, t), a) := hH₀
  refine ⟨⟨H, fun m => ?_, fun m => ?_⟩, fun s x m => ?_⟩
  · change H (0, m) = f₀.toFun m
    induction m using doubleCylinder_cases with
    | h₁ z => rw [hH₁, h₀]
    | h₂ z => rw [hH₂, h₀']
    | h₀ t a =>
      rw [hH₀]
      rcases le_total (c (0, t)) 1 with h | h
      · rw [hF _ _ _ h, H₀ _ _ h]
      · rw [hF' _ _ _ h, H₀' _ _ h]
  · change H (1, m) = f₁.toFun m
    induction m using doubleCylinder_cases with
    | h₁ z => rw [hH₁, h₁]
    | h₂ z => rw [hH₂, h₁']
    | h₀ t a =>
      rw [hH₀]
      rcases le_total (c (1, t)) 1 with h | h
      · rw [hF _ _ _ h, H₁ _ _ h]
      · rw [hF' _ _ _ h, H₁' _ _ h]
  · change H (s, x • m) = x • H (s, m)
    induction m using doubleCylinder_cases with
    | h₁ z => rw [← (cylLeft k l).map_smul, hH₁, hH₁, (cylLeft k l').map_smul]
    | h₂ z => rw [← (cylRight k l).map_smul, hH₂, hH₂, hR, (cylRight k l').map_smul]
    | h₀ t a =>
      rw [← cylPt_smul, hH₀, hH₀]
      rcases le_total (c (s, t)) 1 with h | h
      · rw [hF _ _ _ h, hF _ _ _ h, cylPt_smul]
      · rw [hF' _ _ _ h, hF' _ _ _ h, hg, (cylRight k l').map_smul]

/-- The shift along a homotopy is a homotopy equivalence. -/
theorem isGHomotopyEquiv_cylShift {l l' : Z₀ ⟶ Z₂} (Φ : C(I × Z₀, Z₂))
    (hG : ∀ t (g : G) a, Φ (t, g • a) = g • Φ (t, a)) (h0 : ∀ a, Φ (0, a) = l'.toFun a)
    (h1 : ∀ a, Φ (1, a) = l.toFun a) {f : doubleCylinder k l ⟶ doubleCylinder k l'}
    (hf₁ : ∀ z, f.toFun ((cylLeft k l).toFun z) = (cylLeft k l').toFun z)
    (hf₂ : ∀ z, f.toFun ((cylRight k l).toFun z) = (cylRight k l').toFun z)
    (hf₀ : ∀ (t : I) a, 2 * (t : ℝ) ≤ 1 → f.toFun (cylPt k l t a) =
      cylPt k l' (projIcc 0 1 zero_le_one (2 * t)) a)
    (hf₀' : ∀ (t : I) a, 1 ≤ 2 * (t : ℝ) → f.toFun (cylPt k l t a) =
      (cylRight k l').toFun (Φ (projIcc 0 1 zero_le_one (2 * t - 1), a))) :
    IsGHomotopyEquiv f := by
  -- the composite of the shifts along a homotopy and its inverse is homotopic to the identity
  have key : ∀ (l l' : Z₀ ⟶ Z₂) (Φ Ψ : C(I × Z₀, Z₂)) (f : doubleCylinder k l ⟶ doubleCylinder k l')
      (f' : doubleCylinder k l' ⟶ doubleCylinder k l),
      (∀ t (g : G) a, Φ (t, g • a) = g • Φ (t, a)) → (∀ a, Φ (0, a) = l'.toFun a) →
      (∀ a, Φ (1, a) = l.toFun a) → (∀ t a, Ψ (unitInterval.symm t, a) = Φ (t, a)) →
      (∀ z, f.toFun ((cylLeft k l).toFun z) = (cylLeft k l').toFun z) →
      (∀ z, f.toFun ((cylRight k l).toFun z) = (cylRight k l').toFun z) →
      (∀ (t : I) a, 2 * (t : ℝ) ≤ 1 → f.toFun (cylPt k l t a) =
        cylPt k l' (projIcc 0 1 zero_le_one (2 * t)) a) →
      (∀ (t : I) a, 1 ≤ 2 * (t : ℝ) → f.toFun (cylPt k l t a) =
        (cylRight k l').toFun (Φ (projIcc 0 1 zero_le_one (2 * t - 1), a))) →
      (∀ z, f'.toFun ((cylLeft k l').toFun z) = (cylLeft k l).toFun z) →
      (∀ z, f'.toFun ((cylRight k l').toFun z) = (cylRight k l).toFun z) →
      (∀ (t : I) a, 2 * (t : ℝ) ≤ 1 → f'.toFun (cylPt k l' t a) =
        cylPt k l (projIcc 0 1 zero_le_one (2 * t)) a) →
      (∀ (t : I) a, 1 ≤ 2 * (t : ℝ) → f'.toFun (cylPt k l' t a) =
        (cylRight k l).toFun (Ψ (projIcc 0 1 zero_le_one (2 * t - 1), a))) →
      GHomotopic (𝟙 _) (f ≫ f') := by
    intro l l' Φ Ψ f f' hG h0 h1 hΨ hf₁ hf₂ hf₀ hf₀' hg₁ hg₂ hg₀ hg₀'
    refine gHomotopic_of_cylPath ⟨Prod.snd, continuous_snd⟩ (fun _ _ _ => rfl)
      ⟨fun p => (1 + 3 * (p.1 : ℝ)) * p.2, by fun_prop⟩ (Φ.comp ⟨fun p => (projIcc 0 1 zero_le_one
        (1 - min ((1 + 3 * (p.1.1 : ℝ)) * p.1.2 - 1) (2 - 2 * p.1.2)), p.2),
        (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd⟩)
      (fun s t x a => hG _ x a) (fun s t a h => ?_) (fun s => ?_) (fun s => ?_) (fun s a => ?_)
      (fun _ => rfl) (fun _ => rfl) (fun z => ?_) (fun z => ?_) (fun t a h => ?_) (fun t a h => ?_)
      (fun t a h => ?_) fun t a h => ?_
    · change (1 + 3 * (s : ℝ)) * t = 1 at h
      change _ = Φ (projIcc 0 1 zero_le_one
        (1 - min ((1 + 3 * (s : ℝ)) * t - 1) (2 - 2 * t)), a)
      rw [h, sub_self, min_eq_left (by linarith [t.2.2]), sub_zero, projIcc_right]
      exact (h1 a).symm
    · change (1 + 3 * (s : ℝ)) * (0 : ℝ) = 0
      ring
    · change 1 ≤ (1 + 3 * (s : ℝ)) * (1 : ℝ)
      linarith [s.2.1]
    · change Φ (projIcc 0 1 zero_le_one
        (1 - min ((1 + 3 * (s : ℝ)) * (1 : ℝ) - 1) (2 - 2 * (1 : ℝ))), a) = l.toFun a
      rw [min_eq_right (by linarith [s.2.1]), show (1 - (2 - 2 * 1) : ℝ) = 1 by norm_num,
        projIcc_right]
      exact h1 a
    · exact (congrArg f'.toFun (hf₁ z)).trans (hg₁ z)
    · exact (congrArg f'.toFun (hf₂ z)).trans (hg₂ z)
    · change cylPt k l t a = cylPt k l (projIcc 0 1 zero_le_one ((1 + 3 * (0 : ℝ)) * t)) a
      rw [show (1 + 3 * (0 : ℝ)) * t = t by ring, projIcc_val]
    · change 1 ≤ (1 + 3 * (0 : ℝ)) * t at h
      obtain rfl : t = 1 := le_antisymm unitInterval.le_one' (show (1 : ℝ) ≤ t by linarith)
      change cylPt k l 1 a = (cylRight k l).toFun (Φ (projIcc 0 1 zero_le_one
        (1 - min ((1 + 3 * (0 : ℝ)) * (1 : ℝ) - 1) (2 - 2 * (1 : ℝ))), a))
      rw [show (1 - min ((1 + 3 * (0 : ℝ)) * (1 : ℝ) - 1) (2 - 2 * (1 : ℝ))) = 1 by norm_num,
        projIcc_right]
      exact (cylMid_one k l a).trans (congrArg _ (h1 a).symm)
    · change (1 + 3 * (1 : ℝ)) * t ≤ 1 at h
      change f'.toFun (f.toFun _) = cylPt k l (projIcc 0 1 zero_le_one ((1 + 3 * (1 : ℝ)) * t)) a
      have h2 : (2 * (t : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
      rw [hf₀ _ _ h2.2, projIcc_of_mem _ h2, hg₀ _ _ (by change 2 * (2 * (t : ℝ)) ≤ 1; linarith)]
      congr 2
      change 2 * (2 * (t : ℝ)) = _
      ring
    · change 1 ≤ (1 + 3 * (1 : ℝ)) * t at h
      change f'.toFun (f.toFun _) = (cylRight k l).toFun (Φ (projIcc 0 1 zero_le_one
        (1 - min ((1 + 3 * (1 : ℝ)) * t - 1) (2 - 2 * t)), a))
      rcases le_total (2 * (t : ℝ)) 1 with h2 | h2
      · have h3 : (2 * (t : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], h2⟩
        rw [hf₀ _ _ h2, projIcc_of_mem _ h3, hg₀' _ _ (by change 1 ≤ 2 * (2 * (t : ℝ)); linarith)]
        congr 1
        have h4 : 2 * (2 * (t : ℝ)) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        change Ψ (projIcc 0 1 zero_le_one (2 * (2 * (t : ℝ)) - 1), a) = _
        rw [projIcc_of_mem _ h4, min_eq_left (by linarith), ← hΨ]
        congr 2
        have h5 : 1 - ((1 + 3 * (1 : ℝ)) * t - 1) ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith, by linarith⟩
        rw [projIcc_of_mem _ h5]
        apply Subtype.ext
        change 2 * (2 * (t : ℝ)) - 1 = 1 - (1 - ((1 + 3 * (1 : ℝ)) * t - 1))
        ring
      · rw [hf₀' _ _ h2, hg₂, min_eq_right (by linarith)]
        congr 4
        ring
  let Ψ : C(I × Z₀, Z₂) := Φ.comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩
  have hΨG : ∀ t (g : G) a, Ψ (t, g • a) = g • Ψ (t, a) := fun t g a => hG _ g a
  have hΨ0 : ∀ a, Ψ (0, a) = l.toFun a := fun a => by
    change Φ (unitInterval.symm 0, a) = _
    rw [unitInterval.symm_zero, h1]
  have hΨ1 : ∀ a, Ψ (1, a) = l'.toFun a := fun a => by
    change Φ (unitInterval.symm 1, a) = _
    rw [unitInterval.symm_one, h0]
  obtain ⟨f', hg₁, hg₂, hg₀, hg₀'⟩ := exists_cylShift (k := k) l' l Ψ hΨG hΨ0 hΨ1
  refine ⟨f', .symm ?_, .symm ?_⟩
  · refine key l l' Φ Ψ f f' hG h0 h1 (fun t a => ?_) hf₁ hf₂ hf₀ hf₀' hg₁ hg₂ hg₀ hg₀'
    change Φ (unitInterval.symm (unitInterval.symm t), a) = _
    rw [unitInterval.symm_symm]
  · exact key l' l Ψ Φ f' f hΨG hΨ0 hΨ1 (fun t a => rfl) hg₁ hg₂ hg₀ hg₀' hf₁ hf₂ hf₀ hf₀'

/-- The map of double cylinders induced by a map of `Z₂`. -/
theorem exists_cylPush {l : Z₀ ⟶ Z₂} {l' : Z₀ ⟶ Z₂'} (h : Z₂ ⟶ Z₂') (w : l ≫ h = l') :
    ∃ f : doubleCylinder k l ⟶ doubleCylinder k l',
      (∀ z, f.toFun ((cylLeft k l).toFun z) = (cylLeft k l').toFun z) ∧
      (∀ z, f.toFun ((cylRight k l).toFun z) = (cylRight k l').toFun (h.toFun z)) ∧
      ∀ t a, f.toFun (cylPt k l t a) = cylPt k l' t a := by
  subst w
  obtain ⟨f, hf₁, hf₂, hf₀⟩ := exists_cylDesc (k := k) (l := l) (cylLeft k (l ≫ h)).toFun
    ((cylRight k (l ≫ h)).toFun.comp h.toFun) ⟨_, continuous_cylPt k (l ≫ h)⟩
    (fun a => cylMid_zero k _ a) (fun a => cylMid_one k _ a)
  replace hf₂ : ∀ z, f ((cylRight k l).toFun z) = (cylRight k (l ≫ h)).toFun (h.toFun z) := hf₂
  replace hf₀ : ∀ t a, f (cylPt k l t a) = cylPt k (l ≫ h) t a := hf₀
  refine ⟨⟨f, doubleCylinder_smul_eq (fun g z => ?_) (fun g z => ?_) fun g t a => ?_⟩,
    hf₁, hf₂, hf₀⟩
  · rw [hf₁, hf₁, (cylLeft k _).map_smul]
  · rw [hf₂, hf₂, h.map_smul, (cylRight k _).map_smul]
  · rw [hf₀, hf₀, cylPt_smul]

/-- The map induced by a self-map of `Z₂` homotopic to the identity is a homotopy equivalence. -/
theorem isGHomotopyEquiv_cylPush_self {l l' : Z₀ ⟶ Z₂} {h : Z₂ ⟶ Z₂} (w : l ≫ h = l')
    (hh : GHomotopic (𝟙 _) h) {f : doubleCylinder k l ⟶ doubleCylinder k l'}
    (hf₁ : ∀ z, f.toFun ((cylLeft k l).toFun z) = (cylLeft k l').toFun z)
    (hf₂ : ∀ z, f.toFun ((cylRight k l).toFun z) = (cylRight k l').toFun (h.toFun z))
    (hf₀ : ∀ t a, f.toFun (cylPt k l t a) = cylPt k l' t a) : IsGHomotopyEquiv f := by
  subst w
  obtain ⟨H, hH⟩ := hh
  have H0 : ∀ z, H (0, z) = z := fun z => H.apply_zero z
  have H1 : ∀ z, H (1, z) = h.toFun z := fun z => H.apply_one z
  let Φ : C(I × Z₀, Z₂) := H.toContinuousMap.comp
    ⟨fun p => (unitInterval.symm p.1, l.toFun p.2), by fun_prop⟩
  have hΦ : ∀ t a, Φ (t, a) = H (unitInterval.symm t, l.toFun a) := fun _ _ => rfl
  have hΦG : ∀ t (g : G) a, Φ (t, g • a) = g • Φ (t, a) := fun t g a => by
    rw [hΦ, hΦ, l.map_smul, hH]
  have hΦ0 : ∀ a, Φ (0, a) = (l ≫ h).toFun a := fun a => by
    rw [hΦ, unitInterval.symm_zero, H1]
    rfl
  have hΦ1 : ∀ a, Φ (1, a) = l.toFun a := fun a => by rw [hΦ, unitInterval.symm_one, H0]
  obtain ⟨q, hq₁, hq₂, hq₀, hq₀'⟩ := exists_cylShift (k := k) l (l ≫ h) Φ hΦG hΦ0 hΦ1
  refine (isGHomotopyEquiv_cylShift Φ hΦG hΦ0 hΦ1 hq₁ hq₂ hq₀ hq₀').congr (.symm ?_)
  refine gHomotopic_of_cylPath (H.toContinuousMap.comp
      ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩) (fun t g z => hH _ g z)
    ⟨fun p => (1 + (p.1 : ℝ)) * p.2, by fun_prop⟩ (H.toContinuousMap.comp
      ⟨fun p => (projIcc 0 1 zero_le_one (2 - (1 + (p.1.1 : ℝ)) * p.1.2), l.toFun p.2),
        (continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)⟩)
    (fun s t x a => ?_) (fun s t a h' => ?_) (fun s => ?_) (fun s => ?_) (fun s a => ?_)
    hf₁ (fun z => ?_) hq₁ (fun z => ?_) (fun t a h' => ?_) (fun t a h' => ?_)
    (fun t a h' => ?_) fun t a h' => ?_
  · change H (_, l.toFun (x • a)) = x • H (_, l.toFun a)
    rw [l.map_smul, hH]
  · change (1 + (s : ℝ)) * t = 1 at h'
    change _ = H (projIcc 0 1 zero_le_one (2 - (1 + (s : ℝ)) * t), l.toFun a)
    rw [h', show (2 - 1 : ℝ) = 1 by norm_num, projIcc_right]
    exact (H1 _).symm
  · change (1 + (s : ℝ)) * (0 : ℝ) = 0
    ring
  · change 1 ≤ (1 + (s : ℝ)) * (1 : ℝ)
    linarith [s.2.1]
  · change H (projIcc 0 1 zero_le_one (2 - (1 + (s : ℝ)) * (1 : ℝ)), l.toFun a) =
      H (unitInterval.symm s, l.toFun a)
    congr 2
    rw [projIcc_of_mem _ (show 2 - (1 + (s : ℝ)) * (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [s.2.2], by linarith [s.2.1]⟩)]
    apply Subtype.ext
    change 2 - (1 + (s : ℝ)) * (1 : ℝ) = 1 - s
    ring
  · rw [hf₂]
    change _ = (cylRight k _).toFun (H (unitInterval.symm 0, z))
    rw [unitInterval.symm_zero, H1]
  · rw [hq₂]
    change _ = (cylRight k _).toFun (H (unitInterval.symm 1, z))
    rw [unitInterval.symm_one, H0]
  · change _ = cylPt k _ (projIcc 0 1 zero_le_one ((1 + (0 : ℝ)) * t)) a
    rw [hf₀, show (1 + (0 : ℝ)) * t = t by ring, projIcc_val]
  · change 1 ≤ (1 + (0 : ℝ)) * t at h'
    obtain rfl : t = 1 := le_antisymm unitInterval.le_one' (show (1 : ℝ) ≤ t by linarith)
    change _ = (cylRight k _).toFun (H (projIcc 0 1 zero_le_one
      (2 - (1 + (0 : ℝ)) * (1 : ℝ)), l.toFun a))
    rw [hf₀, show (2 - (1 + (0 : ℝ)) * (1 : ℝ)) = 1 by norm_num, projIcc_right]
    exact (cylMid_one k _ a).trans (congrArg _ (H1 _).symm)
  · change (1 + (1 : ℝ)) * t ≤ 1 at h'
    change _ = cylPt k _ (projIcc 0 1 zero_le_one ((1 + (1 : ℝ)) * t)) a
    rw [hq₀ _ _ (by linarith), show (1 + (1 : ℝ)) * t = 2 * t by ring]
  · change 1 ≤ (1 + (1 : ℝ)) * t at h'
    change _ = (cylRight k _).toFun (H (projIcc 0 1 zero_le_one (2 - (1 + (1 : ℝ)) * t), l.toFun a))
    rw [hq₀' _ _ (by linarith), hΦ]
    congr 3
    rw [projIcc_of_mem _ (show 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith [t.2.2]⟩), projIcc_of_mem _ (show 2 - (1 + (1 : ℝ)) * t ∈
        Icc (0 : ℝ) 1 from ⟨by linarith [t.2.2], by linarith⟩)]
    apply Subtype.ext
    change 1 - (2 * (t : ℝ) - 1) = _
    ring

/-- Double cylinders of homotopic data are homotopy equivalent. -/
theorem exists_doubleCylinder_equiv {l : Z₀ ⟶ Z₂} {l' : Z₀ ⟶ Z₂'} {h : Z₂ ⟶ Z₂'}
    (hh : IsGHomotopyEquiv h) (hl : GHomotopic (l ≫ h) l') :
    ∃ f : doubleCylinder k l ⟶ doubleCylinder k l', IsGHomotopyEquiv f := by
  obtain ⟨h', h₁, h₂⟩ := hh
  obtain ⟨a, ha₁, ha₂, ha₀⟩ := exists_cylPush (k := k) (l := l) h rfl
  obtain ⟨b, hb₁, hb₂, hb₀⟩ := exists_cylPush (k := k) (l := l ≫ h) h' rfl
  obtain ⟨c, hc₁, hc₂, hc₀⟩ := exists_cylPush (k := k) (l := (l ≫ h) ≫ h') h rfl
  have hab : IsGHomotopyEquiv (a ≫ b) := by
    refine isGHomotopyEquiv_cylPush_self (h := h ≫ h') (Category.assoc _ _ _).symm h₁.symm
      (fun z => ?_) (fun z => ?_) fun t x => ?_
    · exact (congrArg b.toFun (ha₁ z)).trans (hb₁ z)
    · exact (congrArg b.toFun (ha₂ z)).trans (hb₂ _)
    · exact (congrArg b.toFun (ha₀ t x)).trans (hb₀ t x)
  have hbc : IsGHomotopyEquiv (b ≫ c) := by
    refine isGHomotopyEquiv_cylPush_self (h := h' ≫ h) (Category.assoc _ _ _).symm h₂.symm
      (fun z => ?_) (fun z => ?_) fun t x => ?_
    · exact (congrArg c.toFun (hb₁ z)).trans (hc₁ z)
    · exact (congrArg c.toFun (hb₂ z)).trans (hc₂ _)
    · exact (congrArg c.toFun (hb₀ t x)).trans (hc₀ t x)
  obtain ⟨H, hH⟩ := hl.symm
  obtain ⟨q, hq₁, hq₂, hq₀, hq₀'⟩ := exists_cylShift (k := k) (l ≫ h) l' H.toContinuousMap hH
    H.apply_zero H.apply_one
  exact ⟨a ≫ q, (IsGHomotopyEquiv.of_comp_of_comp hab hbc).comp
    (isGHomotopyEquiv_cylShift H.toContinuousMap hH H.apply_zero H.apply_one hq₁ hq₂ hq₀ hq₀')⟩

/-- **Homotopy invariance of pushouts along a `G`-cofibration.** -/
theorem exists_pushout_equiv {P P' : GSpaceCat.{u} G} {l : Z₀ ⟶ Z₂} {l' : Z₀ ⟶ Z₂'}
    {j₁ : Z₁ ⟶ P} {j₂ : Z₂ ⟶ P} {j₁' : Z₁ ⟶ P'} {j₂' : Z₂' ⟶ P'} (hk : IsGCofibration k)
    (hP : IsPushout k l j₁ j₂) (hP' : IsPushout k l' j₁' j₂') {h : Z₂ ⟶ Z₂'}
    (hh : IsGHomotopyEquiv h) (hl : GHomotopic (l ≫ h) l') :
    ∃ f : P ⟶ P', IsGHomotopyEquiv f := by
  obtain ⟨p, hp, -⟩ := exists_isGHomotopyEquiv_doubleCylinder hk hP
  obtain ⟨p', hp', -⟩ := exists_isGHomotopyEquiv_doubleCylinder hk hP'
  obtain ⟨q, hq⟩ := hp.exists_symm
  obtain ⟨f, hf⟩ := exists_doubleCylinder_equiv (k := k) hh hl
  exact ⟨q ≫ f ≫ p', hq.comp (hf.comp hp')⟩

end TopComb.GSpaceCat
