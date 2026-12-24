module

public import TopComb.BurnsideRingLie.Restriction.MappingConeInvariants

/-!
# The homotopy invariance of mapping cones

The pointed `G`-homotopy type of the mapping cone `C(f)` depends only on the homotopy class of `f`,
and it does not change if `f` is composed with homotopy equivalences
(`TopComb.PointedGSpace.HomotopyEquivalent.cone`).

It follows that the universal additive invariant of a class of pointed `G`-spaces does not change if
one adds spaces of the homotopy type of objects of the class
(`TopComb.ConeGroup.homotopyTypeEquiv`). For example, the `G`-complexes with some finiteness
property and the spaces of their homotopy type have the same group; the second class contains the
mapping cones of maps which are not cellular.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

namespace TopComb

universe u v

namespace PointedGSpace

variable {G : Type v} [Group G] {X Y Z W : PointedGSpace.{u} G}

/-! ### Two out of six -/

theorem IsHomotopyEquivalence.of_homotopic {f f' : X ⟶ Y} (h : IsHomotopyEquivalence f)
    (hf : Homotopic f f') : IsHomotopyEquivalence f' := by
  obtain ⟨g, h₁, h₂⟩ := h
  exact ⟨g, (hf.symm.comp .rfl').trans h₁, (Homotopic.rfl'.comp hf.symm).trans h₂⟩

/-- If `f g` and `g h` are homotopy equivalences, then so is `g`. -/
theorem IsHomotopyEquivalence.middle {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    (h₁ : IsHomotopyEquivalence (f ≫ g)) (h₂ : IsHomotopyEquivalence (g ≫ h)) :
    IsHomotopyEquivalence g := by
  obtain ⟨a, -, ha⟩ := h₁
  obtain ⟨b, hb, -⟩ := h₂
  rw [← Category.assoc] at ha
  rw [Category.assoc] at hb
  -- `a f` is a left inverse and `h b` a right inverse
  have h : Homotopic (h ≫ b) (a ≫ f) := by
    have h₃ := ha.comp (Homotopic.rfl' (f := h ≫ b))
    have h₄ := (Homotopic.rfl' (f := a ≫ f)).comp hb
    simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₃ h₄
    exact h₃.symm.trans h₄
  exact ⟨a ≫ f, (Homotopic.rfl'.comp h.symm).trans hb, ha⟩

/-- If `f` is a homotopy equivalence and `f g ≃ 1`, then `g` is a homotopy equivalence. -/
theorem IsHomotopyEquivalence.of_comp_homotopic_id {f : X ⟶ Y} {g : Y ⟶ X}
    (h : IsHomotopyEquivalence f) (hfg : Homotopic (f ≫ g) (𝟙 X)) : IsHomotopyEquivalence g := by
  obtain ⟨f', h₁, h₂⟩ := h
  have h₃ : Homotopic f' g := by
    have h₄ := (Homotopic.rfl' (f := f')).comp hfg
    have h₅ := h₂.comp (Homotopic.rfl' (f := g))
    simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₄ h₅
    exact h₄.symm.trans h₅
  exact IsHomotopyEquivalence.of_homotopic ⟨f, h₂, h₁⟩ h₃

/-! ### Paths in mapping cones -/

/-- The path in `C(f)` which runs, for `0 ≤ r ≤ 1`, through the points `[x, r]` and, for
`1 ≤ r ≤ 2`, through the points `H(r - 1, x)` of `Y`. -/
def track (f : X ⟶ Y) (H : I × X → Y) (r : ℝ) (x : X) : cone f :=
  if r ≤ 1 then conePoint f x (projIcc 0 1 zero_le_one r)
  else (map (coneIncl f)).1 (H (projIcc 0 1 zero_le_one (r - 1), x))

section Track

variable {f : X ⟶ Y} {H : I × X → Y} (hH : Continuous H) (h0 : ∀ x, H (0, x) = (map f).1 x)

theorem track_of_le {r : ℝ} (hr : r ≤ 1) (x : X) :
    track f H r x = conePoint f x (projIcc 0 1 zero_le_one r) := ite_eq_left hr

include h0 in
theorem track_of_ge {r : ℝ} (hr : 1 ≤ r) (x : X) :
    track f H r x = (map (coneIncl f)).1 (H (projIcc 0 1 zero_le_one (r - 1), x)) := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [track_of_le le_rfl, projIcc_unit_one, conePoint_one, sub_self, projIcc_unit_zero, h0]
  · exact ite_eq_right (not_le.2 hr)

include hH h0 in
theorem continuous_track : Continuous fun p : ℝ × X ↦ track f H p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × X ↦ conePoint f p.2 (projIcc 0 1 zero_le_one p.1) :=
    (continuous_conePoint f).comp (continuous_snd.prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_fst))
  have h2 : Continuous fun p : ℝ × X ↦
      (map (coneIncl f)).1 (H (projIcc 0 1 zero_le_one (p.1 - 1), p.2)) :=
    (map (coneIncl f)).1.continuous.comp (hH.comp (((continuous_projIcc (h := zero_le_one)).comp
      (continuous_fst.sub continuous_const)).prodMk continuous_snd))
  refine h1.if_le h2 continuous_fst continuous_const fun p hp ↦ ?_
  rw [← track_of_le hp.le, track_of_ge h0 hp.ge]

theorem track_zero (x : X) : track f H 0 x = (cone f).pt := by
  rw [track_of_le zero_le_one, projIcc_unit_zero, conePoint_zero]

theorem track_one (x : X) : track f H 1 x = (map (coneIncl f)).1 ((map f).1 x) := by
  rw [track_of_le le_rfl, projIcc_unit_one, conePoint_one]

theorem track_pt (hpt : ∀ t, H (t, X.pt) = Y.pt) (r : ℝ) : track f H r X.pt = (cone f).pt := by
  unfold track
  split_ifs
  · exact conePoint_pt _ _
  · rw [hpt]
    rfl

theorem smul_track (hG : ∀ t (g : G) x, H (t, g • x) = g • H (t, x)) (r : ℝ) (g : G) (x : X) :
    track f H r (g • x) = g • track f H r x := by
  unfold track
  split_ifs
  · rfl
  · rw [hG]
    rfl

end Track

/-- Pointed `G`-maps out of a mapping cone. -/
def coneDesc (f : X ⟶ Y) (P : X → I → W) (q : Y ⟶ W)
    (hP : Continuous fun p : X × I ↦ P p.1 p.2) (hPG : ∀ (g : G) x t, P (g • x) t = g • P x t)
    (h0 : ∀ x, P x 0 = W.pt) (hx : ∀ t, P X.pt t = W.pt)
    (h1 : ∀ x, P x 1 = (map q).1 ((map f).1 x)) :
    cone f ⟶ W :=
  MappingCone.desc X.smul_pt (map f) P (map q).1 (fun x ↦ (h0 x).trans (map q).2.symm)
    (fun t ↦ (hx t).trans (map q).2.symm) h1 hP (map q).1.continuous hPG (map q).1.map_smul
    (map q).2

variable {f f' : X ⟶ Y}

/-- The map `C(f) → C(f')` of a homotopy `H : f' ≃ f`. -/
def coneOfHomotopy (f f' : X ⟶ Y) (K : EquivariantHomotopy (map f').1 (map f).1)
    (hK : ∀ s, K (s, X.pt) = Y.pt) : cone f ⟶ cone f' :=
  coneDesc f (fun x t ↦ track f' K (2 * (t : ℝ)) x) (coneIncl f')
    ((continuous_track K.continuous K.apply_zero).comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst))
    (fun g x t ↦ smul_track (fun t g x ↦ K.map_smul t g x) _ g x)
    (fun x ↦ by simpa using track_zero (f := f') (H := K) x) (fun t ↦ track_pt hK _)
    (fun x ↦ by
      rw [Icc.coe_one, mul_one, track_of_ge K.apply_zero one_le_two]
      norm_num)

theorem coneOfHomotopy_conePoint (K : EquivariantHomotopy (map f').1 (map f).1)
    (hK : ∀ s, K (s, X.pt) = Y.pt) (x : X) (t : I) :
    (map (coneOfHomotopy f f' K hK)).1 (conePoint f x t) = track f' K (2 * (t : ℝ)) x := rfl

theorem coneOfHomotopy_coneIncl (K : EquivariantHomotopy (map f').1 (map f).1)
    (hK : ∀ s, K (s, X.pt) = Y.pt) (y : Y) :
    (map (coneOfHomotopy f f' K hK)).1 ((map (coneIncl f)).1 y) = (map (coneIncl f')).1 y := rfl

/-- The composite of the maps `C(f) → C(f') → C(f)` of a homotopy and its inverse is homotopic to
the identity. -/
theorem coneOfHomotopy_comp (K : EquivariantHomotopy (map f').1 (map f).1)
    (L : EquivariantHomotopy (map f).1 (map f').1) (hKL : ∀ t x, K (t, x) = L (σ t, x))
    (hK : ∀ s, K (s, X.pt) = Y.pt) (hL : ∀ s, L (s, X.pt) = Y.pt) :
    Homotopic (coneOfHomotopy f f' K hK ≫ coneOfHomotopy f' f L hL) (𝟙 _) := by
  have hc := continuous_track (f := f) L.continuous L.apply_zero
  let ρ : I → I → ℝ := fun s t ↦ (s : ℝ) * t + (1 - s) * min (4 * (t : ℝ)) (3 - 2 * t)
  refine cone_homotopic_of f (fun s x t ↦ track f L (ρ s t) x)
    (fun _ y ↦ (map (coneIncl f)).1 y) ?_ ((map (coneIncl f)).1.continuous.comp continuous_snd)
    (fun g s x t ↦ smul_track (fun t g x ↦ L.map_smul t g x) _ g x) (fun _ _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun s x ↦ ?_) (fun s t ↦ track_pt hL _) (fun s x ↦ ?_) (fun x t ↦ ?_)
    (fun x t ↦ ?_) (fun _ ↦ rfl) fun _ ↦ rfl
  · have : Continuous fun p : I × (X × I) ↦ (ρ p.1 p.2.2, p.2.1) := by
      dsimp only [ρ]
      fun_prop
    exact hc.comp this
  · have : ρ s 0 = 0 := by simp [ρ]
    rw [this, track_zero]
  · have : ρ s 1 = 1 := by
      simp only [ρ, Icc.coe_one]
      norm_num
    rw [this, track_one]
  · have h0 : ρ 0 t = min (4 * (t : ℝ)) (3 - 2 * t) := by simp [ρ]
    change _ = (map (coneOfHomotopy f' f L hL)).1 (track f' K (2 * (t : ℝ)) x)
    rw [h0]
    have ht0 := t.2.1
    have ht1 := t.2.2
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · rw [min_eq_left (by linarith), track_of_le h, coneOfHomotopy_conePoint,
        projIcc_of_mem _ ⟨by linarith, h⟩]
      congr 1
      change _ = 2 * (2 * (t : ℝ))
      ring
    · rw [min_eq_right (by linarith), track_of_ge K.apply_zero h, track_of_ge L.apply_zero
        (by linarith), coneOfHomotopy_coneIncl, hKL]
      congr 3
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      refine Subtype.ext ?_
      rw [coe_symm_eq]
      change 3 - 2 * (t : ℝ) - 1 = 1 - (2 * (t : ℝ) - 1)
      ring
  · have h1 : ρ 1 t = t := by simp [ρ]
    rw [h1, track_of_le t.2.2, projIcc_val]
    rfl

/-- **Homotopic maps have homotopy equivalent mapping cones.** -/
theorem isHomotopyEquivalence_coneOfHomotopy (K : EquivariantHomotopy (map f').1 (map f).1)
    (hK : ∀ s, K (s, X.pt) = Y.pt) : IsHomotopyEquivalence (coneOfHomotopy f f' K hK) := by
  refine ⟨coneOfHomotopy f' f K.symm fun s ↦ hK (σ s), coneOfHomotopy_comp _ _ (fun t x ↦ ?_) _ _,
    coneOfHomotopy_comp _ _ (fun t x ↦ rfl) _ _⟩
  change K (t, x) = K (σ (σ t), x)
  rw [symm_symm]

/-! ### Composition with homotopy equivalences -/

/-- If `u : X → X` is homotopic to the identity, then `C(u f) → C(f)` is an equivalence. -/
theorem isHomotopyEquivalence_coneMap_left_self {f f' : X ⟶ Y} {u : X ⟶ X}
    (hu : Homotopic u (𝟙 X)) (h : u ≫ f = f' ≫ 𝟙 Y) :
    IsHomotopyEquivalence (coneMap f' f u (𝟙 Y) h) := by
  obtain rfl : u ≫ f = f' := h.trans (Category.comp_id _)
  obtain ⟨K, hK⟩ := hu
  let K' : EquivariantHomotopy (map (u ≫ f)).1 (map f).1 :=
    ⟨⟨(map f).1.toContinuousMap.comp K.toContinuousMap,
      fun x ↦ congrArg (map f).1 (K.apply_zero x), fun x ↦ congrArg (map f).1 (K.apply_one x)⟩,
      fun s g x ↦ (congrArg (map f).1 (K.map_smul s g x)).trans ((map f).1.map_smul _ _)⟩
  have hK' : ∀ s, K' (s, X.pt) = Y.pt := fun s ↦ (congrArg (map f).1 (hK s)).trans (map f).2
  refine IsHomotopyEquivalence.of_comp_homotopic_id
    (isHomotopyEquivalence_coneOfHomotopy K' hK') ?_
  let κ : I → I → I := fun s t ↦ projIcc 0 1 zero_le_one ((s : ℝ) + (1 - s) * (2 * t - 1))
  let μ : I → I → I := fun s t ↦
    projIcc 0 1 zero_le_one ((s : ℝ) * t + (1 - s) * min 1 (2 * (t : ℝ)))
  refine cone_homotopic_of f (fun s x t ↦ conePoint f (K (κ s t, x)) (μ s t))
    (fun _ y ↦ (map (coneIncl f)).1 y) ?_ ((map (coneIncl f)).1.continuous.comp continuous_snd)
    (fun g s x t ↦ congrArg (conePoint f · _) (K.map_smul _ g x)) (fun _ _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun s x ↦ ?_) (fun s t ↦ ?_) (fun s x ↦ ?_) (fun x t ↦ ?_)
    (fun x t ↦ ?_) (fun _ ↦ rfl) fun _ ↦ rfl
  · refine (continuous_conePoint f).comp ((K.continuous.comp (Continuous.prodMk ?_
      (continuous_fst.comp continuous_snd))).prodMk ?_)
    · exact (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)
    · exact (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)
  · have : μ s 0 = 0 := by simp [μ]
    rw [this, conePoint_zero]
  · rw [hK, conePoint_pt]
  · have h1 : μ s 1 = 1 := by simp [μ]
    have h2 : κ s 1 = 1 := by
      have : (s : ℝ) + (1 - s) * (2 * ((1 : I) : ℝ) - 1) = 1 := by
        rw [Icc.coe_one]
        ring
      simp only [κ, this, projIcc_unit_one]
    rw [h1, h2, conePoint_one, K.apply_one]
    rfl
  · have h1 : μ 0 t = projIcc 0 1 zero_le_one (min 1 (2 * (t : ℝ))) := by simp [μ]
    have h2 : κ 0 t = projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) := by simp [κ]
    change _ = (map (coneMap (u ≫ f) f u (𝟙 Y) h)).1 (track (u ≫ f) K' (2 * (t : ℝ)) x)
    rw [h1, h2]
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · rw [min_eq_right h, track_of_le h, projIcc_of_le_left _ (by linarith)]
      exact congrArg (conePoint f · _) (K.apply_zero x)
    · rw [min_eq_left h, track_of_ge K'.apply_zero h, projIcc_unit_one, conePoint_one]
      rfl
  · have h1 : μ 1 t = t := by simp [μ]
    have h2 : κ 1 t = 1 := by simp [κ]
    rw [h1, h2, K.apply_one]
    rfl

/-- If `v : Y → Y` is homotopic to the identity, then `C(f) → C(f v)` is an equivalence. -/
theorem isHomotopyEquivalence_coneMap_right_self {f f' : X ⟶ Y} {v : Y ⟶ Y}
    (hv : Homotopic (𝟙 Y) v) (h : 𝟙 X ≫ f' = f ≫ v) :
    IsHomotopyEquivalence (coneMap f f' (𝟙 X) v h) := by
  obtain rfl : f' = f ≫ v := (Category.id_comp _).symm.trans h
  obtain ⟨K, hK⟩ := hv
  let K' : EquivariantHomotopy (map f).1 (map (f ≫ v)).1 :=
    ⟨⟨K.toContinuousMap.comp ((ContinuousMap.id I).prodMap (map f).1.toContinuousMap),
      fun x ↦ K.apply_zero _, fun x ↦ K.apply_one _⟩,
      fun s g x ↦ (congrArg (fun y ↦ K (s, y)) ((map f).1.map_smul g x)).trans (K.map_smul _ _ _)⟩
  have hK' : ∀ s, K' (s, X.pt) = Y.pt := fun s ↦
    (congrArg (fun y ↦ K (s, y)) (map f).2).trans (hK s)
  have he := isHomotopyEquivalence_coneOfHomotopy K' hK'
  obtain ⟨e', h₁, h₂⟩ := he
  have hh : Homotopic (coneMap f (f ≫ v) (𝟙 X) v (Category.id_comp _) ≫
      coneOfHomotopy (f ≫ v) f K' hK') (𝟙 _) := by
    refine cone_homotopic_of f (fun s x t ↦ track f K' ((2 - (s : ℝ)) * t) x)
      (fun s y ↦ (map (coneIncl f)).1 (K (σ s, y))) ?_ ?_
      (fun g s x t ↦ smul_track (fun t g x ↦ K'.map_smul t g x) _ g x)
      (fun g s y ↦ (congrArg (map (coneIncl f)).1 (K.map_smul _ g y)).trans
        ((map (coneIncl f)).1.map_smul _ _))
      (fun s ↦ congrArg (map (coneIncl f)).1 (hK _)) (fun s x ↦ ?_) (fun s t ↦ track_pt hK' _)
      (fun s x ↦ ?_) (fun x t ↦ ?_) (fun x t ↦ ?_) (fun y ↦ ?_) fun y ↦ ?_
    · have : Continuous fun p : I × (X × I) ↦ ((2 - (p.1 : ℝ)) * p.2.2, p.2.1) := by fun_prop
      exact (continuous_track K'.continuous K'.apply_zero).comp this
    · exact (map (coneIncl f)).1.continuous.comp (K.continuous.comp
        ((continuous_symm.comp continuous_fst).prodMk continuous_snd))
    · rw [Icc.coe_zero, mul_zero, track_zero]
    · have hs := s.2.2
      rw [Icc.coe_one, mul_one, track_of_ge K'.apply_zero (by linarith),
        projIcc_of_mem _ ⟨by linarith, by linarith [s.2.1]⟩]
      refine congrArg (map (coneIncl f)).1 (congrArg (fun r : I ↦ K (r, (map f).1 x)) ?_)
      refine Subtype.ext ?_
      rw [coe_symm_eq]
      change 2 - (s : ℝ) - 1 = 1 - s
      ring
    · rw [Icc.coe_zero, sub_zero]
      rfl
    · rw [Icc.coe_one]
      norm_num
      rw [track_of_le t.2.2, projIcc_val]
      rfl
    · rw [symm_zero, K.apply_one]
      rfl
    · rw [symm_one, K.apply_zero]
      rfl
  -- `e' ≃ C(f) → C(f v)`
  have h₃ := hh.comp (Homotopic.rfl' (f := e'))
  have h₄ := (Homotopic.rfl' (f := coneMap f (f ≫ v) (𝟙 X) v (Category.id_comp _))).comp h₁
  simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₃ h₄
  exact IsHomotopyEquivalence.of_homotopic ⟨_, h₂, h₁⟩ (h₃.symm.trans h₄)

theorem IsHomotopyEquivalence.of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsHomotopyEquivalence f)
    (h : IsHomotopyEquivalence (f ≫ g)) : IsHomotopyEquivalence g := by
  obtain ⟨f', h₁, h₂⟩ := hf
  have h₃ := h₂.comp (Homotopic.rfl' (f := g))
  simp only [Category.assoc, Category.id_comp] at h₃
  exact (IsHomotopyEquivalence.comp ⟨f, h₂, h₁⟩ h).of_homotopic h₃

theorem IsHomotopyEquivalence.of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsHomotopyEquivalence g)
    (h : IsHomotopyEquivalence (f ≫ g)) : IsHomotopyEquivalence f := by
  obtain ⟨g', h₁, h₂⟩ := hg
  have h₃ := (Homotopic.rfl' (f := f)).comp h₁
  rw [Category.comp_id, ← Category.assoc] at h₃
  exact (h.comp ⟨g, h₂, h₁⟩).of_homotopic h₃

theorem coneMap_comp {X' X'' Y' Y'' : PointedGSpace.{u} G} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {f'' : X'' ⟶ Y''} {a : X ⟶ X'} {b : Y ⟶ Y'} {a' : X' ⟶ X''} {b' : Y' ⟶ Y''}
    (h : a ≫ f' = f ≫ b) (h' : a' ≫ f'' = f' ≫ b') :
    coneMap f f' a b h ≫ coneMap f' f'' a' b' h' = coneMap f f'' (a ≫ a') (b ≫ b') (by
      rw [Category.assoc, h', reassoc_of% h]) :=
  cone_hom_ext _ (fun _ _ ↦ rfl) fun _ ↦ rfl

/-- For a homotopy equivalence `a : X' → X` the map `C(a f) → C(f)` is a homotopy equivalence. -/
theorem IsHomotopyEquivalence.coneMap_left {X' : PointedGSpace.{u} G} {a : X' ⟶ X}
    (ha : IsHomotopyEquivalence a) (f : X ⟶ Y) :
    IsHomotopyEquivalence (coneMap (a ≫ f) f a (𝟙 Y) (Category.comp_id _).symm) := by
  obtain ⟨b, h₁, h₂⟩ := ha
  have h₃ : IsHomotopyEquivalence (coneMap (b ≫ a ≫ f) (a ≫ f) b (𝟙 Y) (Category.comp_id _).symm ≫
      coneMap (a ≫ f) f a (𝟙 Y) (Category.comp_id _).symm) := by
    rw [coneMap_comp]
    simp only [Category.comp_id]
    exact isHomotopyEquivalence_coneMap_left_self h₂ _
  have h₄ : IsHomotopyEquivalence (coneMap (a ≫ b ≫ a ≫ f) (b ≫ a ≫ f) a (𝟙 Y)
      (Category.comp_id _).symm ≫ coneMap (b ≫ a ≫ f) (a ≫ f) b (𝟙 Y)
        (Category.comp_id _).symm) := by
    rw [coneMap_comp]
    simp only [Category.comp_id]
    exact isHomotopyEquivalence_coneMap_left_self h₁ _
  exact (h₄.middle h₃).of_comp_left h₃

/-- For a homotopy equivalence `b : Y → Y'` the map `C(f) → C(f b)` is a homotopy equivalence. -/
theorem IsHomotopyEquivalence.coneMap_right {Y' : PointedGSpace.{u} G} {b : Y ⟶ Y'}
    (hb : IsHomotopyEquivalence b) (f : X ⟶ Y) :
    IsHomotopyEquivalence (coneMap f (f ≫ b) (𝟙 X) b (Category.id_comp _)) := by
  obtain ⟨c, h₁, h₂⟩ := hb
  have h₃ : IsHomotopyEquivalence (coneMap f (f ≫ b) (𝟙 X) b (Category.id_comp _) ≫
      coneMap (f ≫ b) ((f ≫ b) ≫ c) (𝟙 X) c (Category.id_comp _)) := by
    rw [coneMap_comp]
    simp only [Category.comp_id]
    exact isHomotopyEquivalence_coneMap_right_self h₁.symm _
  have h₄ : IsHomotopyEquivalence (coneMap (f ≫ b) ((f ≫ b) ≫ c) (𝟙 X) c (Category.id_comp _) ≫
      coneMap ((f ≫ b) ≫ c) (((f ≫ b) ≫ c) ≫ b) (𝟙 X) b (Category.id_comp _)) := by
    rw [coneMap_comp]
    simp only [Category.comp_id]
    exact isHomotopyEquivalence_coneMap_right_self h₂.symm _
  exact (h₃.middle h₄).of_comp_right h₃

/-- **The homotopy invariance of the mapping cone**: if `a : X → X'` and `b : Y → Y'` are homotopy
equivalences and `f b ≃ a f'`, then `C(f) ≃ C(f')`. -/
theorem HomotopyEquivalent.cone {X' Y' : PointedGSpace.{u} G} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (ha : IsHomotopyEquivalence a) (hb : IsHomotopyEquivalence b)
    (h : Homotopic (f ≫ b) (a ≫ f')) :
    HomotopyEquivalent (PointedGSpace.cone f) (PointedGSpace.cone f') := by
  obtain ⟨K, hK⟩ := h.symm
  exact ((HomotopyEquivalent.trans ⟨_, hb.coneMap_right f⟩
    ⟨_, isHomotopyEquivalence_coneOfHomotopy K hK⟩)).trans ⟨_, ha.coneMap_left f'⟩

/-- A cofibration sequence `X → Y → Z` can be replaced by homotopy equivalent spaces. -/
theorem IsCofibrationSequence.exists_congr {X' Y' Z' : PointedGSpace.{u} G} {f : X ⟶ Y}
    {p : Y ⟶ Z} (h : IsCofibrationSequence f p) (hX : HomotopyEquivalent X X')
    (hY : HomotopyEquivalent Y Y') (hZ : HomotopyEquivalent Z Z') :
    ∃ (f' : X' ⟶ Y') (p' : Y' ⟶ Z'), IsCofibrationSequence f' p' := by
  obtain ⟨a, a', h₁, h₂⟩ := hX
  obtain ⟨b, hb⟩ := hY
  obtain ⟨e, he, -⟩ := h
  have hc : Homotopic (f ≫ b) (a ≫ a' ≫ f ≫ b) := by
    have := h₁.symm.comp (Homotopic.rfl' (f := f ≫ b))
    simpa only [Category.id_comp, Category.assoc] using this
  obtain ⟨e', he'⟩ := (HomotopyEquivalent.cone ⟨a', h₁, h₂⟩ hb hc).symm.trans
    (HomotopyEquivalent.trans ⟨e, he⟩ hZ)
  exact ⟨a' ≫ f ≫ b, coneIncl _ ≫ e', e', he', .rfl'⟩

end PointedGSpace

/-! ### The invariance of the universal additive invariant -/

open PointedGSpace

variable {G : Type v} [Group G] {C D : ObjectProperty (PointedGSpace.{u} G)}

/-- An additive invariant for `C` extends to every class of spaces which are homotopy equivalent to
objects of `C`. -/
def MappingConeInvariant.extendHomotopyType {A : Type*} [AddCommGroup A]
    (h : ∀ X, D X → ∃ X', C X' ∧ HomotopyEquivalent X X') (K : MappingConeInvariant C A) :
    MappingConeInvariant D A where
  k X := K.k ⟨(h X.obj X.property).choose, (h X.obj X.property).choose_spec.1⟩
  k_congr {X Y} e := K.k_congr (((h X.obj X.property).choose_spec.2.symm.trans e).trans
    (h Y.obj Y.property).choose_spec.2)
  k_sequence {X Y Z} f p e := by
    obtain ⟨f', p', e'⟩ := e.exists_congr (h X.obj X.property).choose_spec.2
      (h Y.obj Y.property).choose_spec.2 (h Z.obj Z.property).choose_spec.2
    exact K.k_sequence f' p' e'

theorem MappingConeInvariant.extendHomotopyType_k {A : Type*} [AddCommGroup A]
    (h : ∀ X, D X → ∃ X', C X' ∧ HomotopyEquivalent X X') (K : MappingConeInvariant C A)
    {X : D.FullSubcategory} {X' : C.FullSubcategory} (e : HomotopyEquivalent X.obj X'.obj) :
    (K.extendHomotopyType h).k X = K.k X' :=
  K.k_congr ((h X.obj X.property).choose_spec.2.symm.trans e)

/-- **The group `K(C)` depends only on the homotopy types**: if `C ⊆ D` and every object of `D` is
homotopy equivalent to an object of `C`, then the inclusion induces `K(C) ≅ K(D)`. -/
def ConeGroup.homotopyTypeEquiv (hCD : ∀ X, C X → D X)
    (h : ∀ X, D X → ∃ X', C X' ∧ HomotopyEquivalent X X') : ConeGroup C ≃+ ConeGroup D :=
  AddMonoidHom.toAddEquiv (ConeGroup.inclusion hCD)
    (ConeGroup.lift ((ConeGroup.univ C).extendHomotopyType h))
    (ConeGroup.hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, ConeGroup.inclusion_univ, ConeGroup.lift_univ]
      exact MappingConeInvariant.extendHomotopyType_k h _ (X' := X) (.refl _))
    (ConeGroup.hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, ConeGroup.lift_univ]
      refine (ConeGroup.inclusion_univ hCD
        ⟨_, (h X.obj X.property).choose_spec.1⟩).trans ((ConeGroup.univ D).k_congr ?_)
      exact (h X.obj X.property).choose_spec.2.symm)

theorem ConeGroup.homotopyTypeEquiv_univ (hCD : ∀ X, C X → D X)
    (h : ∀ X, D X → ∃ X', C X' ∧ HomotopyEquivalent X X') (X : C.FullSubcategory) :
    ConeGroup.homotopyTypeEquiv hCD h ((ConeGroup.univ C).k X) =
      (ConeGroup.univ D).k ⟨X.obj, hCD _ X.property⟩ := ConeGroup.inclusion_univ hCD X

end TopComb
