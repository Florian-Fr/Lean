module

public import TopComb.MW.LinearFrame.Bridge.LevelShift
public import TopComb.MW.LinearFrame.Bridge.DimTools
public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# The coordinate transport `SlicedConfig → SurgeryData` (the surgery-step bridge)

`T b (x, u) = (x, ι (levelDown b u))`, where `ι : ℝ^c → ℝ^{(s + c) − s}` reindexes the
vertical coordinates. `T b` is a PL bijection of `ℝ^s × ℝ^c` onto `ℝ^s × ℝ^{(s+c)−s}` with PL
inverse `T' b`, preserving the closed unit ball and the unit sphere (sup norms), and taking the
level `b` to `0` (`T_level`).
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LinearFrame

variable {s c : ℕ}

/-- The reindexing `Fin ((s + c) − s) ≃ Fin c`. -/
def vEquiv (s c : ℕ) : Fin (s + c - s) ≃ Fin c := finCongr (Nat.add_sub_cancel_left s c)

/-- Reindex the vertical coordinates. -/
def vcast (u : Fin c → ℝ) : Fin (s + c - s) → ℝ := fun j => u (vEquiv s c j)

/-- Inverse reindexing. -/
def vuncast (t : Fin (s + c - s) → ℝ) : Fin c → ℝ := fun j => t ((vEquiv s c).symm j)

@[simp] theorem vuncast_vcast (u : Fin c → ℝ) : vuncast (vcast (s := s) u) = u := by
  ext j; simp [vcast, vuncast]

@[simp] theorem vcast_vuncast (t : Fin (s + c - s) → ℝ) : vcast (vuncast t) = t := by
  ext j; simp [vcast, vuncast]

@[simp] theorem vcast_zero : vcast (s := s) (0 : Fin c → ℝ) = 0 := rfl

theorem norm_vcast (u : Fin c → ℝ) : ‖vcast (s := s) u‖ = ‖u‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm u _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  have := norm_le_pi_norm (vcast (s := s) u) ((vEquiv s c).symm j)
  simpa [vcast] using this

/-- `vcast` as a continuous linear map. -/
def vcastL : (Fin c → ℝ) →L[ℝ] (Fin (s + c - s) → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (vEquiv s c j)

theorem vcastL_apply (u : Fin c → ℝ) : vcastL (s := s) u = vcast u := rfl

/-- `vuncast` as a continuous linear map. -/
def vuncastL : (Fin (s + c - s) → ℝ) →L[ℝ] (Fin c → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ((vEquiv s c).symm j)

theorem vuncastL_apply (t : Fin (s + c - s) → ℝ) : vuncastL t = vuncast t := rfl

/-- The transport: level `b` to `0`, then reindex. -/
def T (b : Fin c → ℝ) (p : (Fin s → ℝ) × (Fin c → ℝ)) : (Fin s → ℝ) × (Fin (s + c - s) → ℝ) :=
  (p.1, vcast (levelDown b p.2))

/-- Its inverse. -/
def T' (b : Fin c → ℝ) (p : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)) : (Fin s → ℝ) × (Fin c → ℝ) :=
  (p.1, levelUp b (vuncast p.2))

variable {b : Fin c → ℝ}

theorem T'_T (hb : ‖b‖ < 1) (p : (Fin s → ℝ) × (Fin c → ℝ)) : T' b (T b p) = p := by
  simp [T, T', levelUp_levelDown hb]

theorem T_T' (hb : ‖b‖ < 1) (hc : 0 < c) (p : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)) :
    T b (T' b p) = p := by
  simp [T, T', levelDown_levelUp hb hc]

theorem T_injective (hb : ‖b‖ < 1) : Function.Injective (T (s := s) b) := fun p p' h => by
  rw [← T'_T hb p, h, T'_T hb]

theorem T_level (hb : ‖b‖ < 1) (hc : 0 < c) (x : Fin s → ℝ) : T b (x, b) = (x, 0) := by
  simp [T, levelDown_self hb hc]

theorem norm_T_le (hb : ‖b‖ < 1) {p : (Fin s → ℝ) × (Fin c → ℝ)} (hp : ‖p‖ ≤ 1) :
    ‖T b p‖ ≤ 1 := by
  rw [Prod.norm_def] at hp ⊢
  simp only [T, norm_vcast]
  exact max_le (le_of_max_le_left hp) (norm_levelDown_le hb (le_of_max_le_right hp))

theorem norm_T_eq_one_iff (hb : ‖b‖ < 1) (hc : 0 < c) {p : (Fin s → ℝ) × (Fin c → ℝ)}
    (hp : ‖p‖ ≤ 1) : ‖T b p‖ = 1 ↔ ‖p‖ = 1 := by
  rw [Prod.norm_def] at hp ⊢
  rw [Prod.norm_def]
  simp only [T, norm_vcast]
  have h1 := le_of_max_le_left hp
  have h2 := le_of_max_le_right hp
  have h2' := norm_levelDown_le hb h2
  have key := norm_levelDown_eq_one_iff hb hc (z := p.2)
  constructor
  · intro h
    rcases max_choice ‖p.1‖ ‖levelDown b p.2‖ with hm | hm <;> rw [hm] at h
    · exact le_antisymm (max_le h1 h2) (h ▸ le_max_left _ _)
    · exact le_antisymm (max_le h1 h2) (key.1 h ▸ le_max_right _ _)
  · intro h
    rcases max_choice ‖p.1‖ ‖p.2‖ with hm | hm <;> rw [hm] at h
    · exact le_antisymm (max_le h1 h2') (h ▸ le_max_left _ _)
    · exact le_antisymm (max_le h1 h2') (key.2 h ▸ le_max_right _ _)

theorem isPiecewiseAffineOn_T (b : Fin c → ℝ) :
    TauCeti.IsPiecewiseAffineOn (T (s := s) b) univ := by
  have h1 : TauCeti.IsPiecewiseAffineOn (fun p : (Fin s → ℝ) × (Fin c → ℝ) => p.1) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ _ _).toContinuousAffineMap univ |>.congr fun _ _ => rfl
  have h2 : TauCeti.IsPiecewiseAffineOn (fun p : (Fin s → ℝ) × (Fin c → ℝ) => p.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ _ _).toContinuousAffineMap univ |>.congr fun _ _ => rfl
  have h3 := ((isPiecewiseAffineOn_levelDown b).comp h2 (mapsTo_univ _ _)).clm_comp
    (vcastL (s := s))
  exact (h1.prodMk h3).congr fun p _ => rfl

theorem isPiecewiseAffineOn_T' (b : Fin c → ℝ) :
    TauCeti.IsPiecewiseAffineOn (T' (s := s) b) univ := by
  have h1 : TauCeti.IsPiecewiseAffineOn
      (fun p : (Fin s → ℝ) × (Fin (s + c - s) → ℝ) => p.1) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ _ _).toContinuousAffineMap univ |>.congr fun _ _ => rfl
  have h2 : TauCeti.IsPiecewiseAffineOn
      (fun p : (Fin s → ℝ) × (Fin (s + c - s) → ℝ) => vuncast p.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((vuncastL (s := s) (c := c)).comp (ContinuousLinearMap.snd ℝ _ _)).toContinuousAffineMap
      univ |>.congr fun _ _ => rfl
  have h3 := (isPiecewiseAffineOn_levelUp b).comp h2 (mapsTo_univ _ _)
  exact (h1.prodMk h3).congr fun p _ => rfl

theorem norm_levelUp_eq_one_iff (hb : ‖b‖ < 1) (hc : 0 < c) {y : Fin c → ℝ} :
    ‖levelUp b y‖ = 1 ↔ ‖y‖ = 1 := by
  constructor
  · intro h
    have := (norm_levelDown_eq_one_iff hb hc (z := levelUp b y)).2 h
    rwa [levelDown_levelUp hb hc] at this
  · intro h; rw [levelUp_of_norm_eq_one h, h]

theorem T'_injective (hb : ‖b‖ < 1) (hc : 0 < c) : Function.Injective (T' (s := s) b) :=
  fun p p' h => by rw [← T_T' hb hc p, h, T_T' hb hc]

theorem norm_T'_le (hb : ‖b‖ < 1) {p : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)} (hp : ‖p‖ ≤ 1) :
    ‖T' b p‖ ≤ 1 := by
  rw [Prod.norm_def] at hp ⊢
  have h2 : ‖vuncast p.2‖ ≤ 1 := by
    have := norm_vcast (s := s) (vuncast p.2)
    rw [vcast_vuncast] at this
    rw [← this]; exact le_of_max_le_right hp
  exact max_le (le_of_max_le_left hp) (norm_levelUp_le hb h2)

theorem norm_T'_eq_one_iff (hb : ‖b‖ < 1) (hc : 0 < c)
    {p : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)} (hp : ‖p‖ ≤ 1) : ‖T' b p‖ = 1 ↔ ‖p‖ = 1 := by
  have hT := norm_T_eq_one_iff (s := s) hb hc (p := T' b p) (norm_T'_le hb hp)
  rw [T_T' hb hc] at hT
  exact hT.symm

theorem mem_T'_image_iff (hb : ‖b‖ < 1) (hc : 0 < c)
    {A : Set ((Fin s → ℝ) × (Fin (s + c - s) → ℝ))} (p : (Fin s → ℝ) × (Fin c → ℝ)) :
    p ∈ T' b '' A ↔ T b p ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [T_T' hb hc]
  · intro h; exact ⟨_, h, T'_T hb p⟩

end TopComb.MW.LinearFrame
