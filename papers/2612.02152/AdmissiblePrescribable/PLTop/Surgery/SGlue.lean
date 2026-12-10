module

public import AdmissiblePrescribable.PLTop.Surgery.SBoxPL

@[expose] public section

/-!
# Gluing the box map into the sheet (C1♭)

`glue_F'`: let `Ψ : E → ℝ^p` be a bijection (the box chart), PL, with inverse `Ψinv` PL on the
cube, and let `cl` be a PL retraction of `E` onto the box `B`. If `Q` is PL on `B`, `Ψ(B)` lies in
the cube, and `Q = F ∘ Ψ` on `cl(E ∖ B)` (the boundary of `B`), then

`F' u = F u + (Q (cl (Ψinv u)) - F (Ψ (cl (Ψinv u))))`

is PL on the cube, equals `Q ∘ Ψinv` on `Ψ(B)` and `F` off it. This is the gluing of
`PLTop/Whitney/Assemble.lean` for a chart that is only PL, not affine.

`clX`: the clamp of `X3 = ℝ × ℝ^k × ℝ^{nN}` onto `[tlo, thi] × {‖m‖ ≤ 1} × {‖z‖ ≤ 1}`;
`clX_boundary`: off the box it lands on a face.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable

namespace SBox

/-- The glued sheet. -/
def glue {E : Type*} {p d : ℕ} (F : (Fin p → ℝ) → Fin d → ℝ) (Ψ : E → Fin p → ℝ)
    (Ψinv : (Fin p → ℝ) → E) (cl : E → E) (Q : E → Fin d → ℝ) (u : Fin p → ℝ) : Fin d → ℝ :=
  F u + (Q (cl (Ψinv u)) - F (Ψ (cl (Ψinv u))))

section glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p d : ℕ}
  {F : (Fin p → ℝ) → Fin d → ℝ} {Ψ : E → Fin p → ℝ} {Ψinv : (Fin p → ℝ) → E} {cl : E → E}
  {Q : E → Fin d → ℝ} {B : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_of_mem (hΨ' : ∀ u, Ψ (Ψinv u) = u) (hcl : ∀ x ∈ B, cl x = x) {u : Fin p → ℝ}
    (hu : Ψinv u ∈ B) : glue F Ψ Ψinv cl Q u = Q (Ψinv u) := by
  rw [glue, hcl _ hu, hΨ']
  abel

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_of_not_mem (hbd : ∀ x, x ∉ B → Q (cl x) = F (Ψ (cl x))) {u : Fin p → ℝ}
    (hu : Ψinv u ∉ B) : glue F Ψ Ψinv cl Q u = F u := by
  rw [glue, hbd _ hu, sub_self, add_zero]

theorem isPL_glue (hΨpl : TauCeti.IsPiecewiseAffineOn Ψ univ)
    (hΨinv : TauCeti.IsPiecewiseAffineOn Ψinv (unitCube p))
    (hclpl : TauCeti.IsPiecewiseAffineOn cl univ) (hclB : ∀ x, cl x ∈ B)
    (hQ : TauCeti.IsPiecewiseAffineOn Q B) (hF : TauCeti.IsPiecewiseAffineOn F (unitCube p))
    (hΨB : MapsTo Ψ B (unitCube p)) :
    TauCeti.IsPiecewiseAffineOn (glue F Ψ Ψinv cl Q) (unitCube p) := by
  have hc : TauCeti.IsPiecewiseAffineOn (fun u => cl (Ψinv u)) (unitCube p) :=
    hclpl.comp hΨinv (mapsTo_univ _ _)
  have h1 : TauCeti.IsPiecewiseAffineOn (fun u => Q (cl (Ψinv u))) (unitCube p) :=
    hQ.comp hc fun u _ => hclB _
  have h2 : TauCeti.IsPiecewiseAffineOn (fun u => F (Ψ (cl (Ψinv u)))) (unitCube p) :=
    hF.comp ((hΨpl.comp hc (mapsTo_univ _ _))) fun u _ => hΨB (hclB _)
  exact hF.vadd (Box.pl_vsub h1 h2)

end glue

section clamp

variable {k nN : ℕ}

/-- The clamp onto the box. -/
def clX (tlo thi : ℝ) (x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ)) : ℝ × (Fin k → ℝ) × (Fin nN → ℝ) :=
  (max tlo (min x.1 thi), fun i => clampS 1 (x.2.1 i), fun i => clampS 1 (x.2.2 i))

theorem norm_clampS_le {n : ℕ} (w : Fin n → ℝ) : ‖fun i => clampS 1 (w i)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clampS_one_of_norm_le {n : ℕ} {w : Fin n → ℝ} (hw : ‖w‖ ≤ 1) :
    (fun i => clampS 1 (w i)) = w :=
  funext fun i => clampS_of_abs_le (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hw)

theorem clX_mem {tlo thi : ℝ} (h : tlo ≤ thi) (x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ)) :
    clX tlo thi x ∈ Data.box tlo thi :=
  ⟨⟨le_max_left _ _, max_le h (min_le_right _ _)⟩, norm_clampS_le _, norm_clampS_le _⟩

theorem clX_of_mem {tlo thi : ℝ} {x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ)}
    (hx : x ∈ Data.box tlo thi) : clX tlo thi x = x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  simp only [clX, min_eq_left h2, max_eq_right h1, clampS_one_of_norm_le h3,
    clampS_one_of_norm_le h4]

/-- A clamped vector of norm `> 1` has norm `1`. -/
theorem norm_clampS_eq_one {n : ℕ} {w : Fin n → ℝ} (hw : 1 < ‖w‖) :
    ‖fun i => clampS 1 (w i)‖ = 1 := by
  refine le_antisymm (norm_clampS_le w) ?_
  obtain ⟨i, hi⟩ : ∃ i, 1 < |w i| := by
    by_contra hc
    simp only [not_exists, not_lt] at hc
    exact absurd ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]; exact hc i) (not_le.2 hw)
  refine le_trans ?_ (norm_le_pi_norm (fun i => clampS 1 (w i)) i)
  rw [Real.norm_eq_abs]
  simp only [clampS]
  rcases lt_abs.1 hi with h | h
  · rw [min_eq_right h.le, max_eq_right (by norm_num)]; norm_num
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; norm_num

/-- **Off the box, the clamp lands on a face.** -/
theorem clX_boundary {tlo thi : ℝ} (h : tlo ≤ thi) {x : ℝ × (Fin k → ℝ) × (Fin nN → ℝ)}
    (hx : x ∉ Data.box tlo thi) :
    (clX tlo thi x).1 = tlo ∨ (clX tlo thi x).1 = thi ∨ ‖(clX tlo thi x).2.1‖ = 1 ∨
      ‖(clX tlo thi x).2.2‖ = 1 := by
  by_cases h1 : x.1 ∈ Icc tlo thi
  · by_cases h2 : ‖x.2.1‖ ≤ 1
    · have h3 : 1 < ‖x.2.2‖ := by
        by_contra h3; exact hx ⟨h1, h2, not_lt.1 h3⟩
      exact Or.inr (Or.inr (Or.inr (norm_clampS_eq_one h3)))
    · exact Or.inr (Or.inr (Or.inl (norm_clampS_eq_one (not_le.1 h2))))
  · rw [mem_Icc, not_and_or, not_le, not_le] at h1
    rcases h1 with h1 | h1
    · left; simp only [clX]; rw [max_eq_left ((min_le_left _ _).trans h1.le)]
    · right; left; simp only [clX]; rw [min_eq_right h1.le, max_eq_right h]

theorem isPL_clX (tlo thi : ℝ) :
    TauCeti.IsPiecewiseAffineOn (clX (k := k) (nN := nN) tlo thi) univ := by
  refine TauCeti.IsPiecewiseAffineOn.prodMk ?_ (TauCeti.IsPiecewiseAffineOn.prodMk ?_ ?_)
  · exact (TauCeti.isPiecewiseAffineOn_const _ _).max (pl_t.min (TauCeti.isPiecewiseAffineOn_const _ _))
  · exact Box.pl_pi fun i => (TauCeti.isPiecewiseAffineOn_const 1 _).clampS (pl_coord pl_m i)
  · exact Box.pl_pi fun i => (TauCeti.isPiecewiseAffineOn_const 1 _).clampS (pl_coord pl_z i)

end clamp

end SBox

end AdmissiblePrescribable
