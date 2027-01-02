import SphericalRips.RipsSymPolygon
import SphericalRips.RipsCritical

/-!
# The symmetry group of the regular odd pyramids

For odd `p ≥ 5` the regular `p`-gon pyramid (the lift of the regular `p`-gon, Section
`subsec:lifts`) has orthogonal symmetry group the dihedral group `D_p`, fixing the apex and
acting on the ring as on the polygon (`pyramidSymmEquiv`); its rotations have determinant `1`
and its reflections determinant `-1` (`isoDet_pyramidSymmEquiv`), so the orientation-preserving
subgroup is `C_p` (`pyramidSymmPlusEquiv`). This is used in the manuscript for the pentagonal
pyramid `X^*_3`, the heptagonal pyramid (`D_7 = SO(3) ×_{C_7} P_7`, proof of `prop:third`) and
the nonagon pyramid (`D_9`, `prop:fourth`). For `p = 3` the pyramid is the regular tetrahedron,
whose symmetry group is larger.

The apex is fixed by every symmetry because it is the only point tight to every other point: a
ring point and its ring neighbour are not tight, since `cos(2π/p) ≠ -cos(π/p)` for `p ≥ 5`.
-/

noncomputable section

open Real Finset DihedralGroup
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Lifts of index permutations and of point sets -/

section OptionPerm

variable {α : Type*}

/-- Extension of permutations to `Option α` fixing `none`. -/
def optionPermHom (α : Type*) : Equiv.Perm α →* Equiv.Perm (Option α) where
  toFun σ := Equiv.optionCongr σ
  map_one' := by ext o; cases o <;> rfl
  map_mul' σ τ := by ext o; cases o <;> rfl

@[simp] theorem optionPermHom_none (σ : Equiv.Perm α) : optionPermHom α σ none = none := rfl

@[simp] theorem optionPermHom_some (σ : Equiv.Perm α) (a : α) :
    optionPermHom α σ (some a) = some (σ a) := rfl

theorem optionPermHom_injective : Function.Injective (optionPermHom α) := by
  intro σ τ h
  ext a
  have := congrArg (fun f : Equiv.Perm (Option α) => f (some a)) h
  simpa using this

end OptionPerm

section LiftRange

variable {m : ℕ} {ι κ : Type*}

theorem range_lift (h : ℝ) (x : ι → Eu m) :
    Set.range (lift h x) =
      insert (app 0 (-1)) ((fun v => app (√(1 - h ^ 2) • v) h) '' Set.range x) := by
  ext w; constructor
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact Set.mem_insert _ _
    | some i => exact Set.mem_insert_of_mem _ ⟨x i, ⟨i, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

theorem range_lift_congr (h : ℝ) {x : ι → Eu m} {y : κ → Eu m}
    (hxy : Set.range x = Set.range y) : Set.range (lift h x) = Set.range (lift h y) := by
  rw [range_lift, range_lift, hxy]

/-- Lifting preserves spanning. -/
theorem span_range_lift {h : ℝ} (hh : h ^ 2 < 1) {x : ι → Eu m}
    (hx : Submodule.span ℝ (Set.range x) = ⊤) :
    Submodule.span ℝ (Set.range (lift h x)) = ⊤ := by
  rw [range_lift]
  exact span_lift_eq_top hx (Real.sqrt_ne_zero'.mpr (by linarith)) (by norm_num)

end LiftRange

/-! ## The pyramid indexed by `Option (ZMod p)` -/

section Pyramid

variable {p : ℕ}

/-- The regular `p`-gon pyramid, ring indexed by `ZMod p` (same point set as `pyramid p`). -/
def pyramidM (p : ℕ) : Option (ZMod p) → Eu 3 := lift (aP p) (polyM p)

theorem range_pyramidM [NeZero p] : Set.range (pyramidM p) = Set.range (pyramid p) :=
  range_lift_congr _ range_polyM

theorem pyramidM_injective [NeZero p] (hp3 : 2 < p) : Function.Injective (pyramidM p) :=
  lift_injective _ (by linarith [aP_pos hp3]) (by linarith [aP_lt_half hp3]) polyM_injective

theorem aP_sq_lt_one (hp3 : 2 < p) : aP p ^ 2 < 1 := by
  have h0 := aP_pos hp3; have h1 := aP_lt_half hp3; nlinarith

theorem span_pyramidM [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    Submodule.span ℝ (Set.range (pyramidM p)) = ⊤ :=
  span_range_lift (aP_sq_lt_one (by omega)) (span_polyM hp hp3)

theorem inner_pyramidM_some [NeZero p] (hp3 : 2 < p) (a b : ZMod p) :
    ⟪pyramidM p (some a), pyramidM p (some b)⟫ =
      (1 - aP p ^ 2) * ⟪polyM p a, polyM p b⟫ + aP p ^ 2 :=
  inner_lift_some_some _ (aP_sq_le_one hp3) a b

theorem inner_pyramidM_none_some (a : ZMod p) :
    ⟪pyramidM p none, pyramidM p (some a)⟫ = -aP p := inner_lift_none_some _ _

theorem inner_pyramidM_some_none (a : ZMod p) :
    ⟪pyramidM p (some a), pyramidM p none⟫ = -aP p := inner_lift_some_none _ _

theorem inner_pyramidM_none_none : ⟪pyramidM p none, pyramidM p none⟫ = 1 := by
  rw [pyramidM, lift_none, inner_app]; simp

/-- The dihedral action on the labels of the pyramid, fixing the apex. -/
def pyramidPerm (p : ℕ) : DihedralGroup p →* Equiv.Perm (Option (ZMod p)) :=
  (optionPermHom (ZMod p)).comp (dihedralPerm p)

theorem pyramidPerm_injective (hp3 : 3 ≤ p) : Function.Injective (pyramidPerm p) :=
  optionPermHom_injective.comp (dihedralPerm_injective hp3)

/-- For `p ≥ 5` a ring point is not tight to its ring neighbour. -/
theorem cos_two_pi_div_ne (hp5 : 5 ≤ p) : cos (2 * π / p) ≠ -cos (π / p) := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have h1 : 0 < cos (2 * π / p) := by
    apply cos_pos_of_mem_Ioo; constructor
    · have : 0 < 2 * π / p := by positivity
      linarith [pi_pos]
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  have h2 : 0 < cos (π / p) := by
    apply cos_pos_of_mem_Ioo; constructor
    · have : 0 < π / p := by positivity
      linarith [pi_pos]
    · rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]
  intro h; linarith

theorem range_pyramidPerm [NeZero p] (hp5 : 5 ≤ p) :
    (pyramidPerm p).range = gramPerms (pyramidM p) := by
  have hp3 : 2 < p := by omega
  have ha := aP_sq_lt_one hp3
  ext σ
  constructor
  · rintro ⟨g, rfl⟩ o o'
    have hg := dihedralPerm_mem_gramPerms (p := p) g
    cases o with
    | none => cases o' with
      | none => rfl
      | some b => simp [pyramidPerm, inner_pyramidM_none_some]
    | some a => cases o' with
      | none => simp [pyramidPerm, inner_pyramidM_some_none]
      | some b =>
        simp only [pyramidPerm, MonoidHom.coe_comp, Function.comp_apply, optionPermHom_some]
        rw [inner_pyramidM_some hp3, inner_pyramidM_some hp3, hg a b]
  · intro hσ
    -- the apex is fixed
    have hnone : σ none = none := by
      rcases hnσ : σ none with _ | c
      · rfl
      · exfalso
        obtain ⟨j, hj⟩ := σ.surjective (some (c + 1))
        cases j with
        | none =>
          rw [hnσ] at hj
          have : (1 : ZMod p) = 0 := by
            have := Option.some.inj hj
            linear_combination -this
          exact two_ne_zero_zmod (p := p) (by omega) (by linear_combination 2 * this)
        | some b =>
          have h := hσ none (some b)
          rw [hnσ, hj, inner_pyramidM_none_some, inner_pyramidM_some hp3, real_inner_comm,
            inner_polyM_add_one] at h
          -- `(1 - a²) cos(2π/p) + a² = -a` forces `cos(2π/p) = -cos(π/p)`
          have hrel := aP_rel (p := p) hp3
          have hne := cos_two_pi_div_ne hp5
          apply hne
          have h1 : (1 - aP p ^ 2) * (cos (2 * π / p) + cos (π / p)) = 0 := by
            linear_combination h - (1 + aP p) * hrel
          rcases mul_eq_zero.mp h1 with h1 | h1
          · exact absurd h1 (ne_of_gt (by linarith))
          · linarith
    -- the ring permutation
    have hsome : ∀ a, ∃ b, σ (some a) = some b := by
      intro a
      rcases h : σ (some a) with _ | b
      · rw [← hnone] at h; exact absurd (σ.injective h) (by simp)
      · exact ⟨b, rfl⟩
    choose f hf using hsome
    have hfinv : ∀ b, ∃ a, f a = b := by
      intro b
      obtain ⟨o, ho⟩ := σ.surjective (some b)
      cases o with
      | none => rw [hnone] at ho; exact absurd ho (by simp)
      | some a => exact ⟨a, Option.some.inj ((hf a).symm.trans ho)⟩
    have hfinj : Function.Injective f := by
      intro a b h
      have := σ.injective ((hf a).trans (h ▸ (hf b).symm))
      exact Option.some.inj this
    let τ : Equiv.Perm (ZMod p) := Equiv.ofBijective f ⟨hfinj, fun b => hfinv b⟩
    have hτ : τ ∈ gramPerms (polyM p) := by
      intro a b
      have h := hσ (some a) (some b)
      rw [hf, hf, inner_pyramidM_some hp3, inner_pyramidM_some hp3] at h
      have h1 : (1 - aP p ^ 2) ≠ 0 := by linarith
      exact mul_left_cancel₀ h1 (by change (1 - aP p ^ 2) * ⟪polyM p (f a), polyM p (f b)⟫ = _
                                    linarith)
    have hτ' : τ ∈ (dihedralPerm p).range := by
      rw [range_dihedralPerm_poly (by omega)]; exact hτ
    obtain ⟨g, hg⟩ := hτ'
    refine ⟨g, Equiv.ext fun o => ?_⟩
    cases o with
    | none => rw [hnone]; rfl
    | some a =>
      simp only [pyramidPerm, MonoidHom.coe_comp, Function.comp_apply, optionPermHom_some]
      rw [hg, hf]; rfl

/-- **The symmetry group of the regular odd pyramid (`p ≥ 5`) is `D_p`**, fixing the apex. -/
def pyramidSymmEquiv [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) :
    DihedralGroup p ≃* symmGroup (pyramidM p) :=
  symmEquivOf (pyramidM_injective (by omega)) (span_pyramidM hp (by omega)) (pyramidPerm p)
    (pyramidPerm_injective (by omega)) (range_pyramidPerm hp5)

theorem pyramidSymmEquiv_apply [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) (g : DihedralGroup p)
    (o : Option (ZMod p)) :
    (pyramidSymmEquiv hp hp5 g : OrthEu 3) (pyramidM p o) =
      pyramidM p (Option.map (dihedralFun g) o) := by
  rw [pyramidSymmEquiv, symmEquivOf_apply]
  cases o <;> rfl

/-- Every symmetry of the pyramid fixes the apex. -/
theorem pyramidSymmEquiv_apex [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) (g : DihedralGroup p) :
    (pyramidSymmEquiv hp hp5 g : OrthEu 3) (pyramidM p none) = pyramidM p none :=
  pyramidSymmEquiv_apply hp hp5 g none

theorem symmGroup_pyramid_eq [NeZero p] : symmGroup (pyramid p) = symmGroup (pyramidM p) :=
  symmGroup_congr range_pyramidM.symm

theorem symmGroupPlus_pyramid_eq [NeZero p] :
    symmGroupPlus (pyramid p) = symmGroupPlus (pyramidM p) :=
  symmGroupPlus_congr range_pyramidM.symm

/-- Rotations of the pyramid have determinant `1`, reflections determinant `-1`. -/
theorem isoDet_pyramidSymmEquiv [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) (g : DihedralGroup p) :
    isoDet 3 (pyramidSymmEquiv hp hp5 g) = ((dihedralSign p g : ℤ) : ℝ) := by
  have hp3 : 2 < p := by omega
  refine dihedral_hom_eq_sign hp ((isoDet 3).comp ((symmGroup (pyramidM p)).subtype.comp
    (pyramidSymmEquiv hp hp5).toMonoidHom)) ?_ g
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom]
  have hap := pyramidSymmEquiv_apply hp hp5 (sr 0)
  have h10 : ⟪polyM p 1, polyM p 0⟫ = ⟪polyM p (-1), polyM p 0⟫ := by
    have := dihedralPerm_mem_gramPerms (p := p) (sr 0) 1 0
    simp only [dihedralPerm_apply, dihedralFun_sr, neg_zero, zero_sub, sub_zero] at this
    exact this.symm
  apply isoDet_eq_neg_one_of_swap (u := pyramidM p (some 1)) (v := pyramidM p (some (-1)))
    (T := {pyramidM p none, pyramidM p (some 0)})
  · intro h
    exact one_ne_neg_one_zmod (p := p) (by omega)
      (Option.some.inj (pyramidM_injective hp3 h))
  · have hu : IsUnit (pyramidM p) := lift_unit _ (aP_sq_le_one hp3) polyM_unit
    rw [hu, hu]
  · rw [hap]; simp
  · rw [hap]; simp
  · rintro w (rfl | rfl)
    · refine ⟨by rw [hap]; rfl, ?_⟩
      rw [inner_sub_left, real_inner_comm, inner_pyramidM_none_some, real_inner_comm,
        inner_pyramidM_none_some, sub_self]
    · refine ⟨by rw [hap]; simp, ?_⟩
      rw [inner_sub_left, inner_pyramidM_some hp3, inner_pyramidM_some hp3, h10, sub_self]
  · rw [eq_top_iff]
    have hspan := span_lift_eq_top (m := 2) (span_polyM_pm_one hp (by omega))
      (s := √(1 - aP p ^ 2)) (c := -1) (h := aP p)
      (Real.sqrt_ne_zero'.mpr (by linarith [aP_sq_lt_one hp3])) (by norm_num)
    rw [← hspan]
    apply Submodule.span_mono
    rintro w (rfl | ⟨v, (rfl | rfl), rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

/-- The pyramid is preserved by a reflection of determinant `-1`. -/
theorem exists_pyramidSymm_det_neg [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) :
    ∃ g ∈ symmGroup (pyramid p), isoDet 3 g = -1 :=
  ⟨pyramidSymmEquiv hp hp5 (sr 0), by
    rw [symmGroup_pyramid_eq]; exact (pyramidSymmEquiv hp hp5 (sr 0)).2,
    by rw [isoDet_pyramidSymmEquiv]; simp⟩

/-- **The orientation-preserving symmetry group of the regular odd pyramid is `C_p`.** -/
def pyramidSymmPlusEquiv [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) :
    Multiplicative (ZMod p) ≃* symmGroupPlus (pyramidM p) :=
  plusEquivOfDihedral _ (isoDet_pyramidSymmEquiv hp hp5)

theorem pyramidSymmPlusEquiv_apply [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p)
    (a : Multiplicative (ZMod p)) (o : Option (ZMod p)) :
    (pyramidSymmPlusEquiv hp hp5 a : OrthEu 3) (pyramidM p o) =
      pyramidM p (Option.map (· + a.toAdd) o) :=
  pyramidSymmEquiv_apply hp hp5 (r a.toAdd) o

end Pyramid

end SphericalRips
