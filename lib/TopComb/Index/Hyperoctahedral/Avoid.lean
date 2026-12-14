module

public import TopComb.Index.Dihedral.Avoid
public import TopComb.Basic.AverageGroup

@[expose] public section

/-!
# Equivariant avoidance of small sets for a finite group

Let a finite group `G` act linearly on finite-dimensional real spaces `X` and `Y` (`GrpAct`), and
let `H : ℝ × X → Y` be a continuous homotopy, equivariant in the second variable. If `S ⊆ X` is
compact, `G` acts freely on `S`, and every differentiable `g : ℝ × X → Y` maps `[0, 1] × S` to a
set with dense complement, then `H` is uniformly approximated by equivariant homotopies with no
zeros on `[0, 1] × S` (`GrpAct.exists_avoid`).

This is the argument of `TopComb.Dihedral.D4Act.exists_avoid` for an arbitrary finite group, as
needed for the hyperoctahedral group `W_k` of arXiv:1509.02959, Section 2; both are instances of
`TopComb.SymAvoid` (`GrpAct.toSymAvoid`). The symmetrization of a map `f` is
`∑_g g⁻¹ ∘ f ∘ g = |G| · groupAverage f` (`GrpAct.sym`, `GrpAct.sym_apply`); it is equivariant,
`|G|` times `f` for equivariant `f`, and `f` itself near a point whose ball is disjoint from its
translates, for `f` supported in the ball (`GrpAct.sym_eq_self`).
-/

noncomputable section

open Set Metric Function

namespace TopComb.Hyperoctahedral

/-- A linear action of a group `G` on `X` and on `Y`. -/
structure GrpAct (G X Y : Type*) [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The action on `X`. -/
  A : G → X →L[ℝ] X
  /-- The action on `Y`. -/
  T : G → Y →L[ℝ] Y
  A_one : ∀ z, A 1 z = z
  A_mul : ∀ g h z, A (g * h) z = A g (A h z)
  T_one : ∀ y, T 1 y = y
  T_mul : ∀ g h y, T (g * h) y = T g (T h y)

namespace GrpAct

variable {G X Y : Type*} [Group G] [Fintype G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : GrpAct G X Y)

/-- Equivariance of a homotopy `ℝ × X → Y` in the second variable. -/
def Equivariant (h : ℝ × X → Y) : Prop := ∀ g t z, h (t, D.A g z) = D.T g (h (t, z))

omit [Fintype G] in
theorem T_inv_T (g : G) (y : Y) : D.T g⁻¹ (D.T g y) = y := by
  rw [← D.T_mul, inv_mul_cancel, D.T_one]

/-- The action `(t, z) ↦ (t, g z)` on homotopies' domain `ℝ × X`. -/
def actP (g : G) (p : ℝ × X) : ℝ × X := (p.1, D.A g p.2)

omit [Fintype G] in
theorem isGroupAct_actP : IsGroupAct D.actP where
  one p := by simp [actP, D.A_one]
  mul g h p := by simp [actP, D.A_mul]

omit [Fintype G] in
theorem isLinearGroupAct_T : IsLinearGroupAct fun g => (D.T g : Y →ₗ[ℝ] Y) where
  one := D.T_one
  mul := D.T_mul

/-- The sum over `G` of the translates `g⁻¹ ∘ f ∘ g`, that is `|G|` times the group average. -/
def sym (f : ℝ × X → Y) (p : ℝ × X) : Y :=
  (Fintype.card G : ℝ) • groupAverage D.actP (fun g => (D.T g : Y →ₗ[ℝ] Y)) f p

theorem sym_apply (f : ℝ × X → Y) (p : ℝ × X) :
    D.sym f p = ∑ g, D.T g⁻¹ (f (p.1, D.A g p.2)) := by
  rw [sym, groupAverage, smul_smul,
    mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', one_smul]
  rfl

theorem sym_equivariant (f : ℝ × X → Y) : D.Equivariant (D.sym f) := fun g t z => by
  simp only [sym]
  rw [show ((t, D.A g z) : ℝ × X) = D.actP g (t, z) from rfl,
    groupAverage_equivariant D.isGroupAct_actP D.isLinearGroupAct_T, map_smul]
  rfl

theorem sym_of_equivariant {f : ℝ × X → Y} (hf : D.Equivariant f) (p : ℝ × X) :
    D.sym f p = (Fintype.card G : ℝ) • f p := by
  rw [sym, groupAverage_eq_of_equivariant D.isLinearGroupAct_T fun g => hf g p.1 p.2]

theorem sym_sub (f g : ℝ × X → Y) (p : ℝ × X) :
    D.sym (fun q => f q - g q) p = D.sym f p - D.sym g p := by
  simp only [sym_apply, map_sub, Finset.sum_sub_distrib]

/-- A bound for the norm of the symmetrization. -/
def K : ℝ := 1 + ∑ g, ‖D.T g⁻¹‖

theorem one_le_K : 1 ≤ D.K := by
  unfold K
  linarith [Finset.sum_nonneg fun g (_ : g ∈ Finset.univ) => norm_nonneg (D.T g⁻¹)]

theorem norm_sym_le {f : ℝ × X → Y} {δ : ℝ} (hf : ∀ q, ‖f q‖ ≤ δ) (p : ℝ × X) :
    ‖D.sym f p‖ ≤ D.K * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hf p)
  calc ‖D.sym f p‖ ≤ ∑ g, ‖D.T g⁻¹ (f (p.1, D.A g p.2))‖ := by
        rw [sym_apply]; exact norm_sum_le _ _
    _ ≤ ∑ g, ‖D.T g⁻¹‖ * δ := Finset.sum_le_sum fun g _ =>
        (D.T g⁻¹).le_opNorm_of_le (hf _)
    _ = (∑ g, ‖D.T g⁻¹‖) * δ := (Finset.sum_mul _ _ _).symm
    _ ≤ D.K * δ := by unfold K; nlinarith

theorem differentiable_sym {f : ℝ × X → Y} (hf : Differentiable ℝ f) :
    Differentiable ℝ (D.sym f) := by
  have e : D.sym f = ∑ g, fun p : ℝ × X => D.T g⁻¹ (f (p.1, D.A g p.2)) := by
    funext p; simp [sym_apply, Finset.sum_apply]
  rw [e]
  exact Differentiable.sum fun g _ => (D.T g⁻¹).differentiable.comp
    (hf.comp (differentiable_fst.prodMk ((D.A g).differentiable.comp differentiable_snd)))

/-- No nontrivial element of the group fixes `z`. -/
def Free (z : X) : Prop := ∀ g, g ≠ 1 → D.A g z ≠ z

/-- The ball `B(z₀, r)` is disjoint from its translates by the nontrivial elements. -/
def FreeBall (z₀ : X) (r : ℝ) : Prop := ∀ z ∈ ball z₀ r, ∀ g, g ≠ 1 → D.A g z ∉ ball z₀ r

theorem Free.exists_freeBall {z₀ : X} (hz : D.Free z₀) : ∃ r > 0, D.FreeBall z₀ r := by
  have hex : ∀ g : G, ∃ r > 0, g ≠ 1 → ∀ z ∈ ball z₀ r, r ≤ ‖D.A g z - z₀‖ := fun g => by
    by_cases hg : g = 1
    · exact ⟨1, one_pos, fun h => absurd hg h⟩
    · obtain ⟨r, hr, h⟩ := Dihedral.D4Act.exists_ball_of_ne (D.A g) (hz g hg)
      exact ⟨r, hr, fun _ => h⟩
  choose r hr hball using hex
  set R := Finset.univ.inf' Finset.univ_nonempty r
  have hR : 0 < R := (Finset.lt_inf'_iff _).2 fun g _ => hr g
  refine ⟨R, hR, fun z hz g hg => ?_⟩
  exact Dihedral.D4Act.notMem_ball_of_le (hball g hg) (Finset.inf'_le _ (Finset.mem_univ g)) hz

/-- On a free ball, the symmetrization of a map supported in the ball is the map itself. -/
theorem sym_eq_self {f : ℝ × X → Y} {z₀ : X} {r : ℝ} (hB : D.FreeBall z₀ r)
    (hf : ∀ p : ℝ × X, p.2 ∉ ball z₀ r → f p = 0) {p : ℝ × X} (hp : p.2 ∈ ball z₀ r) :
    D.sym f p = f p := by
  rw [sym_apply, Finset.sum_eq_single (1 : G) (fun g _ hg => by
    rw [hf (p.1, D.A g p.2) (hB p.2 hp g hg), map_zero]) (fun h => absurd (Finset.mem_univ _) h),
    inv_one, D.A_one, D.T_one]

/-- **Smoothing.** A continuous equivariant homotopy is uniformly approximated by differentiable
equivariant ones. -/
theorem exists_differentiable_equivariant_near [FiniteDimensional ℝ X] {H : ℝ × X → Y}
    (hH : Continuous H) (he : D.Equivariant H) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ × X → Y, Differentiable ℝ h ∧ D.Equivariant h ∧ ∀ p, ‖h p - H p‖ < η := by
  have hK := D.one_le_K
  have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨g, hg, hgH, -⟩ := hH.exists_contDiff_approx 1 (ε := fun _ => η / (2 * D.K))
    continuous_const fun _ => by positivity
  refine ⟨fun p => (Fintype.card G : ℝ)⁻¹ • D.sym g p,
    (D.differentiable_sym (hg.differentiable one_ne_zero)).const_smul _,
    fun h t z => ?_, fun p => ?_⟩
  · simp only
    rw [D.sym_equivariant g, map_smul]
  · have hb : ∀ q, ‖g q - H q‖ ≤ η / (2 * D.K) := fun q => by
      rw [← dist_eq_norm]; exact (hgH q).le
    have := D.norm_sym_le hb p
    rw [D.sym_sub, D.sym_of_equivariant he] at this
    have hKη : D.K * (η / (2 * D.K)) = η / 2 := by field_simp
    rw [hKη] at this
    have h8 : (Fintype.card G : ℝ)⁻¹ • D.sym g p - H p =
        (Fintype.card G : ℝ)⁻¹ • (D.sym g p - (Fintype.card G : ℝ) • H p) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    rw [h8, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    calc (Fintype.card G : ℝ)⁻¹ * ‖D.sym g p - (Fintype.card G : ℝ) • H p‖
        ≤ 1 * (η / 2) := mul_le_mul (inv_le_one_of_one_le₀ h1) this (norm_nonneg _) zero_le_one
      _ < η := by linarith

omit [Fintype G] in
theorem equivariant_add {h g : ℝ × X → Y} (hh : D.Equivariant h) (hg : D.Equivariant g) :
    D.Equivariant fun p => h p + g p := fun a t z => by
  simp only [hh a t z, hg a t z, map_add]

/-- The symmetrization data of the action, for the avoidance argument of `TopComb.SymAvoid`. -/
def toSymAvoid : SymAvoid X Y where
  Equivariant := D.Equivariant
  sym := D.sym
  K := D.K
  FreeBall := D.FreeBall
  one_le_K := D.one_le_K
  sym_equivariant := D.sym_equivariant
  equivariant_add := D.equivariant_add
  norm_sym_le := D.norm_sym_le
  differentiable_sym := D.differentiable_sym
  sym_eq_self := D.sym_eq_self

/-- **Equivariant avoidance.** Let `H` be a continuous equivariant homotopy, `S ⊆ X` compact with
free action, and suppose every differentiable `g : ℝ × X → Y` maps `[0, 1] × S` to a set with
dense complement. Then for every `η > 0` there is a continuous equivariant `H'` with
`‖H' − H‖ < η` and no zeros on `[0, 1] × S` (`SymAvoid.exists_avoid`). -/
theorem exists_avoid [FiniteDimensional ℝ X] {H : ℝ × X → Y} (hH : Continuous H)
    (he : D.Equivariant H) {S : Set X} (hS : IsCompact S) (hfree : ∀ z ∈ S, D.Free z)
    (hR : ∀ g : ℝ × X → Y, Differentiable ℝ g → Dense (g '' (Icc (0 : ℝ) 1 ×ˢ S))ᶜ)
    {η : ℝ} (hη : 0 < η) :
    ∃ H' : ℝ × X → Y, Continuous H' ∧ D.Equivariant H' ∧ (∀ p, ‖H' p - H p‖ < η) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, H' (t, z) ≠ 0 :=
  D.toSymAvoid.exists_avoid (fun _ hη' => D.exists_differentiable_equivariant_near hH he hη') hS
    (fun z hz => (hfree z hz).exists_freeBall) hR hη

end GrpAct

end TopComb.Hyperoctahedral
