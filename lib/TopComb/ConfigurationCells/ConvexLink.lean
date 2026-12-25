module

public import TopComb.ConfigurationCells.MayerVietoris
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# The complement of a linear subspace in an open convex set

Let `W` be an open convex subset of a topological vector space `V` and `P : V → E` a continuous
linear map to a Euclidean space of dimension `c` with a continuous linear section, such that `P`
has a zero in `W`. Then `W ∖ ker P` is homotopy equivalent to the unit sphere of `E`
(`ConfigurationCells.convexLinkEquiv`): the maps are `x ↦ P x / ‖P x‖` and `u ↦ p + ρ s(u)`, and the
straight-line homotopy stays in `W ∖ ker P`. So its cohomology with coefficients in `𝔽₂` is that of
the sphere of dimension `c - 1` (`IsLink`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CategoryTheory Module Topology Metric TauCeti
open TopComb.Height (F R H)
open TopComb.Postnikov (pull)

/-! ### The homotopy equivalence -/

section Convex

variable {V E : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : V →L[ℝ] E} {s : E →L[ℝ] V} {W : Set V} {p : V}

/-- There is a homotopy equivalence between `W ∖ ker P` and the unit sphere of the target of
`P`, for an open convex set `W` that contains a zero of `P`. -/
theorem nonempty_convexLinkEquiv [ContinuousSMul ℝ V] (hs : ∀ e, P (s e) = e)
    (hW : Convex ℝ W) (hWo : IsOpen W) (hp : p ∈ W) (hPp : P p = 0) :
    Nonempty (ContinuousMap.HomotopyEquiv {x : V // x ∈ W ∧ P x ≠ 0} (sphere (0 : E) 1)) := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball (0 : E) ε ⊆ (fun e ↦ p + s e) ⁻¹' W :=
    Metric.isOpen_iff.mp (hWo.preimage (by fun_prop)) 0 (by simpa using hp)
  have hρ (u : sphere (0 : E) 1) : p + s ((ε / 2) • u.1) ∈ W := hball (by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hρ' (u : sphere (0 : E) 1) : P (p + s ((ε / 2) • u.1)) = (ε / 2) • u.1 := by
    rw [map_add, hPp, zero_add, hs]
  have hu (u : sphere (0 : E) 1) : u.1 ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hfc : Continuous fun x : {x : V // x ∈ W ∧ P x ≠ 0} ↦ ‖P x.1‖⁻¹ • P x.1 :=
    ((by fun_prop : Continuous fun x : {x : V // x ∈ W ∧ P x ≠ 0} ↦ ‖P x.1‖).inv₀
      fun x ↦ norm_ne_zero_iff.mpr x.2.2).smul (by fun_prop)
  have hfs (x : {x : V // x ∈ W ∧ P x ≠ 0}) : ‖P x.1‖⁻¹ • P x.1 ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2.2)]
  let f : C({x : V // x ∈ W ∧ P x ≠ 0}, sphere (0 : E) 1) :=
    ⟨fun x ↦ ⟨‖P x.1‖⁻¹ • P x.1, hfs x⟩, hfc.subtype_mk hfs⟩
  let g : C(sphere (0 : E) 1, {x : V // x ∈ W ∧ P x ≠ 0}) :=
    ⟨fun u ↦ ⟨p + s ((ε / 2) • u.1), hρ u, by
      rw [hρ']; exact smul_ne_zero (half_pos hε).ne' (hu u)⟩, by fun_prop⟩
  have hPf (x : {x : V // x ∈ W ∧ P x ≠ 0}) (t : unitInterval) :
      P (((1 : ℝ) - t) • (g (f x)).1 + (t : ℝ) • x.1) =
        ((1 - (t : ℝ)) * (ε / 2 * ‖P x.1‖⁻¹) + t) • P x.1 := by
    rw [map_add, map_smul, map_smul]
    change (1 - (t : ℝ)) • P (p + s ((ε / 2) • (f x).1)) + _ = _
    rw [hρ']
    change (1 - (t : ℝ)) • (ε / 2) • ‖P x.1‖⁻¹ • P x.1 + _ = _
    module
  have hne (q : unitInterval × {x : V // x ∈ W ∧ P x ≠ 0}) :
      P (((1 : ℝ) - q.1) • (g (f q.2)).1 + (q.1 : ℝ) • q.2.1) ≠ 0 := by
    rw [hPf]
    refine smul_ne_zero ?_ q.2.2.2
    have h₁ : 0 < ε / 2 * ‖P q.2.1‖⁻¹ :=
      mul_pos (half_pos hε) (inv_pos.mpr (norm_pos_iff.mpr q.2.2.2))
    rcases eq_or_lt_of_le q.1.2.1 with h | h
    · rw [← h]
      simpa using ⟨hε.ne', q.2.2.2⟩
    · exact (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr q.1.2.2) h₁.le) h).ne'
  let G : C(unitInterval × {x : V // x ∈ W ∧ P x ≠ 0}, {x : V // x ∈ W ∧ P x ≠ 0}) :=
    ⟨fun q ↦ ⟨((1 : ℝ) - q.1) • (g (f q.2)).1 + (q.1 : ℝ) • q.2.1,
      hW (g (f q.2)).2.1 q.2.2.1 (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring), hne q⟩, by fun_prop⟩
  have hG₀ (x : {x : V // x ∈ W ∧ P x ≠ 0}) : G (0, x) = g (f x) :=
    Subtype.ext (show ((1 : ℝ) - (0 : unitInterval)) • (g (f x)).1 +
      ((0 : unitInterval) : ℝ) • x.1 = (g (f x)).1 by simp)
  have hG₁ (x : {x : V // x ∈ W ∧ P x ≠ 0}) : G (1, x) = x :=
    Subtype.ext (show ((1 : ℝ) - (1 : unitInterval)) • (g (f x)).1 +
      ((1 : unitInterval) : ℝ) • x.1 = x.1 by simp)
  refine ⟨⟨f, g, ⟨⟨G, hG₀, hG₁⟩⟩, ?_⟩⟩
  · refine (ContinuousMap.ext fun u ↦ Subtype.ext ?_ : f.comp g = ContinuousMap.id _) ▸
      ContinuousMap.Homotopic.refl _
    change ‖P (p + s ((ε / 2) • u.1))‖⁻¹ • P (p + s ((ε / 2) • u.1)) = u.1
    rw [hρ', norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul]

end Convex

/-! ### Dimensions of the cohomology groups of links -/

/-- The dimension of `Hⁱ(S^{c-1}; 𝔽₂)`; the sphere of dimension `-1` is empty. -/
def linkDim : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => (if i = 0 then 1 else 0) + if i = k then 1 else 0

/-- The space `A` has cohomology groups with coefficients in `𝔽₂` of the dimensions of those of the
sphere of dimension `c - 1`. -/
structure IsLink (c : ℕ) (A : Type) [TopologicalSpace A] : Prop where
  finite : ∀ i, Module.Finite F (H A i)
  finrank_eq : ∀ i, finrank F (H A i) = linkDim c i

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem IsLink.of_homotopyEquiv {c : ℕ} (h : IsLink c Y) (e : ContinuousMap.HomotopyEquiv X Y) :
    IsLink c X :=
  ⟨fun i ↦ have := h.finite i; Module.Finite.equiv (pullHomotopyEquiv e i),
    fun i ↦ (pullHomotopyEquiv e i).symm.finrank_eq.trans (h.finrank_eq i)⟩

theorem isLink_zero [IsEmpty X] : IsLink 0 X := by
  have h (i : ℕ) : Subsingleton (H X i) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ (TopCat.of X) i)
  exact ⟨fun i ↦ inferInstance, fun i ↦ finrank_zero_of_subsingleton⟩

/-- The cohomology of a contractible space. -/
theorem finrank_of_contractibleSpace [ContractibleSpace X] (i : ℕ) :
    Module.Finite F (H X i) ∧ finrank F (H X i) = if i = 0 then 1 else 0 := by
  split_ifs with hi
  · subst hi
    let e : H X 0 ≃ₗ[F] F := valueEquiv (Classical.arbitrary X)
    exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (finrank_self F)⟩
  · have : Subsingleton (H X i) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_contractibleSpace _ _ _ (TopCat.of X) hi)
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩

/-- The unit sphere of `ℝ^{k+1}`. -/
abbrev USphere (k : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

private theorem positive_degree (k i : ℕ) :
    Module.Finite F (H (USphere k) (i + 1)) ∧
      finrank F (H (USphere k) (i + 1)) = if i + 1 = k then 1 else 0 := by
  let e : H (TopCat.sphere.{0} k) (i + 1) ≃ₗ[F] H (USphere k) (i + 1) :=
    pullHomotopyEquiv Homeomorph.ulift.symm.toHomotopyEquiv (i + 1)
  split_ifs with h
  · subst h
    let e' := e.symm.trans (singularCohomologyTopCatSphereEquiv F R i)
    exact ⟨Module.Finite.equiv e'.symm, e'.finrank_eq.trans (finrank_self F)⟩
  · have : Subsingleton (H (TopCat.sphere.{0} k) (i + 1)) :=
      ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_topCatSphere_of_ne F R k i h)
    have : Subsingleton (H (USphere k) (i + 1)) := e.symm.toEquiv.subsingleton
    exact ⟨inferInstance, finrank_zero_of_subsingleton⟩

private theorem not_joined_neg (u : USphere 0) : ¬ Joined u (-u) := by
  rintro ⟨γ⟩
  let f : unitInterval → ℝ := fun t ↦ (γ t).1 0
  have hf : Continuous f := by fun_prop
  have hne (v : USphere 0) : v.1 0 ≠ 0 := fun h ↦ ne_zero_of_mem_unit_sphere v <| by
    ext i
    rw [Fin.eq_zero i, h]
    rfl
  have h₀ : f 0 = u.1 0 := by simp [f]
  have h₁ : f 1 = -(u.1 0) := by simp [f]
  have : (0 : ℝ) ∈ Set.range f := by
    rcases lt_or_gt_of_ne (hne u) with h | h
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, by linarith⟩ ⟨1, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨1, by linarith⟩ ⟨0, by linarith⟩
  obtain ⟨t, ht⟩ := this
  exact hne _ ht

private theorem eq_or_eq_neg (u v : USphere 0) : v = u ∨ v = -u := by
  have h (w : USphere 0) : w.1 0 = 1 ∨ w.1 0 = -1 := by
    have hw := norm_eq_of_mem_sphere w
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hw
    exact (mul_eq_zero.mp (show (w.1 0 - 1) * (w.1 0 + 1) = 0 by linear_combination hw)).imp
      sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hext {a b : USphere 0} (hab : a.1 0 = b.1 0) : a = b :=
    Subtype.ext (by ext i; rw [Fin.eq_zero i, hab])
  rcases h u with hu | hu <;> rcases h v with hv | hv
  exacts [.inl (hext (hv.trans hu.symm)), .inr (hext (by simp [hu, hv])),
    .inr (hext (by simp [hu, hv])), .inl (hext (hv.trans hu.symm))]

theorem isLink_sphere (k : ℕ) : IsLink (k + 1) (USphere k) := by
  have h₀ : Module.Finite F (H (USphere k) 0) ∧
      finrank F (H (USphere k) 0) = linkDim (k + 1) 0 := by
    cases k with
    | zero =>
      let u : USphere 0 := Classical.choice
        (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
      let e : H (USphere 0) 0 ≃ₗ[F] F × F := LinearEquiv.ofBijective ((value u).prod (value (-u)))
        ⟨fun x y hxy ↦ value_ext fun v ↦ by
          rcases eq_or_eq_neg u v with rfl | rfl
          · exact congrArg Prod.fst hxy
          · exact congrArg Prod.snd hxy, fun ⟨a, b⟩ ↦ by
          classical
          obtain ⟨x, hx⟩ := exists_value_eq (fun v : USphere 0 ↦ if v = u then a else b)
            fun v w hvw ↦ by
              rcases eq_or_eq_neg v w with rfl | rfl
              · rfl
              · exact absurd hvw (not_joined_neg v)
          have hne : -u ≠ u := (ne_neg_of_mem_unit_sphere ℝ u).symm
          exact ⟨x, Prod.ext (by simp [hx]) (by simp [hx, hne])⟩⟩
      exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (by simp [linkDim])⟩
    | succ k =>
      have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (k + 2))) := by
        rw [← finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
        omega
      have : PathConnectedSpace (USphere (k + 1)) := isPathConnected_iff_pathConnectedSpace.mp
        (isPathConnected_sphere hr 0 zero_le_one)
      let e : H (USphere (k + 1)) 0 ≃ₗ[F] F := valueEquiv (Classical.arbitrary _)
      exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (by simp [linkDim])⟩
  exact ⟨fun i ↦ i.casesOn h₀.1 fun i ↦ (positive_degree k i).1,
    fun i ↦ i.casesOn h₀.2 fun i ↦ (positive_degree k i).2.trans (by simp [linkDim])⟩

/-- **The link of a convex set along a linear subspace.** Let `W` be open and convex and let
`P : V → ℝ^σ` be linear with a linear section and with a zero in `W`. Then `W ∖ ker P` has the
cohomology groups of a sphere of dimension `|σ| - 1`. -/
theorem isLink_convex {V σ : Type} [Fintype σ] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {P : V →L[ℝ] EuclideanSpace ℝ σ}
    {s : EuclideanSpace ℝ σ →L[ℝ] V} (hs : ∀ e, P (s e) = e) {W : Set V} (hW : Convex ℝ W)
    (hWo : IsOpen W) {p : V} (hp : p ∈ W) (hPp : P p = 0) {c : ℕ} (hc : Fintype.card σ = c) :
    IsLink c {x : V // x ∈ W ∧ P x ≠ 0} := by
  cases c with
  | zero =>
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hc
    have : IsEmpty {x : V // x ∈ W ∧ P x ≠ 0} := ⟨fun x ↦ x.2.2 (Subsingleton.elim _ _)⟩
    exact isLink_zero
  | succ k =>
    let e : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hc)
    let a : EuclideanSpace ℝ σ →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) := e.toContinuousLinearEquiv
    let b : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ σ :=
      e.symm.toContinuousLinearEquiv
    have hab (x) : a (P (s (b x))) = x := (congrArg e (hs (b x))).trans (e.apply_symm_apply x)
    obtain ⟨h⟩ := nonempty_convexLinkEquiv (P := a.comp P) (s := s.comp b) hab hW hWo hp
      ((congrArg a hPp).trans (map_zero a))
    let f : {x : V // x ∈ W ∧ P x ≠ 0} ≃ₜ
        {x : V // x ∈ W ∧ a.comp P x ≠ 0} :=
      Homeomorph.setCongr (s := {x | x ∈ W ∧ P x ≠ 0}) (t := {x | x ∈ W ∧ a.comp P x ≠ 0})
        (Set.ext fun x ↦ and_congr_right fun _ ↦ not_congr
        (e.map_eq_zero_iff (x := P x)).symm)
    exact ((isLink_sphere k).of_homotopyEquiv h).of_homotopyEquiv f.toHomotopyEquiv

end TopComb.ConfigurationCells
