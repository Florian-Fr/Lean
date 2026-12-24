module

public import TopComb.LensSpace.Equivalence
public import TopComb.LensSpace.Lifting
public import Mathlib.Topology.Homotopy.Equiv

/-!
# The homotopy classification of lens spaces

`TopComb.lensSpace_homotopyEquiv_iff`: let `n = k + 1 ≥ 1` and let `r₁, …, rₙ` and `s₁, …, sₙ` be
units of `ℤ/m`. The lens spaces `L(r₁, …, rₙ)` and `L(s₁, …, sₙ)` are homotopy equivalent if and
only if there is a unit `u` of `ℤ/m` with `r₁ ⋯ rₙ = ± uⁿ s₁ ⋯ sₙ` (T. tom Dieck, *Transformation
Groups*, II(4.13)).

A homotopy equivalence lifts to a map `H : S(r) → S(s)` with `H(ax) = (ua) H(x)` for a unit `u`.
This is a `ℤ/m`-map from `S(r)` to `S(us₁, …, usₙ)`, and it has degree `±1`. Conversely, a `ℤ/m`-map
`S(r) → S(us₁, …, usₙ)` of degree `±1` is a `ℤ/m`-homotopy equivalence, and the lens spaces
`L(us₁, …, usₙ)` and `L(s₁, …, sₙ)` have the same orbits.
-/

@[expose] public section

noncomputable section

open TauCeti unitInterval ContinuousMap

namespace TopComb

variable {m k : ℕ} [NeZero m]

namespace LensSphere

variable {r s : Fin (k + 1) → (ZMod m)ˣ}

local notation "Γ" => Multiplicative (ZMod m)

omit [NeZero m] in
variable (s) in
/-- The identity as a map from `S(us₁, …, usₙ)` to `S(s₁, …, sₙ)`. -/
def rescale (u : (ZMod m)ˣ) : LensSphere m (fun i ↦ u * s i) ≃ₜ LensSphere m s :=
  (toSphere _).trans (toSphere s).symm

omit [NeZero m] in
theorem coord_rescale (u : (ZMod m)ˣ) (x : LensSphere m fun i ↦ u * s i) :
    (rescale s u x).coord = x.coord := rfl

/-- `a ∈ ℤ/m` acts on `S(us₁, …, usₙ)` as `ua` acts on `S(s₁, …, sₙ)`. -/
theorem rescale_smul (u : (ZMod m)ˣ) (a : Γ) (x : LensSphere m fun i ↦ u * s i) :
    rescale s u (a • x) = Multiplicative.ofAdd ((u : ZMod m) * a.toAdd) • rescale s u x := by
  refine ext_coord fun i ↦ ?_
  rw [coord_rescale, coord_smul, coord_smul, coord_rescale, toAdd_ofAdd, Units.val_mul]
  congr 3
  ring

theorem rescale_symm_smul (u : (ZMod m)ˣ) (a : Γ) (x : LensSphere m s) :
    (rescale s u).symm (a • x) =
      Multiplicative.ofAdd (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * a.toAdd) • (rescale s u).symm x := by
  rw [Homeomorph.symm_apply_eq, rescale_smul, Homeomorph.apply_symm_apply, toAdd_ofAdd,
    Units.mul_inv_cancel_left, ofAdd_toAdd]

omit [NeZero m] in
theorem prod_rescale (u : (ZMod m)ˣ) (s : Fin (k + 1) → (ZMod m)ˣ) :
    ∏ i, ((u * s i : (ZMod m)ˣ) : ZMod m) = (u : ZMod m) ^ (k + 1) * ∏ i, (s i : ZMod m) := by
  simp only [Units.val_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A `ℤ/m`-homotopy equivalence `S(r) → S(us₁, …, usₙ)` induces a homotopy equivalence
`L(r) → L(s)`. -/
theorem nonempty_homotopyEquiv_of_gHomotopyInverse (u : (ZMod m)ˣ)
    (f : GMap Γ (LensSphere m r) (LensSphere m fun i ↦ u * s i))
    (g : GMap Γ (LensSphere m fun i ↦ u * s i) (LensSphere m r))
    (hgf : IsGHomotopic Γ (g.1.comp f.1) (ContinuousMap.id _))
    (hfg : IsGHomotopic Γ (f.1.comp g.1) (ContinuousMap.id _)) :
    Nonempty (LensSpace m r ≃ₕ LensSpace m s) := by
  let e := rescale s u
  let F : C(LensSphere m r, LensSphere m s) := (e : C(_, _)).comp f.1
  let G : C(LensSphere m s, LensSphere m r) := g.1.comp (e.symm : C(_, _))
  have hF (a : Γ) (x) : ∃ b : Γ, b • F x = F (a • x) :=
    ⟨_, (rescale_smul u a (f.1 x)).symm.trans (congrArg e (f.2 a x).symm)⟩
  have hG (a : Γ) (x) : ∃ b : Γ, b • G x = G (a • x) :=
    ⟨_, (g.2 _ (e.symm x)).symm.trans (congrArg g.1 (rescale_symm_smul u a x).symm)⟩
  obtain ⟨H, hH, hH0, hH1⟩ := hgf
  obtain ⟨H', hH', hH0', hH1'⟩ := hfg
  refine ⟨⟨descend F hF, descend G hG, ?_, ?_⟩⟩
  · refine homotopic_descend H (fun a t x ↦ ⟨a, (hH a t x).symm⟩) (fun x ↦ ?_) fun x ↦ ?_
    · rw [ContinuousMap.comp_apply, descend_proj, descend_proj, hH0]
      exact congrArg (fun y ↦ proj r (g.1 y)) (e.symm_apply_apply (f.1 x))
    · rw [hH1]
      rfl
  · refine homotopic_descend ⟨fun p ↦ e (H' (p.1, e.symm p.2)), by fun_prop⟩
      (fun a t x ↦ ⟨a, ?_⟩) (fun x ↦ ?_) fun x ↦ ?_
    · change a • e (H' (t, e.symm x)) = e (H' (t, e.symm (a • x)))
      rw [rescale_symm_smul, hH', rescale_smul, toAdd_ofAdd, Units.mul_inv_cancel_left,
        ofAdd_toAdd]
    · rw [ContinuousMap.comp_apply, descend_proj, descend_proj]
      exact congrArg (fun y ↦ proj s (e y)) (hH0' (e.symm x)).symm
    · change proj s x = proj s (e (H' (1, e.symm x)))
      rw [hH1']
      exact congrArg (proj s) (e.apply_symm_apply x).symm

/-- For `n = k + 1 ≥ 2` a homotopy equivalence `L(r) → L(s)` lifts to a map of spheres which is a
`ℤ/m`-map `S(r) → S(us₁, …, usₙ)` of degree `±1`, for a unit `u` of `ℤ/m`. -/
theorem exists_gMap_of_homotopyEquiv (hk : 1 ≤ k) (h : LensSpace m r ≃ₕ LensSpace m s) :
    ∃ (u : (ZMod m)ˣ) (f : GMap Γ (LensSphere m r) (LensSphere m fun i ↦ u * s i)),
      (degree f.1 = 1 ∨ degree f.1 = -1) ∧
        ∀ x, proj s (rescale s u (f.1 x)) = h.toFun (proj r x) := by
  obtain ⟨F, hF⟩ := exists_lift hk h.toFun
  obtain ⟨F', hF'⟩ := exists_lift hk h.invFun
  obtain ⟨c, hc⟩ := exists_twist F h.toFun hF
  obtain ⟨c', hc'⟩ := exists_twist F' h.invFun hF'
  obtain ⟨h1, h2⟩ := lift_homotopy (F'.comp F) (h := h.invFun.comp h.toFun)
    (fun x ↦ (hF' (F x)).trans (congrArg h.invFun (hF x))) h.left_inv
  have hcc : c' * c = 1 := h2 _ fun a x ↦ by
    rw [ContinuousMap.comp_apply, hc, hc', toAdd_ofAdd, mul_assoc]
    rfl
  let u : (ZMod m)ˣ := ⟨c, c', (mul_comm c c').trans hcc, hcc⟩
  let e := rescale s u
  let f : GMap Γ (LensSphere m r) (LensSphere m fun i ↦ u * s i) :=
    ⟨(e.symm : C(_, _)).comp F, fun a x ↦ e.injective (by
      refine Eq.trans ?_ (rescale_smul u a _).symm
      change e (e.symm (F (a • x))) = Multiplicative.ofAdd (c * a.toAdd) • e (e.symm (F x))
      rw [e.apply_symm_apply, e.apply_symm_apply, hc])⟩
  have h3 : (F'.comp (e : C(_, _))).comp f.1 = F'.comp F :=
    ContinuousMap.ext fun x ↦ congrArg F' (e.apply_symm_apply (F x))
  refine ⟨u, f, degree_eq_one_or_neg_one (h3 ▸ h1), fun x ↦ ?_⟩
  exact (congrArg (proj s) (e.apply_symm_apply (F x))).trans (hF x)

end LensSphere

/-- **The homotopy classification of lens spaces.** The lens spaces `L(r₁, …, rₙ)` and
`L(s₁, …, sₙ)`, `n = k + 1 ≥ 1`, with group `ℤ/m` are homotopy equivalent if and only if there is a
unit `u` of `ℤ/m` with `r₁ ⋯ rₙ = ± uⁿ s₁ ⋯ sₙ` in `ℤ/m`. -/
theorem lensSpace_homotopyEquiv_iff (r s : Fin (k + 1) → (ZMod m)ˣ) :
    Nonempty (LensSpace m r ≃ₕ LensSpace m s) ↔ ∃ u : (ZMod m)ˣ,
      ∏ i, (r i : ZMod m) = (u : ZMod m) ^ (k + 1) * ∏ i, (s i : ZMod m) ∨
        ∏ i, (r i : ZMod m) = -((u : ZMod m) ^ (k + 1) * ∏ i, (s i : ZMod m)) := by
  constructor
  · rintro ⟨h⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨r 0 * (s 0)⁻¹, .inl ?_⟩
      rw [Fin.prod_univ_one, Fin.prod_univ_one]
      refine Eq.trans ?_ (congrArg (· * (s 0 : ZMod m)) (pow_one _).symm)
      rw [← Units.val_mul, inv_mul_cancel_right]
    · obtain ⟨u, f, hf, -⟩ := LensSphere.exists_gMap_of_homotopyEquiv hk h
      have h1 := LensSphere.degree_mul_prod f
      rw [LensSphere.prod_rescale] at h1
      refine ⟨u, hf.imp (fun hf ↦ ?_) fun hf ↦ ?_⟩
      · rwa [hf, Int.cast_one, one_mul] at h1
      · rw [← h1, hf]
        simp
  · rintro ⟨u, hu⟩
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ (d : ZMod m) * ∏ i, (r i : ZMod m) =
        ∏ i, ((u * s i : (ZMod m)ˣ) : ZMod m) := by
      rw [LensSphere.prod_rescale]
      rcases hu with hu | hu
      · exact ⟨1, .inl rfl, by rw [hu, Int.cast_one, one_mul]⟩
      · exact ⟨-1, .inr rfl, by rw [hu]; simp⟩
    obtain ⟨f, rfl⟩ := LensSphere.exists_degree_eq hd'
    obtain ⟨g, h1, h2⟩ := LensSphere.exists_gHomotopyInverse f hd
    exact LensSphere.nonempty_homotopyEquiv_of_gHomotopyInverse u f g h1 h2

end TopComb
