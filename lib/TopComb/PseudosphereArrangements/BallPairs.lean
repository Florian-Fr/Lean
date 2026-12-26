module

public import TopComb.PseudosphereArrangements.Dimension
import DifferentialGeometry.Topology.Homeomorph.SphereExtension
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Balls and their boundary spheres

A pair `(C, B)` of subsets of a space is a ball of dimension `n` with its boundary (`IsBallPair`) if
there is a homeomorphism of the closed unit ball of `ℝ^n` with `C` under which the unit sphere
corresponds to `B`.

## Main results

* `IsBallPair.exists_extension`: a homeomorphism of the boundaries of two balls extends to the
  balls. The extension is the cone (the trick of J. W. Alexander).
* `exists_union`: gluing of homeomorphisms of closed sets.
* `IsCut.isBallPair`, `isCut_of_isBallPair`: a sphere is cut by a sign function if and only if its
  two closed sides are balls whose common boundary is the set of the zeros.
* `isBallPair_of_homeomorph`: the boundary of an `n`-dimensional ball in an `n`-dimensional sphere
  is its frontier.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {C B : Set X} {C' B' : Set X'}
  {n : ℕ} {g : X → SignType} {s : SignType}

/-- The set `C` is a ball of dimension `n` with the boundary `B`. -/
def IsBallPair (n : ℕ) (C B : Set X) : Prop :=
  B ⊆ C ∧ ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ C, ∀ x, (e x : X) ∈ B ↔ ‖x.1‖ = 1

theorem IsBallPair.subset (h : IsBallPair n C B) : B ⊆ C := h.1

theorem IsBallPair.isCompact (h : IsBallPair n C B) : IsCompact C := by
  obtain ⟨-, e, -⟩ := h
  exact isCompact_iff_compactSpace.2 e.compactSpace

theorem IsBallPair.nonempty (h : IsBallPair n C B) : C.Nonempty := by
  obtain ⟨-, e, -⟩ := h
  exact ⟨e ⟨0, by simp⟩, (e _).2⟩

/-- The restriction of the homeomorphism to the boundary. -/
theorem IsBallPair.exists_boundary (h : IsBallPair n C B) :
    ∃ (e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ C)
      (e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ B),
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (e₀ x : X) = e ⟨x.1, sphere_subset_closedBall x.2⟩ := by
  obtain ⟨hBC, e, he⟩ := h
  have hn : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖x.1‖ = 1 := fun x =>
    mem_sphere_zero_iff_norm.1 x.2
  refine ⟨e,
    { toFun := fun x => ⟨e ⟨x.1, sphere_subset_closedBall x.2⟩, (he _).2 (hn x)⟩
      invFun := fun y => ⟨e.symm ⟨y.1, hBC y.2⟩, mem_sphere_zero_iff_norm.2
        ((he _).1 (by rw [e.apply_symm_apply]; exact y.2))⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun x => rfl⟩

/-- The boundary of a ball of dimension `n + 1` is a sphere of dimension `n`. -/
theorem IsBallPair.isTopSphere (h : IsBallPair (n + 1) C B) : IsTopSphere n B := by
  obtain ⟨-, e₀, -⟩ := h.exists_boundary
  exact ⟨e₀⟩

theorem IsBallPair.boundary_eq_empty (h : IsBallPair 0 C B) : B = ∅ := by
  obtain ⟨-, e₀, -⟩ := h.exists_boundary
  refine eq_empty_of_forall_notMem fun y hy => ?_
  have h1 := mem_sphere_zero_iff_norm.1 (e₀.symm ⟨y, hy⟩).2
  rw [Subsingleton.elim (e₀.symm ⟨y, hy⟩).1 0, norm_zero] at h1
  exact zero_ne_one h1

theorem IsBallPair.isCompact_boundary (h : IsBallPair n C B) : IsCompact B := by
  obtain ⟨-, e₀, -⟩ := h.exists_boundary
  exact isCompact_iff_compactSpace.2 e₀.compactSpace

/-- A function that is continuous and bijective on a compact set gives a homeomorphism. -/
theorem exists_homeomorph_of_bijOn [T2Space X'] {f : X → X'} (hC : IsCompact C)
    (hf : ContinuousOn f C) (hb : BijOn f C C') : ∃ e : C ≃ₜ C', ∀ x, (e x : X') = f x := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hc : Continuous (hb.equiv f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2, fun x => rfl⟩

/-- A homeomorphism of subsets is given by a function that is defined everywhere. -/
theorem exists_bijOn_of_homeomorph (e : C ≃ₜ C') (h : C'.Nonempty) :
    ∃ F : X → X', ContinuousOn F C ∧ BijOn F C C' ∧ ∀ x : C, F x = e x := by
  classical
  obtain ⟨p, hp⟩ := h
  let F : X → X' := fun x => if hx : x ∈ C then e ⟨x, hx⟩ else p
  have hF : ∀ x : C, F x = e x := fun x => by simp [F]
  refine ⟨F, ?_, ⟨fun x hx => hF ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    hF⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (hF x).symm
  · rw [hF ⟨x, hx⟩, hF ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x, x.2, by rw [hF, hx]⟩

/-- The image of a ball under a function that is continuous and injective on it. -/
theorem IsBallPair.image [T2Space X'] (h : IsBallPair n C B) {f : X → X'} (hf : ContinuousOn f C)
    (hb : BijOn f C C') (hB : ∀ x ∈ C, f x ∈ B' ↔ x ∈ B) (hB' : B' ⊆ C') : IsBallPair n C' B' := by
  obtain ⟨e', he'⟩ := exists_homeomorph_of_bijOn h.isCompact hf hb
  obtain ⟨-, e, he⟩ := h
  exact ⟨hB', e.trans e', fun x => by
    rw [Homeomorph.trans_apply, he', hB _ (e x).2, he]⟩

/-- **Extension to a ball.** A homeomorphism of the boundaries of two balls of the same dimension
extends to a homeomorphism of the balls. -/
theorem IsBallPair.exists_extension (h : IsBallPair n C B) (h' : IsBallPair n C' B') {f : X → X'}
    (hf : ContinuousOn f B) (hb : BijOn f B B') [T2Space X'] :
    ∃ F : X → X', ContinuousOn F C ∧ BijOn F C C' ∧ EqOn F f B := by
  classical
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_bijOn h.isCompact_boundary hf hb
  obtain ⟨e, e₀, he₀⟩ := h.exists_boundary
  obtain ⟨e', e₀', he₀'⟩ := h'.exists_boundary
  let ψ := DifferentialGeometry.Topology.closedBallHomeomorphExtension
    ((e₀.trans φ).trans e₀'.symm)
  let Φ : C ≃ₜ C' := (e.symm.trans ψ).trans e'
  obtain ⟨F, hF, hbF, hFΦ⟩ := exists_bijOn_of_homeomorph Φ h'.nonempty
  refine ⟨F, hF, hbF, ?_⟩
  · intro x hx
    have hxC := h.subset hx
    rw [hFΦ ⟨x, hxC⟩]
    obtain ⟨u, hu⟩ := e₀.surjective ⟨x, hx⟩
    have h1 : e.symm ⟨x, hxC⟩ = ⟨u.1, sphere_subset_closedBall u.2⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext ((congrArg Subtype.val hu).symm.trans (he₀ u))
    have h2 : Φ ⟨x, hxC⟩ = e' (ψ (e.symm ⟨x, hxC⟩)) := rfl
    rw [h2, h1, DifferentialGeometry.Topology.closedBallHomeomorphExtension_apply_sphere, ← he₀']
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hu]
    exact hφ _

/-- **Gluing.** Two functions that are continuous and bijective on closed sets, agree on the
intersection, and whose images meet only in the image of the intersection, can be glued. -/
theorem exists_union {C₁ C₂ : Set X} {D₁ D₂ : Set X'} {f₁ f₂ : X → X'} (h₁ : IsClosed C₁)
    (h₂ : IsClosed C₂) (hf₁ : ContinuousOn f₁ C₁) (hf₂ : ContinuousOn f₂ C₂) (hb₁ : BijOn f₁ C₁ D₁)
    (hb₂ : BijOn f₂ C₂ D₂) (heq : EqOn f₁ f₂ (C₁ ∩ C₂))
    (hD : ∀ x ∈ C₁, f₁ x ∈ D₂ → x ∈ C₂) :
    ∃ f : X → X', ContinuousOn f (C₁ ∪ C₂) ∧ BijOn f (C₁ ∪ C₂) (D₁ ∪ D₂) ∧ EqOn f f₁ C₁ ∧
      EqOn f f₂ C₂ := by
  classical
  let f : X → X' := fun x => if x ∈ C₁ then f₁ x else f₂ x
  have e₁ : EqOn f f₁ C₁ := fun x hx => by simp [f, hx]
  have e₂ : EqOn f f₂ C₂ := fun x hx => by
    by_cases h : x ∈ C₁
    · simpa [f, h] using heq ⟨h, hx⟩
    · simp [f, h]
  refine ⟨f, (hf₁.congr e₁).union_of_isClosed (hf₂.congr e₂) h₁ h₂, ⟨?_, ?_, ?_⟩, e₁, e₂⟩
  · rintro x (hx | hx)
    · exact Or.inl (e₁ hx ▸ hb₁.mapsTo hx)
    · exact Or.inr (e₂ hx ▸ hb₂.mapsTo hx)
  · have key : ∀ x ∈ C₁, ∀ y ∈ C₂, f x = f y → x = y := fun x hx y hy hxy => by
      rw [e₁ hx, e₂ hy] at hxy
      have hx2 : x ∈ C₂ := hD x hx (hxy ▸ hb₂.mapsTo hy)
      exact hb₂.injOn hx2 hy ((heq ⟨hx, hx2⟩).symm.trans hxy)
    rintro x (hx | hx) y (hy | hy) hxy
    · exact hb₁.injOn hx hy (by rwa [e₁ hx, e₁ hy] at hxy)
    · exact key x hx y hy hxy
    · exact (key y hy x hx hxy.symm).symm
    · exact hb₂.injOn hx hy (by rwa [e₂ hx, e₂ hy] at hxy)
  · rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := hb₁.surjOn hy
      exact ⟨x, Or.inl hx, e₁ hx⟩
    · obtain ⟨x, hx, rfl⟩ := hb₂.surjOn hy
      exact ⟨x, Or.inr hx, e₂ hx⟩

/-! ### Hemispheres -/

private theorem sign_real {s : SignType} (hs : s ≠ 0) :
    SignType.sign (((s : ℤ) : ℝ)) = s ∧ ((s : ℤ) : ℝ) ^ 2 = 1 := by
  rcases s.trichotomy with rfl | rfl | rfl
  · simp
  · exact absurd rfl hs
  · simp

/-- The point of the hemisphere above a point of the ball. -/
private noncomputable def lift (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  addZero v + EuclideanSpace.single (Fin.last n) (a * √(1 - ‖v‖ ^ 2))

private theorem lift_last (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    lift a v (Fin.last n) = a * √(1 - ‖v‖ ^ 2) := by simp [lift]

private theorem dropLast_lift (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) : dropLast (lift a v) = v := by
  ext k
  simp [lift, Fin.castSucc_ne_last]

private theorem norm_sq (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ‖dropLast x‖ ^ 2 + x (Fin.last n) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]

private theorem ext_dropLast {x y : EuclideanSpace ℝ (Fin (n + 1))} (h : dropLast x = dropLast y)
    (h' : x (Fin.last n) = y (Fin.last n)) : x = y := by
  ext k
  induction k using Fin.lastCases with
  | last => exact h'
  | cast k => exact congrArg (fun z => z.ofLp k) h

private theorem isBallPair_hemisphere (hs : s ≠ 0) :
    IsBallPair n {x : UnitSphere n | SignType.sign (x.1 (Fin.last n)) = 0 ∨
      SignType.sign (x.1 (Fin.last n)) = s} {x | SignType.sign (x.1 (Fin.last n)) = 0} := by
  obtain ⟨h1, h2⟩ := sign_real hs
  set a : ℝ := ((s : ℤ) : ℝ)
  have hv : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ 1 - ‖v.1‖ ^ 2 := fun v => by
    have := mem_closedBall_zero_iff.1 v.2
    nlinarith [norm_nonneg v.1]
  have hl : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖lift a v.1‖ = 1 := fun v => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq, dropLast_lift, lift_last, mul_pow, h2,
      Real.sq_sqrt (hv v)]
    ring
  have hsgn : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      SignType.sign (lift a v.1 (Fin.last n)) = 0 ∨
        SignType.sign (lift a v.1 (Fin.last n)) = s := fun v => by
    rw [lift_last, sign_mul, h1]
    rcases (Real.sqrt_nonneg (1 - ‖v.1‖ ^ 2)).eq_or_lt with h | h
    · rw [← h, sign_zero, mul_zero]
      exact Or.inl rfl
    · rw [sign_pos h, mul_one]
      exact Or.inr rfl
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) => lift a v := by
    unfold lift
    refine continuous_addZero.add ?_
    have h3 : Continuous fun t : ℝ => (Pi.single (Fin.last n) t : Fin (n + 1) → ℝ) :=
      continuous_single (A := fun _ => ℝ) (Fin.last n)
    exact ((PiLp.continuous_toLp 2 _).comp h3).comp (by fun_prop)
  refine ⟨fun x hx => Or.inl hx,
    { toFun := fun v => ⟨⟨lift a v.1, mem_sphere_zero_iff_norm.2 (hl v)⟩, hsgn v⟩
      invFun := fun x => ⟨dropLast x.1.1, by
        have h3 := norm_sq x.1.1
        rw [mem_sphere_zero_iff_norm.1 x.1.2] at h3
        rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
        nlinarith [sq_nonneg (x.1.1 (Fin.last n))]⟩
      left_inv := fun v => Subtype.ext (dropLast_lift _ _)
      right_inv := fun x => Subtype.ext (Subtype.ext (ext_dropLast (dropLast_lift _ _) ?_))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun v => ?_⟩
  · have h3 := norm_sq x.1.1
    rw [mem_sphere_zero_iff_norm.1 x.1.2, one_pow] at h3
    have h4 : 1 - ‖dropLast x.1.1‖ ^ 2 = x.1.1 (Fin.last n) ^ 2 := by linarith
    rw [lift_last, h4, Real.sqrt_sq_eq_abs]
    rcases x.2 with h5 | h5
    · rw [sign_eq_zero_iff.1 h5, abs_zero, mul_zero]
    · nth_rw 2 [← sign_mul_abs (x.1.1 (Fin.last n))]
      rw [h5]
      rcases s.trichotomy with rfl | rfl | rfl <;> simp [a]
  · change SignType.sign (lift a v.1 (Fin.last n)) = 0 ↔ _
    have ha : a ≠ 0 := fun h => by simp [h] at h2
    rw [sign_eq_zero_iff, lift_last, mul_eq_zero, Real.sqrt_eq_zero (hv v)]
    refine ⟨fun h => ?_, fun h => Or.inr (by rw [h]; norm_num)⟩
    have h5 := h.resolve_left ha
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    linarith

/-- The closed sides of a sphere that is cut are balls, and their boundary is the equator. -/
theorem IsCut.isBallPair [T2Space X] (h : IsCut n C g) (hs : s ≠ 0) :
    IsBallPair n {x ∈ C | g x = 0 ∨ g x = s} {x ∈ C | g x = 0} := by
  obtain ⟨f, hf⟩ := h
  refine (isBallPair_hemisphere (n := n) hs).image (f := fun x => (f x : X)) (by fun_prop) ?_ ?_ ?_
  · refine ⟨fun x hx => ⟨(f x).2, ?_⟩, fun x _ y _ hxy => f.injective (Subtype.ext hxy), ?_⟩
    · rw [hf]
      exact hx
    · rintro y ⟨hy, hys⟩
      refine ⟨f.symm ⟨y, hy⟩, ?_, by simp⟩
      change SignType.sign _ = 0 ∨ SignType.sign _ = s
      rwa [← hf, f.apply_symm_apply]
  · intro x _
    exact ⟨fun h => (hf x).symm.trans h.2, fun h => ⟨(f x).2, (hf x).trans h⟩⟩
  · exact fun x hx => ⟨hx.1, Or.inl hx.2⟩

private theorem isCut_unitSphere :
    IsCut n (univ : Set (UnitSphere n)) fun x => SignType.sign (x.1 (Fin.last n)) :=
  ⟨(Homeomorph.Set.univ _).symm, fun _ => rfl⟩

private theorem sign_cases : ∀ a : SignType, a = 0 ∨ a = 1 ∨ a = -1 := by decide

/-- **Spheres with two sides.** Let the closed sides of `g` in `C` be balls of dimension `n`, whose
common boundary is the set of the zeros of `g` in `C`. Then `C` is a sphere that is cut by `g`. -/
theorem isCut_of_isBallPair [T2Space X]
    (h₁ : IsBallPair n {x ∈ C | g x = 0 ∨ g x = 1} {x ∈ C | g x = 0})
    (h₂ : IsBallPair n {x ∈ C | g x = 0 ∨ g x = -1} {x ∈ C | g x = 0}) : IsCut n C g := by
  have k₁ := (isCut_unitSphere (n := n)).isBallPair (s := 1) (by decide)
  have k₂ := (isCut_unitSphere (n := n)).isBallPair (s := -1) (by decide)
  set g₀ : UnitSphere n → SignType := fun x => SignType.sign (x.1 (Fin.last n)) with hg₀
  -- a homeomorphism of the first sides
  obtain ⟨f₁, hf₁, hb₁, h0₁⟩ : ∃ f : UnitSphere n → X,
      ContinuousOn f {x ∈ univ | g₀ x = 0 ∨ g₀ x = 1} ∧
      BijOn f {x ∈ univ | g₀ x = 0 ∨ g₀ x = 1} {x ∈ C | g x = 0 ∨ g x = 1} ∧
      BijOn f {x ∈ univ | g₀ x = 0} {x ∈ C | g x = 0} := by
    have hne := h₁.nonempty
    obtain ⟨-, e, he⟩ := k₁
    obtain ⟨-, e', he'⟩ := h₁
    let Φ := e.symm.trans e'
    have hΦ : ∀ x, (Φ x : X) ∈ {x ∈ C | g x = 0} ↔ (x : UnitSphere n) ∈ {x ∈ univ | g₀ x = 0} := by
      intro x
      have h1 := he (e.symm x)
      rw [e.apply_symm_apply] at h1
      exact (he' (e.symm x)).trans h1.symm
    obtain ⟨F, hF, hbF, hFΦ⟩ := exists_bijOn_of_homeomorph Φ hne
    refine ⟨F, hF, hbF, fun x hx => ?_, fun x hx y hy hxy =>
      hbF.injOn ⟨hx.1, Or.inl hx.2⟩ ⟨hy.1, Or.inl hy.2⟩ hxy,
      fun y hy => ?_⟩
    · have h1 := hFΦ ⟨x, hx.1, Or.inl hx.2⟩
      exact h1 ▸ (hΦ ⟨x, hx.1, Or.inl hx.2⟩).2 hx
    · obtain ⟨x, hx⟩ := Φ.surjective ⟨y, hy.1, Or.inl hy.2⟩
      exact ⟨x, (hΦ x).1 (by rw [hx]; exact hy), by rw [hFΦ, hx]⟩
  obtain ⟨f₂, hf₂, hb₂, he₂⟩ := k₂.exists_extension h₂
    (hf₁.mono fun x hx => ⟨hx.1, Or.inl hx.2⟩) h0₁
  have hc₁ : IsClosed {x ∈ univ | g₀ x = 0 ∨ g₀ x = 1} := k₁.isCompact.isClosed
  have hc₂ : IsClosed {x ∈ univ | g₀ x = 0 ∨ g₀ x = -1} := k₂.isCompact.isClosed
  have aux : ∀ a : SignType, (a = 0 ∨ a = 1) → (a = 0 ∨ a = -1) → a = 0 := by decide
  obtain ⟨f, hf, hb, hff₁, hff₂⟩ := exists_union hc₁ hc₂ hf₁ hf₂ hb₁ hb₂
    (fun x hx => (he₂ ⟨hx.1.1, aux _ hx.1.2 hx.2.2⟩).symm) (fun x hx hx2 => by
      have h3 : f₁ x ∈ {x ∈ C | g x = 0} := ⟨hx2.1, aux _ (hb₁.mapsTo hx).2 hx2.2⟩
      obtain ⟨y, hy, hyx⟩ := h0₁.surjOn h3
      obtain rfl := hb₁.injOn ⟨hy.1, Or.inl hy.2⟩ hx hyx
      exact ⟨hy.1, Or.inl hy.2⟩)
  have hu : {x ∈ univ | g₀ x = 0 ∨ g₀ x = 1} ∪ {x ∈ univ | g₀ x = 0 ∨ g₀ x = -1} = univ :=
    eq_univ_of_forall fun x => (sign_cases (g₀ x)).elim (fun h => Or.inl ⟨mem_univ x, Or.inl h⟩)
      fun h => h.imp (fun h => ⟨mem_univ x, Or.inr h⟩) fun h => ⟨mem_univ x, Or.inr h⟩
  have hu' : {x ∈ C | g x = 0 ∨ g x = 1} ∪ {x ∈ C | g x = 0 ∨ g x = -1} = C := by
    refine Subset.antisymm (union_subset (fun x h => h.1) fun x h => h.1) fun x hx => ?_
    exact (sign_cases (g x)).elim (fun h => Or.inl ⟨hx, Or.inl h⟩)
      fun h => h.imp (fun h => ⟨hx, Or.inr h⟩) fun h => ⟨hx, Or.inr h⟩
  rw [hu] at hf hb
  rw [hu'] at hb
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_bijOn isCompact_univ hf hb
  refine ⟨(Homeomorph.Set.univ _).symm.trans Φ, fun x => ?_⟩
  have h1 : (((Homeomorph.Set.univ _).symm.trans Φ) x : X) = f x := hΦ _
  rw [h1]
  change g (f x) = g₀ x
  have aux₂ : ∀ {a b c : SignType}, (a = 0 ↔ b = 0) → (a = 0 ∨ a = c) → (b = 0 ∨ b = c) →
    b = a := by decide
  rcases (hu.ge (mem_univ x) : _) with hx | hx
  · refine aux₂ ?_ hx.2 (hff₁ hx ▸ (hb₁.mapsTo hx).2)
    rw [hff₁ hx]
    refine ⟨fun h => (h0₁.mapsTo ⟨hx.1, h⟩).2, fun h => ?_⟩
    obtain ⟨y, hy, hyx⟩ := h0₁.surjOn (⟨(hb₁.mapsTo hx).1, h⟩ : f₁ x ∈ {x ∈ C | g x = 0})
    obtain rfl := hb₁.injOn ⟨hy.1, Or.inl hy.2⟩ hx hyx
    exact hy.2
  · refine aux₂ ?_ hx.2 (hff₂ hx ▸ (hb₂.mapsTo hx).2)
    rw [hff₂ hx]
    refine ⟨fun h => by rw [he₂ ⟨hx.1, h⟩]; exact (h0₁.mapsTo ⟨hx.1, h⟩).2, fun h => ?_⟩
    obtain ⟨y, hy, hyx⟩ := h0₁.surjOn (⟨(hb₂.mapsTo hx).1, h⟩ : f₂ x ∈ {x ∈ C | g x = 0})
    obtain rfl := hb₂.injOn ⟨hy.1, Or.inl hy.2⟩ hx ((he₂ hy).trans hyx)
    exact hy.2

/-! ### Balls in a sphere of the same dimension -/

/-- **The boundary of a ball in a sphere.** Let `Z` be a sphere of dimension `n` and let `C ⊆ Z` be
homeomorphic to the closed unit ball of `ℝ^n`. Then the boundary of the ball `C` is the set of its
points that are limits of points of `Z \ C`. -/
theorem isBallPair_of_homeomorph [T2Space X] {Z : Set X} (hZ : IsTopSphere n Z) (hCZ : C ⊆ Z)
    (e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ C) :
    IsBallPair n C (C ∩ closure (Z \ C)) := by
  obtain ⟨f⟩ := hZ
  let C₀ : Set (UnitSphere n) := {x | (f x : X) ∈ C}
  let f₀ : C ≃ₜ C₀ :=
    { toFun := fun x => ⟨f.symm ⟨x, hCZ x.2⟩, by simp [C₀]⟩
      invFun := fun x => ⟨f x.1, x.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  refine ⟨inter_subset_left, e, fun x => ?_⟩
  have h1 := (e.trans f₀).coe_apply_mem_interior_iff (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin n)) rfl x
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h1
  have hx := mem_closedBall_zero_iff.1 x.2
  have h2 : ‖x.1‖ = 1 ↔ ((e.trans f₀) x : UnitSphere n) ∉ interior C₀ := by
    rw [h1, not_lt]
    exact ⟨fun h => h.ge, fun h => hx.antisymm h⟩
  rw [h2, mem_inter_iff, and_iff_right (e x).2, ← mem_compl_iff, ← closure_compl]
  -- compare the closures
  have h3 : (fun z => (f z : X)) '' C₀ᶜ = Z \ C := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(f z).2, hz⟩
    · rintro ⟨hy, hyC⟩
      exact ⟨f.symm ⟨y, hy⟩, by simpa [C₀] using hyC, by simp⟩
  have hemb : IsClosedEmbedding fun z => (f z : X) :=
    Continuous.isClosedEmbedding (by fun_prop) fun _ _ h => f.injective (Subtype.ext h)
  rw [← h3, hemb.closure_image_eq]
  have h4 : (f ((e.trans f₀) x).1 : X) = e x := by simp [f₀]
  rw [← h4]
  exact hemb.injective.mem_set_image

end TopComb.PseudosphereArrangements
