module

public import TopComb.TransformationGroups.BrieskornPages.SectorRoot
public import TopComb.Cech.Homotopy
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Weighted cones and the points of nonnegative value

A weighted cone (`TopComb.WeightedCone`) is a space `U` with a point `o`, a map `f : U → ℂ` and
maps `u ↦ c · u`, `c ≥ 0`, with `f (c · u) = c f(u)`, `1 · u = u`, `0 · u = o`. The example in
mind is `ℂⁿ` with `f(u) = ∑ uᵢ^{aᵢ}` and `c · u = (c^{1/aᵢ} uᵢ)`. The set of interest is

`P(f) = {u ≠ o | f(u) is real and ≥ 0}` (`TopComb.WeightedCone.posSet`),

the closed page of the open book of the Brieskorn manifold of `f`, up to the scaling.

For `a ≥ 1` the space `U × ℂ` with `f(u) + z^a` is again a weighted cone
(`TopComb.WeightedCone.addPow`). For `A ⊆ ℂ` let `X_A ⊆ P(f + z^a)` be the part over `z ∈ A`
(`TopComb.WeightedCone.over`).

* `TopComb.WeightedCone.contractibleSpace_over`: `X_A` is contractible when `A` is one of the `a`
  closed sectors `|arg (ω z)| ≤ π/a`, `ω^a = 1`, `a ≥ 2`.
* `TopComb.WeightedCone.overIso`: if `A` contains `s z` for `z ∈ A` and `0 ≤ s ≤ 1` and
  `z^a ≤ 0` for `z ∈ A`, the inclusion `u ↦ (u, 0)` of `P(f)` in `X_A` is a homotopy
  equivalence, hence an isomorphism in Čech cohomology, also relative to a point.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped unitInterval

namespace TopComb

/-- **A weighted cone**: a space with a point `o`, a map `f` to `ℂ` and a scaling by `c ≥ 0` with
`f (c · u) = c f(u)`. -/
structure WeightedCone (U : Type) [TopologicalSpace U] where
  /-- the apex -/
  o : U
  /-- the function -/
  f : U → ℂ
  /-- the scaling -/
  scale : ℝ → U → U
  continuous_f : Continuous f
  continuous_scale : Continuous fun p : ℝ × U => scale p.1 p.2
  f_scale : ∀ {c : ℝ}, 0 ≤ c → ∀ u, f (scale c u) = c * f u
  scale_one : ∀ u, scale 1 u = u
  scale_zero : ∀ u, scale 0 u = o
  scale_ne : ∀ {c : ℝ}, 0 < c → ∀ {u}, u ≠ o → scale c u ≠ o

namespace WeightedCone

variable {U : Type} [TopologicalSpace U] (C : WeightedCone U)

theorem f_o : C.f C.o = 0 := by
  rw [← C.scale_zero C.o, C.f_scale le_rfl, Complex.ofReal_zero, zero_mul]

/-- **The points of nonnegative value** `P(f) = {u ≠ o | f(u) ∈ [0, ∞)}`. -/
def posSet : Set U := {u | u ≠ C.o ∧ (C.f u).im = 0 ∧ 0 ≤ (C.f u).re}

/-- **The sum with a power**: `U × ℂ` with `f(u) + z^a` and `c · (u, z) = (c · u, c^{1/a} z)`. -/
def addPow (a : ℕ) (ha : 1 ≤ a) : WeightedCone (U × ℂ) where
  o := (C.o, 0)
  f p := C.f p.1 + p.2 ^ a
  scale c p := (C.scale c p.1, ((c ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * p.2)
  continuous_f := (C.continuous_f.comp continuous_fst).add (continuous_snd.pow a)
  continuous_scale := by
    refine (C.continuous_scale.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      |>.prodMk ((Complex.continuous_ofReal.comp ?_).mul (continuous_snd.comp continuous_snd))
    exact (Real.continuous_rpow_const (by positivity)).comp continuous_fst
  f_scale {c} hc u := by
    rw [C.f_scale hc, mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hc (by omega),
      mul_add]
  scale_one u := by
    rw [C.scale_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  scale_zero u := by
    rw [C.scale_zero, Real.zero_rpow (by positivity), Complex.ofReal_zero, zero_mul]
  scale_ne {c} hc {u} hu h := by
    have h₁ : C.scale c u.1 = C.o := congrArg Prod.fst h
    have h₂ : ((c ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * u.2 = 0 := congrArg Prod.snd h
    have h₃ : u.1 = C.o := by
      by_contra h'
      exact C.scale_ne hc h' h₁
    have h₄ : u.2 = 0 := (mul_eq_zero.1 h₂).resolve_left
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hc _).ne')
    exact hu (Prod.ext h₃ h₄)

variable {C} {a : ℕ} {ha : 1 ≤ a}

theorem addPow_f (u : U) (z : ℂ) : (C.addPow a ha).f (u, z) = C.f u + z ^ a := rfl

theorem mem_posSet_addPow {u : U} {z : ℂ} : (u, z) ∈ (C.addPow a ha).posSet ↔
    ¬ (u = C.o ∧ z = 0) ∧ (C.f u + z ^ a).im = 0 ∧ 0 ≤ (C.f u + z ^ a).re := by
  rw [← Prod.mk.injEq]
  rfl

variable (C a ha) in
/-- **The part of `P(f + z^a)` over `z ∈ A`.** -/
def over (A : Set ℂ) : Set ↥(C.addPow a ha).posSet := {x | x.1.2 ∈ A}

theorem isClosed_over {A : Set ℂ} (hA : IsClosed A) : IsClosed (C.over a ha A) :=
  hA.preimage (continuous_snd.comp continuous_subtype_val)

/-- A point `(c · u, z)` with `z^a = (1 - c) + c ζ` and `f(u) + ζ ≥ 0`. -/
theorem scale_mem_posSet {u : U} {ζ z : ℂ} {c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1)
    (hne : ¬ (u = C.o ∧ ζ = 0)) (him : (C.f u + ζ).im = 0) (hre : 0 ≤ (C.f u + ζ).re)
    (hz : z ^ a = (1 - c : ℝ) + c * ζ) : (C.scale c u, z) ∈ (C.addPow a ha).posSet := by
  have e : C.f (C.scale c u) + z ^ a = (1 - c : ℝ) + c * (C.f u + ζ) := by
    rw [C.f_scale h₀, hz]
    ring
  refine mem_posSet_addPow.2 ⟨?_, ?_, ?_⟩
  · rintro ⟨hu, rfl⟩
    rw [zero_pow (by omega)] at hz
    rcases h₀.eq_or_lt with rfl | hc
    · norm_num at hz
    · have hu' : u = C.o := by
        by_contra h'
        exact C.scale_ne hc h' hu
      rw [hu', f_o, zero_add] at him hre
      have hr := congrArg Complex.re hz
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.zero_re] at hr
      have hζ : ζ.re = 0 := by
        have h₂ : c * ζ.re = 0 := by nlinarith [mul_nonneg hc.le hre]
        exact (mul_eq_zero.1 h₂).resolve_left hc.ne'
      exact hne ⟨hu', Complex.ext hζ him⟩
  · rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, him, mul_zero, zero_add]
  · rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    exact add_nonneg (by linarith) (mul_nonneg h₀ hre)

/-- The closed sector `|arg (ω z)| ≤ π / a`. -/
def rotSector (a : ℕ) (ω : ℂ) : Set ℂ := {z | ω * z ∈ closedSector a}

theorem isClosed_rotSector (ha : 1 ≤ a) (ω : ℂ) : IsClosed (rotSector a ω) :=
  (isClosed_closedSector ha).preimage (continuous_const_mul ω)

/-- **The part of `P(f + z^a)` over a closed sector `|arg (ω z)| ≤ π/a`, `ω^a = 1`, is
contractible** (`a ≥ 2`): `(u, z)` moves along `(c · u, z_c)`, `c` from `1` to `0`, where `z_c` is
the root of `z_c^a = (1 - c) + c z^a` in the sector, on the same side of its axis as `z`. -/
theorem contractibleSpace_over (ha₂ : 2 ≤ a) {ω : ℂ} (hω : ω ^ a = 1) :
    ContractibleSpace ↥(C.over a ha (rotSector a ω)) := by
  have hω0 : ω ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hω
    exact zero_ne_one hω
  let s : I × ↥(C.over a ha (rotSector a ω)) → ℝ := fun p => (ω * p.2.1.1.2).im
  let ζ : I × ↥(C.over a ha (rotSector a ω)) → ℂ := fun p =>
    (1 - (1 - (p.1 : ℝ)) : ℝ) + ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (ω * p.2.1.1.2) ^ a
  have hs : Continuous s := by fun_prop
  have hζ : Continuous ζ := by fun_prop
  have hc : ∀ t : I, 0 ≤ 1 - (t : ℝ) := fun t => sub_nonneg.2 t.2.2
  have him : ∀ p, (ζ p).im = (1 - (p.1 : ℝ)) * ((ω * p.2.1.1.2) ^ a).im := fun p => by
    simp only [ζ, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  have hre : ∀ p, (ζ p).re = (p.1 : ℝ) + (1 - (p.1 : ℝ)) * ((ω * p.2.1.1.2) ^ a).re := fun p => by
    simp only [ζ, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, sub_sub_cancel]
  have hpow := fun p : I × ↥(C.over a ha (rotSector a ω)) =>
    closedSector_pow ha₂ (show ω * p.2.1.1.2 ∈ closedSector a from p.2.2)
  have h₁ : ∀ p, 0 ≤ s p → 0 ≤ (ζ p).im := fun p h => by
    rw [him]
    exact mul_nonneg (hc p.1) ((hpow p).1 h)
  have h₂ : ∀ p, s p ≤ 0 → (ζ p).im ≤ 0 := fun p h => by
    rw [him]
    exact mul_nonpos_of_nonneg_of_nonpos (hc p.1) ((hpow p).2.1 h)
  have h₃ : ∀ p, s p = 0 → 0 ≤ (ζ p).re := fun p h => by
    rw [hre]
    exact add_nonneg p.1.2.1 (mul_nonneg (hc p.1) ((hpow p).2.2.1 h))
  let w : I × ↥(C.over a ha (rotSector a ω)) → ℂ := fun p => ω⁻¹ * sectorRoot a (s p) (ζ p)
  have hw : Continuous w := (continuous_sectorRoot ha hs hζ h₁ h₂ h₃).const_mul _
  have hωw : ∀ p, ω * w p = sectorRoot a (s p) (ζ p) := fun p => mul_inv_cancel_left₀ hω0 _
  have hwpow : ∀ p, w p ^ a = (1 - (1 - (p.1 : ℝ)) : ℝ) +
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2.1.1.2 ^ a := fun p => by
    have h := (sectorRoot_spec ha₂ (h₁ p) (h₂ p)).1
    rw [← hωw, mul_pow, hω, one_mul] at h
    rw [h]
    simp only [ζ, mul_pow, hω, one_mul]
  have hmem : ∀ p, (C.scale (1 - (p.1 : ℝ)) p.2.1.1.1, w p) ∈ (C.addPow a ha).posSet := fun p => by
    obtain ⟨h₄, h₅, h₆⟩ := mem_posSet_addPow.1 p.2.1.2
    exact scale_mem_posSet (ζ := p.2.1.1.2 ^ a) (hc p.1) (by linarith [p.1.2.1])
      (fun h => h₄ ⟨h.1, pow_eq_zero_iff (by omega) |>.1 h.2⟩) h₅ h₆ (hwpow p)
  let F : I × ↥(C.over a ha (rotSector a ω)) → ↥(C.over a ha (rotSector a ω)) := fun p =>
    ⟨⟨(C.scale (1 - (p.1 : ℝ)) p.2.1.1.1, w p), hmem p⟩, by
      change ω * w p ∈ closedSector a
      rw [hωw]
      exact (sectorRoot_spec ha₂ (h₁ p) (h₂ p)).2⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ hw) _) _
    exact C.continuous_scale.comp ((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).prodMk (by fun_prop))
  have hF₀ : ∀ x, F (0, x) = x := fun x => by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change C.scale (1 - ((0 : I) : ℝ)) x.1.1.1 = x.1.1.1
      rw [Set.Icc.coe_zero, sub_zero, C.scale_one]
    · change ω⁻¹ * sectorRoot a (ω * x.1.1.2).im (ζ (0, x)) = x.1.1.2
      have hζ₀ : ζ (0, x) = (ω * x.1.1.2) ^ a := by
        simp only [ζ, Set.Icc.coe_zero, sub_zero, sub_self, Complex.ofReal_zero, zero_add,
          Complex.ofReal_one, one_mul]
      rw [hζ₀, (hpow (0, x)).2.2.2, inv_mul_cancel_left₀ hω0]
  have hF₁ : ∀ x, ((F (1, x)).1.1 : U × ℂ) = (C.o, ω⁻¹) := fun x => by
    refine Prod.ext ?_ ?_
    · change C.scale (1 - ((1 : I) : ℝ)) x.1.1.1 = C.o
      rw [Set.Icc.coe_one, sub_self, C.scale_zero]
    · change ω⁻¹ * sectorRoot a (ω * x.1.1.2).im (ζ (1, x)) = ω⁻¹
      have hζ₀ : ζ (1, x) = 1 := by
        simp only [ζ, Set.Icc.coe_one, sub_self, sub_zero, Complex.ofReal_zero, add_zero,
          Complex.ofReal_one, zero_mul]
      rw [hζ₀, sectorRoot_one ha, mul_one]
  have hωa : (ω⁻¹) ^ a = 1 := by rw [inv_pow, hω, inv_one]
  let x₁ : ↥(C.over a ha (rotSector a ω)) := ⟨⟨(C.o, ω⁻¹), mem_posSet_addPow.2 (by
      rw [f_o, zero_add, hωa]
      exact ⟨fun h => inv_ne_zero hω0 h.2, Complex.one_im, zero_le_one⟩)⟩, by
    change ω * ω⁻¹ ∈ closedSector a
    rw [mul_inv_cancel₀ hω0, closedSector, mem_ofPred_eq, Complex.arg_one, abs_zero]
    positivity⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨x₁, ⟨?_⟩⟩
  exact { toFun := F, continuous_toFun := hF, map_zero_left := hF₀
          map_one_left := fun x => Subtype.ext (Subtype.ext (hF₁ x)) }

section Star

variable {A : Set ℂ} (h₀ : (0 : ℂ) ∈ A)
  (hA : ∀ z ∈ A, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (s : ℂ) * z ∈ A)
  (hneg : ∀ z ∈ A, (z ^ a).im = 0 ∧ (z ^ a).re ≤ 0)

/-- The inclusion `u ↦ (u, 0)` of `P(f)` in the part of `P(f + z^a)` over `A ∋ 0`. -/
def zeroIncl : C(↥C.posSet, ↥(C.over a ha A)) where
  toFun u := ⟨⟨(u.1, 0), mem_posSet_addPow.2 (by
    rw [zero_pow (by omega), add_zero]
    exact ⟨fun h => u.2.1 h.1, u.2.2⟩)⟩, h₀⟩
  continuous_toFun := by fun_prop

include hneg in
theorem fst_mem_posSet (x : ↥(C.over a ha A)) : x.1.1.1 ∈ C.posSet := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_posSet_addPow.1 x.1.2
  obtain ⟨h₄, h₅⟩ := hneg _ x.2
  rw [Complex.add_im, h₄, add_zero] at h₂
  rw [Complex.add_re] at h₃
  refine ⟨fun h => h₁ ⟨h, ?_⟩, h₂, by linarith⟩
  rw [h, f_o, Complex.zero_re, zero_add] at h₃
  exact (pow_eq_zero_iff (n := a) (by omega)).1 (Complex.ext (le_antisymm h₅ h₃) h₄)

/-- The projection `(u, z) ↦ u` of the part of `P(f + z^a)` over `A` to `P(f)`, where `z^a ≤ 0`
on `A`. -/
def fstProj : C(↥(C.over a ha A), ↥C.posSet) where
  toFun x := ⟨x.1.1.1, fst_mem_posSet hneg x⟩
  continuous_toFun := by fun_prop

/-- The deformation `(u, z) ↦ (u, s z)`, `0 ≤ s ≤ 1`. -/
def starHomotopy : ((zeroIncl (C := C) (ha := ha) h₀).comp (fstProj hneg)).Homotopy
    (ContinuousMap.id ↥(C.over a ha A)) where
  toFun p := ⟨⟨(p.2.1.1.1, ((p.1 : ℝ) : ℂ) * p.2.1.1.2), mem_posSet_addPow.2 (by
      obtain ⟨h₁, h₂, h₃⟩ := mem_posSet_addPow.1 p.2.1.2
      obtain ⟨h₄, h₅⟩ := hneg _ p.2.2
      have hu := fst_mem_posSet hneg p.2
      have hs : 0 ≤ (p.1 : ℝ) ^ a := pow_nonneg p.1.2.1 _
      have hs' : (p.1 : ℝ) ^ a ≤ 1 := pow_le_one₀ p.1.2.1 p.1.2.2
      rw [mul_pow, ← Complex.ofReal_pow, Complex.add_im, Complex.im_ofReal_mul, h₄, mul_zero,
        add_zero, Complex.add_re, Complex.re_ofReal_mul]
      rw [Complex.add_re] at h₃
      exact ⟨fun h => hu.1 h.1, hu.2.1, by nlinarith⟩)⟩, hA _ p.2.2 _ p.1.2.1 p.1.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (Subtype.ext (Prod.ext rfl (by
    change ((((0 : I) : ℝ)) : ℂ) * x.1.1.2 = 0
    rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul])))
  map_one_left x := Subtype.ext (Subtype.ext (Prod.ext rfl (by
    change ((((1 : I) : ℝ)) : ℂ) * x.1.1.2 = x.1.1.2
    rw [Set.Icc.coe_one, Complex.ofReal_one, one_mul])))

variable [T2Space U]

include hA hneg in
/-- **The part of `P(f + z^a)` over a star-shaped set of points with `z^a ≤ 0`**: the inclusion
`u ↦ (u, 0)` gives an isomorphism in Čech cohomology relative to a point. -/
def overIso [ParacompactSpace ↥C.posSet] [ParacompactSpace ↥(C.over a ha A)] {R : Type}
    [CommRing R] (M : ModuleCat.{0} R) (j : ℕ) (u₀ : ↥C.posSet) :
    Cech.cohomology PUnit.{1} ↥(C.over a ha A) {zeroIncl h₀ u₀} M j ≅
      Cech.cohomology PUnit.{1} ↥C.posSet {u₀} M j :=
  Cech.cohomologyIsoOfHomotopyEquivPair .rel M j (zeroIncl h₀) (fstProj hneg)
    (singleton_subset_iff.2 rfl) (singleton_subset_iff.2 (Subtype.ext rfl))
    (ContinuousMap.Homotopy.refl _ |>.cast (by ext; rfl) rfl) (fun _ _ hx => by
      rw [mem_singleton_iff] at hx ⊢
      exact hx)
    (starHomotopy h₀ hA hneg) (fun t x hx => by
      rw [mem_singleton_iff] at hx ⊢
      subst hx
      exact Subtype.ext (Subtype.ext (Prod.ext rfl (mul_zero _))))

end Star

end WeightedCone

end TopComb
