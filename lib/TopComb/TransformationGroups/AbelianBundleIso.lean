module

public import TopComb.TransformationGroups.AbelianBundleTotal

/-!
# Isomorphisms and the gauge subgroup

Two coordinate descriptions have the same class precisely when the represented
bundles admit a homeomorphism over the base commuting with both group actions.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb.AbelianBundle
open Data

variable {G X A E F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace E] [TopologicalSpace F] [MulAction A E] [MulAction A F]

/-- A map from a realized bundle is continuous if it is continuous along the
local sections in the chart at each point, and is extended by translations. -/
theorem continuous_from_total [ContinuousSMul A E] (d : Data G X A) (s : X → E)
    (hs : ∀ x, ContinuousAt (fun z => (d.frame x z)⁻¹ • s z) x) :
    Continuous (fun w : d.Total => w.label • s w.base) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have hc := Total.chart_center d w
  have ht := (hs w.base).comp (f := Total.base) (x := w) hc.snd
  refine (hc.fst.smul ht).congr (Eventually.of_forall fun z => ?_)
  change (z.label * d.frame w.base z.base) • ((d.frame w.base z.base)⁻¹ • s z.base) = _
  rw [mul_smul, smul_inv_smul]

variable [MulAction G E] [MulAction G F] {p : E → X} {q : F → X}
  {d e : Data G X A} {s : X → E} {t : X → F}

private theorem exists_homeomorph (d : Data G X A)
    (h : IsTwistedBundle (1 : G →* MulAut A) p) (s : X → E)
    (hp : ∀ x, p (s x) = x)
    (hs : ∀ x, ContinuousAt (fun z => (d.frame x z)⁻¹ • s z) x) :
    ∃ f : d.Total ≃ₜ E, ∀ w, f w = w.label • s w.base := by
  let := h.continuous_fiber
  let f : EquivariantMap A d.Total E :=
    ⟨⟨_, continuous_from_total d s hs⟩, fun _ _ => mul_smul _ _ _⟩
  have h₀ := Total.principal d
  have h₁ := h.principal
  have hf : IsHomeomorph f := isHomeomorph_of_continuous_translationFunction
    ⟨h₀.orbitHomeomorph, h₀.orbitHomeomorph_mk⟩ ⟨h₁.orbitHomeomorph, h₁.orbitHomeomorph_mk⟩
    (fun _ _ ha => h₁.eq_one_of_smul_eq ha) f
    (fun w => (h₁.proj_smul _ _).trans (hp w.base)) h₁.continuous_translationFunction
  exact ⟨hf.homeomorph f, fun _ => rfl⟩

/-- Continuity and equivariance of a bundle map force its pointwise comparison
of the two chosen sections to be a gauge change. -/
theorem Presents.eq_of_map (hs : Presents d p s) (ht : Presents e q t)
    (h : IsTwistedBundle (1 : G →* MulAut A) q) (f : C(E, F))
    (hp : ∀ w, q (f w) = p w)
    (ha : ∀ (a : A) w, f (a • w) = a • f w)
    (hg : ∀ (g : G) w, f (g • w) = g • f w) : classOf d = classOf e := by
  choose u hu using fun x => h.principal.exists_smul_eq
    ((ht.over x).trans ((hp (s x)).trans (hs.over x)).symm)
  refine (classOf_eq_iff _ _).mpr ⟨u, fun g x => ?_, fun x => ?_⟩
  · rw [div_eq_div_iff_mul_eq_mul]
    apply ratio_unique (fun _ _ h₀ => h.principal.eq_one_of_smul_eq h₀) (z := t (g • x))
    rw [mul_smul, hu, ← ha, hs.move, hg, ← hu, h.twist, mul_smul, ht.move]
    rfl
  · have h₁ := f.continuous.continuousAt.comp (hs.smooth x).self_of_nhds
    refine continuousAt_ratio h.principal (ht.smooth x).self_of_nhds h₁ _ (fun z => ?_)
    simp only [Function.comp_apply, ha]
    rw [← hu, ← mul_smul, ← mul_smul]
    congr 1
    rw [div_div, div_eq_mul_inv, mul_inv_rev]
    simp [mul_comm, mul_left_comm]

/-- Equality of classes is exactly isomorphism of equivariant principal bundles. -/
theorem Presents.eq_iff_iso (hs : Presents d p s) (ht : Presents e q t)
    (h : IsTwistedBundle (1 : G →* MulAut A) p)
    (k : IsTwistedBundle (1 : G →* MulAut A) q) :
    classOf d = classOf e ↔
      ∃ f : E ≃ₜ F, (∀ w, q (f w) = p w) ∧
        (∀ (a : A) w, f (a • w) = a • f w) ∧ (∀ (g : G) w, f (g • w) = g • f w) := by
  constructor
  · intro he
    obtain ⟨u, hu, hc⟩ := (classOf_eq_iff _ _).mp he
    let := k.continuous_fiber
    let v (x : X) := u x • t x
    have hv (x : X) : q (v x) = x := (k.principal.proj_smul _ _).trans (ht.over x)
    have hvc (x : X) : ContinuousAt (fun z => (d.frame x z)⁻¹ • v z) x := by
      refine ((hc x).inv.smul (ht.smooth x).self_of_nhds).congr (Eventually.of_forall fun z => ?_)
      change (d.frame x z / e.frame x z / u z)⁻¹ • ((e.frame x z)⁻¹ • t z) =
        (d.frame x z)⁻¹ • (u z • t z)
      rw [← mul_smul, ← mul_smul]
      congr 1
      rw [div_div, inv_div, div_mul_eq_mul_div, mul_comm (e.frame x z),
        mul_assoc, mul_inv_cancel, mul_one, div_eq_mul_inv, mul_comm]
    have hve (g : G) (x : X) : d.act (g, x) • v (g • x) = g • v x := by
      unfold v
      rw [← mul_smul, (div_eq_div_iff_mul_eq_mul.mp (hu _ _)), mul_smul, ht.move, k.twist]
      rfl
    obtain ⟨l, hl⟩ := exists_homeomorph d h s hs.over (fun x => (hs.smooth x).self_of_nhds)
    obtain ⟨r, hr⟩ := exists_homeomorph d k v hv hvc
    let f := l.symm.trans r
    have hf (a : A) (x : X) : f (a • s x) = a • v x := by
      have hz := hl ⟨x, a⟩
      change l _ = a • s x at hz
      rw [← hz]
      exact (congrArg r (l.symm_apply_apply _)).trans (hr _)
    have hex (w : E) : ∃ a : A, w = a • s (p w) := by
      obtain ⟨a, ha⟩ := h.principal.exists_smul_eq (hs.over (p w))
      exact ⟨a, ha.symm⟩
    refine ⟨f, fun w => ?_, fun a w => ?_, fun g w => ?_⟩
    · obtain ⟨a, ha⟩ := hex w
      conv_lhs => rw [ha, hf, k.principal.proj_smul, hv]
    · obtain ⟨b, hb⟩ := hex w
      rw [hb, ← mul_smul, hf, hf, mul_smul]
    · obtain ⟨a, ha⟩ := hex w
      rw [ha, hf, h.twist, k.twist, ← hs.move, ← hve, ← mul_smul, hf, mul_smul]
  · rintro ⟨f, hf, ha, hg⟩
    exact hs.eq_of_map ht k (f : C(E, F)) hf ha hg

/-- Class of an equivariant principal bundle. -/
def bundleClass (h : IsTwistedBundle (1 : G →* MulAut A) p) : Classes G X A :=
  classOf (exists_presentation h).choose

theorem Presents.bundleClass_eq (hs : Presents d p s)
    (h : IsTwistedBundle (1 : G →* MulAut A) p) : bundleClass h = classOf d := by
  obtain ⟨t, ht⟩ := (exists_presentation h).choose_spec
  exact ht.eq_of_map hs h (.id E) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem bundleClass_eq_iff_iso (h : IsTwistedBundle (1 : G →* MulAut A) p)
    (k : IsTwistedBundle (1 : G →* MulAut A) q) :
    bundleClass h = bundleClass k ↔
      ∃ f : E ≃ₜ F, (∀ w, q (f w) = p w) ∧
        (∀ (a : A) w, f (a • w) = a • f w) ∧ (∀ (g : G) w, f (g • w) = g • f w) := by
  obtain ⟨s, hs⟩ := (exists_presentation h).choose_spec
  obtain ⟨t, ht⟩ := (exists_presentation k).choose_spec
  exact hs.eq_iff_iso ht h k

/-- Every class comes from the realized principal bundle of a representative. -/
theorem exists_bundleClass [ContinuousSMul G X] (c : Classes G X A) :
    ∃ d : Data G X A, letI := Total.action d
      bundleClass (Total.bundle d) = c := by
  induction c using QuotientGroup.induction_on with
  | H d =>
    let := Total.action d
    exact ⟨d, (Total.presents d).bundleClass_eq (Total.bundle d)⟩

end TopComb.AbelianBundle
