module

public import TopComb.TransformationGroups.AbelianBundleBorel
public import TopComb.TransformationGroups.AbelianBundleIso
public import TopComb.TransformationGroups.TwistedProduct

/-!
# The geometric meaning of the change of base

We identify the bundle represented by the transformed coordinates with the actual
diagonal orbit space `EG ×_G E → EG ×_G X`. Both directions of this identification
are continuous, even though the chosen lifts need only be continuous after local
correction.
-/

@[expose] public section

noncomputable section

open Filter Topology TauCeti MulAction

namespace TopComb.AbelianBundle

open Data

variable {G X A E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace E] [MulAction G E] [MulAction A E] {p : E → X}

/-- Projection of the Borel bundle, induced by the original projection. -/
def borelProjection (h : IsTwistedBundle (1 : G →* MulAut A) p) :
    C(Borel G E, Borel G X) :=
  MilnorJoin.borelMap ⟨p, h.principal.continuous_proj⟩ h.proj_smul

omit [IsTopologicalGroup G] [ContinuousSMul G X] [IsTopologicalGroup A] in
@[simp] theorem borelProjection_mk (h : IsTwistedBundle (1 : G →* MulAut A) p)
    (u : MilnorJoin G) (z : E) :
    borelProjection h (BalancedProduct.mk G u z) = BalancedProduct.mk G u (p z) := rfl

/-- The induced action of the structure group on the Borel bundle. -/
abbrev borelAction (h : IsTwistedBundle (1 : G →* MulAut A) p) : MulAction A (Borel G E) :=
  letI : SMulCommClass G A E := ⟨h.twist⟩
  balancedProductSMulRight G (MilnorJoin G) E A

variable {d : Data G X A} {s : X → E}

private theorem corrected (h : IsTwistedBundle (1 : G →* MulAut A) p)
    (hs : Presents d p s) (b y : Borel G X) (a : A) :
    (a * Borel.coord d b y) •
      ((d.frame (Borel.base b) (Borel.localBase b y))⁻¹ • s (Borel.localBase b y)) =
    (lifts G X).k b y • (a • s (Borel.base y)) := by
  unfold Borel.coord
  rw [mul_smul, mul_comm (d.frame _ _), mul_smul, smul_inv_smul]
  unfold Borel.localBase
  rw [hs.move, h.twist]
  rfl

/-- The coordinates of `changeOfBase` realize precisely the bundle obtained by
taking the diagonal quotient of the product with `EG`. -/
theorem Presents.borel_homeomorph (hs : Presents d p s)
    (h : IsTwistedBundle (1 : G →* MulAut A) p) :
    letI := borelAction h
    ∃ f : (changeOfBase G X A d).Total ≃ₜ Borel G E,
      (∀ w, borelProjection h (f w) = w.base) ∧
      (∀ (a : A) w, f (a • w) = a • f w) := by
  let := borelAction h
  let := h.continuous_total
  let := h.continuous_fiber
  let D := changeOfBase G X A d
  let S := lifts G X
  let f : D.Total → Borel G E := fun w =>
    BalancedProduct.mk G (S.point w.base).1 (w.label • s (Borel.base w.base))
  have hp (w : D.Total) : borelProjection h (f w) = w.base := by
    unfold f
    rw [borelProjection_mk, h.principal.proj_smul, hs.over]
    exact S.over _
  have hf : Function.Injective f := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ he
    have hb : b = b' := (hp _).symm.trans ((congrArg (borelProjection h) he).trans (hp _))
    subst b'
    obtain ⟨g, hg, he'⟩ := BalancedProduct.mk_eq_mk_iff.mp he
    have hg' := MilnorJoin.principal (ContinuousMap.id (MilnorJoin G)) (fun _ _ => rfl)
    have hg₁ : g = 1 := hg'.eq_one_of_smul_eq hg
    rw [hg₁, one_smul] at he'
    exact Total.ext rfl (ratio_unique (fun _ _ hh => h.principal.eq_one_of_smul_eq hh) he'.symm)
  have hlocal (b : Borel G X) :
      ContinuousAt (fun z => (d.frame (Borel.base b) (Borel.localBase b z))⁻¹ •
        s (Borel.localBase b z)) b :=
    (hs.smooth (Borel.base b)).self_of_nhds.comp_of_eq (Borel.smooth b).self_of_nhds
      (Borel.localBase_self _)
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have ht := Total.chart_center D w
    have h₁ := (S.continuousAt_center w.base).fst.comp
      (f := Total.base) (x := w) ht.snd
    have h₂ := ht.fst.smul ((hlocal w.base).comp (f := Total.base) (x := w) ht.snd)
    have hq : Continuous (Quotient.mk (orbitRel G (MilnorJoin G × E))) :=
      continuous_quotient_mk'
    refine (hq.continuousAt.comp (h₁.prodMk h₂)).congr (Eventually.of_forall fun z => ?_)
    exact BalancedProduct.mk_eq_mk_iff.mpr
      ⟨S.k w.base z.base, rfl, (corrected h hs w.base z.base z.label).symm⟩
  -- Compare an arbitrary representative with the chosen one in its orbit.
  let l : C(MilnorJoin G × E, MilnorJoin G × X) :=
    ⟨fun z => (z.1, p z.2), continuous_fst.prodMk
      (h.principal.continuous_proj.comp continuous_snd)⟩
  let β : C(MilnorJoin G × E, Borel G X) :=
    ⟨fun z => Quotient.mk _ (l z), continuous_quotient_mk'.comp l.continuous⟩
  have hP : HasEquivariantCharts G (Quotient.mk (orbitRel G (MilnorJoin G × X))) :=
    MilnorJoin.principal ContinuousMap.fst (fun _ _ => rfl)
  choose g hg using fun z => hP.exists_smul_eq (x := l z) (S.over (β z)).symm
  have hb (z : MilnorJoin G × E) : p (s (Borel.base (β z))) = p (g z • z.2) := by
    rw [hs.over, h.proj_smul]
    exact (congrArg Prod.snd (hg z)).symm
  choose a ha using fun z => h.principal.exists_smul_eq (hb z)
  let M : MilnorJoin G × E → D.Total := fun z => ⟨β z, a z⟩
  have hm (z : MilnorJoin G × E) : f (M z) = Quotient.mk _ z :=
    BalancedProduct.mk_eq_mk_iff.mpr ⟨g z, congrArg Prod.fst (hg z), (ha z).symm⟩
  have hM : Continuous M := by
    refine continuous_iff_continuousAt.mpr fun z => Total.of_chart D ?_
    have ht := (S.continuousAt_center (β z)).comp (f := β) (x := z) β.continuous.continuousAt
    have hδ := continuousAt_ratio hP ht l.continuous.continuousAt
      (fun w => S.k (β z) (β w) * g w) (fun w => by
        simp only [Function.comp_apply, mul_smul, hg])
    have hu := (hlocal (β z)).comp (f := β) (x := z) β.continuous.continuousAt
    have hv := hδ.smul continuous_snd.continuousAt
    have ht' := continuousAt_ratio h.principal hv hu
      (fun w => a w * Borel.coord d (β z) (β w)) (fun w => by
        simp only [Function.comp_apply, corrected h hs, ha]
        exact (mul_smul _ _ _).symm)
    exact ht'.prodMk β.continuous.continuousAt
  let e := homeomorphOfIsQuotientMap
    (isQuotientMap_quotient_mk' (s := orbitRel G (MilnorJoin G × E))) hc hM
    (fun z w he => hf ((hm z).trans (he.trans (hm w).symm))) hm
    (fun w => by
      obtain ⟨z, hz⟩ := Quotient.exists_rep (f w)
      exact ⟨z, hf ((hm z).trans hz), hz⟩)
  refine ⟨e, hp, fun a w => ?_⟩
  exact congrArg (BalancedProduct.mk G (S.point w.base).1)
    (mul_smul a w.label (s (Borel.base w.base)))

omit [IsTopologicalGroup A] in
private theorem transfer {B U V : Type*} [TopologicalSpace B] [TopologicalSpace U]
    [TopologicalSpace V] [MulAction A U] [MulAction A V] [ContinuousSMul A U]
    {r : U → B} {q : V → B} (h : HasEquivariantCharts A r)
    (f : U ≃ₜ V) (hp : ∀ w, q (f w) = r w) (hf : ∀ (a : A) w, f (a • w) = a • f w) :
    IsTwistedBundle (1 : Unit →* MulAut A) q := by
  have hc : Continuous q :=
    f.comp_continuous_iff'.mp (h.continuous_proj.congr fun w => (hp w).symm)
  refine ⟨continuous_snd, ⟨hc, fun x => ?_⟩, ⟨?_⟩, ⟨continuous_snd⟩,
    ⟨continuous_snd⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · obtain ⟨c, he, hx⟩ := h.exists_chart x
    let e : ↥(r ⁻¹' c.base) ≃ₜ ↥(q ⁻¹' c.base) := f.subtype (fun w => by
      change r w ∈ c.base ↔ q (f w) ∈ c.base
      rw [hp])
    refine ⟨⟨c.base, c.isOpen_base, c.toHomeomorph.trans e, ?_⟩,
      fun a b z => (congrArg f (he a b z)).trans (hf _ _), hx⟩
    exact fun w => (hp _).trans (c.proj_apply w)
  · have hu : Continuous fun w : A × V => f (w.1 • f.symm w.2) := by fun_prop
    exact hu.congr fun w => (hf _ _).trans (congrArg (w.1 • ·) (f.apply_symm_apply w.2))

/-- The Borel construction of the total space is a principal bundle over the
Borel construction of the base. The sole residual acting group is trivial. -/
theorem borelBundle (h : IsTwistedBundle (1 : G →* MulAut A) p) :
    letI := borelAction h
    IsTwistedBundle (1 : Unit →* MulAut A) (borelProjection h) := by
  let := borelAction h
  obtain ⟨d, s, hs⟩ := exists_presentation h
  obtain ⟨e, he, he'⟩ := hs.borel_homeomorph h
  exact transfer (Total.principal _) e he he'

/-- The class homomorphism sends `E → X` to `EG ×_G E → EG ×_G X`. -/
theorem alpha_bundleClass (h : IsTwistedBundle (1 : G →* MulAut A) p) :
    letI := borelAction h
    alpha G X A (bundleClass h) = bundleClass (borelBundle h) := by
  let := borelAction h
  obtain ⟨d, s, hs⟩ := exists_presentation h
  obtain ⟨e, he, he'⟩ := hs.borel_homeomorph h
  let D := changeOfBase G X A d
  let := Total.action D
  let : ContinuousSMul Unit (Borel G X) := ⟨continuous_snd⟩
  rw [hs.bundleClass_eq h, alpha_classOf, ← (Total.presents D).bundleClass_eq (Total.bundle D)]
  apply (bundleClass_eq_iff_iso (Total.bundle D) (borelBundle h)).mpr
  refine ⟨e, he, he', fun g w => ?_⟩
  rw [Subsingleton.elim g 1, one_smul, one_smul]

end TopComb.AbelianBundle
