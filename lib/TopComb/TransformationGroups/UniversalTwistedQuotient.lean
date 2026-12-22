module

public import TopComb.TransformationGroups.UniversalTwistedEquivalence

/-!
# Classifying the quotient of a bundle over a free space

In tom Dieck I(8.17), the existence of a classifying map for the quotient bundle can
be proved directly. The labels of a classifying map for `X → X/Γ` give local choices
of representatives on `E`. Taking their join and substituting an ordinary classifying
map for `E` gives a `Γ`-invariant map to `EG`.
-/

@[expose] public section

noncomputable section

open MulAction SemidirectProduct Topology

namespace TopComb.TwistedBundle

open MilnorJoin

variable {Γ G E X : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace E] [TopologicalSpace X] [MulAction G E] [MulAction Γ E] [MulAction Γ X]
  {p : E → X} (h : IsTwistedBundle (1 : Γ →* MulAut G) p)

local notation "α₀" => (1 : Γ →* MulAut G)

include h in
/-- Use each positive coordinate of `l` to normalize a point of `E`, keeping the weights. -/
theorem normalize_join [IsTopologicalGroup Γ] (l : C(X, MilnorJoin Γ))
    (hl : ∀ (γ : Γ) x, l (γ • x) = γ • l x) :
    ∃ N : C(E, MilnorJoin E), (∀ (g : G) x, N (g • x) = g • N x) ∧
      ∀ (γ : Γ) x, N (γ • x) = N x := by
  have := h.continuous_total
  let w : C(E, MilnorJoin Γ) := ⟨l ∘ p, l.continuous.comp h.principal.continuous_proj⟩
  let norm (z : MilnorJoin Γ) (x : E) : MilnorJoin E :=
    { z with label := fun n hn => (z.label n hn)⁻¹ • x }
  let N (x : E) := norm (w x) x
  have hc : Continuous N := by
    refine MilnorJoin.continuous (fun n => (continuous_weight (L := Γ) n).comp w.continuous) ?_
    intro n
    have hu : Continuous fun y : {x : E // 0 < (w x).weight n} =>
        (w y.val).label n y.2 :=
      (continuous_label n).comp
        ((w.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2)
    exact hu.inv.smul continuous_subtype_val
  refine ⟨⟨N,hc⟩, fun g x => ?_, fun γ x => ?_⟩
  · change norm (l (p (g • x))) (g • x) = g • norm (l (p x)) x
    rw [h.principal.proj_smul]
    exact MilnorJoin.ext (fun _ => rfl) (fun n hn _ =>
      h.twist ((l (p x)).label n hn)⁻¹ g x)
  · change norm (l (p (γ • x))) (γ • x) = norm (l (p x)) x
    rw [h.proj_smul, hl]
    refine MilnorJoin.ext (fun _ => rfl) (fun n hn _ => ?_)
    change (γ * (l (p x)).label n hn)⁻¹ • γ • x = ((l (p x)).label n hn)⁻¹ • x
    rw [mul_inv_rev, mul_smul, inv_smul_smul]

/-- The classifying map for the quotient bundle on `X/Γ` exists. Its map on total
spaces is expressed before passage to `E/Γ`, by the invariance equation. -/
theorem quotient_classifying_map [IsTopologicalGroup Γ] [CompactSpace Γ]
    (hn : h.IsNumerable) (l : C(X, MilnorJoin Γ)) (hl : ∀ (γ : Γ) x, l (γ • x) = γ • l x) :
    ∃ (L : C(E, MilnorJoin G)) (k' : C(orbitRel.Quotient Γ X, Base G)),
      (∀ (g : G) x, L (g • x) = g • L x) ∧ (∀ (γ : Γ) x, L (γ • x) = L x) ∧
      ∀ x, proj G (L x) = k' (Quotient.mk _ (p x)) := by
  let := h.action
  let := leftAction α₀ (JoinTotal α₀)
  obtain ⟨K, hK⟩ := exists_join_map h hn
  obtain ⟨R, hR⟩ := forget_map α₀
  obtain ⟨N, hG, hΓ⟩ := normalize_join h l hl
  let f := R.comp K
  have hf (g : G) (x : E) : f (g • x) = g • f x := by
    have he : (inl g : G ⋊[α₀] Γ) • x = g • x := by
      change g • (1 : Γ) • x = _
      rw [one_smul]
    change R (K (g • x)) = g • R (K x)
    rw [← he, hK]
    exact hR _ _
  let L := (MilnorJoin.bind f).comp N
  have he (g : G) (x : E) : L (g • x) = g • L x := by
    change MilnorJoin.bind f (N (g • x)) = _
    rw [hG, bind_smul hf]
    rfl
  have hi (γ : Γ) (x : E) : L (γ • x) = L x := congrArg (MilnorJoin.bind f) (hΓ γ x)
  let q : C(E, orbitRel.Quotient Γ X) :=
    ⟨fun x => Quotient.mk _ (p x), continuous_quotient_mk'.comp h.principal.continuous_proj⟩
  have hq : IsQuotientMap q :=
    isQuotientMap_quotient_mk'.comp h.principal.isOpenQuotientMap.isQuotientMap
  let u := (proj G).comp L
  have hu : Function.FactorsThrough u q := by
    intro x y hxy
    obtain ⟨γ, hγ⟩ := Quotient.exact hxy
    obtain ⟨g, rfl⟩ := h.principal.exists_smul_eq ((h.proj_smul γ y).trans hγ)
    change proj G (L (g • γ • y)) = proj G (L y)
    rw [he, hi]
    exact Quotient.sound (mem_orbit _ _)
  exact ⟨L, hq.lift u hu, he, hi, fun x => (ContinuousMap.congr_fun (hq.lift_comp u hu) x).symm⟩

/-- The structure group still acts after quotienting by the acting group. -/
abbrev quotientAction : MulAction G (orbitRel.Quotient Γ E) where
  smul g := Quotient.map (fun x => g • x) (by
    rintro x y ⟨γ, rfl⟩
    exact ⟨γ, h.twist γ g y⟩)
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel Γ E)) (one_smul G x)
  mul_smul := by
    rintro g k ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel Γ E)) (mul_smul g k x)

theorem continuous_quotientAction :
    letI := quotientAction h
    ContinuousSMul G (orbitRel.Quotient Γ E) := by
  let := quotientAction h
  have := h.continuous_total
  have := h.continuous_fiber
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel Γ E)) := isOpenQuotientMap_quotientMk
  refine ⟨(IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.mpr ?_⟩
  exact continuous_quotient_mk'.comp (f := fun z : G × E => z.1 • z.2)
    (continuous_fst.smul continuous_snd)

/-- The base of the quotient principal space is canonically `X/Γ`. -/
def quotientBase :
    letI := quotientAction h
    orbitRel.Quotient G (orbitRel.Quotient Γ E) ≃ₜ orbitRel.Quotient Γ X := by
  let := quotientAction h
  let P := onOrbits ⟨p, h.principal.continuous_proj⟩ h.proj_smul
  have hq : IsQuotientMap P := IsQuotientMap.of_comp_isQuotientMap
    (isQuotientMap_quotient_mk' (s := orbitRel Γ E))
    (isQuotientMap_quotient_mk'.comp h.principal.isOpenQuotientMap.isQuotientMap)
  refine orbitHomeomorphOfIsQuotientMap hq ?_ ?_
  · rintro g ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel Γ X)) (h.principal.proj_smul g x)
  · rintro ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨γ, hγ⟩ := Quotient.exact hxy
    obtain ⟨g, hg⟩ := h.principal.exists_smul_eq ((h.proj_smul γ y).trans hγ)
    exact ⟨g⁻¹, Quotient.sound ⟨γ, (inv_smul_eq_iff.mpr hg.symm).symm⟩⟩

/-- A numerable twisted bundle over a numerable principal `Γ`-space descends to
a numerable principal `G`-space, with the expected map to `X/Γ`. -/
theorem quotient_numerable [IsTopologicalGroup Γ] [CompactSpace Γ]
    (hn : h.IsNumerable) (hx : IsNumerablePrincipal Γ X) :
    letI := quotientAction h
    IsNumerablePrincipal G (orbitRel.Quotient Γ E) ∧
      ∀ x : E, quotientBase h (Quotient.mk _ (Quotient.mk _ x)) = Quotient.mk _ (p x) := by
  let := quotientAction h
  obtain ⟨l, hl⟩ := hx
  obtain ⟨L, _, he, hi, -⟩ := quotient_classifying_map h hn l hl
  let a : C(orbitRel.Quotient Γ E, MilnorJoin G) :=
    ⟨Quotient.lift L (by rintro x y ⟨γ, rfl⟩; exact hi γ y),
      isQuotientMap_quotient_mk'.continuous_iff.mpr L.continuous⟩
  refine ⟨⟨a, ?_⟩, fun _ => rfl⟩
  rintro g ⟨x⟩
  exact he g x

end TopComb.TwistedBundle

namespace TopComb.MilnorJoin

open TauCeti

/-- The Borel construction on a trivial space is the product with the classifying
space. This identifies the lower left vertex of the diagram in I(8.17). -/
def trivialBorel (Γ Y : Type*) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace Y] :
    letI := trivialAction Γ Y
    BalancedProduct Γ (MilnorJoin Γ) Y ≃ₜ Base Γ × Y := by
  let := trivialAction Γ Y
  have hq : IsOpenQuotientMap (proj Γ) := isOpenQuotientMap_quotientMk
  let P := Prod.map (proj Γ) (id : Y → Y)
  have hp : IsQuotientMap P := (hq.prodMap IsOpenQuotientMap.id).isQuotientMap
  refine orbitHomeomorphOfIsQuotientMap hp (fun (γ : Γ) z =>
    Prod.ext (Quotient.sound (mem_orbit z.1 γ)) rfl) ?_
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain ⟨hxy, rfl⟩ := Prod.mk.inj (show (proj Γ x, a) = (proj Γ y, b) from h)
  obtain ⟨γ, hγ⟩ := Quotient.exact hxy
  exact ⟨γ⁻¹, Prod.ext (inv_smul_eq_iff.mpr hγ.symm) rfl⟩

theorem trivialBorel_mk {Γ Y : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [TopologicalSpace Y] (e : MilnorJoin Γ) (y : Y) :
    letI := trivialAction Γ Y
    trivialBorel Γ Y (BalancedProduct.mk Γ e y) = (proj Γ e, y) := rfl

end TopComb.MilnorJoin
