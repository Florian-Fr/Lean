module

public import TopComb.Cohomology.BorelDimension.TorusSphere

/-!
# The Euler class of a torus action on a rational cohomology sphere

Let the torus `T = (S¹)ᵏ` act on a complex `X` of bounded dimension with finitely many isotropy
groups, and let `X` be a cohomology sphere over `ℚ`. We write dimensions shifted by one, so that the
empty set has shifted dimension zero. For a subtorus `H` of codimension one let `s_H ∈ H²(BT; ℚ)` be
the primitive linear form with kernel `H`. The relative Euler class of `X^T ⊆ X` is, up to a nonzero
rational factor, the product `∏ s_H^{m(H)}` with `2 m(H) = dim X^H - dim X^T`. Comparing degrees we
obtain Borel's formula. If there is no stationary point, the product generates the kernel of
`H^*(BT; ℚ) → H^*_T(X; ℚ)`.

* `TopComb.TorusEuler.exists_euler_eq_product`: the theorem on the relative Euler class;
* `TopComb.TorusEuler.ker_baseMap_eq_span`: the Euler ideal of an action without stationary points.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TopCat Topology TauCeti MulAction DirectSum MvPolynomial

namespace TopComb.TorusEuler

open BorelDimension TorusBorel TorusWeights ElementaryLocalization BorelFormula

variable {k : ℕ} {X : Type} [TopologicalSpace X] [MulAction (Fin k → Circle) X]
  [ContinuousSMul (Fin k → Circle) X]

local notation "T" => Fin k → Circle

/-- The polynomial that corresponds to a class in `H^*(BT; ℚ)`. -/
abbrev poly (e : BaseRing ℚ k) : MvPolynomial (Fin k) ℚ := (torusRingEquiv ℚ k).symm e

/-- A homogeneous class whose polynomial is associated to a homogeneous polynomial of degree `m` has
the degree `2 m`. -/
theorem degree_eq {q m : ℕ} {c : CohomologyGroup ℚ (of (MilnorJoin.Base T)) q}
    {f : MvPolynomial (Fin k) ℚ} (hf : f.IsHomogeneous m) (hf0 : f ≠ 0)
    (h : Associated (poly (cohomologyOf q c)) f) : q = 2 * m := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha, ha'⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced
      (P := (u : MvPolynomial (Fin k) ℚ))).1 u.isUnit
  have h1 : (poly (cohomologyOf q c)) * C a = f := by rw [← hu, ha']
  have h2 : cohomologyOf q (a • c) = torusRingEquiv ℚ k f := by
    rw [← h1, map_mul, AlgEquiv.apply_symm_apply, ← algebraMap_eq, AlgEquiv.commutes, map_smul,
      Algebra.smul_def, Algebra.commutes]
  rw [torusRingEquiv_of_isHomogeneous hf] at h2
  by_contra hq
  have h3 := DFunLike.congr_fun h2 (2 * m)
  have h4 : torusRingEquiv ℚ k f (2 * m) = 0 :=
    (DirectSum.of_eq_same _ _).symm.trans (h3.symm.trans (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq)))
  rw [h4, map_zero] at h2
  refine hf0 ((torusRingEquiv ℚ k).injective ?_)
  rw [torusRingEquiv_of_isHomogeneous hf, h4, map_zero, map_zero]

theorem poly_ne_zero_of_dvd_sq {e s : BaseRing ℚ k} {P : (T →ₜ* Circle) → Prop}
    (hs : s ∈ classes ℚ P)
    (hP : ∀ χ, P χ → χ ≠ 1) (h : ∃ a, s * s = a * e) :
    poly s * poly s ∈ (torusForms k).global ∧ poly e ∣ poly s * poly s := by
  obtain ⟨a, ha⟩ := h
  have h1 := TorusWeights.mem_global (classes_mono hP hs)
  refine ⟨(torusForms k).global.mul_mem h1 h1, poly a, ?_⟩
  rw [← map_mul, ha, map_mul, mul_comm]

/-! ### Thom classes of spheres -/

section Thom

variable {K : Type} [Field K] {Y Y' : Type} [TopologicalSpace Y] [MulAction (Fin k → Circle) Y]
  [ContinuousSMul (Fin k → Circle) Y] [TopologicalSpace Y'] [MulAction (Fin k → Circle) Y']
  [ContinuousSMul (Fin k → Circle) Y']

/-- A cohomology sphere has a Thom class. -/
theorem exists_isThomClass_of_isShiftedSphere {r : ℕ} (h : IsShiftedSphere K Y r) :
    ∃ t : PairCohomology.Group K (conePair k Y) r, JoinBorel.IsThomClass (coneBase T Y) t := by
  obtain ⟨u, hu⟩ := (isShiftedSphere_iff T).1 h
  exact exists_isThomClass hu

/-- Two Thom classes differ by a unit. -/
theorem exists_isUnit_smul {r : ℕ} {u u' : PairCohomology.Group K (conePair k Y) r}
    (hu : IsThom r u)
    (hu' : IsThom r u') : ∃ a : BaseRing K k, IsUnit a ∧
      (PairCohomology.of r u' : Rel K k Y) = a • PairCohomology.of r u := by
  obtain ⟨a, ha⟩ := hu.2 (PairCohomology.of r u')
  obtain ⟨b, hb⟩ := hu'.2 (PairCohomology.of r u)
  refine ⟨a, IsUnit.of_mul_eq_one b (hu.1 ?_), ha.symm⟩
  change (a * b) • _ = (1 : BaseRing K k) • _
  rw [mul_comm, mul_smul, one_smul]
  exact (congrArg (b • ·) ha).trans hb

omit [ContinuousSMul T X] [ContinuousSMul T Y] [ContinuousSMul T Y'] in
/-- The annihilators of an equivariant map are those of its composition with an isomorphism. -/
theorem Annihilates.comp_iso {s : BaseRing K k} {f : EquivariantMap T Y X} (h : Annihilates s f)
    (g : EquivariantMap T Y' Y) (g' : EquivariantMap T Y Y')
      (h1 : g.comp g' = EquivariantMap.id T Y)
    (h2 : g'.comp g = EquivariantMap.id T Y') : Annihilates s (f.comp g) := by
  refine ⟨fun x hx ↦ h.1 x ?_, fun y ↦ ?_⟩
  · rw [← pullRing_id (pullRing K f x), ← h1, pullRing_comp, ← pullRing_comp f g, hx, map_zero]
  · obtain ⟨x, hx⟩ := h.2 (pullRing K g' y)
    refine ⟨x, ?_⟩
    rw [pullRing_comp, hx, pullRing_smul, ← pullRing_comp, h2, pullRing_id]

end Thom

theorem isHomogeneous_product (m : Subtorus k →₀ ℕ) :
    ((torusForms k).product m).IsHomogeneous (∑ H ∈ m.support, m H) :=
  IsHomogeneous.prod _ (fun H ↦ (torusForms k).s H ^ m H) (fun H ↦ m H) fun H _ ↦ by
    simpa only [one_mul] using ((torusForms k).hom H).pow (m H)

/-- **The Euler class of a torus action.** Let `X` be a `T`-complex of bounded dimension with
finitely many isotropy groups and a cohomology sphere over `ℚ` of shifted dimension `d`. Then `X^T`
and the sets `X^H` for the subtori `H` of codimension one are cohomology spheres or empty. If `d₀`
is the shifted dimension of `X^T`, there are multiplicities `m(H)`, almost all zero, such that `X^H`
has the shifted dimension `d₀ + 2 m(H)` and `d = d₀ + ∑ 2 m(H)`. The relative Euler class of `X^T ⊆
X` for any Thom classes of `X^T` and `X` is `∏ s_H^{m(H)}` up to a nonzero rational factor. -/
theorem exists_euler_eq_product (L : GCWComplex T (univ : Set X)) {D : ℕ}
    (hD : L.skeletonLT D = univ) (hfin : (range (stabilizer T : X → Subgroup T)).Finite) {d : ℕ}
    (hX : IsShiftedSphere ℚ X d) :
    ∃ (d₀ : ℕ) (m : Subtorus k →₀ ℕ), IsShiftedSphere ℚ (fixed (⊤ : Subgroup T) X) d₀ ∧
      (∀ H, IsShiftedSphere ℚ (fixed H.1 X) (d₀ + 2 * m H)) ∧
      d = d₀ + ∑ H ∈ m.support, 2 * m H ∧
      ∀ (u : PairCohomology.Group ℚ (conePair k (fixed (⊤ : Subgroup T) X)) d₀)
        (t : PairCohomology.Group ℚ (conePair k X) d) (e : BaseRing ℚ k),
        JoinBorel.IsThomClass (coneBase T _) u → JoinBorel.IsThomClass (coneBase T X) t →
          IsEuler (Volovikov.subMulActionIncl (fixed (⊤ : Subgroup T) X)) u t e →
            Associated (poly e) ((torusForms k).product m) := by
  let F := torusForms k
  obtain ⟨d₀, h₀⟩ := exists_isShiftedSphere_fixed L hD hfin hX (ContinuousMonoidHom.id T)
    (H := ⊤) (MonoidHom.range_eq_top.2 Function.surjective_id)
  have hH (H : Subtorus k) : ∃ r, IsShiftedSphere ℚ (fixed H.1 X) r := by
    obtain ⟨φ, hφ⟩ := exists_hom_range_eq H
    exact exists_isShiftedSphere_fixed L hD hfin hX φ hφ
  choose δ hδ using hH
  obtain ⟨u, hu⟩ := exists_isThomClass_of_isShiftedSphere (k := k) h₀
  obtain ⟨t, ht⟩ := exists_isThomClass_of_isShiftedSphere (k := k) hX
  -- the total Euler class
  let i := Volovikov.subMulActionIncl (fixed (⊤ : Subgroup T) X)
  obtain ⟨s, hs, ha⟩ := exists_annihilates_fixed (K := ℚ) L hD hfin ⊤
  have hP : ∀ χ : T →ₜ* Circle, (∃ h ∈ (⊤ : Subgroup T), χ h ≠ 1) → χ ≠ 1 := by
    rintro χ ⟨h, -, hh⟩ rfl
    exact hh rfl
  have hnz {s : BaseRing ℚ k} (hs : s ∈ classes ℚ fun χ : T →ₜ* Circle ↦ χ ≠ 1) : s * s ≠ 0 :=
    ne_zero_of_mem_characterDenominators
      (Submonoid.mul_mem (characterDenominators ℚ k) hs hs)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (le_of_annihilates hu (isThom_of_isThomClass ht) ha
    (hnz (classes_mono hP hs)))
  obtain ⟨c, hc⟩ := exists_isEuler i hu t hq.symm
  have hglobal := poly_ne_zero_of_dvd_sq hs hP
    (hc.dvd (isThom_of_isThomClass hu) (isThom_of_isThomClass ht) ha)
  obtain ⟨m, hm⟩ := (F.mem_global_iff _).1 (F.global_of_dvd hglobal.1 hglobal.2)
  have hdeg := degree_eq (isHomogeneous_product m) (F.product_ne m) hm
  refine ⟨d₀, m, h₀, fun H ↦ ?_, by rw [hq, hdeg, add_comm, Finset.mul_sum], ?_⟩
  · -- the factorization through `X^H`
    obtain ⟨v, hv⟩ := exists_isThomClass_of_isShiftedSphere (k := k) (hδ H)
    let Z := fixed H.1 X
    let j := Volovikov.subMulActionIncl Z
    let W := fixed (⊤ : Subgroup T) Z
    let g : EquivariantMap T W (fixed (⊤ : Subgroup T) X) :=
      { toFun := fun w ↦ ⟨w.1.1, fun g ↦ congrArg Subtype.val (w.2 g)⟩
        continuous_toFun := by fun_prop
        map_smul' := fun _ _ ↦ rfl }
    let g' : EquivariantMap T (fixed (⊤ : Subgroup T) X) W :=
      { toFun := fun x ↦ ⟨⟨x.1, fun g ↦ x.2 ⟨g.1, trivial⟩⟩, fun g ↦ Subtype.ext (x.2 g)⟩
        continuous_toFun := by fun_prop
        map_smul' := fun _ _ ↦ rfl }
    let j' := (Volovikov.subMulActionIncl W).comp g'
    have hij : i = j.comp j' := rfl
    obtain ⟨s₁, hs₁, ha₁⟩ := exists_annihilates_fixed (K := ℚ) L hD hfin H.1
    obtain ⟨s₂, hs₂, ha₂⟩ := exists_annihilates_top (K := ℚ) L hD hfin H.1
    have ha₂' : Annihilates s₂ j' := ha₂.comp_iso g' g rfl rfl
    have hP₁ : ∀ χ : T →ₜ* Circle, (∃ h ∈ H.1, χ h ≠ 1) → χ ≠ 1 := by
      rintro χ ⟨h, -, hh⟩ rfl
      exact hh rfl
    obtain ⟨q₁, hq₁⟩ := Nat.exists_eq_add_of_le'
        (le_of_annihilates hv (isThom_of_isThomClass ht) ha₁
      (hnz (classes_mono hP₁ hs₁)))
    obtain ⟨q₂, hq₂⟩ := Nat.exists_eq_add_of_le'
        (le_of_annihilates hu (isThom_of_isThomClass hv) ha₂'
      (hnz (classes_mono (fun _ h ↦ h.1) hs₂)))
    obtain ⟨c₁, hc₁⟩ := exists_isEuler j hv t hq₁.symm
    obtain ⟨c₂, hc₂⟩ := exists_isEuler j' hu v hq₂.symm
    have hmul := IsEuler.comp (isThom_of_isThomClass hu) hc₁ hc₂ hc
    have hd₁ := (poly_ne_zero_of_dvd_sq hs₁ hP₁
      (hc₁.dvd (isThom_of_isThomClass hv) (isThom_of_isThomClass ht) ha₁)).2
    have hd₂ := (poly_ne_zero_of_dvd_sq hs₂ (fun _ h ↦ h.1)
      (hc₂.dvd (isThom_of_isThomClass hu) (isThom_of_isThomClass hv) ha₂')).2
    have hn : ¬ F.s H ∣ poly (cohomologyOf q₁ c₁) := fun h ↦
      (((F.prime H).dvd_or_dvd (h.trans hd₁)).elim (not_dvd H hs₁) (not_dvd H hs₁))
    obtain ⟨N, hN⟩ := exists_associated_pow H hs₂
    have hN2 := hd₂.trans (hN.mul_mul hN).dvd
    rw [← pow_add] at hN2
    obtain ⟨M, -, hM⟩ := (dvd_prime_pow (F.prime H) _).1 hN2
    have hMm : M = m H := by
      have h1 : Associated (poly (cohomologyOf q₁ c₁) * poly (cohomologyOf q₂ c₂))
          (F.product m) := by
        rw [← map_mul, ← hmul]
        exact hm
      refine le_antisymm ((F.pow_dvd_product_iff m H M).1 ?_) ?_
      · exact (hM.symm.dvd.trans (dvd_mul_left _ _)).trans h1.dvd
      · have h2 := ((F.pow_dvd_product_iff m H _).2 le_rfl).trans h1.symm.dvd
        have h3 := ((F.prime H).pow_dvd_of_dvd_mul_left _ hn h2).trans hM.dvd
        exact (pow_dvd_pow_iff (F.ne H) (F.prime H).not_isUnit).1 h3
    have h4 := degree_eq (m := M) (by simpa only [one_mul] using (F.hom H).pow M)
      (pow_ne_zero _ (F.ne H)) hM
    have h5 : δ H = d₀ + 2 * m H := by rw [hq₂, h4, hMm, add_comm]
    exact h5 ▸ hδ H
  · intro u' t' e hu' ht' he
    obtain ⟨a, ha, hau⟩ := exists_isUnit_smul (isThom_of_isThomClass hu) (isThom_of_isThomClass hu')
    obtain ⟨b, hb, hbt⟩ := exists_isUnit_smul (isThom_of_isThomClass ht) (isThom_of_isThomClass ht')
    have h1 : e * a = b * cohomologyOf q c := by
      refine (isThom_of_isThomClass hu).1 ?_
      change (e * a) • _ = (b * cohomologyOf q c) • _
      rw [mul_smul, ← hau, ← he, hbt, map_smul, hc, mul_smul]
    have h2 : Associated (poly e) (poly (cohomologyOf q c)) := by
      have h3 : poly e * poly a = poly b * poly (cohomologyOf q c) := by
        rw [← map_mul, h1, map_mul]
      have h4 : Associated (poly e) (poly e * poly a) :=
        ((associated_mul_isUnit_left_iff (ha.map (torusRingEquiv ℚ k).symm)).2
            (Associated.refl _)).symm
      exact h4.trans (h3 ▸ (associated_isUnit_mul_left_iff
        (hb.map (torusRingEquiv ℚ k).symm)).2 (Associated.refl _))
    exact h2.trans hm

/-- **The Euler ideal.** If the torus has no stationary point on `X`, the kernel of
`H^*(BT; ℚ) → H^*_T(X; ℚ)` is generated by `∏ s_H^{m(H)}`, where `X^H` is a cohomology sphere of
dimension `2 m(H) - 1`, and `d = ∑ 2 m(H)`. -/
theorem ker_baseMap_eq_span (L : GCWComplex T (univ : Set X)) {D : ℕ}
    (hD : L.skeletonLT D = univ) (hfin : (range (stabilizer T : X → Subgroup T)).Finite) {d : ℕ}
    (hX : IsShiftedSphere ℚ X d) (h0 : fixedPoints T X = ∅) :
    ∃ m : Subtorus k →₀ ℕ, (∀ H, IsShiftedSphere ℚ (fixed H.1 X) (2 * m H)) ∧
      d = ∑ H ∈ m.support, 2 * m H ∧
      RingHom.ker (baseMap ℚ k X) = Ideal.span {torusRingEquiv ℚ k ((torusForms k).product m)} := by
  obtain ⟨d₀, m, h₀, hH, hd, he⟩ := exists_euler_eq_product L hD hfin hX
  have hem : IsEmpty (fixed (⊤ : Subgroup T) X) :=
    ⟨fun x ↦ (h0 ▸ (show x.1 ∈ fixedPoints T X from fun g ↦ x.2 ⟨g, trivial⟩) :
      x.1 ∈ (∅ : Set X))⟩
  obtain rfl : d₀ = 0 := h₀.unique (Or.inl ⟨rfl, hem⟩)
  simp only [zero_add] at hH hd
  refine ⟨m, hH, hd, ?_⟩
  obtain ⟨u, hu⟩ := exists_isThomClass_of_isShiftedSphere (k := k) h₀
  obtain ⟨t, ht⟩ := exists_isThomClass_of_isShiftedSphere (k := k) hX
  obtain ⟨c, hc⟩ := exists_isEuler (Volovikov.subMulActionIncl (fixed (⊤ : Subgroup T) X)) hu t
    (add_zero d)
  have hm := he u t _ hu ht hc
  -- the class of the empty set is a unit
  have hE : IsEmpty (JoinBorel.Space T (fixed (⊤ : Subgroup T) X)) :=
    ⟨fun z ↦ Quotient.inductionOn z fun z ↦ hem.false z.2⟩
  have hz : baseMap ℚ k (fixed (⊤ : Subgroup T) X) 1 = 0 := DFinsupp.ext fun j ↦
    (ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty _ _ _ _ j)).elim _ _
  obtain ⟨w, hw⟩ := baseMap_eq_zero_iff.1 hz
  obtain ⟨b, rfl⟩ := (isThom_of_isThomClass hu).2 w
  have hub : IsUnit (toBase ℚ k _ (PairCohomology.of 0 u)) := by
    refine IsUnit.of_mul_eq_one b (Eq.trans ?_ hw)
    exact (mul_comm _ _).trans ((toBase ℚ k _).map_smul b _).symm
  have hta : toBase ℚ k X (PairCohomology.of d t) =
      cohomologyOf d c * toBase ℚ k _ (PairCohomology.of 0 u) := by
    rw [← toBase_relMap (Volovikov.subMulActionIncl (fixed (⊤ : Subgroup T) X)), hc]
    exact (toBase ℚ k _).map_smul _ _
  have hassoc : Associated (toBase ℚ k X (PairCohomology.of d t))
      (torusRingEquiv ℚ k ((torusForms k).product m)) := by
    rw [hta]
    refine ((associated_mul_isUnit_left_iff hub).2 (Associated.refl _)).trans ?_
    have h1 := hm.map (torusRingEquiv ℚ k)
    rwa [AlgEquiv.apply_symm_apply] at h1
  have : IsDomain (BaseRing ℚ k) :=
    (torusRingEquiv ℚ k).symm.toMulEquiv.isDomain (MvPolynomial (Fin k) ℚ)
  rw [← Ideal.span_singleton_eq_span_singleton.2 hassoc]
  ext r
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  refine baseMap_eq_zero_iff.trans ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨a, rfl⟩ := (isThom_of_isThomClass ht).2 w
    exact ⟨a, ((toBase ℚ k X).map_smul a _).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a • PairCohomology.of d t, (toBase ℚ k X).map_smul a _⟩

end TopComb.TorusEuler
