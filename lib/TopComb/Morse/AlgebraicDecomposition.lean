module

public import TopComb.Morse.AlgebraicComplex
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

/-!
# Algebraic Morse theory: the decomposition of a complex of free modules

Let `M` be a Morse matching for the differential `d` on the free module on a graded poset `P`
(`TopComb.Morse.AlgebraicComplex`). The complex of `d` is the direct sum of the Morse complex and of
one complex `R --𝟙--> R` for each matched pair `(a, M.up a)`, in the degrees of `M.up a` and `a`.
In the new basis the pair `(a, M.up a)` is replaced by `(d (M.up a), M.up a)`, and a critical
element `s` by its image under the inclusion of the contraction `PosetMatching.IsMorse.contraction`.

## Main definitions

* `PosetMatching.pairComplex`: the free complex on two copies `inl a`, `inr a` of the lower
  elements, with `inr a ↦ inl a`.
* `PosetMatching.pairCofan`: the maps from the complexes `R --𝟙--> R` to the pair complex.

## Main results

* `PosetMatching.IsMorse.isoBiprod`: the complex of `d` is the direct sum of the Morse complex and
  the pair complex.
* `PosetMatching.isColimitPairCofan`: the pair complex is the direct sum of the complexes
  `R --𝟙--> R`, one for each matched pair.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Theorem 11.24.
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module

universe u v

namespace TopComb

open AlgebraicMorse

namespace PosetMatching

variable {P : Type u} [PartialOrder P] (M : PosetMatching P) (R : Type v) [CommRing R] {I : Type*}
  (c : ComplexShape I) (deg : P → I) (d : Module.End R (P →₀ R))

/-! ### The complex of the matched pairs -/

/-- The degree of `inl a` is that of `a`, the degree of `inr a` is that of `M.up a`. -/
def pairDeg : M.lower ⊕ M.lower → I := Sum.elim (fun a => deg a) fun a => deg (M.up a)

@[simp] theorem pairDeg_inl (a : M.lower) : M.pairDeg deg (.inl a) = deg a := rfl

@[simp] theorem pairDeg_inr (a : M.lower) : M.pairDeg deg (.inr a) = deg (M.up a) := rfl

/-- The differential on the free module on the matched pairs, which sends `inr a` to `inl a` and
`inl a` to zero. -/
noncomputable def pairDifferential : Module.End R (M.lower ⊕ M.lower →₀ R) :=
  Finsupp.linearCombination R (Sum.elim (fun _ => 0) fun a => single (.inl a) 1)

@[simp] theorem pairDifferential_inl (a : M.lower) (r : R) :
    M.pairDifferential R (single (.inl a) r) = 0 := by
  rw [pairDifferential, linearCombination_single, Sum.elim_inl, smul_zero]

@[simp] theorem pairDifferential_inr (a : M.lower) (r : R) :
    M.pairDifferential R (single (.inr a) r) = single (.inl a) r := by
  rw [pairDifferential, linearCombination_single, Sum.elim_inr, smul_single_one]

variable {M R c deg d}

theorem isDifferential_pairDifferential (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) :
    IsDifferential c (M.pairDeg deg) (M.pairDifferential R) where
  comp_self := by
    refine Finsupp.lhom_ext fun x r => ?_
    rcases x with a | a <;> simp
  rel x y h := by
    classical
    rcases x with a | a
    · rw [weight, pairDifferential_inl] at h
      exact (h rfl).elim
    · rw [weight, pairDifferential_inr, single_apply] at h
      obtain rfl := (ite_ne_right_iff.mp h).1
      exact hrel a a.2

variable (M R c deg) in
/-- The complex of the matched pairs: the free complex on elements `inl a` in the degree of `a` and
`inr a` in the degree of `M.up a`, with the differential `inr a ↦ inl a`. -/
noncomputable def pairComplex (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) :
    HomologicalComplex (ModuleCat.{max u v} R) c :=
  freeComplex c (M.pairDeg deg) (M.pairDifferential R) (isDifferential_pairDifferential hrel)

/-! ### The splitting -/

variable (M d) in
/-- The inclusion of the matched pairs, which sends `inr a` to `M.up a` and `inl a` to `d (M.up a)`.
-/
noncomputable def pairIncl : (M.lower ⊕ M.lower →₀ R) →ₗ[R] (P →₀ R) :=
  Finsupp.linearCombination R
    (Sum.elim (fun a => d (single (M.up a) 1)) fun a => single (M.up a) 1)

@[simp] theorem pairIncl_inl (a : M.lower) :
    M.pairIncl d (single (.inl a) 1) = d (single (M.up a) 1) := by
  rw [pairIncl, linearCombination_single, Sum.elim_inl, one_smul]

@[simp] theorem pairIncl_inr (a : M.lower) :
    M.pairIncl d (single (.inr a) 1) = single (M.up a) 1 := by
  rw [pairIncl, linearCombination_single, Sum.elim_inr, one_smul]

variable (M R) in
/-- The coefficients of the upper elements. -/
noncomputable def upperCoeff : (P →₀ R) →ₗ[R] (M.lower →₀ R) :=
  Finsupp.lcomapDomain (fun a : M.lower => M.up a)
    fun a b h => Subtype.ext (M.up_injective a.2 b.2 h)

theorem upperCoeff_apply (v : P →₀ R) (a : M.lower) : M.upperCoeff R v a = v (M.up a) := rfl

theorem upperCoeff_up (a : M.lower) (r : R) :
    M.upperCoeff R (single (M.up a) r) = single a r := by
  classical
  ext b
  rw [upperCoeff_apply, single_apply, single_apply]
  exact if_congr ⟨fun h => Subtype.ext (M.up_injective a.2 b.2 h), fun h => h ▸ rfl⟩ rfl rfl

namespace IsMorse

variable (hM : M.IsMorse d)
include hM

section Total

variable (hd : d ∘ₗ d = 0)

/-- The projection onto the matched pairs: the coefficient of `inl a` is that of `M.up a` in the
homotopy of `v`, the coefficient of `inr a` is that of `M.up a` in the homotopy of `d v`. -/
noncomputable def pairProj : (P →₀ R) →ₗ[R] (M.lower ⊕ M.lower →₀ R) :=
  Finsupp.lmapDomain R R Sum.inl ∘ₗ M.upperCoeff R ∘ₗ (hM.contraction hd).homotopy +
    Finsupp.lmapDomain R R Sum.inr ∘ₗ M.upperCoeff R ∘ₗ (hM.contraction hd).homotopy ∘ₗ d

theorem pairProj_apply (v : P →₀ R) : hM.pairProj hd v =
    mapDomain Sum.inl (M.upperCoeff R ((hM.contraction hd).homotopy v)) +
      mapDomain Sum.inr (M.upperCoeff R ((hM.contraction hd).homotopy (d v))) := rfl

/-- The homotopy of the contraction vanishes on the upper elements. -/
theorem homotopy_up {a : P} (ha : a ∈ M.lower) :
    (hM.contraction hd).homotopy (single (M.up a) 1) = 0 := by
  have h := M.matchedHomotopy_of_notMem d (M.up_notMem ha) (1 : R)
  rw [contraction_homotopy, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, h,
    map_zero, map_zero, sub_zero]

theorem proj_up {a : P} (ha : a ∈ M.lower) :
    (hM.contraction hd).proj (single (M.up a) 1) = 0 := by
  have h := M.matchedHomotopy_of_notMem d (M.up_notMem ha) (1 : R)
  rw [contraction_proj, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, h,
    map_zero, map_zero, sub_zero, criticalProj_of_notMem M
      (notMem_critical_of_mem_upper (up_mem_upper ha))]

theorem homotopy_d_up {a : P} (ha : a ∈ M.lower) :
    (hM.contraction hd).homotopy (d (single (M.up a) 1)) = single (M.up a) 1 := by
  have h := (hM.contraction hd).incl_proj_apply (single (M.up a) 1)
  rw [hM.proj_up hd ha, hM.homotopy_up hd ha, map_zero, map_zero, sub_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem pairIncl_inr_upperCoeff (v : P →₀ R) :
    M.pairIncl d (mapDomain Sum.inr (M.upperCoeff R ((hM.contraction hd).homotopy v))) =
      (hM.contraction hd).homotopy v := by
  obtain ⟨w, hw⟩ := hM.homotopy_eq hd v
  rw [hw]
  suffices h : M.pairIncl d ∘ₗ Finsupp.lmapDomain R R Sum.inr ∘ₗ M.upperCoeff R ∘ₗ
      M.matchedHomotopy d = M.matchedHomotopy d from LinearMap.congr_fun h w
  refine Finsupp.lhom_ext fun x r => ?_
  by_cases hx : x ∈ M.lower
  · simp only [LinearMap.comp_apply, matchedHomotopy_of_mem M d hx]
    rw [upperCoeff_up ⟨x, hx⟩, lmapDomain_apply, mapDomain_single, ← smul_single_one, map_smul,
      pairIncl_inr, smul_single_one]
  · simp [matchedHomotopy_of_notMem M d hx]

omit hM in
theorem pairIncl_inl_eq (w : M.lower →₀ R) :
    M.pairIncl d (mapDomain Sum.inl w) = d (M.pairIncl d (mapDomain Sum.inr w)) := by
  suffices h : M.pairIncl d ∘ₗ Finsupp.lmapDomain R R Sum.inl =
      d ∘ₗ M.pairIncl d ∘ₗ Finsupp.lmapDomain R R Sum.inr from LinearMap.congr_fun h w
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  simp [mapDomain_single]

omit hM in
theorem d_comp_pairIncl (hd : d ∘ₗ d = 0) :
    d ∘ₗ M.pairIncl d = M.pairIncl d ∘ₗ M.pairDifferential R := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  rcases x with a | a
  · simpa using LinearMap.congr_fun hd (single (M.up a) 1)
  · simp

theorem pairDifferential_comp_pairProj :
    M.pairDifferential R ∘ₗ hM.pairProj hd = hM.pairProj hd ∘ₗ d := by
  have h1 : M.pairDifferential R ∘ₗ Finsupp.lmapDomain R R Sum.inl = 0 :=
    Finsupp.lhom_ext fun a r => by simp [mapDomain_single]
  have h2 : M.pairDifferential R ∘ₗ Finsupp.lmapDomain R R Sum.inr =
      Finsupp.lmapDomain R R Sum.inl :=
    Finsupp.lhom_ext fun a r => by simp [mapDomain_single]
  refine LinearMap.ext fun v => ?_
  have h3 : d (d v) = 0 := LinearMap.congr_fun hd v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pairProj_apply, pairProj_apply, map_add, h3,
    map_zero, map_zero, mapDomain_zero, add_zero]
  have h1' := LinearMap.congr_fun h1 (M.upperCoeff R ((hM.contraction hd).homotopy v))
  have h2' := LinearMap.congr_fun h2 (M.upperCoeff R ((hM.contraction hd).homotopy (d v)))
  simp only [LinearMap.comp_apply, lmapDomain_apply, LinearMap.zero_apply] at h1' h2'
  rw [h1', h2', zero_add]

/-- The two projections and inclusions decompose the free module. -/
theorem incl_proj_add_pairIncl_pairProj :
    (hM.contraction hd).incl ∘ₗ (hM.contraction hd).proj + M.pairIncl d ∘ₗ hM.pairProj hd =
      LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, pairProj_apply, map_add,
    pairIncl_inl_eq, hM.pairIncl_inr_upperCoeff, hM.pairIncl_inr_upperCoeff,
    (hM.contraction hd).incl_proj_apply, LinearMap.id_apply]
  abel

theorem pairProj_comp_pairIncl : hM.pairProj hd ∘ₗ M.pairIncl d = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  rcases x with a | a
  · have h : d (d (single (M.up a) 1)) = 0 := LinearMap.congr_fun hd _
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
    rw [pairIncl_inl, pairProj_apply, h, hM.homotopy_d_up hd a.2, upperCoeff_up, map_zero, map_zero,
      mapDomain_zero, add_zero, mapDomain_single]
  · simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.id_apply]
    rw [pairIncl_inr, pairProj_apply, hM.homotopy_d_up hd a.2, hM.homotopy_up hd a.2, upperCoeff_up,
      map_zero, mapDomain_zero, zero_add, mapDomain_single]

theorem proj_comp_pairIncl : (hM.contraction hd).proj ∘ₗ M.pairIncl d = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply]
  rcases x with a | a
  · rw [pairIncl_inl, (hM.contraction hd).proj_dM_apply, hM.proj_up hd a.2, map_zero]
  · rw [pairIncl_inr, hM.proj_up hd a.2]

theorem pairProj_comp_incl : hM.pairProj hd ∘ₗ (hM.contraction hd).incl = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, pairProj_apply, (hM.contraction hd).dM_incl_apply,
    (hM.contraction hd).homotopy_incl_apply, (hM.contraction hd).homotopy_incl_apply, map_zero,
    mapDomain_zero, mapDomain_zero, add_zero, LinearMap.zero_apply]

end Total

variable (hd : IsDifferential c deg d)
include hd

omit hM in
theorem deg_pairIncl (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) (x : M.lower ⊕ M.lower)
    (y : P) (h : weight (M.pairIncl d) x y ≠ 0) : deg y = M.pairDeg deg x := by
  classical
  rcases x with a | a
  · rw [weight, pairIncl_inl] at h
    exact c.next_eq (hd.rel _ _ h) (hrel a a.2)
  · rw [weight, pairIncl_inr, single_apply] at h
    rw [← (ite_ne_right_iff.mp h).1, pairDeg_inr]

theorem deg_pairProj (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) (x : P)
    (y : M.lower ⊕ M.lower) (h : weight (hM.pairProj hd.comp_self) x y ≠ 0) :
    M.pairDeg deg y = deg x := by
  rw [weight, pairProj_apply, Finsupp.add_apply] at h
  rcases y with a | a
  · rw [mapDomain_apply_of_injective Sum.inl_injective,
      mapDomain_of_notMem_range _ _ (by simp), add_zero, upperCoeff_apply] at h
    exact c.next_eq (hrel a a.2) (hM.rel_contraction_homotopy hd _ _ h)
  · rw [mapDomain_apply_of_injective Sum.inr_injective,
      mapDomain_of_notMem_range _ _ (by simp), zero_add, upperCoeff_apply] at h
    obtain ⟨z, hz, hza⟩ := exists_weight_ne_zero h
    exact c.prev_eq (hM.rel_contraction_homotopy hd _ _ hza) (hd.rel _ _ hz)

/-- The complex of `d` with the maps from and to the Morse complex and the pair complex. -/
noncomputable def bicone (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) :
    BinaryBicone (hM.morseComplex hd) (M.pairComplex R c deg hrel) :=
  let k := hM.contraction hd.comp_self
  have hd' := hM.isDifferential_morseDifferential hd
  have hp := isDifferential_pairDifferential (R := R) hrel
  { pt := freeComplex c deg d hd
    fst := freeComplexMap hd hd' k.proj (hM.deg_contraction_proj hd) k.proj_comp_dM.symm
    snd := freeComplexMap hd hp (hM.pairProj hd.comp_self) (hM.deg_pairProj hd hrel)
      (hM.pairDifferential_comp_pairProj hd.comp_self)
    inl := freeComplexMap hd' hd k.incl (hM.deg_contraction_incl hd) k.dM_comp_incl
    inr := freeComplexMap hp hd (M.pairIncl d) (deg_pairIncl hd hrel)
      (d_comp_pairIncl hd.comp_self)
    inl_fst := (freeComplexMap_comp hd' hd hd' _ _ _ _ deg_eq_of_weight_id
      (by rw [LinearMap.comp_id, LinearMap.id_comp]) k.proj_comp_incl).trans
        (freeComplexMap_id hd' deg_eq_of_weight_id)
    inl_snd := (freeComplexMap_comp hd' hd hp _ _ _ _ (fun _ _ h => (h rfl).elim)
      (by rw [LinearMap.comp_zero, LinearMap.zero_comp])
        (hM.pairProj_comp_incl hd.comp_self)).trans (freeComplexMap_zero hd' hp)
    inr_fst := (freeComplexMap_comp hp hd hd' _ _ _ _ (fun _ _ h => (h rfl).elim)
      (by rw [LinearMap.comp_zero, LinearMap.zero_comp])
        (hM.proj_comp_pairIncl hd.comp_self)).trans (freeComplexMap_zero hp hd')
    inr_snd := (freeComplexMap_comp hp hd hp _ _ _ _ deg_eq_of_weight_id
      (by rw [LinearMap.comp_id, LinearMap.id_comp])
        (hM.pairProj_comp_pairIncl hd.comp_self)).trans
          (freeComplexMap_id hp deg_eq_of_weight_id) }

/-- The complex of `d` is the direct sum of the Morse complex and the pair complex. -/
noncomputable def isBilimitBicone (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) :
    (hM.bicone hd hrel).IsBilimit :=
  let k := hM.contraction hd.comp_self
  have hd' := hM.isDifferential_morseDifferential hd
  have hp := isDifferential_pairDifferential (R := R) hrel
  have h₁ : ∀ x y, weight (k.incl ∘ₗ k.proj) x y ≠ 0 → deg y = deg x := fun x y h => by
    obtain ⟨z, hz, hzy⟩ := exists_of_weight_comp_ne_zero h
    exact (hM.deg_contraction_incl hd z y hzy).trans (hM.deg_contraction_proj hd x z hz)
  have h₂ : ∀ x y, weight (M.pairIncl d ∘ₗ hM.pairProj hd.comp_self) x y ≠ 0 → deg y = deg x :=
    fun x y h => by
      obtain ⟨z, hz, hzy⟩ := exists_of_weight_comp_ne_zero h
      exact (deg_pairIncl hd hrel z y hzy).trans (hM.deg_pairProj hd hrel x z hz)
  have e₁ : d ∘ₗ k.incl ∘ₗ k.proj = (k.incl ∘ₗ k.proj) ∘ₗ d := by
    rw [k.dM_comp_incl_assoc, LinearMap.comp_assoc, k.proj_comp_dM]
  have e₂ : d ∘ₗ M.pairIncl d ∘ₗ hM.pairProj hd.comp_self =
      (M.pairIncl d ∘ₗ hM.pairProj hd.comp_self) ∘ₗ d := by
    rw [← LinearMap.comp_assoc, d_comp_pairIncl hd.comp_self, LinearMap.comp_assoc,
      hM.pairDifferential_comp_pairProj hd.comp_self, LinearMap.comp_assoc]
  isBinaryBilimitOfTotal _ (by
    refine (congrArg₂ (· + ·)
      (freeComplexMap_comp hd hd' hd (hM.deg_contraction_proj hd) k.proj_comp_dM.symm
        (hM.deg_contraction_incl hd) k.dM_comp_incl h₁ e₁ rfl)
      (freeComplexMap_comp hd hp hd (hM.deg_pairProj hd hrel)
        (hM.pairDifferential_comp_pairProj hd.comp_self) (deg_pairIncl hd hrel)
        (d_comp_pairIncl hd.comp_self)
        h₂ e₂ rfl)).trans ?_
    exact (freeComplexMap_add hd hd _ _ _ _ deg_eq_of_weight_id
      (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (hM.incl_proj_add_pairIncl_pairProj hd.comp_self)).trans
        (freeComplexMap_id hd deg_eq_of_weight_id))

/-- **The main theorem of algebraic Morse theory.** The complex of `d` is the direct sum of the
Morse complex and the pair complex. -/
noncomputable def isoBiprod (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) :
    freeComplex c deg d hd ≅ hM.morseComplex hd ⊞ M.pairComplex R c deg hrel :=
  biprod.uniqueUpToIso _ _ (hM.isBilimitBicone hd hrel)

end IsMorse

/-! ### The pair complex as a direct sum of elementary complexes -/

section Atoms

variable [c.HasNoLoop] (A : ModuleCat.{max u v} R) (e : R ≃ₗ[R] A)
  (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a))

theorem deg_up_ne (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) (a : M.lower) :
    deg (M.up a) ≠ deg a := fun h => c.not_rel_of_eq h (hrel a a.2)

/-- The map `A → (pairComplex).X (deg (M.up a))` that sends the generator to `inr a`. -/
noncomputable def pairGenerator (a : M.lower) :
    A ⟶ (M.pairComplex R c deg hrel).X (deg (M.up a)) :=
  ModuleCat.ofHom (X := A) (Y := {x // M.pairDeg deg x = deg (M.up a)} →₀ R)
    (Finsupp.lsingle ⟨.inr a, rfl⟩ ∘ₗ e.symm.toLinearMap)

/-- The map from the complex `A --𝟙--> A` in the degrees of `M.up a` and `a` to the pair complex
that sends the generator of degree `deg (M.up a)` to `inr a`. -/
noncomputable def pairAtomMap (a : M.lower) :
    HomologicalComplex.double (𝟙 A) (hrel a a.2) ⟶ M.pairComplex R c deg hrel :=
  HomologicalComplex.mkHomFromDouble (hrel a a.2) (deg_up_ne hrel a) (pairGenerator A e hrel a)
    (pairGenerator A e hrel a ≫ (M.pairComplex R c deg hrel).d _ _) (Category.id_comp _).symm
    fun k _ => by rw [Category.assoc, HomologicalComplex.d_comp_d, comp_zero]

/-- The maps from the complexes `A --𝟙--> A`, in the degrees of `M.up a` and `a`, to the pair
complex. Here `A` is a free module of rank one, with the generator `e 1`. -/
noncomputable def pairCofan :
    Cofan fun a : M.lower => HomologicalComplex.double (𝟙 A) (hrel a a.2) :=
  Cofan.mk (M.pairComplex R c deg hrel) (pairAtomMap A e hrel)

variable {A e hrel}

/-- The image of a basis element of the pair complex under the map given by elements `z a`. -/
def pairDescElt {Z : HomologicalComplex (ModuleCat.{max u v} R) c}
    (z : ∀ a : M.lower, Z.X (deg (M.up a))) : ∀ x : M.lower ⊕ M.lower, Z.X (M.pairDeg deg x)
  | .inl a => (Z.d (deg (M.up a)) (deg a)).hom (z a)
  | .inr a => z a

/-- The components of `pairDesc`. -/
noncomputable def pairDescLin {Z : HomologicalComplex (ModuleCat.{max u v} R) c}
    (z : ∀ a : M.lower, Z.X (deg (M.up a))) (i : I) :
    ({x // M.pairDeg deg x = i} →₀ R) →ₗ[R] Z.X i :=
  Finsupp.linearCombination R fun x => x.2 ▸ pairDescElt z x.1

omit [c.HasNoLoop] in
theorem pairDescLin_single {Z : HomologicalComplex (ModuleCat.{max u v} R) c}
    (z : ∀ a : M.lower, Z.X (deg (M.up a))) (x : M.lower ⊕ M.lower) :
    pairDescLin z (M.pairDeg deg x) (single ⟨x, rfl⟩ 1) = pairDescElt z x := by
  rw [pairDescLin, linearCombination_single, one_smul]

/-- The map from the pair complex given by elements `z a` in the degrees of `M.up a`. -/
noncomputable def pairDesc (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a))
    {Z : HomologicalComplex (ModuleCat.{max u v} R) c}
    (z : ∀ a : M.lower, Z.X (deg (M.up a))) : M.pairComplex R c deg hrel ⟶ Z where
  f i := ModuleCat.ofHom (pairDescLin z i)
  comm' i j hij := by
    ext1
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    obtain ⟨x, rfl⟩ := x
    rcases x with a | a
    · have h1 : component (M.pairDeg deg) (M.pairDeg deg) (M.pairDifferential R)
          (M.pairDeg deg (.inl a)) j (single ⟨.inl a, rfl⟩ 1) = 0 := by
        ext y
        rw [component_single, pairDifferential_inl]
        rfl
      have h2 : (Z.d (deg a) j).hom ((Z.d (deg (M.up a)) (deg a)).hom (z a)) = 0 := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Z.d_comp_d, ModuleCat.hom_zero,
          LinearMap.zero_apply]
      exact ((congrArg (Z.d (deg a) j).hom (pairDescLin_single z (.inl a))).trans h2).trans
        ((congrArg (pairDescLin z j) h1).trans (map_zero _)).symm
    · obtain rfl : deg a = j := c.next_eq (hrel a a.2) hij
      have h1 := component_single_of_eq (deg := M.pairDeg deg) (deg' := M.pairDeg deg) (j := deg a)
        (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (M.pairDifferential_inr R a 1) rfl
      exact (congrArg (Z.d (deg (M.up a)) (deg a)).hom (pairDescLin_single z (.inr a))).trans
        ((congrArg (pairDescLin z (deg a)) h1).trans (pairDescLin_single z (.inl a))).symm

omit [c.HasNoLoop] in
theorem pairDesc_inr {Z : HomologicalComplex (ModuleCat.{max u v} R) c}
    (z : ∀ a : M.lower, Z.X (deg (M.up a))) (a : M.lower) :
    ((pairDesc hrel z).f (deg (M.up a))).hom
      (single (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (1 : R)) = z a :=
  pairDescLin_single z (.inr a)

omit [c.HasNoLoop] in
/-- A map from the pair complex is determined by the images of the elements `inr a`. -/
theorem pairComplex_hom_ext {Z : HomologicalComplex (ModuleCat.{max u v} R) c}
    {f g : M.pairComplex R c deg hrel ⟶ Z} (h : ∀ a : M.lower,
      (f.f (deg (M.up a))).hom
        (single (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (1 : R)) =
      (g.f (deg (M.up a))).hom
        (single (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (1 : R))) : f = g := by
  ext1 i
  ext1
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  obtain ⟨x, rfl⟩ := x
  rcases x with a | a
  · have h1 : ((M.pairComplex R c deg hrel).d (deg (M.up a)) (deg a)).hom
        (single (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (1 : R)) =
          single (⟨.inl a, rfl⟩ : {x // M.pairDeg deg x = deg a}) (1 : R) :=
      component_single_of_eq (deg := M.pairDeg deg) (deg' := M.pairDeg deg) (j := deg a)
        (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (M.pairDifferential_inr R a 1) rfl
    have key : ∀ k : M.pairComplex R c deg hrel ⟶ Z, (k.f (deg a)).hom
        (single (⟨.inl a, rfl⟩ : {x // M.pairDeg deg x = deg a}) (1 : R)) =
          (Z.d (deg (M.up a)) (deg a)).hom ((k.f (deg (M.up a))).hom
            (single (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (1 : R))) := by
      intro k
      rw [← h1]
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (k.comm (deg (M.up a)) (deg a))) _).symm
    exact (key f).trans ((congrArg _ (h a)).trans (key g).symm)
  · exact h a

omit [c.HasNoLoop] in
/-- Two maps from the complex `A --𝟙--> A` are equal if they agree on the generator of the first
term. -/
theorem double_hom_ext {i j : I} (hij : c.Rel i j) (h : i ≠ j)
    {Z : HomologicalComplex (ModuleCat.{max u v} R) c}
    {f g : HomologicalComplex.double (𝟙 A) hij ⟶ Z}
    (hfg : (f.f i).hom ((HomologicalComplex.doubleXIso₀ (𝟙 A) hij).inv.hom (e 1)) =
      (g.f i).hom ((HomologicalComplex.doubleXIso₀ (𝟙 A) hij).inv.hom (e 1))) : f = g := by
  refine (HomologicalComplex.evalCompCoyonedaCorepresentableByDoubleId hij h A).homEquiv.injective
    (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨r, rfl⟩ := e.surjective x
  rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, map_smul]
  exact congrArg (r • ·) hfg

theorem pairAtomMap_generator (a : M.lower) :
    ((pairAtomMap A e hrel a).f (deg (M.up a))).hom
      ((HomologicalComplex.doubleXIso₀ (𝟙 A) (hrel a a.2)).inv.hom (e 1)) =
        single (⟨.inr a, rfl⟩ : {x // M.pairDeg deg x = deg (M.up a)}) (1 : R) := by
  rw [pairAtomMap, HomologicalComplex.mkHomFromDouble_f₀, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, Iso.inv_hom_id_assoc]
  exact congrArg (single _) (e.symm_apply_apply 1)

variable (A e hrel) in
/-- **The pair complex is a direct sum of elementary complexes**: it is the coproduct of the
complexes `A --𝟙--> A` with `A ≅ R` in the degrees of `M.up a` and `a`, over all matched pairs
`(a, M.up a)`. -/
noncomputable def isColimitPairCofan : IsColimit (pairCofan A e hrel) :=
  Cofan.IsColimit.mk _
    (fun s => pairDesc hrel fun a => ((s.inj a).f (deg (M.up a))).hom
      ((HomologicalComplex.doubleXIso₀ (𝟙 A) (hrel a a.2)).inv.hom (e 1)))
    (fun s a => double_hom_ext (e := e) (hrel a a.2) (deg_up_ne hrel a)
      ((congrArg _ (pairAtomMap_generator a)).trans (pairDesc_inr _ a)))
    fun s m hm => pairComplex_hom_ext fun a => by
      rw [pairDesc_inr, ← hm a, ← pairAtomMap_generator (A := A) (e := e)]
      rfl

end Atoms

end PosetMatching

end TopComb
