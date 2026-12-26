module

public import TopComb.Arrangement.OrlikSolomonAlgebra.ComplementRing

/-!
# The cohomology ring of the complement depends only on the matroid

The Orlik–Solomon algebra of a matroid is determined by the lattice of flats. Hence the cohomology
ring of the complement of a complex hyperplane arrangement is determined, for every commutative ring
of coefficients, by the intersection lattice of the arrangement.

## Main definitions and results

* `elementMap`: the homomorphism of the algebras for a map of elements that is compatible with the
  closure operators.
* `flatsEquiv`: **an isomorphism of the lattices of flats of two matroids without loops gives an
  isomorphism of the Orlik–Solomon algebras.**
* `hyperplaneRingEquiv`: the cohomology ring of the complement of a family of hyperplanes.
* `intersectionLatticeRingEquiv`: **an isomorphism of the intersection lattices of two complex
  hyperplane arrangements gives an isomorphism of the cohomology rings of the complements.**

## References

* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math. 56
  (1980), 167–189.
* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992, Chapter 5.
-/

@[expose] public section

noncomputable section

open Set Matroid Module TopComb.PolyhedralProducts

namespace TopComb.OrlikSolomon

section Matroid

variable {α β : Type*} {M : Matroid α} {N : Matroid β} (R : Type*) [CommRing R]

/-- A map that is compatible with the closure operators preserves the independence of the sets on
which it is injective. -/
theorem indep_image_iff {f : α → β} (hf : ∀ X x, x ∈ M.closure X ↔ f x ∈ N.closure (f '' X))
    (hE : ∀ x, x ∈ M.E ↔ f x ∈ N.E) {I : Set α} (hI : InjOn f I) :
    N.Indep (f '' I) ↔ M.Indep I := by
  have hE' : f '' I ⊆ N.E ↔ I ⊆ M.E := by
    rw [image_subset_iff]
    exact forall₂_congr fun x _ => (hE x).symm
  by_cases h : I ⊆ M.E
  swap
  · exact iff_of_false (fun h' => h (hE'.1 h'.subset_ground)) fun h' => h h'.subset_ground
  rw [indep_iff_forall_notMem_closure_sdiff h, indep_iff_forall_notMem_closure_sdiff (hE'.2 h),
    forall_mem_image]
  refine forall₂_congr fun x hx => not_congr ?_
  rw [hf, ← image_singleton, hI.image_sdiff_subset (singleton_subset_iff.2 hx)]

/-- The image of a circuit on which the map is injective is a circuit. -/
theorem isCircuit_image {f : α → β} (hf : ∀ X x, x ∈ M.closure X ↔ f x ∈ N.closure (f '' X))
    (hE : ∀ x, x ∈ M.E ↔ f x ∈ N.E) {C : Set α} (hC : M.IsCircuit C) (hI : InjOn f C) :
    N.IsCircuit (f '' C) := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, forall_mem_image]
  refine ⟨⟨fun h => hC.not_indep ((indep_image_iff hf hE hI).1 h), ?_⟩, fun x hx => ?_⟩
  · rw [image_subset_iff]
    exact fun x hx => (hE x).1 (hC.subset_ground hx)
  · rw [← image_singleton, ← hI.image_sdiff_subset (singleton_subset_iff.2 hx),
      indep_image_iff hf hE (hI.mono sdiff_subset)]
    exact hC.sdiff_singleton_indep hx

/-- **The homomorphism of the algebras** for a map of elements that is compatible with the closure
operators. -/
def elementMap (f : α → β) (hf : ∀ X x, x ∈ M.closure X ↔ f x ∈ N.closure (f '' X))
    (hE : ∀ x, x ∈ M.E ↔ f x ∈ N.E) : ElementAlgebra M R →ₐ[R] ElementAlgebra N R :=
  lift ((toElementAlgebra N R).comp (exteriorMapDomain R f)) (fun L hL hC => by
    rw [AlgHom.comp_apply, exteriorMapDomain_exteriorBoundary, exteriorMapDomain_wedgeList]
    by_cases h : (L.map f).Nodup
    · refine toElementAlgebra_exteriorBoundary h ?_
      have h1 : {y | y ∈ L.map f} = f '' {x | x ∈ L} := by
        ext y
        simp
      rw [h1]
      exact isCircuit_image hf hE hC fun x hx y hy hxy => List.inj_on_of_nodup_map h hx hy hxy
    · rw [wedgeList_eq_zero R h, map_zero, map_zero]) fun x hx => by
    have h1 : exteriorMapDomain R f (ExteriorAlgebra.ι R (Finsupp.single x 1)) =
        ExteriorAlgebra.ι R (Finsupp.single (f x) 1) := by
      rw [exteriorMapDomain, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
    rw [AlgHom.comp_apply, h1]
    exact gen_eq_zero (mt (hE x).2 hx)

@[simp] theorem elementMap_mono {f : α → β}
    (hf : ∀ X x, x ∈ M.closure X ↔ f x ∈ N.closure (f '' X)) (hE : ∀ x, x ∈ M.E ↔ f x ∈ N.E)
    (L : List α) : elementMap R f hf hE (mono M R L) = mono N R (L.map f) := by
  change toElementAlgebra N R (exteriorMapDomain R f (wedgeList R L)) = _
  rw [exteriorMapDomain_wedgeList]
  rfl

@[simp] theorem elementMap_gen {f : α → β}
    (hf : ∀ X x, x ∈ M.closure X ↔ f x ∈ N.closure (f '' X)) (hE : ∀ x, x ∈ M.E ↔ f x ∈ N.E)
    (x : α) : elementMap R f hf hE (gen M R x) = gen N R (f x) := by
  have h := elementMap_mono R hf hE [x]
  rwa [List.map_singleton, mono_cons, mono_cons, mono_nil, mono_nil, mul_one, mul_one] at h

/-- The generators of parallel elements are equal. -/
theorem gen_eq_of_closure_eq' [M.Loopless] (hM : M.E = univ) {x y : α}
    (h : M.closure {x} = M.closure {y}) : gen M R x = gen M R y :=
  gen_eq_of_closure_eq (M.isNonloop_of_loopless (hM ▸ mem_univ x)) h

/-- **The isomorphism of the algebras for two maps that are inverse up to parallel elements.** -/
def elementEquiv [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ) (f : α → β)
    (g : β → α) (hf : ∀ X x, x ∈ M.closure X ↔ f x ∈ N.closure (f '' X))
    (hg : ∀ X x, x ∈ N.closure X ↔ g x ∈ M.closure (g '' X))
    (hgf : ∀ x, M.closure {g (f x)} = M.closure {x})
    (hfg : ∀ y, N.closure {f (g y)} = N.closure {y}) :
    ElementAlgebra M R ≃ₐ[R] ElementAlgebra N R :=
  AlgEquiv.ofAlgHom (elementMap R f hf fun x => by simp [hM, hN])
    (elementMap R g hg fun x => by simp [hM, hN])
    (elementAlgebra_hom_ext fun y => by
      rw [AlgHom.comp_apply, elementMap_gen, elementMap_gen, AlgHom.id_apply,
        gen_eq_of_closure_eq' R hN (hfg y)])
    (elementAlgebra_hom_ext fun x => by
      rw [AlgHom.comp_apply, elementMap_gen, elementMap_gen, AlgHom.id_apply,
        gen_eq_of_closure_eq' R hM (hgf x)])

@[simp] theorem elementEquiv_gen [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ)
    {f : α → β} {g : β → α} (hf : ∀ X x, x ∈ M.closure X ↔ f x ∈ N.closure (f '' X))
    (hg : ∀ X x, x ∈ N.closure X ↔ g x ∈ M.closure (g '' X))
    (hgf : ∀ x, M.closure {g (f x)} = M.closure {x})
    (hfg : ∀ y, N.closure {f (g y)} = N.closure {y}) (x : α) :
    elementEquiv R hM hN f g hf hg hgf hfg (gen M R x) = gen N R (f x) :=
  elementMap_gen R hf (fun x => by simp [hM, hN]) x

/-! ### Isomorphisms of the lattices of flats -/

/-- The flat that is generated by an element. -/
def pointFlat (M : Matroid α) (x : α) : {F : Set α // M.IsFlat F} :=
  ⟨M.closure {x}, M.isFlat_closure _⟩

theorem pointFlat_le_iff (hM : M.E = univ) {x : α} {F : {F : Set α // M.IsFlat F}} :
    pointFlat M x ≤ F ↔ x ∈ F.1 := by
  constructor
  · exact fun h => h (M.mem_closure_of_mem (mem_singleton x) (hM ▸ subset_univ _))
  · intro h
    exact (M.closure_subset_closure (singleton_subset_iff.2 h)).trans F.2.closure.subset

theorem closureFlat_le_iff (hM : M.E = univ) {X : Set α} {F : {F : Set α // M.IsFlat F}} :
    ⟨M.closure X, M.isFlat_closure X⟩ ≤ F ↔ ∀ x ∈ X, pointFlat M x ≤ F := by
  constructor
  · exact fun h x hx => (pointFlat_le_iff hM).2
      (h (M.mem_closure_of_mem hx (hM ▸ subset_univ _)))
  · intro h
    exact (M.closure_subset_closure fun x hx => (pointFlat_le_iff hM).1 (h x hx)).trans
      F.2.closure.subset

/-- An isomorphism of the lattices of flats maps the flats of elements to flats of elements. -/
theorem exists_pointFlat_eq [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ)
    (e : {F : Set α // M.IsFlat F} ≃o {F : Set β // N.IsFlat F}) (x : α) :
    ∃ y, e (pointFlat M x) = pointFlat N y := by
  have h0 : M.IsFlat ∅ := by
    rw [← M.loops_eq_empty]
    exact M.isFlat_closure ∅
  have h0' : N.IsFlat ∅ := by
    rw [← N.loops_eq_empty]
    exact N.isFlat_closure ∅
  -- the flat of `x` contains an element after the isomorphism
  obtain ⟨y, hy⟩ : (e (pointFlat M x)).1.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 : e (pointFlat M x) ≤ e ⟨∅, h0⟩ := by
      change (e (pointFlat M x)).1 ⊆ _
      rw [h]
      exact empty_subset _
    exact (pointFlat_le_iff hM).1 (e.le_iff_le.1 h1)
  refine ⟨y, le_antisymm ?_ ((pointFlat_le_iff hN).2 hy)⟩
  obtain ⟨z, hz⟩ : (e.symm (pointFlat N y)).1.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 : e.symm (pointFlat N y) ≤ e.symm ⟨∅, h0'⟩ := by
      change (e.symm (pointFlat N y)).1 ⊆ _
      rw [h]
      exact empty_subset _
    exact (pointFlat_le_iff hN).1 (e.symm.le_iff_le.1 h1)
  have h2 : z ∈ M.closure {x} := by
    have h3 : e.symm (pointFlat N y) ≤ pointFlat M x := by
      rw [OrderIso.symm_apply_le]
      exact (pointFlat_le_iff hN).2 hy
    exact h3 hz
  have h4 : pointFlat M z = pointFlat M x :=
    Subtype.ext ((M.isNonloop_of_loopless (hM ▸ mem_univ z)).closure_eq_of_mem_closure h2)
  rw [← h4, ← OrderIso.le_symm_apply]
  exact (pointFlat_le_iff hM).2 hz

/-- A map of elements that describes an isomorphism of the lattices of flats is compatible with the
closure operators. -/
theorem mem_closure_iff_of_pointFlat_eq (hM : M.E = univ) (hN : N.E = univ)
    (e : {F : Set α // M.IsFlat F} ≃o {F : Set β // N.IsFlat F}) {f : α → β}
    (h : ∀ x, e (pointFlat M x) = pointFlat N (f x)) (X : Set α) (x : α) :
    x ∈ M.closure X ↔ f x ∈ N.closure (f '' X) := by
  have key : e ⟨M.closure X, M.isFlat_closure X⟩ = ⟨N.closure (f '' X), N.isFlat_closure _⟩ := by
    refine le_antisymm ?_ ?_
    · rw [← OrderIso.le_symm_apply, closureFlat_le_iff hM]
      intro y hy
      rw [OrderIso.le_symm_apply, h]
      exact (closureFlat_le_iff hN).1 le_rfl _ (mem_image_of_mem f hy)
    · rw [closureFlat_le_iff hN, forall_mem_image]
      intro y hy
      rw [← h, e.le_iff_le]
      exact (closureFlat_le_iff hM).1 le_rfl y hy
  rw [← pointFlat_le_iff (F := ⟨M.closure X, M.isFlat_closure X⟩) hM, ← e.le_iff_le, key, h,
    pointFlat_le_iff hN]

theorem closure_eq_of_pointFlat_eq {x y : α} (h : pointFlat M x = pointFlat M y) :
    M.closure {x} = M.closure {y} := congrArg Subtype.val h

/-- A map of elements that describes an isomorphism of the lattices of flats. -/
def pointMap [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ)
    (e : {F : Set α // M.IsFlat F} ≃o {F : Set β // N.IsFlat F}) (x : α) : β :=
  (exists_pointFlat_eq hM hN e x).choose

theorem apply_pointFlat [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ)
    (e : {F : Set α // M.IsFlat F} ≃o {F : Set β // N.IsFlat F}) (x : α) :
    e (pointFlat M x) = pointFlat N (pointMap hM hN e x) :=
  (exists_pointFlat_eq hM hN e x).choose_spec

/-- **An isomorphism of the lattices of flats gives an isomorphism of the algebras.** -/
def flatsElementEquiv [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ)
    (e : {F : Set α // M.IsFlat F} ≃o {F : Set β // N.IsFlat F}) :
    ElementAlgebra M R ≃ₐ[R] ElementAlgebra N R :=
  elementEquiv R hM hN (pointMap hM hN e) (pointMap hN hM e.symm)
    (mem_closure_iff_of_pointFlat_eq hM hN e (apply_pointFlat hM hN e))
    (mem_closure_iff_of_pointFlat_eq hN hM e.symm (apply_pointFlat hN hM e.symm))
    (fun x => closure_eq_of_pointFlat_eq (by
      rw [← apply_pointFlat hN hM, ← apply_pointFlat hM hN, e.symm_apply_apply]))
    fun y => closure_eq_of_pointFlat_eq (by
      rw [← apply_pointFlat hM hN, ← apply_pointFlat hN hM, e.apply_symm_apply])

/-- The isomorphism on the generators. -/
theorem flatsElementEquiv_gen [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ)
    (e : {F : Set α // M.IsFlat F} ≃o {F : Set β // N.IsFlat F}) {x : α} {y : β}
    (h : e (pointFlat M x) = pointFlat N y) :
    flatsElementEquiv R hM hN e (gen M R x) = gen N R y := by
  rw [flatsElementEquiv, elementEquiv_gen]
  exact gen_eq_of_closure_eq' R hN
    (closure_eq_of_pointFlat_eq ((apply_pointFlat hM hN e x).symm.trans h))

/-- **An isomorphism of the lattices of flats of two matroids without loops gives an isomorphism of
the Orlik–Solomon algebras.** -/
def flatsEquiv [M.Loopless] [N.Loopless] (hM : M.E = univ) (hN : N.E = univ)
    (e : {F : Set α // M.IsFlat F} ≃o {F : Set β // N.IsFlat F}) :
    OrlikSolomonAlgebra M R ≃ₐ[R] OrlikSolomonAlgebra N R :=
  elementAlgebraEquiv.symm.trans ((flatsElementEquiv R hM hN e).trans elementAlgebraEquiv)

end Matroid

/-! ### Arrangements of hyperplanes -/

section Hyperplanes

variable {ι ι' V V' : Type} [Finite ι] [Finite ι']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [Module ℂ V']
  [IsScalarTower ℝ ℂ V'] [FiniteDimensional ℂ V'] {H : ι → Submodule ℂ V}
  {H' : ι' → Submodule ℂ V'} (R : Type) [CommRing R]

omit [Finite ι] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] in
theorem hyperplaneForm_ne_zero (hH : ∀ i, IsCoatom (H i)) (i : ι) : hyperplaneForm hH i ≠ 0 :=
  fun h => (hH i).1 (by rw [← ker_hyperplaneForm hH i, h, LinearMap.ker_zero])

/-- The complement of a family of hyperplanes and the complement of the kernels of the linear forms
are the same space. -/
def complementHomeomorph (hH : ∀ i, IsCoatom (H i)) : arrangementComplement H ≃ₜ
    arrangementComplement fun i => LinearMap.ker (hyperplaneForm hH i) :=
  Homeomorph.setCongr (by rw [funext (ker_hyperplaneForm hH)])

/-- **The cohomology ring of the complement of a finite family of complex hyperplanes** is the
Orlik–Solomon algebra of the matroid of the family. -/
def hyperplaneRingEquiv (hH : ∀ i, IsCoatom (H i)) :
    OrlikSolomonAlgebra (hyperplaneMatroid hH) R ≃ₐ[R]
      CohomologyRing R (TopCat.of (arrangementComplement H)) :=
  (complementRingEquiv R (hyperplaneForm_ne_zero hH)).trans
    (AlgEquiv.ofBijective (ringPull R (complementHomeomorph hH).toHomotopyEquiv.toFun)
      (bijective_ringPull R (complementHomeomorph hH).toHomotopyEquiv))

/-- The class of a hyperplane in the cohomology ring of the complement. By
`hyperplaneClassOf_eq` it is the class of every linear form that defines the hyperplane. -/
def hyperplaneClassOf (hH : ∀ i, IsCoatom (H i)) (i : ι) :
    CohomologyRing R (TopCat.of (arrangementComplement H)) :=
  ringPull R (complementHomeomorph hH).toHomotopyEquiv.toFun
    (hyperplaneClass (hyperplaneForm hH) R i)

omit [Finite ι] in
/-- **The class of a hyperplane is the class of every linear form that defines it.** -/
theorem hyperplaneClassOf_eq (hH : ∀ i, IsCoatom (H i)) {i : ι} (g : C(arrangementComplement H,
    PuncturedPlane)) {f : V →ₗ[ℂ] ℂ} (hf : LinearMap.ker f = H i) (hg : ∀ x, (g x : ℂ) = f x) :
    hyperplaneClassOf R hH i = logClass R g := by
  refine (logClass_comp _ _).symm.trans ?_
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • hyperplaneForm hH i = f := by
    have h := mem_span_of_iInf_ker_le_ker (ι := Unit) (L := fun _ => hyperplaneForm hH i) (K := f)
      (by rw [iInf_const, ker_hyperplaneForm, hf])
    rwa [range_const, Submodule.mem_span_singleton] at h
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (hH i).1 (by rw [← hf, ← hc, zero_smul, LinearMap.ker_zero])
  refine logClass_eq_of_eq_mul hc0 fun x => ?_
  rw [hg, ← hc]
  rfl

/-- The generator of a hyperplane is mapped to the class of the hyperplane. -/
theorem hyperplaneRingEquiv_generator (hH : ∀ i, IsCoatom (H i)) (i : ι)
    (hi : (hyperplaneMatroid hH).IsNonloop i) :
    hyperplaneRingEquiv R hH (Ideal.Quotient.mk _ (ExteriorAlgebra.ι R (Finsupp.single
      (RankOneFlat.ofNonloop ⟨i, hi⟩) 1))) = hyperplaneClassOf R hH i := by
  refine congrArg (ringPull R (complementHomeomorph hH).toHomotopyEquiv.toFun) ?_
  exact complementRingEquiv_generator R (hyperplaneForm_ne_zero hH) i hi

/-- **The cohomology ring of the complement is determined by the intersection lattice**: an
isomorphism of the intersection lattices of two finite families of complex hyperplanes gives an
isomorphism of the cohomology rings of the complements, for every commutative ring. -/
def intersectionLatticeRingEquiv (hH : ∀ i, IsCoatom (H i)) (hH' : ∀ i, IsCoatom (H' i))
    (e : IntersectionLattice H ≃o IntersectionLattice H') :
    CohomologyRing R (TopCat.of (arrangementComplement H)) ≃ₐ[R]
      CohomologyRing R (TopCat.of (arrangementComplement H')) :=
  have : (hyperplaneMatroid hH).Loopless := loopless_linearMatroid (hyperplaneForm_ne_zero hH)
  have : (hyperplaneMatroid hH').Loopless := loopless_linearMatroid (hyperplaneForm_ne_zero hH')
  (hyperplaneRingEquiv R hH).symm.trans ((flatsEquiv (M := hyperplaneMatroid hH)
    (N := hyperplaneMatroid hH') R rfl rfl ((flatsOrderIsoIntersectionLattice hH).trans
      (e.trans (flatsOrderIsoIntersectionLattice hH').symm))).trans (hyperplaneRingEquiv R hH'))

end Hyperplanes

end TopComb.OrlikSolomon
