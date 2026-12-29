module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.RepresentationTheory.Character
public import TopComb.AcyclicCat.HallTheorem
public import TopComb.AcyclicCat.QuotientSubdivision
public import TopComb.SpectralSequence.NerveCells
public import TopComb.Trisp.ChainOrbits
public import TopComb.Trisp.EulerCharacteristic
public import TopComb.Trisp.FixedSimplices

/-!
# Homology and Euler characteristic of the quotient of a simplicial set

Let a finite group `G` act on a simplicial set `X`, and let `X/G` be the quotient, whose simplices
are the orbits of the simplices of `X`.

* `TopComb.quotientHomologyEquiv`: if the order of `G` is invertible in the commutative ring `k`,
  then the projection induces an isomorphism from the `G`-invariant part of the homology of `X`,
  with coefficients in a `k`-module, to the homology of `X/G`. The inverse is given by the transfer
  `TopComb.quotientTransfer`, which sends an orbit to the sum of the simplices `g x` over `g ∈ G`.
* `TopComb.finrank_homology_orbitSSet`: over a field the dimension of the homology of `X/G` is the
  multiplicity of the trivial character in the character of `G` on the homology of `X`.
* `TopComb.card_mul_trispEulerChar_orbitSSet`: if `X` has finitely many nondegenerate simplices,
  then `|G| χ(X/G) = ∑ χ(X^g)`, where `X^g` consists of the simplices fixed by `g`.

These statements for spaces are due to P. E. Conner, *Concerning the action of a finite group*,
Proc. Nat. Acad. Sci. U.S.A. 42 (1956), 349–351.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Simplicial SSet

universe u v w w'

namespace TopComb

/-! ### The transfer -/

section Transfer

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C]
  {G : Type w'} [Group G] [Fintype G] {X : SSet.{u}} (ρ : G →* End X) (A : C)

/-- The sum of the simplices `g x` over all group elements `g`, as a map to the chains. -/
def orbitSum {n : ℕ} (x : X _⦋n⦌) : A ⟶ (X.chainComplex A).X n :=
  ∑ g : G, X.ιChainComplex ((ρ g).asHom.app _ x)

/-- The sum over an orbit does not depend on the representative. -/
theorem orbitSum_act {n : ℕ} (g : G) (x : X _⦋n⦌) :
    orbitSum ρ A ((ρ g).asHom.app _ x) = orbitSum ρ A x := by
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  rw [Equiv.coe_mulRight, map_mul]
  rfl

/-- The transfer on the chains of degree `n`. -/
def quotientTransferX (n : ℕ) :
    ((orbitSSet ρ).chainComplex A).X n ⟶ (X.chainComplex A).X n :=
  Cofan.IsColimit.desc ((orbitSSet ρ).isColimitChainComplexXCofan A n)
    (Quotient.lift (orbitSum ρ A (n := n)) (by
      rintro x y ⟨g, rfl⟩
      exact orbitSum_act ρ A g y))

theorem ι_quotientTransferX {n : ℕ} (x : X _⦋n⦌) :
    (orbitSSet ρ).ιChainComplex ((orbitsπ ρ).app _ x) ≫ quotientTransferX ρ A n =
      orbitSum ρ A x :=
  Cofan.IsColimit.fac ((orbitSSet ρ).isColimitChainComplexXCofan A n) _ _

omit [Fintype G] in
/-- Maps on the chains of the quotient are determined by their values on the orbits. -/
theorem orbitSSet_chain_hom_ext {n : ℕ} {T : C}
    {f g : ((orbitSSet ρ).chainComplex A).X n ⟶ T}
    (h : ∀ x : X _⦋n⦌, (orbitSSet ρ).ιChainComplex ((orbitsπ ρ).app _ x) ≫ f =
      (orbitSSet ρ).ιChainComplex ((orbitsπ ρ).app _ x) ≫ g) : f = g := by
  refine chainComplex_hom_ext fun z => ?_
  obtain ⟨x, rfl⟩ := orbitsπ_surjective ρ _ z
  exact h x

/-- **The transfer**: the chain map from the quotient that sends an orbit to the sum of the
simplices `g x` over all group elements `g`. -/
def quotientTransfer : (orbitSSet ρ).chainComplex A ⟶ X.chainComplex A where
  f := quotientTransferX ρ A
  comm' i n hin := by
    obtain rfl : n + 1 = i := hin
    refine orbitSSet_chain_hom_ext ρ A fun x => ?_
    have h (i : Fin (n + 2)) : (orbitSSet ρ).δ i ((orbitsπ ρ).app _ x) =
        (orbitsπ ρ).app _ (X.δ i x) := rfl
    have h' (g : G) (i : Fin (n + 2)) : X.δ i ((ρ g).asHom.app _ x) =
        (ρ g).asHom.app _ (X.δ i x) :=
      (NatTrans.naturality_apply (ρ g).asHom (SimplexCategory.δ i).op x).symm
    rw [← Category.assoc, ι_quotientTransferX, orbitSum, Preadditive.sum_comp, ← Category.assoc,
      ιChainComplex_d, Preadditive.sum_comp]
    simp only [ιChainComplex_d, h, h', Preadditive.zsmul_comp, ι_quotientTransferX, orbitSum,
      Finset.smul_sum]
    exact Finset.sum_comm

/-- The transfer on an orbit. -/
@[reassoc]
theorem ι_quotientTransfer_f {n : ℕ} (x : X _⦋n⦌) :
    (orbitSSet ρ).ιChainComplex ((orbitsπ ρ).app _ x) ≫ (quotientTransfer ρ A).f n =
      ∑ g : G, X.ιChainComplex ((ρ g).asHom.app _ x) :=
  ι_quotientTransferX ρ A x

/-- The projection after the transfer is the multiplication with the order of the group. -/
theorem quotientTransfer_comp_orbitsπ :
    quotientTransfer ρ A ≫ chainComplexMap (orbitsπ ρ) A = Fintype.card G • 𝟙 _ := by
  ext1 n
  refine orbitSSet_chain_hom_ext ρ A fun x => ?_
  have h (g : G) : (orbitsπ ρ).app _ ((ρ g).asHom.app _ x) = (orbitsπ ρ).app _ x :=
    (orbitsπ_eq_iff ρ).2 ⟨g, rfl⟩
  rw [HomologicalComplex.comp_f, ← Category.assoc, ι_quotientTransfer_f, Preadditive.sum_comp]
  simp only [ι_chainComplexMap_f, h, Finset.sum_const, Finset.card_univ]
  rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f, Preadditive.comp_nsmul,
    Category.comp_id]

/-- The transfer after the projection is the sum of the maps given by the group elements. -/
theorem orbitsπ_comp_quotientTransfer :
    chainComplexMap (orbitsπ ρ) A ≫ quotientTransfer ρ A =
      ∑ g : G, chainComplexMap (ρ g).asHom A := by
  ext1 n
  refine chainComplex_hom_ext fun x => ?_
  have h : (∑ g : G, chainComplexMap (ρ g).asHom A).f n =
      ∑ g : G, (chainComplexMap (ρ g).asHom A).f n :=
    (HomologicalComplex.eval C (ComplexShape.down ℕ) n).map_sum _ _
  rw [HomologicalComplex.comp_f, ι_chainComplexMap_f_assoc, ι_quotientTransfer_f, h,
    Preadditive.comp_sum]
  simp only [ι_chainComplexMap_f]

/-- The image of the transfer is invariant. -/
theorem quotientTransfer_comp_act (g : G) :
    quotientTransfer ρ A ≫ chainComplexMap (ρ g).asHom A = quotientTransfer ρ A := by
  ext1 n
  refine orbitSSet_chain_hom_ext ρ A fun x => ?_
  rw [HomologicalComplex.comp_f, ← Category.assoc, ι_quotientTransfer_f, Preadditive.sum_comp]
  simp only [ι_chainComplexMap_f]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  rw [Equiv.coe_mulLeft, map_mul]
  rfl

end Transfer

/-! ### The homology of the quotient -/

section Homology

variable {k : Type v} [CommRing k] {G : Type w} [Group G] {X : SSet.{u}} (ρ : G →* End X)
  (A : ModuleCat.{max u v} k) (n : ℕ)

/-- The representation of `G` on the homology of `X` with coefficients in `A`: the element `g` acts
by the map induced by the action of `g` on `X`. -/
def ssetHomologyRep : Representation k G (X.homology A n : ModuleCat.{max u v} k) :=
  (ModuleCat.endRingEquiv (X.homology A n : ModuleCat.{max u v} k)).toMonoidHom.comp
    (((SSet.homologyFunctor A n).mapEnd X).comp ρ)

theorem homologyRep_apply (g : G) (x : (X.homology A n : ModuleCat.{max u v} k)) :
    ssetHomologyRep ρ A n g x = (SSet.homologyMap (ρ g).asHom A n).hom x := rfl

/-- The projection induces a map from the invariant part of the homology of `X` to the homology of
the quotient. -/
def invariantsToQuotient :
    (ssetHomologyRep ρ A n).invariants →ₗ[k] ((orbitSSet ρ).homology A n : ModuleCat.{max u v} k) :=
  (SSet.homologyMap (orbitsπ ρ) A n).hom ∘ₗ (ssetHomologyRep ρ A n).invariants.subtype

/-- **The homology of the quotient.** If the order of the finite group `G` is invertible in `k`,
then the projection maps the invariant part of the homology of `X` bijectively to the homology of
`X/G`. -/
theorem bijective_invariantsToQuotient [Finite G] (hG : IsUnit (Nat.card G : k)) :
    Function.Bijective (invariantsToQuotient ρ A n) := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  let t := HomologicalComplex.homologyMap (quotientTransfer ρ A) n
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{max u v} k) (ComplexShape.down ℕ) n
  have h1 : t ≫ SSet.homologyMap (orbitsπ ρ) A n = Fintype.card G • 𝟙 _ := by
    have h := congrArg F.map (quotientTransfer_comp_orbitsπ ρ A)
    rwa [F.map_comp, F.map_nsmul, F.map_id] at h
  have h2 : SSet.homologyMap (orbitsπ ρ) A n ≫ t = ∑ g : G, SSet.homologyMap (ρ g).asHom A n := by
    have h := congrArg F.map (orbitsπ_comp_quotientTransfer ρ A)
    rwa [F.map_comp, F.map_sum] at h
  have h3 (g : G) : t ≫ SSet.homologyMap (ρ g).asHom A n = t := by
    have h := congrArg F.map (quotientTransfer_comp_act ρ A g)
    rwa [F.map_comp] at h
  have h1' (y : ((orbitSSet ρ).homology A n : ModuleCat.{max u v} k)) :
      (SSet.homologyMap (orbitsπ ρ) A n).hom (t.hom y) = (Fintype.card G : k) • y := by
    have h := congrArg (fun f => f.hom y) h1
    rw [Nat.cast_smul_eq_nsmul]
    simpa using h
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h
    have h : (SSet.homologyMap (orbitsπ ρ) A n).hom x = 0 := h
    have h4 : (Fintype.card G : k) • x = 0 := by
      have h5 := congrArg (fun f => f.hom x) h2
      have h6 (g : G) : (SSet.homologyMap (ρ g).asHom A n).hom x = x := hx g
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, h, map_zero, ModuleCat.hom_sum,
        LinearMap.sum_apply, h6, Finset.sum_const, Finset.card_univ] at h5
      rw [Nat.cast_smul_eq_nsmul]
      exact h5.symm
    exact Subtype.ext ((hG.smul_eq_zero).1 h4)
  · intro y
    refine ⟨⟨t.hom (hG.unit⁻¹ • y), fun g => ?_⟩, ?_⟩
    · exact congrArg (fun f => f.hom (hG.unit⁻¹ • y)) (h3 g)
    · refine (h1' _).trans ?_
      rw [Units.smul_def, smul_smul, IsUnit.mul_val_inv, one_smul]

/-- **The homology of the quotient** is the invariant part of the homology, if the order of the
finite group is invertible in the ring of the coefficients. -/
def quotientHomologyEquiv [Finite G] (hG : IsUnit (Nat.card G : k)) :
    (ssetHomologyRep ρ A n).invariants ≃ₗ[k]
      ((orbitSSet ρ).homology A n : ModuleCat.{max u v} k) :=
  LinearEquiv.ofBijective _ (bijective_invariantsToQuotient ρ A n hG)

theorem quotientHomologyEquiv_apply [Finite G] (hG : IsUnit (Nat.card G : k))
    (x : (ssetHomologyRep ρ A n).invariants) :
    quotientHomologyEquiv ρ A n hG x = (SSet.homologyMap (orbitsπ ρ) A n).hom x := rfl

end Homology

section Character

section

variable {k : Type v} [Field k] (X : SSet.{u}) (A : ModuleCat.{max u v} k) (n : ℕ)

/-- The homology of a simplicial set with finitely many nondegenerate simplices, with coefficients
in a finite-dimensional vector space, is finite-dimensional. -/
instance finite_homology [X.Finite] [Module.Finite k A] :
    Module.Finite k (X.homology A n : ModuleCat.{max u v} k) := by
  classical
  let K : ChainComplex (ModuleCat.{max u v} k) ℕ := X.chainComplex A
  have hX : Module.Finite k (K.X n) := by
    have := Fintype.ofFinite (X _⦋n⦌)
    let f : (X _⦋n⦌ → A) →ₗ[k] K.X n :=
      ∑ x, (X.ιChainComplex (R := A) x).hom ∘ₗ LinearMap.proj x
    refine Module.Finite.of_surjective f (LinearMap.range_eq_top.1 ?_)
    have h : ModuleCat.ofHom (LinearMap.range f).mkQ = 0 := by
      refine chainComplex_hom_ext fun x => ?_
      ext a
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single x a, ?_⟩
      have h (y : X _⦋n⦌) : (if y = x then a else 0 : A) = (Pi.single x a : X _⦋n⦌ → A) y := by
        rw [Pi.single_apply]
      rw [LinearMap.sum_apply, Finset.sum_eq_single x]
      · rw [LinearMap.comp_apply, LinearMap.proj_apply, ← h, ite_eq_left rfl]
        rfl
      · intro y _ hy
        rw [LinearMap.comp_apply, LinearMap.proj_apply, ← h, ite_eq_right hy, map_zero]
      · exact fun h => (h (Finset.mem_univ x)).elim
    rw [← Submodule.ker_mkQ (LinearMap.range f), LinearMap.ker_eq_top]
    exact congrArg ModuleCat.Hom.hom h
  have hZ : Module.Finite k (K.cycles n) :=
    Module.Finite.of_injective (K.iCycles n).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (K.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

end

variable {k : Type v} [Field k] {G : Type w} [Group G] {X : SSet.{u}} (ρ : G →* End X)
  (A : ModuleCat.{max u v} k) (n : ℕ)

/-- **Betti numbers of the quotient**: over a field in which the order of the finite group `G` is
invertible, the dimension of the homology of `X/G` is the multiplicity `|G|⁻¹ ∑ χ(g)` of the trivial
character in the character `χ` of `G` on the homology of `X`. -/
theorem finrank_homology_orbitSSet [Fintype G] (hG : (Nat.card G : k) ≠ 0)
    [Module.Finite k (X.homology A n : ModuleCat.{max u v} k)] :
    (Module.finrank k ((orbitSSet ρ).homology A n : ModuleCat.{max u v} k) : k) =
      (Nat.card G : k)⁻¹ * ∑ g : G, (ssetHomologyRep ρ A n).character g := by
  have := invertibleOfNonzero hG
  rw [Representation.card_inv_mul_sum_char_eq_finrank,
    (quotientHomologyEquiv ρ A n hG.isUnit).finrank_eq]

end Character

/-! ### The Euler characteristic of the quotient -/

section Euler

variable {G : Type w} [Group G] {X : SSet.{u}} (ρ : G →* End X)

/-- Two nondegenerate simplices have the same orbit if and only if a group element maps one to the
other. -/
theorem simplexOrbit_eq_iff {x y : X.N} :
    simplexOrbit ρ x = simplexOrbit ρ y ↔ ∃ g, AcyclicCat.simplexPosetAction ρ g y = x := by
  constructor
  · intro h
    obtain ⟨m, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
    obtain ⟨n, ⟨y, hy⟩, rfl⟩ := y.mk_surjective
    obtain rfl : m = n := congrArg (fun z : (orbitSSet ρ).N => z.dim) h
    obtain ⟨g, hg⟩ := (orbitsπ_eq_iff ρ).1 (AcyclicCat.N_mk_injective _ _ h)
    exact ⟨g, AcyclicCat.N_mk_congr hg _⟩
  · rintro ⟨g, rfl⟩
    exact AcyclicCat.N_mk_congr ((orbitsπ_eq_iff ρ).2 ⟨g, rfl⟩) _

theorem simplexOrbit_surjective : Function.Surjective (simplexOrbit ρ) := by
  intro z
  obtain ⟨n, ⟨z, hz⟩, rfl⟩ := z.mk_surjective
  obtain ⟨x, rfl⟩ := orbitsπ_surjective ρ _ z
  exact ⟨N.mk x ((orbitsπ_mem_nonDegenerate_iff ρ x).1 hz), rfl⟩

/-- The Euler characteristic of the subcomplex of the fixed simplices is the sum over the
nondegenerate simplices that are fixed. -/
theorem trispEulerChar_fixedSubcomplex (T : X ⟶ X) : trispEulerChar (fixedSubcomplex T : SSet) =
    ∑ᶠ x : {x : X.N // T.app _ x.simplex = x.simplex}, (-1 : ℤ) ^ x.1.dim := by
  let e : (fixedSubcomplex T : SSet).N → {x : X.N // T.app _ x.simplex = x.simplex} := fun x =>
    ⟨N.mk ((fixedSubcomplex T).ι.app _ x.simplex)
      ((nonDegenerate_iff_of_mono _ _).2 x.nonDegenerate), x.simplex.2⟩
  refine finsum_eq_of_bijective e ⟨fun x y h => ?_, ?_⟩ fun _ => rfl
  · obtain ⟨m, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
    obtain ⟨n, ⟨y, hy⟩, rfl⟩ := y.mk_surjective
    have h := congrArg Subtype.val h
    obtain rfl : m = n := congrArg (fun z : X.N => z.dim) h
    exact AcyclicCat.N_mk_congr (Subtype.ext (AcyclicCat.N_mk_injective _ _ h)) _
  · rintro ⟨x, hx⟩
    obtain ⟨n, ⟨x, hx'⟩, rfl⟩ := x.mk_surjective
    let y : (fixedSubcomplex T : SSet) _⦋n⦌ := ⟨x, hx⟩
    exact ⟨N.mk y ((nonDegenerate_iff_of_mono (fixedSubcomplex T).ι y).1 hx'), rfl⟩

/-- **The Euler characteristic of the quotient.** For the action of a finite group `G` on a
simplicial set `X` with finitely many nondegenerate simplices, `|G| χ(X/G) = ∑ χ(X^g)`, where `X^g`
is the subcomplex of the simplices fixed by `g`. -/
theorem card_mul_trispEulerChar_orbitSSet [Fintype G] [X.Finite] :
    (Nat.card G : ℤ) * trispEulerChar (orbitSSet ρ) =
      ∑ g : G, trispEulerChar (fixedSubcomplex (ρ g).asHom : SSet) := by
  classical
  have := Fintype.ofFinite X.N
  have hfin : Finite (orbitSSet ρ).N := Finite.of_surjective _ (simplexOrbit_surjective ρ)
  have := Fintype.ofFinite (orbitSSet ρ).N
  let _ : MulAction G X.N :=
    { smul g x := AcyclicCat.simplexPosetAction ρ g x
      one_smul x := by change AcyclicCat.simplexPosetAction ρ 1 x = x; simp
      mul_smul g h x := by
        change AcyclicCat.simplexPosetAction ρ (g * h) x = _
        rw [map_mul]
        rfl }
  have hsmul (g : G) (x : X.N) : g • x = AcyclicCat.simplexPosetAction ρ g x := rfl
  have hfix (g : G) (x : X.N) : (ρ g).asHom.app _ x.simplex = x.simplex ↔ g • x = x := by
    obtain ⟨n, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
    exact ⟨fun h => AcyclicCat.N_mk_congr h _, fun h => AcyclicCat.N_mk_injective _ _ h⟩
  have h1 (g : G) : trispEulerChar (fixedSubcomplex (ρ g).asHom : SSet) =
      ∑ x : X.N, if g • x = x then (-1 : ℤ) ^ x.dim else 0 := by
    rw [trispEulerChar_fixedSubcomplex, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine (Finset.sum_subtype _ (fun x => ?_) fun x : X.N => (-1 : ℤ) ^ x.dim).symm
    rw [Finset.mem_filter_univ, hfix]
  have h2 (z : (orbitSSet ρ).N) : ∑ x : X.N with simplexOrbit ρ x = z,
      ∑ g : G, (if g • x = x then (-1 : ℤ) ^ x.dim else 0) = (Nat.card G : ℤ) * (-1) ^ z.dim := by
    obtain ⟨y, rfl⟩ := simplexOrbit_surjective ρ z
    have h3 : ∀ x ∈ ({x | simplexOrbit ρ x = simplexOrbit ρ y} : Finset X.N),
        ∑ g : G, (if g • x = x then (-1 : ℤ) ^ x.dim else 0) =
          Nat.card (MulAction.stabilizer G y) * (-1) ^ y.dim := by
      intro x hx
      obtain ⟨g, rfl⟩ := (simplexOrbit_eq_iff ρ).1 (Finset.mem_filter.1 hx).2
      have e := MulAction.stabilizerEquivStabilizer (g := g) (a := y) (b := g • y) rfl
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_congr e.toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 1
    have h4 : ({x | simplexOrbit ρ x = simplexOrbit ρ y} : Finset X.N).card =
        Fintype.card (MulAction.orbit G y) := by
      rw [Fintype.card_subtype]
      exact congrArg Finset.card (Finset.filter_congr fun x _ => simplexOrbit_eq_iff ρ)
    rw [h4, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group G y, Nat.cast_mul]
  simp only [h1]
  rw [Finset.sum_comm, trispEulerChar, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.sum_fiberwise (s := Finset.univ) (g := simplexOrbit ρ)]
  exact (Finset.sum_congr rfl fun z _ => h2 z).symm

end Euler

end TopComb
