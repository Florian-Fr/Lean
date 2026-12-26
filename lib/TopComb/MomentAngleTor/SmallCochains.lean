module

public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TopComb.MomentAngleTor.Cochains

/-!
# Cochains that vanish on small simplices

For a family of subsets `U i` of a space `X`, the cochains that vanish on the simplices contained in
one of the `U i` form an ideal of the ring of cochains, closed under the differential. For an open
cover this ideal has no cohomology: this is the theorem on small simplices.

## Main definitions and statements

* `TopComb.MomentAngleTor.cochVan U`: the ideal, as a submodule.
* `TopComb.MomentAngleTor.cochMap_subtypeVal_surjective`: cochains extend from subspaces.
* `TopComb.MomentAngleTor.cochVan_le_sup`: the ideal of a common refinement.
* `TopComb.MomentAngleTor.exists_cochD_eq_of_mem_cochVan`: the ideal of an open cover is acyclic.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex TauCeti Opposite Simplicial DirectSum

namespace TopComb.MomentAngleTor

/-! ### Kernels of quasi-isomorphisms -/

/-- The kernel of a surjective quasi-isomorphism of complexes of modules is acyclic. -/
theorem exists_d_eq_of_quasiIso {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) [QuasiIso f] (hs : ∀ n, Function.Surjective (f.f n)) {n m p q : ℕ}
    (hm : (ComplexShape.up ℕ).prev n = m) (hp : (ComplexShape.up ℕ).prev m = p)
    (hq : (ComplexShape.up ℕ).next n = q) (hmn : (ComplexShape.up ℕ).next m = n)
    (z : K.X n) (hz : K.d n q z = 0) (hfz : f.f n z = 0) :
    ∃ y : K.X m, f.f m y = 0 ∧ K.d m n y = z := by
  have hi (k : ℕ) : Function.Bijective (homologyMap f k) :=
    ((asIso (homologyMap f k)).toLinearEquiv).bijective
  have nat (k : ℕ) (c : K.cycles k) :
      homologyMap f k (K.homologyπ k c) = L.homologyπ k (cyclesMap f k c) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f k) c
  have nat' (k : ℕ) (c : K.cycles k) :
      L.iCycles k (cyclesMap f k c) = f.f k (K.iCycles k c) :=
    ConcreteCategory.congr_hom (cyclesMap_i f k) c
  -- `z` is a boundary
  obtain ⟨y, hy⟩ : ∃ y : K.X m, K.d m n y = z := by
    have h₀ : K.homologyπ n (K.moduleCatCyclesMk z q hq hz) = 0 := by
      apply (hi n).1
      rw [map_zero, nat]
      have : cyclesMap f n (K.moduleCatCyclesMk z q hq hz) = 0 := by
        apply L.moduleCat_iCycles_injective n
        rw [nat', iCycles_moduleCatCyclesMk, hfz, map_zero]
      rw [this, map_zero]
    obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_zero_iff hm _).mp h₀
    refine ⟨y, ?_⟩
    have := congrArg (K.iCycles n) hy
    rwa [iCycles_moduleCatCyclesMk, moduleCat_iCycles_toCycles_apply] at this
  -- the image of `y` is a cocycle
  have hfy : L.d m n (f.f m y) = 0 := by
    have := ConcreteCategory.congr_hom (f.comm m n) y
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hy, hfz] at this
    exact this
  obtain ⟨x, hx⟩ := (hi m).2 (L.homologyπ m (L.moduleCatCyclesMk (f.f m y) n hmn hfy))
  obtain ⟨c, rfl⟩ := K.moduleCat_homologyπ_surjective m x
  rw [nat, eq_comm, L.moduleCat_homologyπ_eq_iff hp] at hx
  obtain ⟨e, he⟩ := hx
  obtain ⟨e', rfl⟩ := hs p e
  rw [iCycles_moduleCatCyclesMk, nat'] at he
  refine ⟨y - K.iCycles m c - K.d p m e', ?_, ?_⟩
  · have h₃ : f.f m (K.d p m e') = L.d p m (f.f p e') :=
      (ConcreteCategory.congr_hom (f.comm p m) e').symm
    rw [map_sub, map_sub, h₃, he, sub_self]
  · have h₁ : K.d m n (K.iCycles m c) = 0 :=
      ConcreteCategory.congr_hom (K.iCycles_d m n) c
    have h₂ : K.d m n (K.d p m e') = 0 :=
      ConcreteCategory.congr_hom (K.d_comp_d p m n) e'
    rw [map_sub, map_sub, hy, h₁, h₂, sub_zero, sub_zero]

/-! ### Values -/

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

/-- The cochains are the functions on the simplices. -/
def cochValues (n : ℕ) : Coch R X n ≃ₗ[R] ((TopCat.toSSet.obj X) _⦋n⦌ → R) :=
  cochainValuesLinearEquiv R (ModuleCat.of R R) (TopCat.toSSet.obj X) n

theorem cochValues_pull (f : X ⟶ Y) (n : ℕ) (a : Coch R Y n) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochValues n (cochPull f n a) s = cochValues n a ((TopCat.toSSet.map f).app _ s) :=
  by
  rw [cochValues, cochValues, coe_cochainValuesLinearEquiv, coe_cochainValuesLinearEquiv]
  exact cochainValuesEquiv_chainComplexMap R (ModuleCat.of R R) (TopCat.toSSet.obj X) _ n a s

/-- Cochains extend along maps of simplicial sets that are injective on simplices. -/
theorem surjective_cochainComplexMap {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ)
    (hf : Function.Injective (f.app (op ⦋n⦌))) : Function.Surjective
      ((SSet.cochainComplexMap (R := ModuleCat.of R R) (k := R)
        (M := ModuleCat.of R R) f).f n) := by
  intro e
  refine ⟨(cochainValuesEquiv R (ModuleCat.of R R) L n).symm
    (Function.extend (f.app (op ⦋n⦌)) (cochainValuesEquiv R (ModuleCat.of R R) K n e) 0), ?_⟩
  apply (cochainValuesEquiv R (ModuleCat.of R R) K n).injective
  funext s
  refine (cochainValuesEquiv_chainComplexMap R (ModuleCat.of R R) K f n _ s).trans ?_
  rw [LinearEquiv.apply_symm_apply, hf.extend_apply]

/-- Two maps of the singular simplices agree if the maps of spaces are injective. -/
theorem injective_toSSet_map {f : X ⟶ Y} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map f).app (op ⦋n⦌)) := by
  have : Mono f := (TopCat.mono_iff_injective f).mpr hf
  have h : Mono (TopCat.toSSet.map f) := inferInstance
  have h' : Mono ((TopCat.toSSet.map f).app (op ⦋n⦌)) := inferInstance
  exact (mono_iff_injective _).mp h'

/-- The inclusion of a subspace. -/
abbrev subIncl (U : Set X) : TopCat.of U ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal U)

theorem cochPull_subtypeVal_surjective (U : Set X) (n : ℕ) :
    Function.Surjective (cochPull (R := R) (subIncl U) n) :=
  surjective_cochainComplexMap (R := R) (TopCat.toSSet.map (subIncl U)) n
    (injective_toSSet_map Subtype.val_injective n)

/-- Cochains extend from subspaces. -/
theorem cochMap_subtypeVal_surjective (U : Set X) :
    Function.Surjective (cochMap (R := R) (subIncl U)) := by
  intro a
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n a =>
    obtain ⟨b, hb⟩ := cochPull_subtypeVal_surjective U n a
    exact ⟨cochOf n b, (cochMap_of _ _ _).trans (congrArg _ hb)⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩

/-! ### The ideal -/

variable {κ : Type*}

variable (R) in
/-- The cochains that vanish on all simplices that lie in one of the sets `U i`. -/
def cochVan (U : κ → Set X) : Submodule R (CochRing R X) :=
  ⨅ i, LinearMap.ker (cochMap (R := R) (subIncl (U i))).toLinearMap

theorem mem_cochVan {U : κ → Set X} {a : CochRing R X} :
    a ∈ cochVan R U ↔ ∀ i, cochMap (subIncl (U i)) a = 0 := by
  simp only [cochVan, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

theorem cochMap_eq_zero_iff {U : Set X} {a : CochRing R X} : cochMap (subIncl U) a = 0 ↔
    ∀ n, ∀ s ∈ (SSet.Subcomplex.range (TopCat.toSSet.map (subIncl U))).obj (op ⦋n⦌),
      cochValues n (a n) s = 0 := by
  constructor
  · rintro h n _ ⟨s, rfl⟩
    have h' : cochPull (subIncl U) n (a n) = 0 := by
      rw [← cochMap_apply, h, DirectSum.zero_apply]
    exact (cochValues_pull (subIncl U) n (a n) s).symm.trans (by rw [h', map_zero]; rfl)
  · intro h
    refine DFinsupp.ext fun n => (cochValues n).injective (funext fun s => ?_)
    change cochValues n (cochMap (subIncl U) a n) s = cochValues n (0 : Coch R _ n) s
    rw [cochMap_apply, cochValues_pull, h n _ ⟨s, rfl⟩, map_zero]
    rfl

theorem mem_cochVan_iff_values {U : κ → Set X} {a : CochRing R X} : a ∈ cochVan R U ↔
    ∀ n, ∀ s ∈ (X.smallSingularSubcomplex U).obj (op ⦋n⦌), cochValues n (a n) s = 0 := by
  rw [mem_cochVan]
  simp only [cochMap_eq_zero_iff]
  constructor
  · rintro h n s hs
    obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X U s).mp hs
    exact h i n s ((TopCat.mem_range_toSSet_subtypeVal_iff _ _ _).mpr hi)
  · intro h i n s hs
    exact h n s ((TopCat.mem_smallSingularSubcomplex_iff X U s).mpr
      ⟨i, (TopCat.mem_range_toSSet_subtypeVal_iff _ _ _).mp hs⟩)

theorem cochD_mem_cochVan {U : κ → Set X} {a : CochRing R X} (h : a ∈ cochVan R U) :
    cochD a ∈ cochVan R U :=
  mem_cochVan.mpr fun i => by rw [cochMap_cochD, mem_cochVan.mp h i, map_zero]

theorem mul_mem_cochVan_right {U : κ → Set X} (a : CochRing R X) {b : CochRing R X}
    (h : b ∈ cochVan R U) : a * b ∈ cochVan R U :=
  mem_cochVan.mpr fun i => by rw [map_mul, mem_cochVan.mp h i, mul_zero]

theorem mul_mem_cochVan_left {U : κ → Set X} {a : CochRing R X} (b : CochRing R X)
    (h : a ∈ cochVan R U) : a * b ∈ cochVan R U :=
  mem_cochVan.mpr fun i => by rw [map_mul, mem_cochVan.mp h i, zero_mul]

/-- Pullbacks along maps that respect the families preserve the ideals. -/
theorem cochMap_mem_cochVan {κ' : Type*} {U : κ → Set X} {V : κ' → Set Y} (f : X ⟶ Y)
    (hf : ∀ i, ∃ j, Set.MapsTo f (U i) (V j)) {a : CochRing R Y} (h : a ∈ cochVan R V) :
    cochMap f a ∈ cochVan R U := by
  refine mem_cochVan.mpr fun i => ?_
  obtain ⟨j, hj⟩ := hf i
  have e : subIncl (U i) ≫ f =
      TopCat.ofHom ⟨fun x => ⟨f x.1, hj x.2⟩, by fun_prop⟩ ≫ subIncl (V j) := rfl
  rw [← cochMap_comp, e, cochMap_comp, mem_cochVan.mp h j, map_zero]

open Classical in
/-- If each simplex that lies in a set of both families `U` and `V` lies in a set of the family `W`,
then a cochain that vanishes on the simplices of `W` is a sum of cochains for `U` and `V`. -/
theorem cochVan_le_sup {κ' κ'' : Type*} {U : κ → Set X} {V : κ' → Set X} {W : κ'' → Set X}
    (h : ∀ i j, ∃ k, U i ∩ V j ⊆ W k) : cochVan R W ≤ cochVan R U ⊔ cochVan R V := by
  intro a ha
  let p : CochRing R X →+ CochRing R X := DirectSum.map fun n =>
    ((cochValues (R := R) (X := X) n).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun s => if s ∈ (X.smallSingularSubcomplex U).obj (op ⦋n⦌) then 0
        else LinearMap.proj s) ∘ₗ (cochValues n).toLinearMap).toAddMonoidHom
  have hp (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) : cochValues n (p a n) s =
      if s ∈ (X.smallSingularSubcomplex U).obj (op ⦋n⦌) then 0 else cochValues n (a n) s := by
    have : p a n = (cochValues n).symm (LinearMap.pi (fun s =>
        if s ∈ (X.smallSingularSubcomplex U).obj (op ⦋n⦌) then 0
          else LinearMap.proj (R := R) (φ := fun _ => R) s) (cochValues n (a n))) :=
      DirectSum.map_apply _ _ _
    rw [this, LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
    split_ifs <;> rfl
  refine Submodule.mem_sup.mpr ⟨p a, ?_, a - p a, ?_, add_sub_cancel _ _⟩
  · exact mem_cochVan_iff_values.mpr fun n s hs => (hp n s).trans (ite_eq_left hs)
  · refine mem_cochVan_iff_values.mpr fun n s hs => ?_
    have e : cochValues n ((a - p a) n) s = cochValues n (a n) s - cochValues n (p a n) s := by
      rw [DirectSum.sub_apply, map_sub, Pi.sub_apply]
    rw [e, hp]
    split_ifs with h'
    · obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X U s).mp h'
      obtain ⟨j, hj⟩ := (TopCat.mem_smallSingularSubcomplex_iff X V s).mp hs
      obtain ⟨k, hk⟩ := h i j
      rw [mem_cochVan_iff_values.mp ha n s ((TopCat.mem_smallSingularSubcomplex_iff X W s).mpr
        ⟨k, (Set.subset_inter hi hj).trans hk⟩), sub_zero]
    · exact sub_self _

/-- **The theorem on small simplices**: for an open cover of `X` each cocycle that vanishes on the
small simplices is the coboundary of a cochain that vanishes on the small simplices. -/
theorem exists_cochD_eq_of_mem_cochVan {κ : Type*} {U : κ → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) {w : CochRing R X} (hw : w ∈ cochVan R U) (hd : cochD w = 0) :
    ∃ w' ∈ cochVan R U, cochD w' = w := by
  classical
  have := quasiIso_cochainComplexMap_smallSingularSubcomplex_ι (ModuleCat.of R R) R
    (ModuleCat.of R R) U hU hcov
  have hs (n : ℕ) := surjective_cochainComplexMap (R := R) (X.smallSingularSubcomplex U).ι n
    Subtype.val_injective
  have hv (n : ℕ) (a : Coch R X n) : (SSet.cochainComplexMap (R := ModuleCat.of R R) (k := R)
      (M := ModuleCat.of R R) (X.smallSingularSubcomplex U).ι).f n a = 0 ↔
        ∀ s ∈ (X.smallSingularSubcomplex U).obj (op ⦋n⦌), cochValues n a s = 0 := by
    rw [cochValues, coe_cochainValuesLinearEquiv]
    refine ((cochainValuesEquiv R (ModuleCat.of R R) _ n).map_eq_zero_iff).symm.trans
      (funext_iff.trans ⟨fun h s hs => ?_, fun h s => ?_⟩)
    · exact (cochainValuesEquiv_chainComplexMap R (ModuleCat.of R R) _
        (X.smallSingularSubcomplex U).ι n a ⟨s, hs⟩).symm.trans (h ⟨s, hs⟩)
    · exact (cochainValuesEquiv_chainComplexMap R (ModuleCat.of R R) _
        (X.smallSingularSubcomplex U).ι n a s).trans (h s.1 s.2)
  have hof (n : ℕ) (a : Coch R X n) (h : ∀ s ∈ (X.smallSingularSubcomplex U).obj (op ⦋n⦌),
      cochValues n a s = 0) : cochOf n a ∈ cochVan R U := by
    refine mem_cochVan_iff_values.mpr fun m s hs => ?_
    by_cases hmn : n = m
    · subst hmn
      exact (congrArg (fun b => cochValues n b s) (DirectSum.of_eq_same _ _)).trans (h s hs)
    · refine (congrArg (fun b => cochValues m b s)
        (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn))).trans ?_
      rw [map_zero]
      rfl
  have hw' := mem_cochVan_iff_values.mp hw
  suffices h : w ∈ (cochVan R U).map (cochD (R := R) (X := X)) from h
  rw [← DirectSum.sum_support_of w]
  refine Submodule.sum_mem _ fun n _ => ?_
  have hdn : cochDeg n (w n) = 0 := by rw [← cochD_apply_succ, hd, DirectSum.zero_apply]
  cases n with
  | zero =>
    -- all simplices of dimension zero are small
    have h₀ : w 0 = 0 := by
      refine (cochValues 0).injective (funext fun s => ?_)
      rw [map_zero]
      refine hw' 0 s ((TopCat.mem_smallSingularSubcomplex_iff X U s).mpr ?_)
      have x : Convexity.StdSimplex ℝ (Fin 1) := default
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (X.toSSetObjEquiv _ s x))
      refine ⟨i, ?_⟩
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y x]
    rw [h₀, map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨y, hy, hy'⟩ := exists_d_eq_of_quasiIso _ hs (CochainComplex.prev_nat_succ m) rfl
      (CochainComplex.next ℕ (m + 1)) (CochainComplex.next ℕ m) (w (m + 1)) hdn
        ((hv (m + 1) _).mpr (hw' (m + 1)))
    exact ⟨cochOf m y, hof m y ((hv m y).mp hy), (cochD_of m y).trans (congrArg _ hy')⟩

end TopComb.MomentAngleTor
