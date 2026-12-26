module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TopComb.SubgroupComplexesWebb.ProjectiveChains

/-!
# Group cohomology with coefficients in modules of homomorphisms

Let `G` be a group and let `M` be a representation of `G` over a commutative ring `k`. This module
contains the contravariant functor that maps a representation `V` to the cohomology
`H^n(G; Hom_k(V, M))`, which is isomorphic to `Ext ^ n (V, M)`.

* `TopComb.SubgroupComplexes.homInto`: the contravariant functor `V ↦ Hom_k(V, M)`.
* `TopComb.SubgroupComplexes.cohomologyInto`: the functor `V ↦ H^n(G; Hom_k(V, M))` as a covariant
  additive functor with values in the opposite of the category of modules.
* `TopComb.SubgroupComplexes.cohomologyInto_projective`: it vanishes on projective modules for
  `n ≥ 1`.
* `TopComb.SubgroupComplexes.homPermToCoind`, `TopComb.SubgroupComplexes.coindToHomPerm`: for a
  `G`-set `X` the representation `Hom_k(k[X], M)` is the direct sum of the modules coinduced from
  the restrictions of `M` to the stabilizers of representatives of the orbits
  (`TopComb.SubgroupComplexes.sum_homPermToCoind_comp`).
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits MulAction

namespace TopComb.SubgroupComplexes

variable {k G : Type u} [CommRing k] [Group G]

/-! ### The functor -/

/-- The contravariant functor `V ↦ Hom_k(V, M)` on the category of representations of `G`. The group
acts by conjugation. -/
def homInto (M : Rep.{u} k G) : (Rep.{u} k G)ᵒᵖ ⥤ Rep.{u} k G where
  obj V := Rep.of (Representation.linHom V.unop.ρ M.ρ)
  map f := Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.lcomp k M.V f.unop.hom.toLinearMap) fun g φ => LinearMap.ext fun x =>
      congrArg (fun y => M.ρ g (φ y)) (Rep.hom_comm_apply f.unop g⁻¹ x).symm)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (M : Rep.{u} k G) : (homInto M).Additive where
  map_add {V _ f g} := Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun φ => LinearMap.ext fun x =>
      map_add (show V.unop.V →ₗ[k] M.V from φ) (f.unop.hom x) (g.unop.hom x)))

instance (n : ℕ) : (groupCohomology.functor k G n).Additive where
  map_add {A B f g} := by
    have h : (groupCohomology.cochainsFunctor k G).map (f + g) =
      (groupCohomology.cochainsFunctor k G).map f + (groupCohomology.cochainsFunctor k G).map g :=
        Functor.map_add _
    exact (congrArg (fun φ => HomologicalComplex.homologyMap φ n) h).trans
      (HomologicalComplex.homologyMap_add _ _ _)

/-- The functor `V ↦ H^n(G; Hom_k(V, M))` as a covariant functor with values in the opposite of the
category of modules. -/
def cohomologyInto (M : Rep.{u} k G) (n : ℕ) : Rep.{u} k G ⥤ (ModuleCat.{u} k)ᵒᵖ :=
  (homInto M ⋙ groupCohomology.functor k G n).rightOp

instance (M : Rep.{u} k G) (n : ℕ) : (cohomologyInto M n).Additive := by
  unfold cohomologyInto
  infer_instance

/-! ### Free and projective modules -/

section Free

variable (M : Rep.{u} k G) (α : Type u)

/-- The functions on `α` with values in `M`, as a representation of the trivial subgroup. -/
def trivialCoeff : Rep.{u} k (⊥ : Subgroup G) :=
  Rep.of (Representation.trivial k (⊥ : Subgroup G) (α → M.V))

/-- The coinduced module of the functions `G → α → M`. -/
def coindTrivial : Rep.{u} k G := Rep.coind (⊥ : Subgroup G).subtype (trivialCoeff M α)

/-- The map from `Hom_k(k[G] ⊗ α, M)` to a coinduced module. -/
def homFreeToCoind : (homInto M).obj (.op (Rep.free k G α)) ⟶ coindTrivial M α :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ({ toFun := fun φ => ⟨fun g i => M.ρ g (φ (Finsupp.single i (.single g⁻¹ 1))), fun h g => by
          obtain ⟨h, hh⟩ := h
          obtain rfl := Subgroup.mem_bot.1 hh
          change (fun i => M.ρ (1 * g) (φ (Finsupp.single i (.single (1 * g)⁻¹ 1)))) = _
          rw [one_mul]
          rfl⟩
       map_add' := fun _ _ => Subtype.ext (funext fun g => funext fun i => map_add (M.ρ g) _ _)
       map_smul' := fun c _ => Subtype.ext (funext fun g => funext fun i =>
        map_smul (M.ρ g) c _) } :
      ((Rep.free k G α).V →ₗ[k] M.V) →ₗ[k]
        Representation.coindV (⊥ : Subgroup G).subtype (trivialCoeff M α).ρ) fun g φ => by
    refine Subtype.ext (funext fun h => funext fun i => ?_)
    change M.ρ h (M.ρ g (φ ((Rep.free k G α).ρ g⁻¹ (Finsupp.single i (.single h⁻¹ 1))))) =
      M.ρ (h * g) (φ (Finsupp.single i (.single (h * g)⁻¹ 1)))
    rw [map_mul, mul_apply_eq_comp, mul_inv_rev]
    exact congrArg (fun y => M.ρ h (M.ρ g (φ y))) (Representation.free_single_single _ _ _ _))

/-- The linear map on the free module with given values on the basis. -/
def freeLinearLift {α : Type u} (v : α → G → M.V) : (Rep.free k G α).V →ₗ[k] M.V :=
  Finsupp.linearCombination k (fun x : α × G => v x.1 x.2) ∘ₗ
    (Finsupp.curryLinearEquiv k).symm.toLinearMap ∘ₗ
      Finsupp.mapRange.linearMap (MonoidAlgebra.coeffLinearEquiv _).toLinearMap

variable {M α} in
theorem freeLinearLift_single (v : α → G → M.V) (i : α) (g : G) :
    freeLinearLift M v (Finsupp.single i (.single g 1)) = v i g := by
  simp [freeLinearLift]

variable {M α} in
theorem free_linearMap_ext {f f' : (Rep.free k G α).V →ₗ[k] M.V}
    (h : ∀ i g, f (Finsupp.single i (.single g 1)) = f' (Finsupp.single i (.single g 1))) :
    f = f' := by
  refine Finsupp.lhom_ext' fun i => ?_
  ext g
  exact h i g

/-- The linear map from a coinduced module to `Hom_k(k[G] ⊗ α, M)`. -/
def coindToHomFreeLinear : Representation.coindV (⊥ : Subgroup G).subtype (trivialCoeff M α).ρ →ₗ[k]
    ((Rep.free k G α).V →ₗ[k] M.V) where
  toFun F := freeLinearLift M fun i g => M.ρ g (F.1 g⁻¹ i)
  map_add' F F' := free_linearMap_ext fun i g => by
    rw [LinearMap.add_apply, freeLinearLift_single, freeLinearLift_single, freeLinearLift_single]
    exact map_add (M.ρ g) _ _
  map_smul' c F := free_linearMap_ext fun i g => by
    rw [RingHom.id_apply, LinearMap.smul_apply, freeLinearLift_single, freeLinearLift_single]
    exact map_smul (M.ρ g) _ _

variable {M α} in
theorem coindToHomFreeLinear_single
    (F : Representation.coindV (⊥ : Subgroup G).subtype (trivialCoeff M α).ρ) (i : α) (g : G) :
    coindToHomFreeLinear M α F (Finsupp.single i (.single g 1)) = M.ρ g (F.1 g⁻¹ i) :=
  freeLinearLift_single _ i g

/-- The map from a coinduced module to `Hom_k(k[G] ⊗ α, M)`. -/
def coindToHomFree : coindTrivial M α ⟶ (homInto M).obj (.op (Rep.free k G α)) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (coindToHomFreeLinear M α)
    fun g F => free_linearMap_ext fun i h => by
      rw [coindToHomFreeLinear_single]
      refine Eq.trans ?_ (congrArg (fun y => M.ρ g (coindToHomFreeLinear M α F y))
        (Representation.free_single_single g⁻¹ h i 1)).symm
      rw [coindToHomFreeLinear_single, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left,
        mul_inv_rev, inv_inv]
      rfl)

theorem homFreeToCoind_comp : homFreeToCoind M α ≫ coindToHomFree M α = 𝟙 _ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun φ => ?_))
  refine free_linearMap_ext (M := M) fun i g => ?_
  refine (coindToHomFreeLinear_single _ i g).trans ?_
  change M.ρ g (M.ρ g⁻¹ ((show (Rep.free k G α).V →ₗ[k] M.V from φ)
    (Finsupp.single i (.single g⁻¹⁻¹ 1)))) = _
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, inv_inv]
  rfl

/-- The cohomology with coefficients in `Hom_k(k[G] ⊗ α, M)` vanishes in positive degrees. -/
theorem isZero_groupCohomology_homFree (n : ℕ) :
    IsZero (groupCohomology ((homInto M).obj (.op (Rep.free k G α))) (n + 1)) := by
  have h1 : IsZero (groupCohomology (coindTrivial M α) (n + 1)) :=
    (isZero_groupCohomology_succ_of_subsingleton _ n).of_iso
      (groupCohomology.coindIso (trivialCoeff M α) (n + 1))
  rw [IsZero.iff_id_eq_zero]
  have h2 := congrArg (groupCohomology.functor k G (n + 1)).map (homFreeToCoind_comp M α)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h2
  refine h2.symm.trans ?_
  rw [h1.eq_of_tgt ((groupCohomology.functor k G (n + 1)).map (homFreeToCoind M α)) 0, zero_comp]

/-- **Vanishing on projective modules.** If `V` is projective, then `H^n(G; Hom_k(V, M)) = 0` for
all `n ≥ 1`. -/
theorem cohomologyInto_projective (n : ℕ) (V : Rep.{u} k G) (hV : Projective V) :
    𝟙 ((cohomologyInto M (n + 1)).obj V) = 0 := by
  let q : Rep.free k G V.V ⟶ V := Rep.freeLift k G V id
  have hq : Epi q := (Rep.epi_iff_surjective q).2 fun v =>
    ⟨Finsupp.single v (.single 1 1), by
      refine (Representation.freeLift_single_single _ v 1 1 _).trans ?_
      rw [map_one, one_smul]
      rfl⟩
  have h0 : IsZero ((cohomologyInto M (n + 1)).obj (Rep.free k G V.V)) :=
    (isZero_groupCohomology_homFree M V.V n).op
  have h1 := congrArg (cohomologyInto M (n + 1)).map (Projective.factorThru_comp (𝟙 V) q)
  rw [CategoryTheory.Functor.map_id, Functor.map_comp] at h1
  rw [← h1, h0.eq_of_tgt ((cohomologyInto M (n + 1)).map (Projective.factorThru (𝟙 V) q)) 0,
    zero_comp]

end Free

/-! ### Permutation modules -/

section Permutation

variable (M : Rep.{u} k G) {X : Type u} [MulAction G X]

/-- The restriction of `M` to the stabilizer of `x`. -/
abbrev resStabilizer (x : X) : Rep.{u} k (stabilizer G x) := Rep.res (stabilizer G x).subtype M

/-- The coinduced module of the restriction of `M` to the stabilizer of `x`. -/
def coindStabilizer (x : X) : Rep.{u} k G :=
  Rep.coind (stabilizer G x).subtype (resStabilizer M x)

/-- The restriction of linear maps on `k[X]` to the orbit of `x`: the map `φ` corresponds to the
function `g ↦ g • φ (g⁻¹ • x)`. -/
def homPermToCoind (x : X) :
    (homInto M).obj (.op (Rep.of (permRep k G X))) ⟶ coindStabilizer M x :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ({ toFun := fun φ => ⟨fun g => M.ρ g (φ (Finsupp.single (g⁻¹ • x) 1)), fun h g => by
          have h1 : (h.1 * g)⁻¹ • x = g⁻¹ • x := by
            rw [mul_inv_rev, mul_smul, inv_smul_eq_iff.2 (mem_stabilizer_iff.1 h.2).symm]
          change M.ρ (h.1 * g) (φ (Finsupp.single ((h.1 * g)⁻¹ • x) 1)) = M.ρ h.1 (M.ρ g _)
          rw [h1, map_mul, mul_apply_eq_comp]⟩
       map_add' := fun _ _ => Subtype.ext (funext fun g => map_add (M.ρ g) _ _)
       map_smul' := fun c _ => Subtype.ext (funext fun g => map_smul (M.ρ g) c _) } :
      ((X →₀ k) →ₗ[k] M.V) →ₗ[k]
        Representation.coindV (stabilizer G x).subtype (resStabilizer M x).ρ) fun g φ => by
    refine Subtype.ext (funext fun h => ?_)
    change M.ρ h (M.ρ g (φ (permRep k G X g⁻¹ (Finsupp.single (h⁻¹ • x) 1)))) =
      M.ρ (h * g) (φ (Finsupp.single ((h * g)⁻¹ • x) 1))
    rw [map_mul, mul_apply_eq_comp, mul_inv_rev, permRep_single, mul_smul])

open Classical in
/-- The value at `y` of the function on the orbit of `x` that corresponds to an element of the
coinduced module. -/
def coindValue (x y : X)
    (F : Representation.coindV (stabilizer G x).subtype (resStabilizer M x).ρ) : M.V :=
  if h : ∃ g : G, g⁻¹ • x = y then M.ρ h.choose⁻¹ (F.1 h.choose) else 0

variable {M} in
theorem coindValue_smul (x : X) (g : G)
    (F : Representation.coindV (stabilizer G x).subtype (resStabilizer M x).ρ) :
    coindValue M x (g⁻¹ • x) F = M.ρ g⁻¹ (F.1 g) := by
  have h : ∃ g' : G, g'⁻¹ • x = g⁻¹ • x := ⟨g, rfl⟩
  rw [coindValue, dite_eq_left h]
  obtain ⟨g', hg'⟩ : ∃ g', g' = h.choose := ⟨_, rfl⟩
  have h1 : g'⁻¹ • x = g⁻¹ • x := hg' ▸ h.choose_spec
  rw [← hg']
  have h2 : g * g'⁻¹ ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, h1, smul_inv_smul]
  have h3 : F.1 (g * g'⁻¹ * g') = M.ρ (g * g'⁻¹) (F.1 g') := F.2 ⟨g * g'⁻¹, h2⟩ g'
  rw [inv_mul_cancel_right] at h3
  rw [h3, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]

variable {M} in
theorem coindValue_of_notMem {x y : X} (h : y ∉ orbit G x)
    (F : Representation.coindV (stabilizer G x).subtype (resStabilizer M x).ρ) :
    coindValue M x y F = 0 :=
  dite_eq_right fun ⟨g, hg⟩ => h ⟨g⁻¹, hg⟩

/-- The extension by zero of functions on the orbit of `x`, as a linear map. -/
def coindToHomPermLinear (x : X) :
    Representation.coindV (stabilizer G x).subtype (resStabilizer M x).ρ →ₗ[k]
      ((X →₀ k) →ₗ[k] M.V) where
  toFun F := Finsupp.linearCombination k fun y => coindValue M x y F
  map_add' F F' := by
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
      Finsupp.linearCombination_single, one_smul]
    by_cases hy : y ∈ orbit G x
    · obtain ⟨g, rfl⟩ := hy
      rw [← inv_inv g, coindValue_smul, coindValue_smul, coindValue_smul]
      exact map_add (M.ρ _) _ _
    · rw [coindValue_of_notMem hy, coindValue_of_notMem hy, coindValue_of_notMem hy, add_zero]
  map_smul' c F := by
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply, RingHom.id_apply,
      Finsupp.linearCombination_single, one_smul]
    by_cases hy : y ∈ orbit G x
    · obtain ⟨g, rfl⟩ := hy
      rw [← inv_inv g, coindValue_smul, coindValue_smul]
      exact map_smul (M.ρ _) _ _
    · rw [coindValue_of_notMem hy, coindValue_of_notMem hy, smul_zero]

variable {M} in
theorem coindToHomPermLinear_single (x y : X)
    (F : Representation.coindV (stabilizer G x).subtype (resStabilizer M x).ρ) :
    coindToHomPermLinear M x F (Finsupp.single y 1) = coindValue M x y F :=
  (Finsupp.linearCombination_single ..).trans (one_smul _ _)

/-- The extension by zero of functions on the orbit of `x`. -/
def coindToHomPerm (x : X) :
    coindStabilizer M x ⟶ (homInto M).obj (.op (Rep.of (permRep k G X))) :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (coindToHomPermLinear M x)
    fun g F => Finsupp.lhom_ext' fun y => LinearMap.ext_ring (by
      refine (coindToHomPermLinear_single x y _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => M.ρ g (coindToHomPermLinear M x F z))
        (permRep_single g⁻¹ y 1)).symm
      rw [coindToHomPermLinear_single]
      by_cases hy : y ∈ orbit G x
      · obtain ⟨h, rfl⟩ := hy
        have h1 : g⁻¹ • h • x = (h⁻¹ * g)⁻¹ • x := by rw [mul_inv_rev, inv_inv, mul_smul]
        change coindValue M x (h • x) _ = _
        rw [h1, coindValue_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv,
          mul_inv_cancel_left]
        refine (congrArg (coindValue M x · _) (by rw [inv_inv])).trans
          ((coindValue_smul x h⁻¹ _).trans ?_)
        rw [inv_inv]
        rfl
      · rw [coindValue_of_notMem hy, coindValue_of_notMem (fun h => hy ?_), map_zero]
        obtain ⟨h, hh⟩ := h
        exact ⟨g * h, by
          change (g * h) • x = y
          rw [mul_smul, show h • x = g⁻¹ • y from hh, smul_inv_smul]⟩))

theorem coindToHomPerm_comp_self (x : X) : coindToHomPerm M x ≫ homPermToCoind M x = 𝟙 _ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_)))
  refine (congrArg (M.ρ g) ((coindToHomPermLinear_single (M := M) x (g⁻¹ • x) F).trans
    (coindValue_smul x g F))).trans ?_
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
    map_one, one_apply_eq_self]
  rfl

theorem coindToHomPerm_comp_of_notMem {x y : X} (h : y ∉ orbit G x) :
    coindToHomPerm M x ≫ homPermToCoind M y = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_)))
  have h1 : g⁻¹ • y ∉ orbit G x := by
    rintro ⟨g', hg'⟩
    exact h ⟨g * g', by
      change (g * g') • x = y
      rw [mul_smul, show g' • x = g⁻¹ • y from hg', smul_inv_smul]⟩
  refine (congrArg (M.ρ g) ((coindToHomPermLinear_single (M := M) x (g⁻¹ • y) F).trans
    (coindValue_of_notMem h1 F))).trans ?_
  rw [map_zero]
  rfl

variable (X) in
theorem sum_homPermToCoind_comp [Fintype (orbitRel.Quotient G X)] :
    ∑ ω : orbitRel.Quotient G X, homPermToCoind M ω.out ≫ coindToHomPerm M ω.out = 𝟙 _ := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun φ => Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_))
  let E : ((homInto M).obj (.op (Rep.of (permRep k G X))) ⟶
      (homInto M).obj (.op (Rep.of (permRep k G X)))) →+ M.V :=
    AddMonoidHom.mk' (fun f => (show (X →₀ k) →ₗ[k] M.V from f.hom φ) (Finsupp.single y 1))
      fun _ _ => rfl
  change E _ = (show (X →₀ k) →ₗ[k] M.V from φ) (Finsupp.single y 1)
  have h2 (ω : orbitRel.Quotient G X) : E (homPermToCoind M ω.out ≫ coindToHomPerm M ω.out) =
      coindValue M ω.out y ((homPermToCoind M ω.out).hom φ) :=
    coindToHomPermLinear_single (M := M) ω.out y _
  rw [map_sum, Finset.sum_congr rfl fun ω _ => h2 ω, Finset.sum_eq_single (Quotient.mk _ y)]
  · obtain ⟨g, hg⟩ : ∃ g : G, g⁻¹ • (Quotient.mk (orbitRel G X) y).out = y := by
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel G X) y))
      exact ⟨g, by rw [inv_smul_eq_iff]; exact hg.symm⟩
    generalize (Quotient.mk (orbitRel G X) y).out = x at hg ⊢
    obtain rfl := hg
    refine (coindValue_smul (M := M) x g _).trans ?_
    change M.ρ g⁻¹ (M.ρ g _) = _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · intro ω _ hω
    refine coindValue_of_notMem (M := M) (fun h => hω ?_) _
    rw [← Quotient.out_eq ω]
    exact (Quotient.sound h).symm
  · exact fun h => (h (Finset.mem_univ _)).elim

end Permutation

end TopComb.SubgroupComplexes
