module

public import TopComb.Trisp.Cohomology

/-!
# Reduced simplicial cohomology of trisps

The augmented cochain complex of a trisp `S` with coefficients in a module `M` has the module `M` in
the degree of the empty simplex, and the first map sends an element of `M` to the constant function
on the vertices. The reduced cohomology is the cohomology of this complex.

## Main definitions and results

* `TopComb.GluingData.constantCochain`: the constant functions on the vertices;
* `TopComb.GluingData.augmentedCochains`: the augmented cochain complex, with
  `TopComb.GluingData.augmentedCochainsIso`: it is the complex of homomorphisms from the augmented
  chain complex;
* `TopComb.GluingData.reducedCohomology`: the reduced cohomology in degrees `n ≥ 0`, with
  `TopComb.GluingData.reducedCohomologyIso`: it is the cohomology of the complex of homomorphisms;
* `TopComb.GluingData.nonempty_cohomology_zero_equiv`: for a trisp with a vertex, the cohomology in
  degree `0` is the product of the reduced cohomology and the module of the coefficients.
-/

@[expose] public section

open CategoryTheory Limits Opposite

open scoped Simplicial

noncomputable section

universe u

namespace TopComb.GluingData

variable (S : GluingData.{u}) (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]

/-- The constant functions on the vertices of a trisp. -/
def constantCochain : M →ₗ[k] (S.Simplex 0 → M) := LinearMap.pi fun _ => LinearMap.id

/-- The constant function that belongs to `m` has the value `m` at every vertex. -/
@[simp]
theorem constantCochain_apply (m : M) (s : S.Simplex 0) : S.constantCochain k M m s = m := rfl

/-- The coboundary of a constant function on the vertices vanishes. -/
theorem coboundary_comp_constantCochain :
    S.coboundary k M 0 ∘ₗ S.constantCochain k M = 0 := by
  ext m s
  simp [Fin.sum_univ_two]

/-- The augmented cochain complex of a trisp: the module of the coefficients, in the degree of the
empty simplex, followed by the functions on the simplices. -/
def augmentedCochains : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.augment (S.cochains k M) (X := ModuleCat.of k M)
    (ModuleCat.ofHom (S.constantCochain k M)) (by
      rw [cochains_d]
      exact ModuleCat.hom_ext (S.coboundary_comp_constantCochain k M))

/-- The augmented cochain complex is the complex of homomorphisms from the augmented chain complex
to the module of the coefficients. -/
def augmentedCochainsIso :
    (S.augmentedChainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M) ≅
      S.augmentedCochains k M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => match n with
      | 0 => ((ModuleCat.homLinearEquiv (M := ModuleCat.of k k) (N := ModuleCat.of k M)
          (S := k)).trans (LinearMap.ringLmapEquivSelf k k M)).toModuleIso
      | n + 1 => (cochainEquiv k M n).toModuleIso) (by
    rintro i j (rfl : i + 1 = j)
    cases i with
    | zero =>
      have h : ∀ (g : ModuleCat.of k k ⟶ ModuleCat.of k M) (s : S.Simplex 0), g.hom (1 : k) =
          (ιChain (ModuleCat.of k k) s ≫ S.chainAugmentation (ModuleCat.of k k) ≫ g).hom
            (1 : k) := fun g s => by rw [ιChain_chainAugmentation_assoc]
      exact ModuleCat.hom_ext (LinearMap.ext fun g => funext fun s => h g s)
    | succ i =>
      have h := (S.cochainsIso k M).hom.comm i (i + 1)
      exact h)

/-- The coboundaries of the augmented cochain complex: in degree `0` the constant functions. -/
def reducedCoboundaries (n : ℕ) : Submodule k (S.Simplex n → M) :=
  match n with
  | 0 => LinearMap.range (S.constantCochain k M)
  | n + 1 => LinearMap.range (S.coboundary k M n)

/-- The **reduced cohomology of a trisp** in degree `n`: the quotient of the cocycles by the
coboundaries of the augmented cochain complex. -/
abbrev reducedCohomology (n : ℕ) : Type u :=
  S.cocycles k M n ⧸ (S.reducedCoboundaries k M n).submoduleOf (S.cocycles k M n)

/-- The coboundaries are the image of the differential of the augmented cochain complex. -/
theorem range_augmentedCochains_d (n : ℕ) : S.reducedCoboundaries k M n =
    LinearMap.range ((S.augmentedCochains k M).sc (n + 1)).f.hom := by
  have h : ∀ i, i = n → LinearMap.range ((S.augmentedCochains k M).d i (n + 1)).hom =
      S.reducedCoboundaries k M n := by
    intro i hi
    subst hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg (fun f => LinearMap.range f.hom) (S.cochains_d k M i)
  exact (h _ (CochainComplex.prev_nat_succ n)).symm

/-- The cocycles are the kernel of the differential of the augmented cochain complex. -/
theorem ker_augmentedCochains_d (n : ℕ) : S.cocycles k M n =
    LinearMap.ker ((S.augmentedCochains k M).sc (n + 1)).g.hom := by
  have h : ∀ i, i = n + 1 + 1 → LinearMap.ker ((S.augmentedCochains k M).d (n + 1) i).hom =
      S.cocycles k M n := by
    rintro _ rfl
    exact congrArg (fun f => LinearMap.ker f.hom) (S.cochains_d k M n)
  exact (h _ (CochainComplex.next _ _)).symm

/-- The reduced cohomology in degree `n` is the cohomology of the complex of homomorphisms from the
augmented chain complex, which has the `n`-simplices in degree `n + 1`. -/
def reducedCohomologyIso (n : ℕ) :
    ((S.augmentedChainComplex (ModuleCat.of k k)).linearYonedaObj k
      (ModuleCat.of k M)).homology (n + 1) ≅ ModuleCat.of k (S.reducedCohomology k M n) :=
  HomologicalComplex.homologyMapIso (S.augmentedCochainsIso k M) (n + 1) ≪≫
    shortComplexHomologyIso k ((S.augmentedCochains k M).sc (n + 1)) (S.cocycles k M n)
      (S.reducedCoboundaries k M n) (S.ker_augmentedCochains_d k M n)
      (S.range_augmentedCochains_d k M n)

/-- If a trisp has a vertex, then its cohomology in degree `0` is the product of the reduced
cohomology and the module of the coefficients. -/
theorem nonempty_cohomology_zero_equiv [h : Nonempty (S.Simplex 0)] :
    Nonempty (S.cohomology k M 0 ≃ₗ[k] S.reducedCohomology k M 0 × M) := by
  obtain ⟨s⟩ := h
  let F : S.cocycles k M 0 →ₗ[k] S.reducedCohomology k M 0 × M :=
    (Submodule.mkQ _).prod (LinearMap.proj s ∘ₗ (S.cocycles k M 0).subtype)
  have hc : ∀ m, S.constantCochain k M m ∈ S.cocycles k M 0 := fun m =>
    LinearMap.congr_fun (S.coboundary_comp_constantCochain k M) m
  have hi : Function.Injective F := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hf)
    have h0 : (f : S.Simplex 0 → M) s = 0 := congrArg Prod.snd hf
    have h1 : m = 0 := by
      rw [← h0, ← show S.constantCochain k M m = (f : S.Simplex 0 → M) from hm]
      rfl
    exact Subtype.ext (by
      rw [← show S.constantCochain k M m = (f : S.Simplex 0 → M) from hm, h1, map_zero]
      rfl)
  have hs : Function.Surjective F := by
    rintro ⟨x, m⟩
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ x
    let c : S.cocycles k M 0 := ⟨S.constantCochain k M (m - (g : S.Simplex 0 → M) s), hc _⟩
    refine ⟨g + c, Prod.ext ?_ ?_⟩
    · have : Submodule.mkQ ((S.reducedCoboundaries k M 0).submoduleOf (S.cocycles k M 0)) c = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
      change Submodule.mkQ _ (g + c) = _
      rw [map_add, this, add_zero]
    · change (g : S.Simplex 0 → M) s + (m - (g : S.Simplex 0 → M) s) = m
      abel
  exact ⟨(Submodule.quotEquivOfEqBot _ (by
    rw [coboundaries, Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype])).trans
      (LinearEquiv.ofBijective F ⟨hi, hs⟩)⟩

/-- In positive degrees the reduced cohomology is the cohomology. -/
theorem reducedCohomology_succ (n : ℕ) :
    S.reducedCohomology k M (n + 1) = S.cohomology k M (n + 1) := rfl

end TopComb.GluingData
