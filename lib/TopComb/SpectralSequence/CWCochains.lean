module

public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Cellular cochains of CW complexes and of their subcomplexes

Let `(C, D)` be a relative CW complex, `R` a commutative ring and `M` an `R`-module. The cellular
cochain complex `C*(C, D; M)` is the complex of homomorphisms from the cellular chain complex
`Hₙ(Xⁿ, Xⁿ⁻¹; R)` to `M` (`TopComb.cwCochains`). Since the chain groups have the cells as a basis,
the cochains of degree `n` are the functions on the `n`-cells (`TopComb.cwCochainsEquiv`). A
cellular map `f` induces the cochain map `TopComb.cwCochainsMap`.

* `TopComb.cwVanishing R M E n`: for a subcomplex `E` the cochains whose restriction to `E` is zero,
  that is, the functions with the value `0` on all cells of `E` (`TopComb.mem_cwVanishing_iff`).
* `TopComb.cwRelCochains E R M`: the cellular cochains of `C` relative to `E`, that is, of the CW
  complex `(C, E)` with the cells of `C` outside `E`. The projection of chains identifies them with
  the cochains that vanish on `E` (`TopComb.cwRelCochainsEquiv`).
* `TopComb.cellularChainGroupMap_eq_zero_of_base`: a map into the base is zero on cellular chains.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.2.
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Topology.RelCWComplex TauCeti Metric Module

universe u

namespace TopComb

/-! ### Linear algebra with bases -/

section Bases

variable {R V W M ι κ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommGroup M] [Module R M] (b : Basis ι R V) (c : Basis κ R W)

/-- Let `g : V → W` map the basis vectors `b (σ k)` to the basis vectors `c k` and the other vectors
of the basis `b` to `0`. The homomorphisms `V → M` that are zero on the other basis vectors factor
uniquely through `g`. -/
theorem existsUnique_comp_eq_of_basis {g : V →ₗ[R] W} {σ : κ → ι} (h₁ : ∀ k, g (b (σ k)) = c k)
    (h₀ : ∀ i, i ∉ Set.range σ → g (b i) = 0) {φ : V →ₗ[R] M}
    (hφ : ∀ i, i ∉ Set.range σ → φ (b i) = 0) : ∃! ψ : W →ₗ[R] M, ψ ∘ₗ g = φ := by
  refine ⟨c.constr R fun k ↦ φ (b (σ k)), b.ext fun i ↦ ?_, fun ψ hψ ↦ c.ext fun k ↦ ?_⟩
  · by_cases hi : i ∈ Set.range σ
    · obtain ⟨k, rfl⟩ := hi
      rw [LinearMap.comp_apply, h₁, Basis.constr_basis]
    · rw [LinearMap.comp_apply, h₀ i hi, map_zero, hφ i hi]
  · rw [Basis.constr_basis, ← h₁, ← hψ, LinearMap.comp_apply]

/-- Let `g : W → V` map the basis `c` to a part of the basis `b`, injectively. Every homomorphism
`ψ : W → M` extends to `V` by zero on the other basis vectors. -/
theorem exists_extension_of_basis {g : W →ₗ[R] V} {σ : κ → ι} (hσ : Function.Injective σ)
    (h : ∀ k, g (c k) = b (σ k)) (ψ : W →ₗ[R] M) :
    ∃ φ : V →ₗ[R] M, φ ∘ₗ g = ψ ∧ ∀ i, i ∉ Set.range σ → φ (b i) = 0 := by
  classical
  refine ⟨b.constr R fun i ↦ if h : ∃ k, σ k = i then ψ (c h.choose) else 0, c.ext fun k ↦ ?_,
    fun i hi ↦ ?_⟩
  · have hk : ∃ l, σ l = σ k := ⟨k, rfl⟩
    rw [LinearMap.comp_apply, h, Basis.constr_basis, dite_eq_left hk, hσ hk.choose_spec]
  · rw [Basis.constr_basis]
    exact dite_eq_right hi

end Bases

/-! ### Cochains and cellular maps -/

section Cochains

variable {X Y Z : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z] {D : Set X} {D' : Set Y} {D'' : Set Z}
  (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' D']
  (C'' : Set Z) [RelCWComplex C'' D''] (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- **The cellular cochain complex** `C*(C, D; M) = Hom(C_*(C, D; R), M)` of a relative CW
complex. -/
abbrev cwCochains : CochainComplex (ModuleCat.{u} R) ℕ :=
  (cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M

/-- The coboundary is the composition with the boundary of cellular chains. -/
theorem cwCochains_d_apply (n m : ℕ) (φ : (cwCochains C R M).X n) :
    (cwCochains C R M).d n m φ = (cellularChainComplex C (ModuleCat.of R R)).d m n ≫ φ := rfl

/-- The cellular basis of the terms of the cellular chain complex. -/
def cwBasis (n : ℕ) :
    Basis (cell C n) R ((cellularChainComplex C (ModuleCat.of R R)).X n : ModuleCat R) :=
  (cellularChainBasis C R n).map
    (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)).toLinearEquiv.symm

/-- The basis element of a cell is its class in the cellular chains. -/
theorem cwBasis_apply (n : ℕ) (i : cell C n) : cwBasis C R n i =
    eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n).symm (cellularChainBasis C R n i) := by
  rfl

/-- **Cochains are functions on the cells**: a cochain corresponds to the function of its values on
the basis of cells. -/
def cwCochainsEquiv (n : ℕ) : (cwCochains C R M).X n ≃ₗ[R] (cell C n → M) :=
  (ModuleCat.homLinearEquiv (S := R)).trans ((cwBasis C R n).constr R).symm

/-- The function of a cochain is given by its values on the cells. -/
@[simp]
theorem cwCochainsEquiv_apply (n : ℕ) (φ : (cwCochains C R M).X n) (i : cell C n) :
    cwCochainsEquiv C R M n φ i = ModuleCat.Hom.hom φ (cwBasis C R n i) := rfl

variable {C C' C''} {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  {g : TopCat.of C' ⟶ TopCat.of C''} (hg : IsCellular C' C'' g)

/-- The cochain map induced by a cellular map. -/
def cwCochainsMap : cwCochains C' R M ⟶ cwCochains C R M :=
  (ChainComplex.linearYonedaFunctor R M).map
    (cellularChainComplexMap C C' hf (ModuleCat.of R R)).op

/-- The cochain map of a cellular map is the composition with the map of cellular chains. -/
theorem cwCochainsMap_f_apply (n : ℕ) (φ : (cwCochains C' R M).X n) :
    (cwCochainsMap R M hf).f n φ =
      (cellularChainComplexMap C C' hf (ModuleCat.of R R)).f n ≫ φ := rfl

/-- The identity induces the identity on cochains. -/
theorem cwCochainsMap_id : cwCochainsMap R M (isCellular_id C) = 𝟙 (cwCochains C R M) := by
  rw [cwCochainsMap, cellularChainComplexMap_id]
  exact CategoryTheory.Functor.map_id _ _

/-- The map of cochains of a composition is the composition in the opposite order. -/
theorem cwCochainsMap_comp : cwCochainsMap R M (IsCellular.comp C C' hf hg) =
    cwCochainsMap R M hg ≫ cwCochainsMap R M hf := by
  rw [cwCochainsMap, cellularChainComplexMap_comp]
  exact (ChainComplex.linearYonedaFunctor R M).map_comp _ _

/-- Equal cellular maps induce equal maps of cochains. -/
theorem cwCochainsMap_congr {f' : TopCat.of C ⟶ TopCat.of C'} (h : f = f')
    (hf' : IsCellular C C' f') : cwCochainsMap R M hf = cwCochainsMap R M hf' := by
  subst h
  rfl

variable {R} in
/-- A cellular map that carries the characteristic map of `i` to that of `i'` maps the basis vector
of `i` to that of `i'`. -/
theorem cellularChainComplexMap_cwBasis {n : ℕ} {i : cell C n} {i' : cell C' n}
    (hi : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ∀ hx : map n i x ∈ C,
      (f ⟨map n i x, hx⟩).1 = map n i' x) :
    (cellularChainComplexMap C C' hf (ModuleCat.of R R)).f n (cwBasis C R n i) =
      cwBasis C' R n i' := by
  rw [cwBasis_apply, cwBasis_apply, ← cellularChainGroupMap_cellularChainBasis C C' hf R hi,
    cellularChainComplexMap_f, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  refine ConcreteCategory.congr_hom ?_ _
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **A map into the base is zero on cellular chains.** -/
theorem cellularChainGroupMap_eq_zero_of_base (h : ∀ x, (f x).1 ∈ D') (n : ℕ) :
    cellularChainGroupMap C C' hf (ModuleCat.of R R) n = 0 := by
  let B : Subcomplex C' := ⊥
  let f₁ : TopCat.of C ⟶ TopCat.of (B : Set Y) :=
    TopCat.ofHom ⟨fun x ↦ ⟨(f x).1, h x⟩, by fun_prop⟩
  let f₂ : TopCat.of (B : Set Y) ⟶ TopCat.of C' :=
    TopCat.ofHom (ContinuousMap.inclusion B.subset_complex)
  have h₁ : IsCellular C (B : Set Y) f₁ := fun m x _ ↦ (skeletonLT (B : Set Y) m).base_subset (h x)
  have h₂ : IsCellular (B : Set Y) C' f₂ := fun m x _ ↦ (skeletonLT C' m).base_subset x.2
  have : IsEmpty (cell (B : Set Y) n) := ⟨fun i ↦ i.2⟩
  have key : cellularChainGroupMap C C' hf (ModuleCat.of R R) n =
      cellularChainGroupMap C (B : Set Y) h₁ (ModuleCat.of R R) n ≫
        cellularChainGroupMap (B : Set Y) C' h₂ (ModuleCat.of R R) n :=
    cellularChainGroupMap_comp C (B : Set Y) h₁ C' h₂ (ModuleCat.of R R) n
  rw [key, (isZero_cellularChainGroup (B : Set Y) n (ModuleCat.of R R)).eq_of_tgt
    (cellularChainGroupMap C (B : Set Y) h₁ (ModuleCat.of R R) n) 0]
  exact Limits.zero_comp

end Cochains

/-! ### Subcomplexes -/

section Subcomplexes

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D : Set X} {D' : Set Y} {C : Set X} [RelCWComplex C D] {C' : Set Y} [RelCWComplex C' D']

/-- The inclusion of a subcomplex. -/
def cwIncl (E : Subcomplex C) : TopCat.of (E : Set X) ⟶ TopCat.of C :=
  TopCat.ofHom (ContinuousMap.inclusion E.subset_complex)

/-- The inclusion of a subcomplex is cellular. -/
theorem isCellular_cwIncl (E : Subcomplex C) : IsCellular (E : Set X) C (cwIncl E) :=
  isCellular_of_map_eq _ _ (fun _ hx ↦ hx) fun _ i ↦ ⟨i.1, fun _ _ _ ↦ rfl⟩

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The inclusion of a subcomplex maps the chain of a cell to the chain of the same cell. -/
theorem cellularChainComplexMap_cwIncl_cwBasis (E : Subcomplex C) (n : ℕ)
    (i : cell (E : Set X) n) :
    (cellularChainComplexMap (E : Set X) C (isCellular_cwIncl E) (ModuleCat.of R R)).f n
      (cwBasis (E : Set X) R n i) = cwBasis C R n i.1 :=
  cellularChainComplexMap_cwBasis _ fun _ _ _ ↦ rfl

/-- The cellular cochains of `C` that vanish on the subcomplex `E`. -/
def cwVanishing (E : Subcomplex C) (n : ℕ) : Submodule R ((cwCochains C R M).X n) :=
  LinearMap.ker ((cwCochainsMap R M (isCellular_cwIncl E)).f n).hom

variable {R M}

/-- A cochain vanishes on `E` if and only if its restriction to `E` is zero. -/
theorem mem_cwVanishing {E : Subcomplex C} {n : ℕ} {φ : (cwCochains C R M).X n} :
    φ ∈ cwVanishing R M E n ↔ (cwCochainsMap R M (isCellular_cwIncl E)).f n φ = 0 := Iff.rfl

/-- **Cochains that take the value `0` on all cells of `E`.** -/
theorem mem_cwVanishing_iff {E : Subcomplex C} {n : ℕ} {φ : (cwCochains C R M).X n} :
    φ ∈ cwVanishing R M E n ↔ ∀ i ∈ E.I n, cwCochainsEquiv C R M n φ i = 0 := by
  rw [mem_cwVanishing, cwCochainsMap_f_apply]
  constructor
  · intro h i hi
    have := ConcreteCategory.congr_hom h (cwBasis (E : Set X) R n ⟨i, hi⟩)
    refine Eq.trans ?_ this
    exact (congrArg (ModuleCat.Hom.hom φ)
      (cellularChainComplexMap_cwIncl_cwBasis R E n ⟨i, hi⟩)).symm
  · intro h
    refine ModuleCat.hom_ext ((cwBasis (E : Set X) R n).ext fun i ↦ ?_)
    refine Eq.trans ?_ (h i.1 i.2)
    exact congrArg (ModuleCat.Hom.hom φ) (cellularChainComplexMap_cwIncl_cwBasis R E n i)

/-- Cochains that vanish on a subcomplex vanish on every smaller one. -/
theorem cwVanishing_anti {E E' : Subcomplex C} (h : E ≤ E') (n : ℕ) :
    cwVanishing R M E' n ≤ cwVanishing R M E n := fun _ hφ ↦
  mem_cwVanishing_iff.2 fun i hi ↦
    mem_cwVanishing_iff.1 hφ i (Subcomplex.le_iff_I_subset.1 h n hi)

/-- Every cochain vanishes on the base. -/
theorem cwVanishing_bot (n : ℕ) : cwVanishing R M (⊥ : Subcomplex C) n = ⊤ :=
  top_le_iff.1 fun _ _ ↦ mem_cwVanishing_iff.2 fun _ hi ↦ hi.elim

/-- Only the zero cochain vanishes on the whole complex. -/
theorem cwVanishing_top (n : ℕ) : cwVanishing R M (⊤ : Subcomplex C) n = ⊥ :=
  le_bot_iff.1 fun _ hφ ↦ (cwCochainsEquiv C R M n).map_eq_zero_iff.1
    (funext fun i ↦ mem_cwVanishing_iff.1 hφ i (Set.mem_univ i))

/-- The coboundary of a cochain that vanishes on `E` vanishes on `E`. -/
theorem cwVanishing_d_mem (E : Subcomplex C) (n m : ℕ) {φ : (cwCochains C R M).X n}
    (hφ : φ ∈ cwVanishing R M E n) : (cwCochains C R M).d n m φ ∈ cwVanishing R M E m := by
  rw [mem_cwVanishing] at hφ ⊢
  have h := ConcreteCategory.congr_hom
    ((cwCochainsMap R M (isCellular_cwIncl E)).comm n m) φ
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hφ, map_zero] at h
  exact h.symm

/-! ### Cellular maps that respect subcomplexes -/

/-- The restriction of a map to subcomplexes. -/
def cwRestrict (f : TopCat.of C ⟶ TopCat.of C') (E : Subcomplex C) (E' : Subcomplex C')
    (h : ∀ x : C, x.1 ∈ E → (f x).1 ∈ E') : TopCat.of (E : Set X) ⟶ TopCat.of (E' : Set Y) :=
  TopCat.ofHom ⟨fun x ↦ ⟨(f ⟨x.1, E.subset_complex x.2⟩).1, h _ x.2⟩, by fun_prop⟩

variable {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f) {E : Subcomplex C}
  {E' : Subcomplex C'} (h : ∀ x : C, x.1 ∈ E → (f x).1 ∈ E')

/-- The `n`-skeleton of a subcomplex is its intersection with the `n`-skeleton. -/
theorem mem_skeletonLT_subcomplex_iff (E : Subcomplex C) (n : ℕ∞) (x : X) :
    x ∈ skeletonLT (E : Set X) n ↔ x ∈ E ∧ x ∈ skeletonLT C n := by
  rw [RelCWComplex.mem_skeletonLT_iff, RelCWComplex.mem_skeletonLT_iff]
  constructor
  · rintro (hx | ⟨m, hm, i, hx⟩)
    · exact ⟨E.base_subset hx, Or.inl hx⟩
    · exact ⟨(E.mem_I_iff_of_mem_openCell hx).1 i.2, Or.inr ⟨m, hm, i.1, hx⟩⟩
  · rintro ⟨hE, hx | ⟨m, hm, i, hx⟩⟩
    · exact Or.inl hx
    · exact Or.inr ⟨m, hm, ⟨i, (E.mem_I_iff_of_mem_openCell hx).2 hE⟩, hx⟩

include hf in
/-- The restriction of a cellular map to subcomplexes is cellular. -/
theorem isCellular_cwRestrict : IsCellular (E : Set X) (E' : Set Y) (cwRestrict f E E' h) :=
  fun n x hx ↦ (mem_skeletonLT_subcomplex_iff E' n _).2
    ⟨h _ x.2, hf n ((mem_skeletonLT_subcomplex_iff E n _).1 hx).2⟩

include h in
/-- A cellular map with `f(E) ⊆ E'` pulls cochains that vanish on `E'` back to cochains that vanish
on `E`. -/
theorem cwCochainsMap_mem_cwVanishing {n : ℕ} {φ : (cwCochains C' R M).X n}
    (hφ : φ ∈ cwVanishing R M E' n) : (cwCochainsMap R M hf).f n φ ∈ cwVanishing R M E n := by
  rw [mem_cwVanishing] at hφ ⊢
  have key : cwCochainsMap R M hf ≫ cwCochainsMap R M (isCellular_cwIncl E) =
      cwCochainsMap R M (isCellular_cwIncl E') ≫
        cwCochainsMap R M (isCellular_cwRestrict hf h) := by
    rw [← cwCochainsMap_comp, ← cwCochainsMap_comp]
    exact cwCochainsMap_congr R M _ rfl _
  have := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom key n) φ
  refine this.trans ?_
  exact (congrArg ((cwCochainsMap R M (isCellular_cwRestrict hf h)).f n) hφ).trans
    (map_zero ((cwCochainsMap R M (isCellular_cwRestrict hf h)).f n).hom)

/-! ### Relative cochains -/

section Quotient

variable (R M) {C₁ D₁ : Set X} [r₁ : RelCWComplex C₁ D₁] {q : TopCat.of C ⟶ TopCat.of C₁}
  (hq : IsCellular C C₁ q)

/-- If `q` maps `E` into the base, then it is zero on the basis vectors of the cells of `E`. -/
theorem cellularChainComplexMap_cwBasis_eq_zero (hE : ∀ x : C, x.1 ∈ E → (q x).1 ∈ D₁) {n : ℕ}
    {i : cell C n} (hi : i ∈ E.I n) :
    (cellularChainComplexMap C C₁ hq (ModuleCat.of R R)).f n (cwBasis C R n i) = 0 := by
  have h₁ := isCellular_cwIncl E
  have h₂ : cellularChainComplexMap (E : Set X) C h₁ (ModuleCat.of R R) ≫
      cellularChainComplexMap C C₁ hq (ModuleCat.of R R) =
        cellularChainComplexMap (E : Set X) C₁ (IsCellular.comp _ _ h₁ hq) (ModuleCat.of R R) :=
    (cellularChainComplexMap_comp (E : Set X) C h₁ C₁ hq (ModuleCat.of R R)).symm
  have h₃ : (cellularChainComplexMap (E : Set X) C₁ (IsCellular.comp _ _ h₁ hq)
      (ModuleCat.of R R)).f n = 0 := by
    rw [cellularChainComplexMap_f, cellularChainGroupMap_eq_zero_of_base R
      (IsCellular.comp _ _ h₁ hq) (fun x ↦ hE _ x.2), Limits.zero_comp, Limits.comp_zero]
  have h₄ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h₂ n)
    (cwBasis (E : Set X) R n ⟨i, hi⟩)
  rw [h₃] at h₄
  refine Eq.trans ?_ h₄
  exact (congrArg ((cellularChainComplexMap C C₁ hq (ModuleCat.of R R)).f n)
    (cellularChainComplexMap_cwIncl_cwBasis R E n ⟨i, hi⟩)).symm

/-- Let `q : (C, D) → (C₁, D₁)` map `E` into the base and the cells outside `E` bijectively to the
cells of `(C₁, D₁)`. The cochains of `C` that vanish on `E` are the pullbacks of unique cochains of
`(C₁, D₁)`. -/
theorem existsUnique_cwCochainsMap_eq (hE : ∀ x : C, x.1 ∈ E → (q x).1 ∈ D₁) {n : ℕ}
    (σ : cell C₁ n → cell C n) (hσ : ∀ i, i ∉ Set.range σ → i ∈ E.I n)
    (h : ∀ j, ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ∀ hx : map n (σ j) x ∈ C,
      (q ⟨map n (σ j) x, hx⟩).1 = map n j x)
    {φ : (cwCochains C R M).X n} (hφ : φ ∈ cwVanishing R M E n) :
    ∃! ψ : (cwCochains C₁ R M).X n, (cwCochainsMap R M hq).f n ψ = φ := by
  obtain ⟨ψ, hψ, hu⟩ := existsUnique_comp_eq_of_basis (cwBasis C R n) (cwBasis C₁ R n)
    (g := ((cellularChainComplexMap C C₁ hq (ModuleCat.of R R)).f n).hom) (σ := σ)
    (fun j ↦ cellularChainComplexMap_cwBasis hq (h j))
    (fun i hi ↦ cellularChainComplexMap_cwBasis_eq_zero R hq hE (hσ i hi))
    (φ := ModuleCat.Hom.hom φ) fun i hi ↦ mem_cwVanishing_iff.1 hφ i (hσ i hi)
  exact ⟨ModuleCat.ofHom ψ, ModuleCat.hom_ext hψ, fun ψ' h' ↦
    ModuleCat.hom_ext (hu ψ'.hom (congrArg ModuleCat.Hom.hom h'))⟩

include hq in
/-- If the subcomplex `E` is mapped into the base, then the image of every cochain vanishes on `E`.
-/
theorem cwCochainsMap_mem_cwVanishing_of_base (hE : ∀ x : C, x.1 ∈ E → (q x).1 ∈ D₁) (n : ℕ)
    (ψ : (cwCochains C₁ R M).X n) : (cwCochainsMap R M hq).f n ψ ∈ cwVanishing R M E n :=
  mem_cwVanishing_iff.2 fun _ hi ↦
    (congrArg (ModuleCat.Hom.hom ψ) (cellularChainComplexMap_cwBasis_eq_zero R hq hE hi)).trans
      (map_zero (ModuleCat.Hom.hom ψ))

end Quotient

variable (R M)

/-- **The cellular cochains of `C` relative to a subcomplex `E`**: the cochains of the CW complex
`(C, E)`, whose cells are the cells of `C` outside `E`. -/
def cwRelCochains (E : Subcomplex C) : CochainComplex (ModuleCat.{u} R) ℕ :=
  @cwCochains X _ _ E C E.relCWComplex R _ M

/-- The identity is a cellular map from `(C, D)` to `(C, E)`. -/
theorem isCellular_toRel (E : Subcomplex C) :
    @IsCellular X X _ _ _ _ D E C _ C E.relCWComplex (𝟙 (TopCat.of C)) := by
  intro n x hx
  have hx' : x.1 ∈ skeletonLT C (n : ℕ∞) := hx
  refine (@RelCWComplex.mem_skeletonLT_iff X _ C E _ E.relCWComplex n x.1).2 ?_
  obtain hD | ⟨m, hm, i, hi⟩ := (RelCWComplex.mem_skeletonLT_iff).1 hx'
  · exact Or.inl (E.base_subset hD)
  · by_cases h : i ∈ E.I m
    · exact Or.inl ((E.mem_I_iff_of_mem_openCell hi).1 h)
    · refine Or.inr ⟨m, hm, (E.relCWComplexCellEquiv m).symm ⟨i, h⟩, ?_⟩
      rwa [Subcomplex.openCell_relCWComplex, Equiv.apply_symm_apply]

/-- The map `C*(C, E; M) → C*(C, D; M)`. -/
def cwRelCochainsMap (E : Subcomplex C) : cwRelCochains R M E ⟶ cwCochains C R M :=
  @cwCochainsMap X X _ _ _ _ D E C _ C E.relCWComplex R _ M _ (isCellular_toRel E)

/-- The image of a relative cochain of `(C, E)` in the cochains of `C` vanishes on `E`. -/
theorem cwRelCochainsMap_mem (E : Subcomplex C) (n : ℕ) (ψ : (cwRelCochains R M E).X n) :
    (cwRelCochainsMap R M E).f n ψ ∈ cwVanishing R M E n :=
  cwCochainsMap_mem_cwVanishing_of_base R M (C₁ := C) (r₁ := E.relCWComplex)
    (isCellular_toRel E) (fun _ hx ↦ hx) n ψ

/-- Every cochain that vanishes on `E` is the image of exactly one relative cochain. -/
theorem existsUnique_cwRelCochainsMap_eq (E : Subcomplex C) {n : ℕ} {φ : (cwCochains C R M).X n}
    (hφ : φ ∈ cwVanishing R M E n) :
    ∃! ψ : (cwRelCochains R M E).X n, (cwRelCochainsMap R M E).f n ψ = φ :=
  existsUnique_cwCochainsMap_eq R M (C₁ := C) (r₁ := E.relCWComplex)
    (isCellular_toRel E) (fun _ hx ↦ hx) (fun i ↦ (E.relCWComplexCellEquiv n i).1)
    (fun i hi ↦ by
      by_contra h
      exact hi ⟨(E.relCWComplexCellEquiv n).symm ⟨i, h⟩,
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩)
    (fun j x _ _ ↦ (congrArg (fun e ↦ e x) (E.map_relCWComplex n j)).symm) hφ

/-- **Relative cochains are the cochains that vanish on the subcomplex.** -/
def cwRelCochainsEquiv (E : Subcomplex C) (n : ℕ) :
    (cwRelCochains R M E).X n ≃ₗ[R] cwVanishing R M E n :=
  LinearEquiv.ofBijective
    (((cwRelCochainsMap R M E).f n).hom.codRestrict _ (cwRelCochainsMap_mem R M E n))
    ⟨fun _ ψ' h ↦ (existsUnique_cwRelCochainsMap_eq R M E
        (cwRelCochainsMap_mem R M E n ψ')).unique (congrArg Subtype.val h) rfl,
      fun φ ↦
        have ⟨ψ, hψ, _⟩ := existsUnique_cwRelCochainsMap_eq R M E φ.2
        ⟨ψ, Subtype.ext hψ⟩⟩

/-- The isomorphism to the cochains that vanish on `E` is given by the map of cochains. -/
@[simp]
theorem coe_cwRelCochainsEquiv (E : Subcomplex C) (n : ℕ) (ψ : (cwRelCochains R M E).X n) :
    (cwRelCochainsEquiv R M E n ψ).1 = (cwRelCochainsMap R M E).f n ψ := rfl

/-- The coboundary of relative cochains is that of the cochains that vanish on `E`. -/
theorem cwRelCochainsEquiv_d (E : Subcomplex C) (n m : ℕ) (ψ : (cwRelCochains R M E).X n) :
    (cwRelCochainsEquiv R M E m ((cwRelCochains R M E).d n m ψ)).1 =
      (cwCochains C R M).d n m (cwRelCochainsEquiv R M E n ψ).1 :=
  (ConcreteCategory.congr_hom ((cwRelCochainsMap R M E).comm n m) ψ).symm

end Subcomplexes

end TopComb
