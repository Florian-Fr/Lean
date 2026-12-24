module

public import TopComb.HomPlus.HomSpectralSequence

/-!
# The subcomplex of `Hom₊(T, G)` of the cells without full support

Let `L` be a complex of joins of simplices with factors indexed by `V`, `|V| = k + 1`, for example
`Hom₊(r, s)`, and let `X = JoinComplex.properCells L` be the subcomplex of the cells whose support
is not `V`. The cochains of the pair `(L, X)` are the cochains with full support, and by the
isomorphism `ρ*` of `HomPlus/Orientation.lean` their cohomology is that of the complex of products
`L.fullCells`, which for `Hom₊(r, s)` is `Hom(r, s)`. This gives the long exact sequence

`⋯ → Hⁱ(L.fullCells) → Hⁱ⁺ᵏ(L) → Hⁱ⁺ᵏ(X) → Hⁱ⁺¹(L.fullCells) → ⋯`.

* `JoinComplex.shortExact_properCells`: the short exact sequence of cochain complexes.
* `JoinComplex.fullToHomology`, `JoinComplex.homologyToProper`, `JoinComplex.properToFull`: the maps
  of the long exact sequence, with `JoinComplex.exact_fullToHomology_homologyToProper`,
  `JoinComplex.exact_homologyToProper_properToFull` and
  `JoinComplex.exact_properToFull_fullToHomology`.
* `JoinComplex.onSupport_properCells`: for `S ≠ V` the cells of `X` and of `L` with support in `S`
  are the same, and `JoinComplex.fullCells_properCells`: `X` has no cells with support `V`. Thus,
  for the filtration by the support, the columns `p < |V| - 1` of the pages `E₁` for `X` and for `L`
  are given by the same complexes, and the other columns for `X` are zero
  (`JoinComplex.isFiniteBetween_suppSS_properCells`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 20.6, pp. 369–370.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

universe u

section Cells

variable {V W : Type*} [Fintype V] {L : JoinComplex V W}

/-- The subcomplex of the cells whose support is not `V`. -/
def properCells (L : JoinComplex V W) : JoinComplex V W := L ⊓ properSupport V W

theorem mem_properCells {η : V → Finset W} : η ∈ L.properCells ↔ η ∈ L ∧ supp η ≠ univ := Iff.rfl

theorem properCells_le : L.properCells ≤ L := inf_le_left

/-- For `S ≠ V` the complexes `L` and `properCells L` have the same cells with support in `S`. -/
theorem onSupport_properCells {S : Finset V} (hS : S ≠ univ) :
    L.properCells.onSupport S = L.onSupport S := by
  refine SetLike.ext fun η => ?_
  rw [mem_onSupport, mem_onSupport, mem_properCells]
  refine and_iff_left fun h => hS (eq_univ_iff_forall.2 fun v => ?_)
  obtain ⟨w, hw⟩ := mem_supp.1 (h ▸ mem_univ v)
  exact (mem_zeroExt.1 hw).1

/-- The complex `properCells L` has no cells with support `V`. -/
theorem fullCells_properCells : L.properCells.fullCells = ⊥ :=
  eq_bot_iff.2 fun η hη => (coe_notMem_properSupport η hη.2).elim

end Cells

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{u} R} {k n i : ℕ}

variable (R L M) in
/-- The sequence of the cochains with full support, the cochains of `L` and the cochains of the
subcomplex of the cells without full support. -/
def properShortComplex : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (relInclusion R L M (properSupport V W)) (restrictMap R M properCells_le) (by
    refine HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext
      (LinearMap.ext fun f => ?_))
    exact funext fun η => f.2 _ η.2.1.2)

variable (R L M) in
/-- The sequence of the cochains with full support, the cochains of `L` and the cochains of the
subcomplex of the cells without full support is exact. -/
theorem shortExact_properCells : (properShortComplex R L M).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun f hf => ?_
    refine ⟨⟨f, fun η hη => ?_⟩, rfl⟩
    exact congrFun hf ⟨η.1, ⟨η.2.1, hη⟩, η.2.2⟩
  · exact (ModuleCat.mono_iff_injective _).2
      (relCochains R L M (properSupport V W) n).injective_subtype
  · refine (ModuleCat.epi_iff_surjective _).2 fun g => ?_
    classical
    refine ⟨fun η => valueAt (g : L.properCells.Cell n → M) η.1, funext fun η => ?_⟩
    exact valueAt_coe (g : L.properCells.Cell n → M) η

/-- The last step `F^{|V| - 1}` of the filtration by the support of `properCells L` is zero. -/
theorem suppFiltration_properCells_eq_bot (n : ℕ) :
    suppFiltration R L.properCells M (Fintype.card V - 1) n = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot R).2 (funext fun η => ?_)
  refine mem_suppFiltration.1 hf η (mem_suppLE.1 ?_)
  rw [← properSupport_eq_suppLE]
  exact η.2.1.2

/-- The filtration by the support of `properCells L` has the steps `F^0 = C` and `F^{|V| - 1} = 0`,
so that the columns `p ≥ |V| - 1` of its spectral sequence are zero. -/
theorem isFiniteBetween_suppSS_properCells :
    (suppSS R L.properCells M).IsFiniteBetween 0 (Fintype.card V - 2) :=
  CochainFiltration.isFiniteBetween_ofEmbedding _ _ _ (suppFiltration_eq_top le_rfl) (by
    rw [show (Fintype.card V - 2 + 1 : ℤ) = Fintype.card V - 1 by ring]
    exact suppFiltration_properCells_eq_bot)

/-! ### The long exact sequence -/

variable (R L M n) in
/-- The restriction `Hⁿ(L) → Hⁿ(X)`, where `X` is the complex of the cells without full support. -/
def homologyToProper : (cochainComplex R L M).homology n →ₗ[R]
    (cochainComplex R L.properCells M).homology n :=
  (HomologicalComplex.homologyMap (restrictMap R M properCells_le) n).hom

variable (hk : Fintype.card V = k + 1)

variable (R L M i) in
/-- The map `Hⁱ(L.fullCells) → Hⁱ⁺ᵏ(L)`, `|V| = k + 1`: it maps the class of `ρ f` to the class of
`f`, for cocycles `f` with full support (`fullToHomology_rhoCocycleClass`). -/
def fullToHomology : (ProductComplex.cellCochainComplex R L.fullCells M).homology i →ₗ[R]
    (cochainComplex R L M).homology (i + k) :=
  (HomologicalComplex.homologyMap (relInclusion R L M (properSupport V W)) (i + k)).hom ∘ₗ
    (fullHomologyEquiv R L M i hk).symm.toLinearMap

theorem fullToHomology_rhoCocycleClass
    (f : LinearMap.ker ((fullCochains R L M).d (i + k) (i + k + 1)).hom) :
    fullToHomology R L M i hk (rhoCocycleClass R L M i hk f) =
      HomologicalComplex.homologyMap (relInclusion R L M (properSupport V W)) (i + k)
        (fullCocycleClass R L M k i f) := by
  rw [← fullHomologyEquiv_fullCocycleClass]
  exact congrArg (HomologicalComplex.homologyMap (relInclusion R L M (properSupport V W)) (i + k))
    ((fullHomologyEquiv R L M i hk).symm_apply_apply _)

variable (R L M) in
/-- The connecting homomorphism `Hⁿ(X) → Hⁱ(L.fullCells)` for `n + 1 = i + k`, where `X` is the
complex of the cells without full support. -/
def properToFull (h : n + 1 = i + k) : (cochainComplex R L.properCells M).homology n →ₗ[R]
    (ProductComplex.cellCochainComplex R L.fullCells M).homology i :=
  (fullHomologyEquiv R L M i hk).toLinearMap ∘ₗ
    ((shortExact_properCells R L M).δ n (i + k) h).hom

/-- Exactness at `Hⁱ⁺ᵏ(L)`. -/
theorem exact_fullToHomology_homologyToProper :
    Function.Exact (fullToHomology R L M i hk) (homologyToProper R L M (i + k)) := by
  intro x
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((shortExact_properCells R L M).homology_exact₂ (i + k)) x
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨fullHomologyEquiv R L M i hk y, congrArg _ (LinearEquiv.symm_apply_apply _ y)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩

/-- Exactness at `Hⁿ(X)`, `n + 1 = i + k`. -/
theorem exact_homologyToProper_properToFull (h : n + 1 = i + k) :
    Function.Exact (homologyToProper R L M n) (properToFull R L M hk h) := by
  intro x
  have h' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((shortExact_properCells R L M).homology_exact₃ n (i + k) h) x
  exact ((fullHomologyEquiv R L M i hk).map_eq_zero_iff).trans h'

/-- Exactness at `Hⁱ(L.fullCells)`, `n + 1 = i + k`. -/
theorem exact_properToFull_fullToHomology (h : n + 1 = i + k) :
    Function.Exact (properToFull R L M hk h) (fullToHomology R L M i hk) := by
  intro x
  have h' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((shortExact_properCells R L M).homology_exact₁ n (i + k) h)
      ((fullHomologyEquiv R L M i hk).symm x)
  refine h'.trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (congrArg (fullHomologyEquiv R L M i hk) hy).trans (LinearEquiv.apply_symm_apply _ x)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, (LinearEquiv.symm_apply_apply _ _).symm⟩

end TopComb.JoinComplex
