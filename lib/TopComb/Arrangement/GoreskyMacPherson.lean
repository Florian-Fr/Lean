module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TopComb.Arrangement.AugmentedCells
public import TopComb.Arrangement.ComplementHomology
public import TopComb.Arrangement.ProductComplex

/-!
# The formula of Goresky and MacPherson for a system of subspaces

Let `A` be a system of subspaces `W x` of a real vector space `V`, indexed by a finite partially
ordered set `L` with a largest element `⊤` and `W ⊤ = V`, and let `M` be the complement of the union
of the `W x` with `x ≠ ⊤`. For every ring `R`, every `R`-module `N` and every `i ≥ 0`,

`H̃ⁱ(M; N) ≅ ⨁_{x < ⊤} H̃_{codim (W x) - i - 2}(Δ(x, ⊤); N)`

(`TopComb.FlatSystem.nonempty_augCellCohomology_complement_equiv`), where `Δ(x, ⊤)` is the order
complex of the open interval, and `H̃_{-1}(∅; N) = N`.

The proof compares two chain complexes of free abelian groups: the augmented chains of `M`, and the
product over `x` of the integral cochains of `Δ(x, ⊤)`, read backwards. Their homology groups are
isomorphic by the computation in `TopComb.Arrangement.ComplementHomology`; hence the complexes are
homotopy equivalent, and their cohomology with coefficients in `N` is the same.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology Module Opposite SSet HomologicalComplex TauCeti
open scoped Simplicial

namespace TopComb

/-- The normalized chains compute the singular homology. -/
theorem nonempty_normalizedChains_singularHomology_equiv (Y : TopCat.{0}) (n : ℕ) :
    Nonempty (((TopCat.toSSet.obj Y).normalizedChainComplex (ModuleCat.of ℤ ℤ)).homology n ≃+
      AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) n Y) :=
  ⟨(asIso (homologyMap ((TopCat.toSSet.obj Y).toNormalizedChainComplex
    (ModuleCat.of ℤ ℤ)) n)).symm.toLinearEquiv.toAddEquiv⟩

/-- Cancellation of a summand `ℤ` for a free abelian group that is isomorphic to `A ⊕ ℤ` and to
the sum of `ℤ` and a finite product of finitely generated abelian groups. -/
theorem nonempty_addEquiv_pi_of_prod {ι : Type} [Finite ι] (A C : ModuleCat.{0} ℤ)
    (B : ι → ModuleCat.{0} ℤ) [∀ i, Module.Finite ℤ (B i)] [Module.Free ℤ C]
    (e : C ≃+ A × ℤ) (e' : C ≃+ ℤ × ∀ i, B i) : Nonempty (A ≃+ ∀ i, B i) := by
  let _ : Module ℤ (∀ i, B i) := Pi.module _ _ _
  let _ : Module ℤ ((∀ i, B i) × ℤ) := Prod.instModule
  let _ : Module ℤ (A × ℤ) := Prod.instModule
  have : Module.Finite ℤ (∀ i, B i) := Module.Finite.pi
  have : Module.Finite ℤ ((∀ i, B i) × ℤ) := Module.Finite.prod
  let f : C ≃ₗ[ℤ] A × ℤ := linearEquivOfAdd e
  let f' : C ≃ₗ[ℤ] (∀ i, B i) × ℤ := linearEquivOfAdd (e'.trans AddEquiv.prodComm)
  have : Module.Finite ℤ C := Module.Finite.equiv f'.symm
  obtain ⟨g⟩ := nonempty_linearEquiv_of_prod f f'
  exact ⟨g.toAddEquiv⟩

namespace FlatSystem

variable {L V : Type} [PartialOrder L] [Fintype L] [OrderTop L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V)

/-- The codimension of the subspace `W x`. -/
def codim (x : L) : ℕ := finrank ℝ V - finrank ℝ (A.space x)

variable {A} in
omit [Fintype L] [OrderTop L] in
/-- The dimensions of the subspaces are strictly increasing. -/
theorem finrank_space_lt {a b : L} (h : a < b) :
    finrank ℝ (A.space a) < finrank ℝ (A.space b) :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (A.mono h.le) fun h' =>
    A.vector_notMem h (h' ▸ A.vector_mem b))

omit [Fintype L] in
/-- The chains of the open interval `(x, ⊤)` have at most `codim (W x) - 1` elements. -/
theorem lt_codim_of_mem_nonDegenerate {x : L} {n : ℕ} {s : (nerve (Ioo x ⊤)ᵒᵈ) _⦋n⦌}
    (hs : s ∈ (nerve (Ioo x ⊤)ᵒᵈ).nonDegenerate n) : n + 2 ≤ A.codim x := by
  have hs' : StrictMono s.obj := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).1 hs
  let t : Fin (n + 1) → L := fun i => (OrderDual.ofDual (s.obj i)).1
  have ht : ∀ i j, i < j → t j < t i := fun i j hij => hs' hij
  have hx : ∀ i, x < t i := fun i => (OrderDual.ofDual (s.obj i)).2.1
  have key : ∀ i : ℕ, ∀ hi : i < n + 1,
      finrank ℝ (A.space (t ⟨i, hi⟩)) + 1 + i ≤ finrank ℝ (A.space (⊤ : L)) := by
    intro i
    induction i with
    | zero => exact fun hi => finrank_space_lt (OrderDual.ofDual (s.obj ⟨0, hi⟩)).2.2
    | succ i ih =>
      intro hi
      have h₁ := ih (by lia)
      have h₂ := finrank_space_lt (A := A) (ht ⟨i, by lia⟩ ⟨i + 1, hi⟩
        (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
      lia
  have h₁ := key n (Nat.lt_succ_self n)
  have h₂ := finrank_space_lt (A := A) (hx ⟨n, Nat.lt_succ_self n⟩)
  have h₃ : finrank ℝ (A.space ⊤) ≤ finrank ℝ V := Submodule.finrank_le _
  rw [codim]
  lia

omit [Fintype L] in
/-- The subspaces with an index `x < ⊤` have positive codimension. -/
theorem codim_pos {x : L} (hx : x < ⊤) : 0 < A.codim x := by
  have h₂ := finrank_space_lt (A := A) hx
  have h₃ : finrank ℝ (A.space ⊤) ≤ finrank ℝ V := Submodule.finrank_le _
  rw [codim]
  lia

/-- The order complexes of the open intervals are finite. -/
instance finite_nerve_Ioo (x : L) : (nerve (Ioo x ⊤)ᵒᵈ).Finite :=
  finite_nerve_of_isAcyclicCat (Ioo x ⊤)ᵒᵈ

/-- The product over `x < ⊤` of the integral cochains of the open intervals `(x, ⊤)`, read backwards
from the degree `codim (W x)`. -/
def intervalComplex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  piComplex fun x : Iio (⊤ : L) => reversedCochains (nerve (Ioo x.1 ⊤)ᵒᵈ) (A.codim x)

/-- The groups of the product of the reversed cochain complexes of the intervals are free. -/
instance free_intervalComplex_X (n : ℕ) : Module.Free ℤ (A.intervalComplex.X n) :=
  free_piComplex_X (fun x : Iio (⊤ : L) => reversedCochains (nerve (Ioo x.1 ⊤)ᵒᵈ) (A.codim x)) n

omit [Fintype L] in
/-- The homology of the product of the reversed cochain complexes of the intervals vanishes in
degree `0`. -/
theorem subsingleton_intervalComplex_homology_zero :
    Subsingleton (A.intervalComplex.homology 0) := by
  have h : ∀ x : Iio (⊤ : L),
      Subsingleton ((reversedCochains (nerve (Ioo x.1 ⊤)ᵒᵈ) (A.codim x)).X 0) := by
    intro x
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (A.codim_pos x.2)
    have : IsEmpty (CellsOutside (⊥ : (nerve (Ioo x.1 ⊤)ᵒᵈ).Subcomplex) m) := ⟨fun σ => by
      have := A.lt_codim_of_mem_nonDegenerate σ.2.1
      lia⟩
    have h₁ : Subsingleton ((augCellCochains ℤ ℤ (nerve (Ioo x.1 ⊤)ᵒᵈ)).X (m + 1)) :=
      subsingleton_cellCochains_X ℤ ℤ ⊥ m
    exact ((augCellCochains ℤ ℤ (nerve (Ioo x.1 ⊤)ᵒᵈ)).extendXIso ComplexShape.embeddingUpNat
      (i := m + 1) (by change ((m + 1 : ℕ) : ℤ) = _ - ((0 : ℕ) : ℤ); lia)).toLinearEquiv.injective
        |>.subsingleton
  have : Subsingleton (A.intervalComplex.X 0) :=
    inferInstanceAs (Subsingleton (∀ x : Iio (⊤ : L),
      (reversedCochains (nerve (Ioo x.1 ⊤)ᵒᵈ) (A.codim x)).X 0))
  exact subsingleton_homology_of_exact _ (ChainComplex.prev _ 0) ChainComplex.next_nat_zero
    fun x _ => ⟨0, Subsingleton.elim _ _⟩

omit [Fintype L] [FiniteDimensional ℝ V] in
/-- The homology of the product of the reversed cochain complexes in degree `q + 1` is the product
of the cohomology groups of the intervals for the degree `q`. -/
theorem nonempty_intervalComplex_homology_equiv (q : ℕ) :
    Nonempty (A.intervalComplex.homology (q + 1) ≃+
      ∀ x : Iio (⊤ : L), A.intervalCohomology x q) :=
  ⟨(piComplexHomologyAddEquiv _ (q + 1)).trans (AddEquiv.piCongrRight fun x =>
    (nonempty_reversedCochains_homology_equiv (nerve (Ioo x.1 ⊤)ᵒᵈ) (A.codim x)
      q).some.toAddEquiv)⟩

/-- The simplicial set of the singular simplices of the complement. -/
abbrev complementSimplices : SSet.{0} := TopCat.toSSet.obj (TopCat.of A.complement)

omit [Fintype L] [FiniteDimensional ℝ V] in
/-- The simplicial set of the singular simplices of the complement has a vertex. -/
theorem nonempty_complementSimplices : Nonempty (A.complementSimplices _⦋0⦌) :=
  A.nonempty_complement.map (TopCat.toSSetObj₀Equiv (X := TopCat.of A.complement)).symm

/-- **The reduced integral homology of the complement**: for `q ≥ 0`, `H̃_q(M; ℤ)` is the product
over `x ≠ ⊤` of the reduced cohomology groups of the order complexes of the open intervals `(x, ⊤)`
in degree `codim (W x) - q - 2`. -/
theorem nonempty_reducedHomology_equiv (htop : A.space ⊤ = ⊤) (q : ℕ) :
    Nonempty ((augCellChains ℤ ℤ A.complementSimplices).homology (q + 1) ≃+
      ∀ x : Iio (⊤ : L), A.intervalCohomology x q) := by
  have := A.nonempty_complementSimplices
  cases q with
  | zero =>
    obtain ⟨e₁⟩ := nonempty_cellHomology_zero_addEquiv ℤ ℤ A.complementSimplices
    obtain ⟨e₂⟩ := nonempty_normalizedChains_singularHomology_equiv (TopCat.of A.complement) 0
    obtain ⟨e₃⟩ := A.nonempty_homology_zero_equiv htop
    have hfin : ∀ x : Iio (⊤ : L), Module.Finite ℤ (A.intervalCohomology x 0) := fun x =>
      finite_augCellCohomology ℤ (nerve (Ioo x.1 ⊤)ᵒᵈ) _
    have hfree : Module.Free ℤ (AlexanderDuality.singularHomology (ModuleCat.of ℤ ℤ) 0
      (TopCat.of A.complement)) := ModuleCat.free_singularHomology_zero _
    exact nonempty_addEquiv_pi_of_prod _ _ (fun x : Iio (⊤ : L) => A.intervalCohomology x 0)
      (e₂.symm.trans e₁) e₃
  | succ q =>
    obtain ⟨e₁⟩ := nonempty_augCellChains_homology_equiv ℤ ℤ A.complementSimplices q
    obtain ⟨e₂⟩ := nonempty_normalizedChains_singularHomology_equiv (TopCat.of A.complement) (q + 1)
    obtain ⟨e₃⟩ := A.nonempty_homology_equiv_of_pos htop (Nat.succ_pos q)
    exact ⟨(e₁.toAddEquiv.trans e₂).trans e₃⟩

/-- The augmented chains of the complement are homotopy equivalent to the product of the cochains of
the open intervals, read backwards. -/
theorem nonempty_homotopyEquiv_intervalComplex (htop : A.space ⊤ = ⊤) :
    Nonempty (HomotopyEquiv (augCellChains ℤ ℤ A.complementSimplices) A.intervalComplex) := by
  refine nonempty_homotopyEquiv_of_homology _ _ fun q => ?_
  cases q with
  | zero =>
    have := A.nonempty_complementSimplices
    have h₁ := subsingleton_augCellChains_homology_zero ℤ ℤ A.complementSimplices
    have h₂ := A.subsingleton_intervalComplex_homology_zero
    exact ⟨(ModuleCat.isZero_of_subsingleton _).iso (ModuleCat.isZero_of_subsingleton _)⟩
  | succ q =>
    obtain ⟨e₁⟩ := A.nonempty_reducedHomology_equiv htop q
    obtain ⟨e₂⟩ := A.nonempty_intervalComplex_homology_equiv q
    exact ⟨(linearEquivOfAdd (e₁.trans e₂.symm)).toModuleIso⟩

/-- **The formula of Goresky and MacPherson** for a system of subspaces: for every ring `R`, every
`R`-module `N` and `i ≥ 0`, the reduced cohomology `H̃ⁱ(M; N)` of the complement is the product over
the elements `x < ⊤` of the reduced homology groups `H̃_{codim (W x) - i - 2}(Δ(x, ⊤); N)` of the
order complexes of the open intervals. -/
theorem nonempty_augCellCohomology_complement_equiv (htop : A.space ⊤ = ⊤) (R : Type) [Ring R]
    (N : Type) [AddCommGroup N] [Module R N] (i : ℕ) :
    Nonempty (augCellCohomology R N A.complementSimplices i ≃ₗ[R]
      ∀ x : Iio (⊤ : L), augCellHomology R N (nerve (Ioo x.1 ⊤)ᵒᵈ) ((A.codim x : ℤ) - i - 2)) := by
  obtain ⟨e⟩ := A.nonempty_homotopyEquiv_intervalComplex htop
  obtain ⟨f⟩ := nonempty_homComplex_homology_equiv R N e (i + 1)
  have g := fun x : Iio (⊤ : L) =>
    (nonempty_homComplex_reversedCochains_equiv R N (nerve (Ioo x.1 ⊤)ᵒᵈ) (A.codim x) i).some
  exact ⟨augCellCohomologyNatEquiv R N _ (n := i + 1) (by push_cast; rfl) ≪≫ₗ
    ((homologyFunctor _ _ (i + 1)).mapIso
      (homAugCellChainsIso R N A.complementSimplices)).symm.toLinearEquiv ≪≫ₗ f ≪≫ₗ
        homPiComplexHomologyEquiv _ R N (i + 1) ≪≫ₗ LinearEquiv.piCongrRight g⟩

end FlatSystem

end TopComb
