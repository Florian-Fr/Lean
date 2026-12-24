module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber
public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
public import TauCeti.Algebra.Homology.ModuleCat.HopfTrace

/-!
# Lefschetz numbers of maps which permute the cells

Let `C` be a finite CW complex and `f : C → C` a map which carries the characteristic map of each
`n`-cell `i` onto the characteristic map of an `n`-cell `σₙ(i)`. Then the Lefschetz number of `f`,
over any field, is the alternating number of the cells with `σₙ(i) = i`:
`L(f) = ∑ₙ (-1)ⁿ |{i | σₙ(i) = i}|` (`lefschetzNumber_eq_finsum_fixed_cells`).

On cellular chains `f` permutes the basis vectors, so that its trace in degree `n` is the number of
fixed cells, and the Hopf trace formula and the natural comparison of cellular and singular homology
give the result.

The file also contains the invariance of Lefschetz numbers under conjugation by homeomorphisms
(`lefschetzNumber_homeomorph_conj`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Metric Module Topology Topology.RelCWComplex TauCeti

namespace TopComb

universe u

section Trace

variable {k : Type u} [Field k]

/-- Endomorphisms of vector spaces which correspond under an isomorphism have the same trace. -/
theorem trace_hom_eq_of_iso {V W : ModuleCat.{u} k} (e : V ≅ W) {f : V ⟶ V} {g : W ⟶ W}
    (h : f ≫ e.hom = e.hom ≫ g) : LinearMap.trace k V f.hom = LinearMap.trace k W g.hom := by
  have hg : g = e.inv ≫ f ≫ e.hom := by rw [h, Iso.inv_hom_id_assoc]
  have : g.hom = e.toLinearEquiv.conj f.hom := by
    rw [hg]
    rfl
  rw [this, LinearMap.trace_conj']

/-- The trace of a linear map which permutes a basis, `b i ↦ b (σ i)`, is the number of the fixed
basis vectors. -/
theorem trace_eq_card_fixed_basis {ι V : Type*} [Finite ι] [AddCommGroup V] [Module k V]
    (b : Basis ι k V) (f : V →ₗ[k] V) (σ : ι → ι) (h : ∀ i, f (b i) = b (σ i)) :
    LinearMap.trace k V f = (Nat.card {i // σ i = i} : k) := by
  classical
  have := Fintype.ofFinite ι
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

end Trace

section Conj

variable (k : Type u) [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Self-maps which correspond under a homeomorphism have the same Lefschetz number. -/
theorem lefschetzNumber_homeomorph_conj (e : X ≃ₜ Y) (f : C(X, X)) (g : C(Y, Y))
    (h : ∀ x, e (f x) = g (e x)) : f.lefschetzNumber k = g.lefschetzNumber k := by
  rw [ContinuousMap.lefschetzNumber_def, ContinuousMap.lefschetzNumber_def]
  refine finsum_congr fun n => congrArg _ ?_
  refine trace_hom_eq_of_iso (((singularChains k) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) _ n).mapIso (TopCat.isoOfHomeo e)) ?_
  have hc : TopCat.ofHom f ≫ (TopCat.isoOfHomeo e).hom =
      (TopCat.isoOfHomeo e).hom ≫ TopCat.ofHom g := by
    ext x
    exact h x
  exact (((singularChains k) ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map_comp
    _ _).symm.trans ((congrArg _ hc).trans (((singularChains k) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map_comp _ _))

end Conj

section Cells

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
  [CWComplex C] [RelCWComplex.Finite C]

/-- **The Lefschetz number of a map which permutes the cells.** Let `C` be a finite CW complex and
`f` a self-map with `f ∘ φᵢ = φ_{σ(i)}` for the characteristic maps `φᵢ`. Then
`L(f) = ∑ₙ (-1)ⁿ |{i | σₙ(i) = i}|`. -/
theorem lefschetzNumber_eq_finsum_fixed_cells (f : C(C, C)) (σ : ∀ n, cell C n → cell C n)
    (hσ : ∀ (n : ℕ) (i : cell C n), ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ∀ hx : map n i x ∈ C,
      (f ⟨map n i x, hx⟩).1 = map n (σ n i) x) :
    f.lefschetzNumber k = ((∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card {i // σ n i = i} : ℤ) : k) := by
  have hfin : Finite (Σ n, cell C n) := RelCWComplex.finite_cells_of_finite
  have hfin' : ∀ n, Finite (cell C n) := fun n =>
    Finite.of_injective (Sigma.mk n) sigma_mk_injective
  have hf : IsCellular C C (TopCat.ofHom f) :=
    isCellular_of_map_eq C C (fun _ hx => hx.elim) fun n i => ⟨σ n i, hσ n i⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (FiniteDimensional.eventually_isEmpty_cell
    (C := C) (D := (∅ : Set X)))
  let R : ModuleCat.{u} k := ModuleCat.of k k
  let K := cellularChainComplex C R
  let φ : K ⟶ K := cellularChainComplexMap C C hf R
  have hK : ∀ n, IsEmpty (cell C n) → IsZero (K.X n) := fun n hn => by
    change IsZero ((cellularChainComplex C R).X n)
    rw [cellularChainComplex_X]
    exact isZero_cellularChainGroup C n R
  have htr : ∀ n, LinearMap.trace k (K.X n) (φ.f n).hom = (Nat.card {i // σ n i = i} : k) := by
    intro n
    have hX := cellularChainComplex_X C R n
    have h1 : (φ.f n) ≫ (eqToIso hX).hom = (eqToIso hX).hom ≫ cellularChainGroupMap C C hf R n := by
      change (cellularChainComplexMap C C hf R).f n ≫ _ = _
      rw [cellularChainComplexMap_f]
      simp
    rw [trace_hom_eq_of_iso _ h1]
    exact trace_eq_card_fixed_basis (cellularChainBasis C k n) _ (σ n) fun i =>
      cellularChainGroupMap_cellularChainBasis C C hf k (hσ n i)
  have hmod : ∀ n, Module.Finite k (K.X n) := fun n => by
    have h2 : Module.Finite k (cellularChainGroup C R n : ModuleCat k) :=
      Module.Finite.of_basis (cellularChainBasis C k n)
    exact Module.Finite.equiv (eqToIso (cellularChainComplex_X C R n)).toLinearEquiv.symm
  have hH : ∀ n, LinearMap.trace k _ (HomologicalComplex.homologyMap φ n).hom =
      LinearMap.trace k _ (ContinuousMap.singularHomologyMap k n f) := fun n =>
    trace_hom_eq_of_iso (cellularSingularHomologyIsoOfCWComplex C R n)
      (cellularSingularHomologyIsoOfCWComplex_hom_naturality C C hf R n)
  have hd : K.d (N + 1) N = 0 := (hK (N + 1) (hN _ (Nat.le_succ N))).eq_of_src _ _
  have hopf := ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap φ
    (fun i _ => hmod i) hd
  rw [ContinuousMap.lefschetzNumber_eq_sum (s := Finset.range (N + 1)) (fun n hn => ?_)]
  · rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1)) _ fun n hn => ?_, Int.cast_sum]
    · refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_)
        (hopf.symm.trans (Finset.sum_congr rfl fun n _ => ?_))
      · rw [hH]
      · rw [htr]
        push_cast
        rfl
    · by_contra hn'
      have := hN n (Nat.le_of_succ_le (by simpa using hn'))
      exact hn (by simp)
  · have := hN n (Nat.le_of_succ_le (by simpa using hn))
    have h3 := isZero_singularHomology_of_isEmpty_cell (C := C) R n
    exact ModuleCat.isZero_iff_subsingleton.1 h3

end Cells

end TopComb
