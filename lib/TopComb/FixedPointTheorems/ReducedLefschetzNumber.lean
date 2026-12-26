module

public import TopComb.LefschetzFixedPoint.Overview
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Triangulable.FiniteCWType
public import TauCeti.Topology.Triangulable.Vertices

/-!
# The Lefschetz number on reduced homology

The Lefschetz number `L(f) = ∑ (-1)ⁿ tr (f | Hₙ(X; k))` of a map `f : X → X` is
`ContinuousMap.lefschetzNumber`. Some authors use reduced homology,

`Λ(f) = ∑ (-1)ⁿ tr (f | H̃ₙ(X; k))`,

which is `TopComb.reducedLefschetzNumber`. For a nonempty space of finite CW type, for instance a
compact triangulable space, `L(f) = Λ(f) + 1`
(`TopComb.lefschetzNumber_eq_reducedLefschetzNumber_add_one`). So `Λ(f) = 0` for maps that are
homotopic to a constant map and for all self-maps of an acyclic space, and the Lefschetz fixed point
theorem says that `f` has a fixed point if `Λ(f) ≠ -1`.

* `TopComb.reducedLefschetzNumber_eq_of_homotopic`: homotopy invariance;
* `TopComb.reducedLefschetzNumber_of_homotopic_const`,
  `TopComb.reducedLefschetzNumber_of_forall_isZero`: the two cases with `Λ(f) = 0`;
* `TauCeti.IsTriangulable.isENR`: compact triangulable spaces are Euclidean neighbourhood retracts;
* `TauCeti.IsTriangulable.exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one`: the Lefschetz
  fixed point theorem for compact triangulable spaces;
* `TauCeti.IsTriangulable.exists_isFixedPt_of_homotopic_const`,
  `TauCeti.IsTriangulable.exists_isFixedPt_of_forall_isZero`: maps homotopic to a constant map, and
  all self-maps of a `ℚ`-acyclic space, have fixed points.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 13.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti Module

universe v u

namespace TopComb

/-! ### Traces and split exact sequences -/

/-- Let `φ` be an endomorphism of `V` and `ψ` one of `W`, compatible with `i : W → V`, and let
`ε : V → k` be a functional with `ε ∘ φ = ε`. If `a : V → W` and `s : k → V` split `V` as the sum of
`W` and `k`, then `tr φ = tr ψ + 1`. -/
theorem trace_eq_trace_add_one {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] {φ : V →ₗ[k] V} {ψ : W →ₗ[k] W}
    {i : W →ₗ[k] V} {a : V →ₗ[k] W} {ε : V →ₗ[k] k} {s : k →ₗ[k] V}
    (hai : a ∘ₗ i = LinearMap.id) (hεs : ε ∘ₗ s = LinearMap.id)
    (hsum : i ∘ₗ a + s ∘ₗ ε = LinearMap.id) (hi : φ ∘ₗ i = i ∘ₗ ψ) (hε : ε ∘ₗ φ = ε) :
    LinearMap.trace k V φ = LinearMap.trace k W ψ + 1 := by
  have : FiniteDimensional k W := FiniteDimensional.of_injective i
    (Function.LeftInverse.injective (g := a) fun x => LinearMap.congr_fun hai x)
  calc LinearMap.trace k V φ = LinearMap.trace k V (φ ∘ₗ (i ∘ₗ a + s ∘ₗ ε)) := by
        rw [hsum, LinearMap.comp_id]
    _ = LinearMap.trace k V ((i ∘ₗ ψ) ∘ₗ a) + LinearMap.trace k V ((φ ∘ₗ s) ∘ₗ ε) := by
        rw [LinearMap.comp_add, map_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hi]
    _ = LinearMap.trace k W (a ∘ₗ i ∘ₗ ψ) + LinearMap.trace k k (ε ∘ₗ φ ∘ₗ s) := by
        rw [LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' (φ ∘ₗ s)]
    _ = LinearMap.trace k W ψ + 1 := by
        rw [← LinearMap.comp_assoc, hai, LinearMap.id_comp, ← LinearMap.comp_assoc, hε, hεs,
          LinearMap.trace_id, finrank_self, Nat.cast_one]

/-! ### The Lefschetz number on reduced homology -/

section Definition

variable (k : Type u) [Field k] {X : Type u} [TopologicalSpace X]

/-- The action of a map `f : X → X` on the reduced singular homology `H̃ₙ(X; k)`. -/
def reducedHomologyMap (n : ℕ) (f : C(X, X)) :
    (reducedSingularHomologyFunctor (ModuleCat.of k k) n).obj (TopCat.of X) →ₗ[k]
      (reducedSingularHomologyFunctor (ModuleCat.of k k) n).obj (TopCat.of X) :=
  ((reducedSingularHomologyFunctor (ModuleCat.of k k) n).map (TopCat.ofHom f)).hom

/-- **The Lefschetz number on reduced homology** of a map `f : X → X`: the alternating sum
`∑ (-1)ⁿ tr (f | H̃ₙ(X; k))` of the traces of `f` on the reduced singular homology. -/
def reducedLefschetzNumber (f : C(X, X)) : k :=
  ∑ᶠ n : ℕ, (-1) ^ n * LinearMap.trace k _ (reducedHomologyMap k n f)

variable {k}

/-- **Homotopy invariance** of the Lefschetz number on reduced homology. -/
theorem reducedLefschetzNumber_eq_of_homotopic {f g : C(X, X)} (H : f.Homotopic g) :
    reducedLefschetzNumber k f = reducedLefschetzNumber k g := by
  have h : ∀ n, reducedHomologyMap k n f = reducedHomologyMap k n g := fun n =>
    congrArg ModuleCat.Hom.hom (reducedSingularHomologyFunctor_map_eq_of_homotopy
      (ModuleCat.of k k) (f := TopCat.ofHom f) (g := TopCat.ofHom g) H.some n)
  simp only [reducedLefschetzNumber, h]

/-- If the reduced homology of `X` vanishes, then `Λ(f) = 0` for every self-map `f`. -/
theorem reducedLefschetzNumber_of_forall_isZero
    (h : ∀ n, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) n).obj (TopCat.of X)))
    (f : C(X, X)) : reducedLefschetzNumber k f = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  have := ModuleCat.isZero_iff_subsingleton.1 (h n)
  rw [Subsingleton.elim (reducedHomologyMap k n f) 0, map_zero, mul_zero]

/-- `Λ(f) = 0` for a map `f` that is homotopic to a constant map. -/
theorem reducedLefschetzNumber_of_homotopic_const {f : C(X, X)} {x : X}
    (hf : f.Homotopic (ContinuousMap.const X x)) : reducedLefschetzNumber k f = 0 := by
  rw [reducedLefschetzNumber_eq_of_homotopic hf]
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  -- the constant map factors through a point
  have h : reducedHomologyMap k n (ContinuousMap.const X x) = 0 := by
    let c : TopCat.of X ⟶ TopCat.of PUnit.{u + 1} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
    let s : TopCat.of PUnit.{u + 1} ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const PUnit x)
    have h1 : (reducedSingularHomologyFunctor (ModuleCat.of k k) n).map (c ≫ s) = 0 := by
      rw [Functor.map_comp, (isZero_reducedSingularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of k k) (TopCat.of PUnit.{u + 1}) n).eq_of_src
          ((reducedSingularHomologyFunctor (ModuleCat.of k k) n).map s) 0, comp_zero]
    exact congrArg ModuleCat.Hom.hom h1
  rw [h, map_zero, mul_zero]

/-- In positive degrees the traces on homology and on reduced homology agree. -/
theorem trace_reducedHomologyMap_succ (n : ℕ) (f : C(X, X)) :
    LinearMap.trace k _ (reducedHomologyMap k (n + 1) f) =
      LinearMap.trace k _ (ContinuousMap.singularHomologyMap k (n + 1) f) :=
  trace_hom_eq_of_iso ((reducedSingularHomologySuccIso (ModuleCat.of k k) n).app (TopCat.of X))
    ((reducedSingularHomologySuccIso (ModuleCat.of k k) n).hom.naturality (TopCat.ofHom f))

/-- In degree `0` the trace on the homology of a nonempty space is larger by `1` than the trace on
the reduced homology. -/
theorem trace_singularHomologyMap_zero [Nonempty X]
    [FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology 0)] (f : C(X, X)) :
    LinearMap.trace k _ (ContinuousMap.singularHomologyMap k 0 f) =
      LinearMap.trace k _ (reducedHomologyMap k 0 f) + 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let R := ModuleCat.of k k
  let Y := TopCat.of X
  let e := singularHomology₀SplitIso R (X := Y) x
  have h1 : (reducedSingularHomologyι R 0).app Y ≫ e.hom ≫ biprod.fst = 𝟙 _ := by
    rw [← inl_singularHomology₀SplitIso_inv R (X := Y) x, Category.assoc, e.inv_hom_id_assoc,
      biprod.inl_fst]
  have h2 : singularHomology₀Section R (X := Y) x ≫ Y.singularHomology₀ε R = 𝟙 _ := by simp
  have h3 : (e.hom ≫ biprod.fst) ≫ (reducedSingularHomologyι R 0).app Y +
      Y.singularHomology₀ε R ≫ singularHomology₀Section R (X := Y) x = 𝟙 _ := by
    rw [← inl_singularHomology₀SplitIso_inv R (X := Y) x,
      ← inr_singularHomology₀SplitIso_inv R (X := Y) x,
      ← singularHomology₀SplitIso_hom_snd R (X := Y) x]
    simp only [Category.assoc]
    rw [← Preadditive.comp_add, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
      ← Preadditive.add_comp, biprod.total, Category.id_comp, Iso.hom_inv_id]
  have h4 := (reducedSingularHomologyι R 0).naturality (TopCat.ofHom f)
  have h5 := singularHomologyMap_singularHomology₀ε R (TopCat.ofHom f)
  exact trace_eq_trace_add_one (k := k)
    (i := ((reducedSingularHomologyι R 0).app Y).hom) (a := (e.hom ≫ biprod.fst).hom)
    (ε := (Y.singularHomology₀ε R).hom) (s := (singularHomology₀Section R (X := Y) x).hom)
    (congrArg ModuleCat.Hom.hom h1) (congrArg ModuleCat.Hom.hom h2)
    (congrArg ModuleCat.Hom.hom h3) (congrArg ModuleCat.Hom.hom h4).symm
    (congrArg ModuleCat.Hom.hom h5)

/-- **The two Lefschetz numbers**: for a self-map `f` of a nonempty space of finite CW type
`L(f) = Λ(f) + 1`, where `Λ(f)` is the alternating sum of the traces on reduced homology. -/
theorem lefschetzNumber_eq_reducedLefschetzNumber_add_one [FiniteCWType X] [Nonempty X]
    (f : C(X, X)) : f.lefschetzNumber k = reducedLefschetzNumber k f + 1 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_isZero_singularHomology_of_finiteCWType (X := X) (M := ModuleCat.of k k))
  have hs : ∀ n ∉ Finset.range (N + 1),
      Subsingleton (((singularChains k).obj (TopCat.of X)).homology n) := fun n hn =>
    ModuleCat.isZero_iff_subsingleton.1 (hN n (by simp at hn; omega))
  have hred : reducedLefschetzNumber k f = ∑ n ∈ Finset.range (N + 1),
      (-1) ^ n * LinearMap.trace k _ (reducedHomologyMap k n f) := by
    refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
    by_contra h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h)
    have := hs (m + 1) h
    refine hn ?_
    dsimp only
    rw [trace_reducedHomologyMap_succ,
      Subsingleton.elim (ContinuousMap.singularHomologyMap k (m + 1) f) 0, map_zero, mul_zero]
  rw [ContinuousMap.lefschetzNumber_eq_sum hs, hred, Finset.sum_range_succ', Finset.sum_range_succ',
    trace_singularHomologyMap_zero, pow_zero, one_mul, one_mul, add_assoc]
  simp only [trace_reducedHomologyMap_succ]

end Definition

end TopComb

/-! ### Compact triangulable spaces -/

namespace TauCeti.IsTriangulable

open TopComb Function

/-- **Compact triangulable spaces are Euclidean neighbourhood retracts.** -/
theorem isENR {X : Type u} [TopologicalSpace X] [CompactSpace X] (h : IsTriangulable.{v} X) :
    IsENR X := by
  obtain ⟨ι, K, ⟨e⟩⟩ := (isTriangulable_iff.{0} X).1 h.lift_of_compactSpace
  have := e.symm.compactSpace
  have : Finite ι := K.compactSpace_realization_iff_finite.1 inferInstance
  exact (isENR_realization_of_finite K).of_homeomorph e

/-- **Maps homotopic to a constant map** of a compact triangulable space have fixed points
(Björner, *Topological methods*, Corollary 13.4(a)). -/
theorem exists_isFixedPt_of_homotopic_const {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (h : IsTriangulable.{v} X) (f : C(X, X)) {x : X}
    (hf : f.Homotopic (ContinuousMap.const X x)) : ∃ y, IsFixedPt f y := by
  obtain ⟨Z, _, hZ, ⟨e⟩⟩ := h.isENR.exists_homeomorph_type
  have := e.compactSpace
  obtain ⟨z, hz⟩ := hZ.exists_isFixedPt_of_homotopic_const
    ((e : C(X, Z)).comp (f.comp (e.symm : C(Z, X)))) (x := e x)
    (.comp (.refl (e : C(X, Z))) (hf.comp (.refl (e.symm : C(Z, X)))))
  exact ⟨e.symm z, e.injective (by simpa [IsFixedPt] using hz)⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The Lefschetz fixed point theorem for compact triangulable spaces** (S. Lefschetz, H. Hopf;
Björner, *Topological methods*, Theorem 13.3). Let `k` be a field of characteristic zero. A map
`f : X → X` with `Λ(f) ≠ -1`, where `Λ(f) = ∑ (-1)ⁿ tr (f | H̃ₙ(X; k))`, has a fixed point. -/
theorem exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one [Nonempty X]
    (h : IsTriangulable.{v} X) {k : Type} [Field k] [CharZero k] (f : C(X, X))
    (hf : reducedLefschetzNumber k f ≠ -1) : ∃ x, IsFixedPt f x := by
  have := h.finiteCWType
  refine h.isENR.exists_isFixedPt_of_lefschetzNumber_ne_zero (k := k) f ?_
  rwa [lefschetzNumber_eq_reducedLefschetzNumber_add_one, Ne, add_eq_zero_iff_eq_neg]

/-- **Acyclic spaces have the fixed point property**: every self-map of a nonempty compact
triangulable space whose reduced rational homology vanishes has a fixed point (Björner, *Topological
methods*, Corollary 13.4(b)). -/
theorem exists_isFixedPt_of_forall_isZero [Nonempty X] (h : IsTriangulable.{v} X)
    (hX : ∀ n, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) n).obj (TopCat.of X)))
    (f : C(X, X)) : ∃ x, IsFixedPt f x := by
  refine h.exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one (k := ℚ) f ?_
  rw [reducedLefschetzNumber_of_forall_isZero hX]
  norm_num

end TauCeti.IsTriangulable
