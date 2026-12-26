module

public import TopComb.AdditiveInvariant.PointedClasses.FixedInducedComplexes
public import TopComb.Arrangement.ChainConeCohomology
public import TopComb.EquivariantHomotopy.LefschetzIndex.DegreeFormula
public import TopComb.EulerCharacteristicBundles.ProductFormula
public import TopComb.GCW.ClassicalCW
public import TopComb.GCW.Lefschetz.CellPermutation
public import TopComb.Smith.Singular

/-!
# The Lefschetz fixed point theorem

Let `X` be a compact Euclidean neighbourhood retract, for instance a finite simplicial complex or a
finite CW complex, and let `f : X → X` be a map. The Lefschetz number of `f` is
`L(f) = ∑ (-1)ⁱ Tr(f_*; Hᵢ(X; ℚ))`.

* `TopComb.IsENR.exists_isFixedPt_of_lefschetzNumber_ne_zero`: **if `L(f) ≠ 0`, then `f` has a fixed
  point**, for Lefschetz numbers over any field of characteristic zero.
* `TopComb.exists_isFixedPt_realization_of_lefschetzNumber_ne_zero`,
  `TopComb.exists_isFixedPt_of_lefschetzNumber_ne_zero_of_cwComplex`: the theorem for finite
  simplicial complexes and for finite CW complexes.
* `TopComb.IsENR.exists_isFixedPt_of_homotopic_const`: a map that is homotopic to a constant map has
  a fixed point.
* `TopComb.IsENR.exists_isFixedPt_of_isSingularAcyclic`: every self-map of a `ℚ`-acyclic space has a
  fixed point; `TopComb.IsENR.exists_isFixedPt_of_contractibleSpace` is the case of contractible
  spaces, in every universe.
* `TopComb.IsENR.exists_isFixedPt_of_homotopic_id`: if the Euler characteristic of `X` is not zero,
  then every map that is homotopic to the identity has a fixed point.

The proof: let `X` be a subset of a vector space `E` with a retraction `r : U → X` of a
neighbourhood, and let `f` have no fixed points. Then the map `(u, s) ↦ (u - f (r u), s)` from
`U × ℝ²` to `E × ℝ²` has no zeros, and neither has the straight homotopy from this map to the
constant map with the value `(0, 1)`. So `L(f)` is the degree of a constant map of the sphere, by
`TopComb.selfMapDegree_eq_lefschetzNumber`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Theorem 13.3 and Corollary 13.4.
* A. Dold, *Fixed point index and fixed point theorem for Euclidean neighborhood retracts*,
  Topology 4 (1965), 1–8.
* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Section II.5.
-/

@[expose] public section

noncomputable section

open Set Module Function OnePoint Topology TauCeti

namespace TopComb

universe u

/-! ### Sets with a neighbourhood retraction -/

section Subset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X U : Set E}

/-- **The Lefschetz fixed point theorem** for a compact set `X` with a retraction `r : U → X` of an
open neighbourhood in a finite-dimensional space: a map without fixed points has Lefschetz number
`0`. -/
theorem lefschetzNumber_eq_zero_of_neighborhoodRetraction (hX : IsCompact X) (hU : IsOpen U)
    (hXU : X ⊆ U) (r : C(U, X)) (hr : ∀ u : U, ∀ h : (u : E) ∈ X, r u = ⟨u, h⟩) (f : C(X, X))
    (hf : ∀ x, f x ≠ x) : f.lefschetzNumber ℚ = 0 := by
  -- the set `X × 0` in `E × ℝ²`
  let X' : Set (E × (ℝ × ℝ)) := X ×ˢ {0}
  let U' : Set (E × (ℝ × ℝ)) := Prod.fst ⁻¹' U
  let e : X ≃ₜ X' :=
    { toFun := fun x ↦ ⟨(x, 0), x.2, rfl⟩
      invFun := fun x ↦ ⟨x.1.1, x.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.2.2.symm)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let p : C(U', U) := ⟨fun u ↦ ⟨u.1.1, u.2⟩, by fun_prop⟩
  let r' : C(U', X') := (e : C(X, X')).comp (r.comp p)
  let f' : C(X', X') := (e : C(X, X')).comp (f.comp (e.symm : C(X', X)))
  have hne : ∀ u : U, (u : E) - f (r u) ≠ 0 := by
    intro u h
    have h₁ : (u : E) = f (r u) := sub_eq_zero.1 h
    have h₂ : (u : E) ∈ X := h₁ ▸ (f (r u)).2
    refine hf ⟨u, h₂⟩ (Subtype.ext ?_)
    rw [← hr u h₂]
    exact (h₁.symm.trans (congrArg Subtype.val (hr u h₂).symm))
  let c : E × (ℝ × ℝ) := (0, (0, 1))
  have hc : c ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun z ↦ z.2.2) h)
  -- the straight homotopy to a constant map
  let H : (ContinuousMap.const U' c).Homotopy (PairHomology.subRetraction r' f') :=
    { toFun := fun q ↦ (1 - (q.1 : ℝ)) • c + (q.1 : ℝ) • PairHomology.subRetraction r' f' q.2
      continuous_toFun := by fun_prop
      map_zero_left := fun u ↦ by simp
      map_one_left := fun u ↦ by simp }
  have hH : ∀ t, ∀ u : U', H (t, u) ≠ 0 := by
    intro t u h
    have h₁ : (1 - (t : ℝ)) • c + (t : ℝ) • PairHomology.subRetraction r' f' u = 0 := h
    have h₂ := congrArg Prod.fst h₁
    have h₃ : (t : ℝ) • ((p u : E) - f (r (p u))) = 0 := by
      simpa [c, PairHomology.subRetraction, p, r', f', e] using h₂
    rcases smul_eq_zero.1 h₃ with h₄ | h₄
    · rw [h₄] at h₁
      exact hc (by simpa using h₁)
    · exact hne _ h₄
  have key := selfMapDegree_eq_lefschetzNumber (E := E × (ℝ × ℝ)) (n := finrank ℝ E + 2)
    (by simp) (by omega) (hX.prod isCompact_singleton) (hU.preimage continuous_fst)
    (fun x hx ↦ hXU hx.1) r' (fun u h ↦ Subtype.ext (Prod.ext
      (congrArg Subtype.val (hr (p u) h.1)) h.2.symm)) f'
    (ContinuousMap.const _ (c : OnePoint (E × (ℝ × ℝ)))) (ContinuousMap.const U' c) (fun _ ↦ rfl)
    (fun z hz ↦ absurd (OnePoint.coe_injective hz) hc) H fun t u _ ↦ hH t u
  rw [selfMapDegree_const (by omega), Int.cast_zero] at key
  rw [key]
  exact lefschetzNumber_homeomorph_conj ℚ e f f' fun x ↦ by simp [f']

end Subset

/-! ### Euclidean neighbourhood retracts -/

namespace IsENR

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The Lefschetz fixed point theorem**: a self-map of a compact Euclidean neighbourhood retract
without fixed points has Lefschetz number `0`. -/
theorem lefschetzNumber_eq_zero (h : IsENR X) (k : Type) [Field k] [CharZero k] (f : C(X, X))
    (hf : ∀ x, f x ≠ x) : f.lefschetzNumber k = 0 := by
  suffices hℚ : f.lefschetzNumber ℚ = 0 by
    rw [h.lefschetzNumber_eq_cech k, ← h.lefschetzNumber_rat_eq_cech, hℚ, Rat.cast_zero]
  have key : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (Y U : Set E) (_ : X ≃ₜ Y) (r : C(U, Y)), IsOpen U ∧ Y ⊆ U ∧
        ∀ u : U, ∀ h : (u : E) ∈ Y, r u = ⟨u, h⟩ := by
    rcases h with h | ⟨N, e, U, r, he, hU, hsub, hrc, hr⟩
    · refine ⟨ℝ, inferInstance, inferInstance, inferInstance, ∅, ∅, Homeomorph.empty,
        ContinuousMap.id _, isOpen_empty, subset_rfl, fun _ _ ↦ rfl⟩
    · refine ⟨_, inferInstance, inferInstance, inferInstance, range e, U, he.toHomeomorph,
        ⟨fun u ↦ ⟨e (r u), mem_range_self _⟩, ?_⟩, hU, hsub, ?_⟩
      · exact (he.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hrc)).subtype_mk _
      · rintro ⟨u, hu⟩ hx
        obtain ⟨x, rfl⟩ : ∃ x, e x = u := hx
        exact Subtype.ext (congrArg e (hr x))
  obtain ⟨E, _, _, _, Y, U, e, r, hU, hYU, hr⟩ := key
  have hY : IsCompact Y := isCompact_iff_compactSpace.2 e.compactSpace
  let f' : C(Y, Y) := (e : C(X, Y)).comp (f.comp (e.symm : C(Y, X)))
  rw [lefschetzNumber_homeomorph_conj ℚ e f f' fun x ↦ by simp [f']]
  refine lefschetzNumber_eq_zero_of_neighborhoodRetraction hY hU hYU r hr f' fun y hy ↦ ?_
  exact hf (e.symm y) (e.injective (by simpa [f'] using hy))

/-- **The Lefschetz fixed point theorem**: a self-map of a compact Euclidean neighbourhood retract
whose Lefschetz number is not zero has a fixed point. -/
theorem exists_isFixedPt_of_lefschetzNumber_ne_zero (h : IsENR X) {k : Type} [Field k] [CharZero k]
    (f : C(X, X)) (hf : f.lefschetzNumber k ≠ 0) : ∃ x, IsFixedPt f x := by
  by_contra! hx
  exact hf (h.lefschetzNumber_eq_zero k f hx)

/-- The constant maps of a nonempty space with finite-dimensional homology have Lefschetz number
`1`. -/
theorem _root_.TopComb.lefschetzNumber_const {k X : Type} [Field k] [TopologicalSpace X]
    [∀ n, FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology n)] (x : X) :
    (ContinuousMap.const X x).lefschetzNumber k = 1 := by
  have hu : ∀ n, FiniteDimensional k
      (((singularChains k).obj (TopCat.of Unit)).homology n) := fun n ↦ by
    infer_instance
  exact (ContinuousMap.lefschetzNumber_comp_comm (k := k) (ContinuousMap.const X ())
    (ContinuousMap.const Unit x)).trans (ContinuousMap.lefschetzNumber_of_contractibleSpace _)

/-- **Maps homotopic to a constant map** of a compact Euclidean neighbourhood retract have a fixed
point (Björner, *Topological methods*, Corollary 13.4(a)). -/
theorem exists_isFixedPt_of_homotopic_const (h : IsENR X) (f : C(X, X)) {x : X}
    (hf : f.Homotopic (ContinuousMap.const X x)) : ∃ x, IsFixedPt f x := by
  have := h.finite_singularHomology_rat
  refine h.exists_isFixedPt_of_lefschetzNumber_ne_zero (k := ℚ) f ?_
  rw [ContinuousMap.lefschetzNumber_eq_of_homotopic hf, lefschetzNumber_const]
  exact one_ne_zero

/-- If the Euler characteristic of a compact Euclidean neighbourhood retract is not zero, then every
map that is homotopic to the identity has a fixed point. -/
theorem exists_isFixedPt_of_homotopic_id (h : IsENR X) (hχ : Cech.eulerChar X ∅ ≠ 0) (f : C(X, X))
    (hf : f.Homotopic (ContinuousMap.id X)) : ∃ x, IsFixedPt f x := by
  refine h.exists_isFixedPt_of_lefschetzNumber_ne_zero (k := ℚ) f ?_
  rw [ContinuousMap.lefschetzNumber_eq_of_homotopic hf, h.lefschetzNumber_id_eq_eulerChar]
  exact_mod_cast hχ

/-- Every self-map of a space that is acyclic over a field `k` has Lefschetz number `1` over
`k`. -/
theorem _root_.TopComb.lefschetzNumber_of_isSingularAcyclic {k X : Type} [Field k]
    [TopologicalSpace X] (h : Smith.IsSingularAcyclic k X) (f : C(X, X)) :
    f.lefschetzNumber k = 1 := by
  obtain ⟨hpos, ⟨e₀⟩⟩ := h
  have hfin : finrank k (Smith.singularHomologyModule k X 0) = 1 := by
    rw [e₀.finrank_eq, finrank_self]
  have : FiniteDimensional k (Smith.singularHomologyModule k X 0) := e₀.symm.finiteDimensional
  obtain ⟨x⟩ : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have h₀ : Subsingleton (Smith.singularHomologyModule k X 0) :=
      ModuleCat.isZero_iff_subsingleton.1
        (TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of k k) (TopCat.of X))
    exact absurd hfin (by rw [finrank_zero_of_subsingleton]; exact zero_ne_one)
  let c : C(X, Unit) := ContinuousMap.const X ()
  let s : C(Unit, X) := ContinuousMap.const Unit x
  have hcs : ∀ n y, ContinuousMap.singularHomologyMap k n c
      (ContinuousMap.singularHomologyMap k n s y) = y := fun n y ↦ by
    rw [← LinearMap.comp_apply, ← ContinuousMap.singularHomologyMap_comp']
    exact LinearMap.congr_fun (ContinuousMap.singularHomologyMap_id') y
  have hsurj : ∀ n, Surjective (ContinuousMap.singularHomologyMap k n c) := fun n y ↦ ⟨_, hcs n y⟩
  have hU : ∀ n, Subsingleton (((singularChains k).obj (TopCat.of Unit)).homology (n + 1)) :=
    fun n ↦ by
      have : Subsingleton (((singularChains k).obj (TopCat.of X)).homology (n + 1)) := hpos n
      exact (hsurj (n + 1)).subsingleton
  -- the homology of a point is not zero in degree `0`
  have hX : ∀ n ∉ ({0} : Finset ℕ), Subsingleton
      (((singularChains k).obj (TopCat.of X)).homology n) := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    exact hpos m
  have hU' : ∀ n ∉ ({0} : Finset ℕ), Subsingleton
      (((singularChains k).obj (TopCat.of Unit)).homology n) := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    exact hU m
  have hid := ContinuousMap.lefschetzNumber_of_contractibleSpace (k := k) (ContinuousMap.id Unit)
  rw [ContinuousMap.lefschetzNumber_eq_sum hU', Finset.sum_singleton, pow_zero, one_mul,
    ContinuousMap.singularHomologyMap_id'] at hid
  have hne : Nontrivial (((singularChains k).obj (TopCat.of Unit)).homology 0) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim LinearMap.id 0, map_zero] at hid
    exact zero_ne_one hid
  have hfin' : finrank k (((singularChains k).obj (TopCat.of X)).homology 0) = 1 := hfin
  have : FiniteDimensional k (((singularChains k).obj (TopCat.of X)).homology 0) := this
  have : FiniteDimensional k (((singularChains k).obj (TopCat.of Unit)).homology 0) :=
    Module.Finite.of_surjective _ (hsurj 0)
  have hinj : Injective (ContinuousMap.singularHomologyMap k 0 c) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm ?_ ?_)).2
      (hsurj 0)
    · rw [hfin']
      exact finrank_pos
    · exact LinearMap.finrank_le_finrank_of_surjective (hsurj 0)
  have hf : ContinuousMap.singularHomologyMap k 0 f = LinearMap.id := by
    refine LinearMap.ext fun y ↦ hinj ?_
    rw [← LinearMap.comp_apply, ← ContinuousMap.singularHomologyMap_comp']
    rfl
  rw [ContinuousMap.lefschetzNumber_eq_sum hX, Finset.sum_singleton, pow_zero, one_mul, hf,
    LinearMap.trace_id, hfin', Nat.cast_one]

/-- **Acyclic spaces have the fixed point property**: every self-map of a compact Euclidean
neighbourhood retract that is acyclic over `ℚ` has a fixed point (Björner, *Topological methods*,
Corollary 13.4(b)). -/
theorem exists_isFixedPt_of_isSingularAcyclic (h : IsENR X) (hX : Smith.IsSingularAcyclic ℚ X)
    (f : C(X, X)) : ∃ x, IsFixedPt f x := by
  refine h.exists_isFixedPt_of_lefschetzNumber_ne_zero (k := ℚ) f ?_
  rw [lefschetzNumber_of_isSingularAcyclic hX]
  exact one_ne_zero

/-- **Contractible spaces**: every self-map of a contractible compact Euclidean neighbourhood
retract has a fixed point. For balls this is Brouwer's theorem. -/
theorem exists_isFixedPt_of_contractibleSpace {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [ContractibleSpace X] (h : IsENR X) (f : C(X, X)) : ∃ x, IsFixedPt f x := by
  obtain ⟨Z, _, hZ, ⟨e⟩⟩ := h.exists_homeomorph_type
  have := e.compactSpace
  have : ContractibleSpace Z := e.symm.contractibleSpace
  obtain ⟨z, hz⟩ := hZ.exists_isFixedPt_of_lefschetzNumber_ne_zero (k := ℚ)
    ((e : C(X, Z)).comp (f.comp (e.symm : C(Z, X))))
    (by rw [ContinuousMap.lefschetzNumber_of_contractibleSpace]; exact one_ne_zero)
  exact ⟨e.symm z, e.injective (by simpa [IsFixedPt] using hz)⟩

end IsENR

/-! ### Finite complexes -/

/-- **The Lefschetz fixed point theorem for finite simplicial complexes** (S. Lefschetz, H. Hopf;
Björner, *Topological methods*, Theorem 13.3). Let `K` be a finite simplicial complex. If the
Lefschetz number of a map `f : |K| → |K|` over a field of characteristic zero is not zero, then `f`
has a fixed point. The map need not be simplicial. -/
theorem exists_isFixedPt_realization_of_lefschetzNumber_ne_zero {V : Type} [Finite V]
    (K : AbstractSimplicialComplex V) {k : Type} [Field k] [CharZero k]
    (f : C(K.Realization, K.Realization)) (hf : f.lefschetzNumber k ≠ 0) :
    ∃ x, IsFixedPt f x := by
  have := K.compactSpace_realization_of_finite_faces (toFinite _)
  exact (isENR_realization_of_finite K).exists_isFixedPt_of_lefschetzNumber_ne_zero f hf

section CW

variable (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)]

/-- **Finite CW complexes are Euclidean neighbourhood retracts**, and they are compact. -/
theorem compactSpace_and_isENR_of_finite_cwComplex : CompactSpace X ∧ IsENR X := by
  have hX : CompactSpace X :=
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set X)))
  have : ContinuousSMul Unit X := ⟨continuous_snd⟩
  let K : GCWComplex Unit (univ : Set X) := IsCellularAction.toGCWComplex
    { smul_openCell := fun _ _ i ↦ ⟨i, Set.image_id _⟩
      eq_of_smul_openCell := fun g _ _ _ x _ ↦ by rw [Subsingleton.elim g 1, one_smul] }
  have : Finite K.Cells := K.finite_cells_of_compactSpace
  exact ⟨hX, (K.isGENR_of_finite (isFiniteDimRealLieGroup_of_finite_discrete Unit)).isENR⟩

variable {X}

/-- **The Lefschetz fixed point theorem for finite CW complexes**: if the Lefschetz number of a
self-map of a finite CW complex over a field of characteristic zero is not zero, then the map has a
fixed point. -/
theorem exists_isFixedPt_of_lefschetzNumber_ne_zero_of_cwComplex {k : Type} [Field k] [CharZero k]
    (f : C(X, X)) (hf : f.lefschetzNumber k ≠ 0) : ∃ x, IsFixedPt f x := by
  obtain ⟨_, h⟩ := compactSpace_and_isENR_of_finite_cwComplex X
  exact h.exists_isFixedPt_of_lefschetzNumber_ne_zero f hf

end CW

end TopComb
