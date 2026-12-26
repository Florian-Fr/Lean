module

public import TopComb.IndexClasses.AffineCopies
public import TopComb.IndexClasses.Bundles
public import TopComb.IndexClasses.ProductIndex

@[expose] public section

/-!
# The index and the characteristic functionals of a cycle

Let `ξ` be a normalized bundle of rank `r` over a space `K`, and let `X` be a real vector space of
dimension `n` with a generator `u`. A *cycle* for `ξ` is a map `c : X → Th(ξ)` to the Thom space
that is transverse to the zero section and has the value `∞` outside a bounded set
(`TopComb.IndexClasses.IsCycle`). Its zero set `Y` is a closed oriented manifold of dimension
`d = n - r`, with a map `Y → K` that pulls `ξ` back to the normal bundle.

* `TopComb.IndexClasses.OrBundle.lam`: the functional `x ↦ ⟨x, c⟩ = ∫ c^*(x ⌣ Θ)` on `Hᵈ(K; ℝ)`;
* `TopComb.IndexClasses.OrBundle.idx`: the index of `Y` for `d ∈ 4ℤ`, and `0` in the other cases;
* `TopComb.IndexClasses.OrBundle.IsCopies.idx_eq_sum`,
  `TopComb.IndexClasses.OrBundle.IsCopies.lam_eq_sum`: additivity for disjoint affine copies.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.IndexClasses

section Generic

variable {X K E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : C(K, E →L[ℝ] E)} {d n r : ℕ}

/-- The zero set of a transverse map is a manifold. -/
theorem exists_chartedSpace_zeroSet (hP : ∀ x, IsIdempotentElem (P x))
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F = r)
    (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = r) {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r}
    (hΘ : IsFibrewiseNonzero F Θ) {c : C(X, ThomSpace P)} (hc : IsTransverse c) (hr₀ : 0 < r)
    (hX : d + r = finrank ℝ X) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (zeroSet c)) := by
  subst hF
  obtain ⟨h, -⟩ := hc.exists_orientation hP hr hΘ hr₀ hX
  exact ⟨h⟩

end Generic

/-- **Cycles** for a bundle over `K`: maps to the Thom space that are transverse to the zero section
and have the value `∞` outside a bounded set. -/
structure IsCycle {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} (c : C(X, ThomSpace P)) :
    Prop where
  isTransverse : IsTransverse c
  isBounded : IsBounded (finiteSet c)

/-- The pull back of the classes of the total space, as a linear map. -/
def thomPullₗ {X K E : Type} [TopologicalSpace X] [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} (c : C(X, ThomSpace P)) (r : ℕ) :
    PairH ℝ (Tot P) {z | z.vec ≠ 0} r →ₗ[ℝ] PairH ℝ X (zeroSet c)ᶜ r :=
  (LinearEquiv.ofBijective _ (bijective_res (k := ℝ) (isClosed_zeroSet c) (isOpen_finiteSet c)
    (zeroSet_subset c) r)).symm.toLinearMap ∘ₗ pairPull (finiteMap c) (mapsTo_finiteMap c) r

theorem thomPullₗ_apply {X K E : Type} [TopologicalSpace X] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} (c : C(X, ThomSpace P)) {r : ℕ}
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) : thomPullₗ c r Θ = thomPull c Θ := rfl

/-- **Additivity of the index**: if the functional `μ` on a disjoint union is the sum of the
functionals `νᵢ` of the parts, then its index is the sum of the indices of the `νᵢ`. -/
theorem cupIndex_eq_sum_of_eq {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, TopologicalSpace (M i)]
    {X : Type} [TopologicalSpace X] (s : ∀ i, C(M i, X)) (hs : ∀ i, IsOpenEmbedding (s i))
    (hb : Bijective fun z : Σ i, M i ↦ s z.1 z.2) {m d : ℕ} (h : m + m = d)
    [∀ i, FiniteDimensional ℝ (AbsH ℝ (M i) m)] {μ : AbsH ℝ X d →ₗ[ℝ] ℝ}
    {ν : ∀ i, AbsH ℝ (M i) d →ₗ[ℝ] ℝ} (hμ : ∀ a, μ a = ∑ i, ν i (absPull (s i) d a)) :
    cupIndex h μ = ∑ i, cupIndex h (ν i) := by
  classical
  obtain ⟨ν', hν, hν'⟩ := cupIndex_eq_sum s hs hb h μ
  have h₂ (j) : ν' j = ν j := LinearMap.ext fun a ↦ by
    obtain ⟨x, hx⟩ := (bijective_familyPull (k := ℝ) s hs hb d).2 (Pi.single j a)
    have hx' (i) : absPull (s i) d x = (Pi.single j a : ∀ i, AbsH ℝ (M i) d) i := congrFun hx i
    have h₃ := (hν x).symm.trans (hμ x)
    simp only [hx'] at h₃
    rwa [Finset.sum_eq_single j, Finset.sum_eq_single j, Pi.single_eq_same] at h₃
    all_goals first
      | exact fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero]
      | exact fun h ↦ absurd (Finset.mem_univ j) h
  rw [hν']
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (h₂ j)

namespace OrBundle

variable {K : Type} [TopologicalSpace K] (ξ : OrBundle K) {X X' : Type} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] {d n : ℕ}

/-- **The functional of a cycle** on `Hᵈ(K; ℝ)`: `x ↦ ∫ c^*(x ⌣ Θ)`. -/
def lam (h : d + ξ.rk = n) (u : PairH ℝ X {0}ᶜ n) (c : C(X, ThomSpace ξ.P)) :
    AbsH ℝ K d →ₗ[ℝ] ℝ := integ u (zeroSet c) ∘ₗ thomPullₗ c n ∘ₗ ξ.thomMap h

theorem lam_apply (h : d + ξ.rk = n) (u : PairH ℝ X {0}ᶜ n) (c : C(X, ThomSpace ξ.P))
    (x : AbsH ℝ K d) : ξ.lam h u c x = integ u (zeroSet c) (thomPull c (ξ.thomMap h x)) := rfl

/-- `μ` is the functional on the top cohomology of the zero set `Y` of a cycle: `μ(x) = ∫ x_!`, for
the Gysin homomorphism of the class `c^*Θ`. -/
def IsEval (h : d + ξ.rk = n) (u : PairH ℝ X {0}ᶜ n) (c : C(X, ThomSpace ξ.P))
    (μ : AbsH ℝ (zeroSet c) d →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y, IsGysin h (thomPull c ξ.Θ) x y → μ x = integ u (zeroSet c) y

variable {ξ} {u : PairH ℝ X {0}ᶜ n} {c : C(X, ThomSpace ξ.P)}

section Existence

variable (hu : IsGenerator u) (hc : IsCycle c) (h : d + ξ.rk = n)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem two_le_rk [Nonempty K] : 2 ≤ ξ.rk := (ξ.unit (Classical.arbitrary K)).two_le

omit [NormedSpace ℝ X] in
/-- The map from the zero set of a cycle to the base. -/
def zeroMap (c : C(X, ThomSpace ξ.P)) : C(zeroSet c, K) :=
  (baseMap c).comp (inclusionMap (zeroSet_subset c))

omit [NormedSpace ℝ X] in
theorem isEmpty_zeroSet (hK : IsEmpty K) (c : C(X, ThomSpace ξ.P)) : IsEmpty (zeroSet c) :=
  ⟨fun z ↦ hK.elim (zeroMap c z)⟩

include hu hc h

theorem _root_.TopComb.IndexClasses.IsCycle.chartedSpace :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (zeroSet c)) := by
  have := hu.finiteDimensional
  rcases isEmpty_or_nonempty K with hK | ⟨⟨x⟩⟩
  · have := isEmpty_zeroSet hK c
    exact ⟨ChartedSpace.empty _ _⟩
  · exact exists_chartedSpace_zeroSet (F := EuclideanSpace ℝ (Fin ξ.rk)) ξ.idem
      finrank_euclideanSpace_fin ξ.finrank_range ξ.isFibrewiseNonzero hc.isTransverse
      (by have := (ξ.unit x).two_le; omega) (h.trans hu.finrank_eq.symm)

omit h in
theorem _root_.TopComb.IndexClasses.IsCycle.compactSpace : CompactSpace (zeroSet c) := by
  have := hu.finiteDimensional
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  exact isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded (isClosed_zeroSet c)
    (hc.isBounded.subset (zeroSet_subset c)))

theorem _root_.TopComb.IndexClasses.IsCycle.finiteDimensional (q : ℕ) :
    FiniteDimensional ℝ (AbsH ℝ (zeroSet c) q) := by
  obtain ⟨_⟩ := hc.chartedSpace hu h
  have := hc.compactSpace hu
  exact finiteDimensional_absH ℝ (zeroSet c) (EuclideanSpace ℝ (Fin d)) q

theorem exists_gysin : ∃ (N : Set X) (_ : IsOpen N) (hAN : zeroSet c ⊆ N)
    (ρ : C(N, zeroSet c)), ∀ z, ρ (inclusionMap hAN z) = z := by
  have := hu.finiteDimensional
  have : ProperSpace X := FiniteDimensional.proper ℝ X
  obtain ⟨_⟩ := hc.chartedSpace hu h
  obtain ⟨N, hN, hAN, ρ, -, hρ⟩ := exists_retraction (G := EuclideanSpace ℝ (Fin d))
    (isClosed_zeroSet c) isOpen_univ (subset_univ _)
  exact ⟨N, hN, hAN, ρ, hρ⟩

/-- The functional of the top cohomology of the zero set of a cycle exists. -/
theorem exists_isEval : ∃ μ, ξ.IsEval h u c μ := by
  obtain ⟨N, hN, hAN, ρ, hρ⟩ := exists_gysin hu hc h
  exact ⟨integ u (zeroSet c) ∘ₗ gysin (isClosed_zeroSet c) hN hAN ρ h (thomPull c ξ.Θ),
    fun x y hy ↦ congrArg (integ u (zeroSet c)) (hy.eq_gysin (isClosed_zeroSet c) hN hAN ρ hρ).symm⟩

theorem exists_isGysin' (x : AbsH ℝ (zeroSet c) d) : ∃ y, IsGysin h (thomPull c ξ.Θ) x y := by
  obtain ⟨N, hN, hAN, ρ, hρ⟩ := exists_gysin hu hc h
  exact ⟨_, isGysin_gysin (isClosed_zeroSet c) hN hAN ρ hρ h _ x⟩

theorem IsEval.unique {μ μ'} (hμ : ξ.IsEval h u c μ) (hμ' : ξ.IsEval h u c μ') : μ = μ' := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := exists_isGysin' hu hc h x
  rw [hμ x y hy, hμ' x y hy]

end Existence

omit [NormedSpace ℝ X] in
/-- The class `c^*(x ⌣ Θ)` is the image under the Gysin homomorphism of the pull back of `x` to the
zero set. -/
theorem isGysin_thomMap (h : d + ξ.rk = n) (c : C(X, ThomSpace ξ.P)) (x : AbsH ℝ K d) :
    IsGysin h (thomPull c ξ.Θ) (absPull (zeroMap c) d x) (thomPull c (ξ.thomMap h x)) := by
  refine ⟨finiteSet c, isOpen_finiteSet c, zeroSet_subset c, absPull (baseMap c) d x, ?_, ?_⟩
  · rw [absPull_absPull]
    rfl
  · rw [res_thomPull, res_thomPull, thomMap, pairPull_cupPull]
    exact cupPull_comp (ContinuousMap.id (finiteSet c)) (baseMap c) h
      (pairPull (finiteMap c) (mapsTo_finiteMap c) ξ.rk ξ.Θ) x

/-- **The functional of a cycle** is the composition of the pull back to the zero set and of the
functional of the top cohomology. -/
theorem IsEval.lam_eq {h : d + ξ.rk = n} {μ} (hμ : ξ.IsEval h u c μ) (x : AbsH ℝ K d) :
    ξ.lam h u c x = μ (absPull (zeroMap c) d x) := (hμ _ _ (isGysin_thomMap h c x)).symm

open Classical in
variable (ξ) in
/-- **The index of a cycle** with a zero set `Y` of dimension `d`: the index of the form
`(x, y) ↦ μ(x ⌣ y)` on `Hᵐ(Y; ℝ)` for `d = 2m` with `m` even, and `0` in the other cases. -/
def idx (h : d + ξ.rk = n) (u : PairH ℝ X {0}ᶜ n) (c : C(X, ThomSpace ξ.P)) : ℤ :=
  if h : ∃ m, m + m = d ∧ Even m ∧ ∃ μ, ξ.IsEval h u c μ then
    cupIndex h.choose_spec.1 h.choose_spec.2.2.choose else 0

theorem idx_eq (hu : IsGenerator u) (hc : IsCycle c) (h : d + ξ.rk = n) {m : ℕ} (hm : m + m = d)
    (hm' : Even m) {μ} (hμ : ξ.IsEval h u c μ) : ξ.idx h u c = cupIndex hm μ := by
  have H : ∃ m, m + m = d ∧ Even m ∧ ∃ μ, ξ.IsEval h u c μ := ⟨m, hm, hm', μ, hμ⟩
  rw [idx, dite_eq_left H]
  have h₁ : H.choose = m := by have := H.choose_spec.1; omega
  have h₂ := IsEval.unique hu hc h H.choose_spec.2.2.choose_spec hμ
  rw [h₂]
  congr 1

theorem idx_eq_zero (h : d + ξ.rk = n) (hd : ¬ 4 ∣ d) (u : PairH ℝ X {0}ᶜ n)
    (c : C(X, ThomSpace ξ.P)) : ξ.idx h u c = 0 := by
  rw [idx, dite_eq_right]
  rintro ⟨m, hm, ⟨k, rfl⟩, -⟩
  exact hd ⟨k, by omega⟩

theorem idx_neg (hu : IsGenerator u) (hc : IsCycle c) (h : d + ξ.rk = n) :
    ξ.idx h (-u) c = -ξ.idx h u c := by
  by_cases hd : 4 ∣ d
  · obtain ⟨k, hk⟩ := hd
    have hm : 2 * k + 2 * k = d := by omega
    obtain ⟨μ, hμ⟩ := exists_isEval hu hc h
    have hμ' : ξ.IsEval h (-u) c (-μ) := fun x y hy ↦ by
      rw [LinearMap.neg_apply, hμ x y hy, integ_neg hu (hc.isBounded.subset (zeroSet_subset c))]
    rw [idx_eq hu hc h hm (even_two_mul k) hμ, idx_eq hu.neg hc h hm (even_two_mul k) hμ',
      cupIndex_neg]
  · rw [idx_eq_zero h hd, idx_eq_zero h hd, neg_zero]

theorem lam_neg (hu : IsGenerator u) (hc : IsCycle c) (h : d + ξ.rk = n) :
    ξ.lam h (-u) c = -ξ.lam h u c := LinearMap.ext fun _ ↦
  integ_neg hu (hc.isBounded.subset (zeroSet_subset c)) _

/-! ### Affine copies -/

section Copies

variable {ι : Type} [Fintype ι] {c' : ι → C(X', ThomSpace ξ.P)} {D : ι → Set X'} {T : ι → X' ≃ₜ X}
  {l : ι → X' ≃L[ℝ] X} {b : ι → X}

/-- **Affine copies of cycles**: the map `c` agrees on the disjoint sets `Tⱼ(Dⱼ)` with the maps
`c'ⱼ ∘ Tⱼ⁻¹`, where `Dⱼ` is an open set that contains the points with a value `≠ ∞` of `c'ⱼ`, and it
has the value `∞` elsewhere. -/
structure IsCopies (c : C(X, ThomSpace ξ.P)) (c' : ι → C(X', ThomSpace ξ.P)) (D : ι → Set X')
    (T : ι → X' ≃ₜ X) (l : ι → X' ≃L[ℝ] X) (b : ι → X) : Prop where
  isOpen : ∀ j, IsOpen (D j)
  subset : ∀ j, finiteSet (c' j) ⊆ D j
  apply_eq : ∀ j x, T j x = l j x + b j
  disjoint : ∀ i j, ∀ x ∈ D i, ∀ y ∈ D j, T i x = T j y → i = j
  map_eq : ∀ j, ∀ x ∈ D j, c (T j x) = c' j x
  exists_eq : ∀ x, c x ≠ ThomSpace.infty → ∃ j, ∃ y ∈ D j, T j y = x

theorem IsCopies.isCycle {c : C(X, ThomSpace ξ.P)} (H : IsCopies c c' D T l b)
    (hc' : ∀ j, IsCycle (c' j)) : IsCycle c := by
  constructor
  · refine isTransverse_of_local (X := X') fun x hx ↦ ?_
    obtain ⟨j, y, hy, rfl⟩ := H.exists_eq x hx
    have h₁ : ((T j).symm : X → X') = fun x ↦ (l j).symm (x - b j) := funext fun x ↦ by
      refine (T j).symm_apply_eq.2 ?_
      rw [H.apply_eq, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
    refine ⟨c' j, (T j).symm, (hc' j).isTransverse, ?_, ?_, ?_⟩
    · rw [h₁]
      exact ((l j).symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    · have h₂ : HasFDerivAt (fun x ↦ (l j).symm (x - b j)) ((l j).symm : X →L[ℝ] X') (T j y) :=
        ((l j).symm : X →L[ℝ] X').hasFDerivAt.comp (T j y)
          ((hasFDerivAt_id (T j y)).sub_const (b j))
      rw [h₁, h₂.fderiv]
      exact (l j).symm.surjective
    · filter_upwards [((T j).isOpenMap _ (H.isOpen j)).mem_nhds ⟨y, hy, rfl⟩]
      rintro _ ⟨y, hy, rfl⟩
      rw [H.map_eq j y hy, comp_apply, Homeomorph.symm_apply_apply]
  · have h₁ : finiteSet c ⊆ ⋃ j, T j '' finiteSet (c' j) := fun x hx ↦ by
      obtain ⟨j, y, hy, rfl⟩ := H.exists_eq x hx
      exact mem_iUnion.2 ⟨j, y, fun h ↦ hx ((H.map_eq j y hy).trans h), rfl⟩
    refine IsBounded.subset (isBounded_iUnion.2 fun j ↦ ?_) h₁
    have h₂ : T j '' finiteSet (c' j) = (fun x ↦ x + b j) '' (l j '' finiteSet (c' j)) := by
      rw [image_image]
      exact image_congr fun x _ ↦ H.apply_eq j x
    rw [h₂]
    exact (IsometryEquiv.addRight (b j)).isometry.lipschitzWith.isBounded_image
      ((ContinuousLinearMap.lipschitzWith (l j : X' →L[ℝ] X)).isBounded_image (hc' j).isBounded)

theorem IsCopies.isAffineCopies {c : C(X, ThomSpace ξ.P)} (H : IsCopies c c' D T l b)
    (hc' : ∀ j, IsCycle (c' j)) :
    IsAffineCopies (zeroSet c) (fun j ↦ zeroSet (c' j)) D T l b where
  isClosed := isClosed_zeroSet c
  isBounded := (H.isCycle hc').isBounded.subset (zeroSet_subset c)
  isClosed_piece j := isClosed_zeroSet (c' j)
  isBounded_piece j := (hc' j).isBounded.subset (zeroSet_subset (c' j))
  isOpen := H.isOpen
  subset j := (zeroSet_subset (c' j)).trans (H.subset j)
  apply_eq := H.apply_eq
  disjoint := H.disjoint
  mem_iff j x hx := by
    change c (T j x) ≠ _ ∧ (c (T j x)).vec = 0 ↔ _
    rw [H.map_eq j x hx]
    rfl
  exists_eq x hx := by
    obtain ⟨j, y, hy, rfl⟩ := H.exists_eq x hx.1
    refine ⟨j, y, ?_, rfl⟩
    have h₁ : c (T j y) ≠ _ ∧ (c (T j y)).vec = 0 := hx
    rwa [H.map_eq j y hy] at h₁

theorem IsCopies.pairPull_thomPull {c : C(X, ThomSpace ξ.P)} (H : IsCopies c c' D T l b)
    (hc' : ∀ j, IsCycle (c' j)) (j : ι) {r : ℕ} (Φ : PairH ℝ (Tot ξ.P) {z | z.vec ≠ 0} r) :
    pairPull (onSet (T j) (D j)) ((H.isAffineCopies hc').mapsTo_onSet j) r (thomPull c Φ) =
      res (D j) r (thomPull (c' j) Φ) := by
  have h₁ : c.comp (onSet (T j) (D j)) = (c' j).comp (inclMap (D j)) :=
    ContinuousMap.ext fun x ↦ H.map_eq j x x.2
  exact (pairPull_thomPull_of_eq (c := c) h₁ ((H.isAffineCopies hc').mapsTo_onSet j) Φ).trans
    (pairPull_thomPull_of_eq (c := c' j) rfl (fun _ hx ↦ hx) Φ).symm

/-- **Additivity of the functional** for affine copies. -/
theorem IsCopies.lam_eq_sum (hu : IsGenerator u) (H : IsCopies c c' D T l b)
    (hc' : ∀ j, IsCycle (c' j)) (h : d + ξ.rk = n) :
    ξ.lam h u c = ∑ j, ξ.lam h (linPull (l j) n u) (c' j) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.sum_apply]
  exact (H.isAffineCopies hc').integ_eq_sum hu _ _ fun j ↦ H.pairPull_thomPull hc' j _

/-- **Additivity of the index** for affine copies. -/
theorem IsCopies.idx_eq_sum (hu : IsGenerator u) (H : IsCopies c c' D T l b)
    (hc' : ∀ j, IsCycle (c' j)) (h : d + ξ.rk = n) :
    ξ.idx h u c = ∑ j, ξ.idx h (linPull (l j) n u) (c' j) := by
  by_cases hd : 4 ∣ d
  swap
  · rw [idx_eq_zero h hd]
    exact (Finset.sum_eq_zero fun j _ ↦ idx_eq_zero h hd _ _).symm
  obtain ⟨k, hk⟩ := hd
  have hm : 2 * k + 2 * k = d := by omega
  have hc := H.isCycle hc'
  have H' := H.isAffineCopies hc'
  obtain ⟨μ, hμ⟩ := exists_isEval hu hc h
  choose μ' hμ' using fun j ↦ exists_isEval (hu.linPull (l j)) (hc' j) h
  have h₁ (x) : μ x = ∑ j, μ' j (absPull (H'.incl j) d x) := by
    obtain ⟨y, hy⟩ := exists_isGysin' hu hc h x
    choose z hz hz' using fun j ↦ H'.exists_isGysin h j _ (H.pairPull_thomPull hc' j ξ.Θ) hy
    rw [hμ x y hy, H'.integ_eq_sum hu y z hz']
    exact Finset.sum_congr rfl fun j _ ↦ (hμ' j _ _ (hz j)).symm
  have := fun j ↦ (hc' j).finiteDimensional (hu.linPull (l j)) h (2 * k)
  rw [idx_eq hu hc h hm (even_two_mul k) hμ,
    cupIndex_eq_sum_of_eq H'.incl H'.isOpenEmbedding_incl H'.bijective_incl hm h₁]
  exact Finset.sum_congr rfl fun j _ ↦
    (idx_eq (hu.linPull (l j)) (hc' j) h hm (even_two_mul k) (hμ' j)).symm

end Copies

end OrBundle

end TopComb.IndexClasses
