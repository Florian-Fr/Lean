module

public import TopComb.ElementaryAbelianIndex.PartialIndex
public import TopComb.ElementaryAbelianIndex.RestrictionClasses

/-!
# The Fadell–Husseini index as an ideal of the cohomology ring

Let `G` act on a space `X`, let `X_G` be the Borel construction and `k` a commutative ring. The
**Fadell–Husseini index** of `X` is the kernel of the homomorphism `H^*(BG; k) → H^*(X_G; k)`, an
ideal of the cohomology ring `H^*(BG; k)`.

* `indexIdeal k G X`: the index as an ideal of the ring `CohomologyRing k BG`, for Milnor's
  classifying space of the discrete group `G`; `mem_indexIdeal_iff` describes it by degrees.
* `indexIdeal_anti`: a `G`-map `X → Y` gives `indexIdeal Y ≤ indexIdeal X`.
* `degreeIdeal k Y N`: the ideal `H^{≥ N}(Y; k)`. The inclusions `indexIdeal ≤ H^{≥ N}` and
  `H^{≥ N} ≤ indexIdeal` in terms of the homomorphisms `H^j(BG; k) → H^j(X_G; k)`:
  `indexIdeal_le_degreeIdeal_iff`, `degreeIdeal_le_indexIdeal_iff`.
* `partialIndexIdeal k G X r`: the partial index `Index^r(X)` as an ideal, for the spectral sequence
  over Milnor's join.

References: E. Fadell, S. Husseini, *An ideal-valued cohomological index theory with applications to
Borsuk–Ulam and Bourgin–Yang theorems*, Ergodic Theory Dynam. Systems 8 (1988), 73–85;
P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
J. Topology 8 (2015), Section 6.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum AlgebraicTopology TopComb.JoinBorel

namespace TopComb.ConfigurationIndex

/-! ### Homogeneous components -/

section Degree

variable {k : Type} [CommRing k] {Y : TopCat.{0}}

/-- The component of degree `n` of a product of a class of degree `p` with an element of the
cohomology ring. -/
theorem cohomologyOf_mul_apply {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup k Y p)
    (x : CohomologyRing k Y) : (cohomologyOf p a * x) n = cohomologyCup h a (x q) := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of j b =>
    change (cohomologyOf p a * cohomologyOf j b) n = cohomologyCup h a (cohomologyOf j b q)
    rw [cohomologyOf_mul rfl]
    by_cases hj : j = q
    · subst hj
      subst h
      exact (DirectSum.of_eq_same _ _).trans
        (congrArg (cohomologyCup rfl a) (DirectSum.of_eq_same _ _).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
      rw [show cohomologyOf j b q = 0 from DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero]
  | add x y hx hy => rw [mul_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- The product of a class of degree `p > n` has no component of degree `n`. -/
theorem cohomologyOf_mul_apply_of_lt {p n : ℕ} (h : n < p) (a : CohomologyGroup k Y p)
    (x : CohomologyRing k Y) : (cohomologyOf p a * x) n = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply]
  | of j b =>
    change (cohomologyOf p a * cohomologyOf j b) n = 0
    rw [cohomologyOf_mul rfl]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  | add x y hx hy => rw [mul_add, DirectSum.add_apply, hx, hy, add_zero]

/-- An additive subgroup of the cohomology ring that is described by submodules `J n ⊆ Hⁿ(Y; k)`
which are stable under multiplication with homogeneous classes from the left. -/
def homogeneousIdeal (J : ∀ n, Submodule k (CohomologyGroup k Y n))
    (hJ : ∀ {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup k Y p) {b : CohomologyGroup k Y q},
      b ∈ J q → cohomologyCup h a b ∈ J n) : Ideal (CohomologyRing k Y) where
  carrier := {x | ∀ n, x n ∈ J n}
  add_mem' {x y} hx hy n := by
    rw [DirectSum.add_apply]
    exact add_mem (hx n) (hy n)
  zero_mem' n := by
    rw [DirectSum.zero_apply]
    exact zero_mem _
  smul_mem' c x hx n := by
    rw [smul_eq_mul]
    induction c using DirectSum.induction_on with
    | zero => rw [zero_mul, DirectSum.zero_apply]; exact zero_mem _
    | of p a =>
      rcases Nat.lt_or_ge n p with h | h
      · exact (cohomologyOf_mul_apply_of_lt h a x).symm ▸ zero_mem _
      · exact (cohomologyOf_mul_apply (Nat.add_sub_cancel' h) a x).symm ▸
          hJ (Nat.add_sub_cancel' h) a (hx _)
    | add c c' hc hc' => rw [add_mul, DirectSum.add_apply]; exact add_mem hc hc'

theorem mem_homogeneousIdeal_iff {J : ∀ n, Submodule k (CohomologyGroup k Y n)}
    {hJ : ∀ {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup k Y p) {b : CohomologyGroup k Y q},
      b ∈ J q → cohomologyCup h a b ∈ J n} {x : CohomologyRing k Y} :
    x ∈ homogeneousIdeal J hJ ↔ ∀ n, x n ∈ J n := Iff.rfl

/-- A homogeneous element of a homogeneous ideal. -/
theorem cohomologyOf_mem_homogeneousIdeal_iff {J : ∀ n, Submodule k (CohomologyGroup k Y n)}
    {hJ : ∀ {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup k Y p) {b : CohomologyGroup k Y q},
      b ∈ J q → cohomologyCup h a b ∈ J n} {m : ℕ} {a : CohomologyGroup k Y m} :
    cohomologyOf m a ∈ homogeneousIdeal J hJ ↔ a ∈ J m := by
  refine ⟨fun h ↦ (DirectSum.of_eq_same (β := CohomologyGroup k Y) m a) ▸ h m, fun h n ↦ ?_⟩
  by_cases hn : n = m
  · subst hn
    exact (DirectSum.of_eq_same (β := CohomologyGroup k Y) n a).symm ▸ h
  · exact (DirectSum.of_eq_of_ne (β := CohomologyGroup k Y) m n a hn).symm ▸ zero_mem _

variable (k Y) in
/-- **The ideal `H^{≥ N}(Y; k)`** of the elements of the cohomology ring without components of
degree less than `N`. -/
def degreeIdeal (N : ℕ) : Ideal (CohomologyRing k Y) :=
  homogeneousIdeal (fun n ↦ if n < N then ⊥ else ⊤) fun {p q n} h a b hb ↦ by
    split_ifs with hn
    · rw [ite_eq_left (by omega), Submodule.mem_bot] at hb
      rw [hb, map_zero]
      exact zero_mem _
    · trivial

theorem mem_degreeIdeal_iff {N : ℕ} {x : CohomologyRing k Y} :
    x ∈ degreeIdeal k Y N ↔ ∀ n < N, x n = 0 := by
  refine forall_congr' fun n ↦ ?_
  beta_reduce
  split_ifs with h
  · simp [h]
  · simp [h]

theorem cohomologyOf_mem_degreeIdeal {N m : ℕ} (h : N ≤ m) (a : CohomologyGroup k Y m) :
    cohomologyOf m a ∈ degreeIdeal k Y N :=
  mem_degreeIdeal_iff.2 fun n hn ↦ DirectSum.of_eq_of_ne m n a (by omega)

/-- An ideal that contains all homogeneous elements of degree at least `N` contains
`H^{≥ N}(Y; k)`. -/
theorem degreeIdeal_le_of_forall {N : ℕ} {I : Ideal (CohomologyRing k Y)}
    (h : ∀ m, N ≤ m → ∀ a : CohomologyGroup k Y m, cohomologyOf m a ∈ I) :
    degreeIdeal k Y N ≤ I := fun x hx ↦ by
  classical
  rw [← DirectSum.sum_support_of x]
  refine sum_mem fun m _ ↦ ?_
  rcases Nat.lt_or_ge m N with hm | hm
  · rw [mem_degreeIdeal_iff.1 hx m hm, map_zero]
    exact zero_mem _
  · exact h m hm (x m)

end Degree

/-! ### The index -/

section Index

variable (k : Type) [CommRing k] (G : Type) [Group G] (X : Type) [TopologicalSpace X]
  [MulAction G X]

/-- **The Fadell–Husseini index** of a `G`-space `X`: the kernel of the ring homomorphism
`H^*(BG; k) → H^*(X_G; k)` that is induced by the projection of the Borel construction. -/
def indexIdeal : Ideal (CohomologyRing k (TopCat.of (classifyingSpace G))) :=
  RingHom.ker (cohomologyRingMap (K := k) (TopCat.ofHom (borelBaseProj G X)))

variable {k G X}

/-- The index consists of the elements whose homogeneous components are mapped to zero in the
cohomology of the Borel construction. -/
theorem mem_indexIdeal_iff {x : CohomologyRing k (TopCat.of (classifyingSpace G))} :
    x ∈ indexIdeal k G X ↔
      ∀ n, cohomologyMap (TopCat.ofHom (borelBaseProj G X)) n (x n) = 0 := by
  refine RingHom.mem_ker.trans ⟨fun h n ↦ ?_, fun h ↦ DFinsupp.ext fun n ↦ ?_⟩
  · rw [← cohomologyRingMap_apply, h, DirectSum.zero_apply]
  · exact (cohomologyRingMap_apply _ _ _).trans (h n)

/-- A class of degree `n` lies in the index if and only if it is mapped to zero in the cohomology of
the Borel construction. -/
theorem cohomologyOf_mem_indexIdeal_iff {n : ℕ}
    {a : CohomologyGroup k (TopCat.of (classifyingSpace G)) n} :
    cohomologyOf n a ∈ indexIdeal k G X ↔
      cohomologyMap (TopCat.ofHom (borelBaseProj G X)) n a = 0 := by
  rw [indexIdeal, RingHom.mem_ker, cohomologyRingMap_of]
  exact map_eq_zero_iff _ (DirectSum.of_injective n)

/-- **Monotonicity**: a `G`-map `X → Y` gives `Index(Y) ⊆ Index(X)`. -/
theorem indexIdeal_anti {Y : Type} [TopologicalSpace Y] [MulAction G Y] (f : EquivariantMap G X Y) :
    indexIdeal k G Y ≤ indexIdeal k G X := fun x hx ↦ by
  have h : TopCat.ofHom (borelBaseProj G X) =
      TopCat.ofHom (borelMap f) ≫ TopCat.ofHom (borelBaseProj G Y) :=
    congrArg TopCat.ofHom (borelBaseProj_comp_borelMap f).symm
  rw [mem_indexIdeal_iff] at hx ⊢
  intro n
  rw [h, cohomologyMap_comp, hx n, map_zero]

/-- The index is contained in `H^{≥ N}(BG; k)` if and only if `H^j(BG; k) → H^j(X_G; k)` is
injective for `j < N`. -/
theorem indexIdeal_le_degreeIdeal_iff {N : ℕ} :
    indexIdeal k G X ≤ degreeIdeal k (TopCat.of (classifyingSpace G)) N ↔
      ∀ j < N, Function.Injective
        (cohomologyMap (K := k) (TopCat.ofHom (borelBaseProj G X)) j) := by
  refine ⟨fun h j hj ↦ (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun h x hx ↦ ?_⟩
  · have h₁ := mem_degreeIdeal_iff.1 (h (cohomologyOf_mem_indexIdeal_iff.2 ha)) j hj
    exact (DirectSum.of_eq_same j a).symm.trans h₁
  · exact mem_degreeIdeal_iff.2 fun j hj ↦
      (injective_iff_map_eq_zero _).1 (h j hj) _ (mem_indexIdeal_iff.1 hx j)

/-- The index contains `H^{≥ N}(BG; k)` if and only if `H^j(BG; k) → H^j(X_G; k)` is zero for
`j ≥ N`. -/
theorem degreeIdeal_le_indexIdeal_iff {N : ℕ} :
    degreeIdeal k (TopCat.of (classifyingSpace G)) N ≤ indexIdeal k G X ↔
      ∀ j, N ≤ j → ∀ a, cohomologyMap (K := k) (TopCat.ofHom (borelBaseProj G X)) j a = 0 :=
  ⟨fun h _ hj a ↦ cohomologyOf_mem_indexIdeal_iff.1 (h (cohomologyOf_mem_degreeIdeal hj a)),
    fun h ↦ degreeIdeal_le_of_forall fun j hj a ↦ cohomologyOf_mem_indexIdeal_iff.2 (h j hj a)⟩

end Index

/-! ### The partial indices -/

section PartialIndex

variable (k : Type) [CommRing k] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The partial Fadell–Husseini index `Index^r(X; k)` as an ideal** of the cohomology ring of `BG`:
the elements whose components of degree `s` lie in the kernel of `H^s(BG; k) → E_r^{s,0}(X)` for the
Leray–Serre spectral sequence of the Borel construction, and the ideal `0` for `r ≤ 1`. -/
def partialIndexIdeal (r : ℕ) : Ideal (CohomologyRing k (TopCat.of (MilnorJoin.Base G))) :=
  homogeneousIdeal (partialIndex G k X r) cohomologyCup_mem_partialIndex

variable {k G X}

theorem mem_partialIndexIdeal_iff {r : ℕ} {x : CohomologyRing k (TopCat.of (MilnorJoin.Base G))} :
    x ∈ partialIndexIdeal k G X r ↔ ∀ s, x s ∈ partialIndex G k X r s := Iff.rfl

theorem cohomologyOf_mem_partialIndexIdeal_iff {r s : ℕ}
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s} :
    cohomologyOf s a ∈ partialIndexIdeal k G X r ↔ a ∈ partialIndex G k X r s :=
  cohomologyOf_mem_homogeneousIdeal_iff

theorem partialIndexIdeal_mono {r r' : ℕ} (h : r ≤ r') :
    partialIndexIdeal k G X r ≤ partialIndexIdeal k G X r' :=
  fun _ hx s ↦ partialIndex_mono h s (hx s)

/-- Monotonicity of the partial index: a `G`-map `X → Y` gives `Index^r(Y) ⊆ Index^r(X)`. -/
theorem partialIndexIdeal_anti {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G X Y) (r : ℕ) :
    partialIndexIdeal k G Y r ≤ partialIndexIdeal k G X r :=
  fun _ hx s ↦ partialIndex_anti f r s (hx s)

/-- The index of `X` is the union of the partial indices. -/
theorem iUnion_partialIndexIdeal : ⋃ r, (partialIndexIdeal k G X r : Set _) =
    {x | cohomologyRingMap (K := k) (projHom G X) x = 0} := by
  classical
  ext x
  have hx : cohomologyRingMap (K := k) (projHom G X) x = 0 ↔
      ∀ s, cohomologyMap (projHom G X) s (x s) = 0 :=
    ⟨fun h s ↦ by rw [← cohomologyRingMap_apply, h, DirectSum.zero_apply],
      fun h ↦ DFinsupp.ext fun s ↦ (cohomologyRingMap_apply _ _ _).trans (h s)⟩
  refine Set.mem_iUnion.trans (Iff.trans ?_ hx.symm)
  refine ⟨fun ⟨r, hr⟩ s ↦ partialIndex_le_ker r s (hr s), fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := (DFinsupp.support x).bddAbove
  refine ⟨N + 2, fun s ↦ ?_⟩
  by_cases hs : x s = 0
  · rw [hs]
    exact zero_mem _
  · have := hN (DFinsupp.mem_support_iff.2 hs)
    rw [partialIndex_eq_ker (by omega) (by omega)]
    exact h s

end PartialIndex

end TopComb.ConfigurationIndex
