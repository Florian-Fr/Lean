module

public import TopComb.Algebra.HomogeneousComponentMul
public import TopComb.FaceRing.CohenMacaulayRing
public import TopComb.FaceRingLocalCohomology.Hochster
public import TopComb.FaceRingLocalCohomology.KoszulStrand

/-!
# The partition complex and the Koszul complex of linear forms

Let `K` be a simplicial complex on a finite set of vertices, `k` a field and `S` the polynomial ring
in the vertices. The partition complex `0 → k[K] → P^1 → P^2 → …` has the terms
`P^n = ∏_{|τ| = n} k[st τ]`, a product over the faces of `K` with `n` vertices; see
`TopComb.FaceRing.PartitionComplex`. Let `Q^n` be the quotient of the `n`-th term by the image of
the preceding one, so that `Q^0 = k[K]` and there are exact sequences
`0 → H^n → Q^n → P^{n+1} → Q^{n+1} → 0`.

* `TopComb.FaceRingLocalCohomology.quotProj`: the projections of the graded module `Q^n` or `P^n`
  onto its parts.
* `TopComb.FaceRingLocalCohomology.finrank_ker_partitionMap`: **the cohomology of the partition
  complex** `H^n` has the dimension of the reduced homology `H̃_{n-1}(K; k)`. It is concentrated in
  degree zero and annihilated by all linear forms.
* `TopComb.FaceRingLocalCohomology.finrank_strand_partition`: if a sequence of `D` linear forms is
  regular on `P^n` for all `n ≥ 1`, then the part of degree `s` of the Koszul homology of `Q^n` in
  degree `s - p > 0` has dimension `(D choose s) · dim H̃_{n+p-1}(K; k)`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRing
  TopComb.MonomialIdeals RingTheory.Sequence

namespace TopComb.FaceRingLocalCohomology

/-! ### Homogeneous components -/

section Components

variable {ι : Type*} {k : Type*} [Field k]

/-- The homogeneous components of functions with values in the polynomial ring. -/
def compProj (p : ℕ) : (Finset ι → MvPolynomial ι k) →ₗ[k] (Finset ι → MvPolynomial ι k) :=
  (homogeneousComponent p).compLeft (Finset ι)

theorem compProj_apply (p : ℕ) (f : Finset ι → MvPolynomial ι k) (ρ : Finset ι) :
    compProj p f ρ = homogeneousComponent p (f ρ) := rfl

theorem compProj_compProj (p : ℕ) (f : Finset ι → MvPolynomial ι k) :
    compProj p (compProj p f) = compProj p f := by
  funext ρ
  rw [compProj_apply, compProj_apply, homogeneousComponent_of_mem (homogeneousComponent_mem _ _),
    ite_eq_left rfl]

/-- A submodule is stable under the homogeneous components. -/
def IsGradedSubmodule (U : Submodule (MvPolynomial ι k) (Finset ι → MvPolynomial ι k)) : Prop :=
  ∀ p, ∀ f ∈ U, compProj p f ∈ U

variable {U : Submodule (MvPolynomial ι k) (Finset ι → MvPolynomial ι k)}

/-- The projections of the quotient by a graded submodule. -/
def quotMap (hU : IsGradedSubmodule U) (p : ℕ) :
    ((Finset ι → MvPolynomial ι k) ⧸ U) →ₗ[k] ((Finset ι → MvPolynomial ι k) ⧸ U) :=
  (Submodule.Quotient.restrictScalarsEquiv k U).toLinearMap ∘ₗ
    Submodule.mapQ (U.restrictScalars k) (U.restrictScalars k) (compProj p) (hU p) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k U).symm.toLinearMap

theorem quotMap_mk (hU : IsGradedSubmodule U) (p : ℕ) (f : Finset ι → MvPolynomial ι k) :
    quotMap hU p (Submodule.Quotient.mk f) = Submodule.Quotient.mk (compProj p f) := rfl

/-- The projections of the quotient by a graded submodule, with their compatibility with linear
forms. -/
def quotProj (hU : IsGradedSubmodule U) {D : ℕ} (x : Fin D → MvPolynomial ι k)
    (hx : ∀ i, (x i).IsHomogeneous 1) :
    PieceProj k x ((Finset ι → MvPolynomial ι k) ⧸ U) where
  proj := quotMap hU
  proj_proj p m := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [quotMap_mk, quotMap_mk, compProj_compProj]
  proj_smul_succ i p m := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, quotMap_mk, quotMap_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    exact funext fun ρ => homogeneousComponent_succ_mul (hx i) p (f ρ)
  proj_smul_zero i m := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, quotMap_mk]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rw [show compProj 0 (x i • f) = 0 from
      funext fun ρ => homogeneousComponent_zero_mul (hx i) (f ρ)]
    exact zero_mem _

theorem finite_quotProj_piece [Finite ι] (hU : IsGradedSubmodule U) {D : ℕ}
    (x : Fin D → MvPolynomial ι k) (hx : ∀ i, (x i).IsHomogeneous 1) (p : ℕ) :
    Module.Finite k ((quotProj hU x hx).piece p) := by
  have h1 : Module.Finite k
      (Submodule.pi Set.univ fun _ : Finset ι => homogeneousSubmodule ι k p) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_pi fun _ => homogeneousSubmodule_fg _ _ p)
  let q : (Finset ι → MvPolynomial ι k) →ₗ[k] ((Finset ι → MvPolynomial ι k) ⧸ U) :=
    U.mkQ.restrictScalars k
  have h2 : (quotProj hU x hx).piece p ≤
      (Submodule.pi Set.univ fun _ : Finset ι => homogeneousSubmodule ι k p).map q := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨compProj p f, fun ρ _ => homogeneousComponent_mem _ _, rfl⟩
  have h3 := Module.Finite.map (Submodule.pi Set.univ fun _ : Finset ι =>
    homogeneousSubmodule ι k p) q
  exact Submodule.finiteDimensional_of_le h2

end Components

/-! ### The modules of the partition complex -/

section Partition

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι}

omit [Fintype ι] in
theorem isGradedSubmodule_vanishing (n : ℕ) : IsGradedSubmodule (vanishing k K ∅ n) := by
  intro p f hf
  rw [mem_vanishing_iff] at hf ⊢
  intro ρ h1 h2 m hm
  rw [compProj_apply, coeff_homogeneousComponent, hf ρ h1 h2 m hm, ite_self]

omit [Fintype ι] in
theorem compProj_cobdry (p : ℕ) (f : Finset ι → MvPolynomial ι k) :
    compProj p (cobdry k (MvPolynomial ι k) (MvPolynomial ι k) f) =
      cobdry k (MvPolynomial ι k) (MvPolynomial ι k) (compProj p f) := by
  funext ρ
  rw [compProj_apply, cobdry_apply, cobdry_apply, map_sum]
  exact sum_congr rfl fun v _ => map_smul _ _ _

omit [Fintype ι] in
theorem isGradedSubmodule_coboundaries (n : ℕ) : IsGradedSubmodule (coboundaries k K ∅ n) := by
  intro p f hf
  obtain ⟨_, ⟨g, rfl⟩, e, he, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add, compProj_cobdry]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (isGradedSubmodule_vanishing n p e he)

omit [Fintype ι] in
theorem coboundaries_le_comap (n : ℕ) : coboundaries k K ∅ n ≤ (vanishing k K ∅ (n + 1)).comap
    (cobdry k (MvPolynomial ι k) (MvPolynomial ι k)) := by
  refine sup_le ?_ fun p hp => cobdry_mem_vanishing hp
  rintro _ ⟨q, rfl⟩
  rw [Submodule.mem_comap, cobdry_cobdry]
  exact zero_mem _

variable (k K) in
/-- The map `Q^n → P^{n+1}` of the partition complex. -/
def partitionMap (n : ℕ) : ((Finset ι → MvPolynomial ι k) ⧸ coboundaries k K ∅ n)
    →ₗ[MvPolynomial ι k] ((Finset ι → MvPolynomial ι k) ⧸ vanishing k K ∅ (n + 1)) :=
  Submodule.mapQ _ _ _ (coboundaries_le_comap n)

omit [Fintype ι] in
theorem vanishing_le_coboundaries (n : ℕ) : vanishing k K ∅ n ≤ coboundaries k K ∅ n := by
  rw [FaceRing.coboundaries]
  exact le_sup_right

variable (k K) in
/-- The projection `P^n → Q^n`. -/
def partitionQuot (n : ℕ) : ((Finset ι → MvPolynomial ι k) ⧸ vanishing k K ∅ n)
    →ₗ[MvPolynomial ι k] ((Finset ι → MvPolynomial ι k) ⧸ coboundaries k K ∅ n) :=
  Submodule.factor (vanishing_le_coboundaries n)

omit [Fintype ι] in
theorem partitionMap_exact (n : ℕ) :
    Function.Exact (partitionMap k K n) (partitionQuot k K (n + 1)) := by
  intro x
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
  constructor
  · intro hx
    obtain ⟨_, ⟨q, rfl⟩, e, he, hp⟩ :=
      Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp hx)
    refine ⟨Submodule.Quotient.mk q, ?_⟩
    have hp' : cobdry k _ _ q + e = p := hp
    rw [partitionMap, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hp',
      sub_add_cancel_left]
    exact neg_mem he
  · rintro ⟨y, hy⟩
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← hy]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left ⟨q, rfl⟩)

omit [Fintype ι] in
theorem partitionQuot_surjective (n : ℕ) : Function.Surjective (partitionQuot k K n) :=
  Submodule.factor_surjective (vanishing_le_coboundaries n)

omit [Fintype ι] in
theorem cobdry_zero_apply (ρ : Finset ι) : cobdry k k k 0 ρ = 0 := by
  rw [cobdry_apply]
  exact sum_eq_zero fun v _ => smul_zero _

/-- A cocycle of the partition complex is a coboundary if its constant terms are. -/
theorem mem_coboundaries_of_coeff_zero {n : ℕ} {p : Finset ι → MvPolynomial ι k}
    (hp : cobdry k (MvPolynomial ι k) (MvPolynomial ι k) p ∈ vanishing k K ∅ (n + 1))
    (h0 : ∃ b : Finset ι → k, ∀ ρ ∈ augFaces K, ρ.card = n → (p ρ).coeff 0 = cobdry k k k b ρ) :
    p ∈ coboundaries k K ∅ n := by
  refine mem_coboundaries_of_forall fun m => ?_
  by_cases hm : m = 0
  · subst hm
    by_cases hz : (fun ρ => (p ρ).coeff 0) = 0
    · refine ⟨0, fun ρ _ _ _ => ?_, fun _ => rfl⟩
      exact (congrFun hz ρ).trans (cobdry_zero_apply ρ).symm
    · obtain ⟨b, hb⟩ := h0
      refine ⟨b, fun ρ _ h2 h3 => hb ρ ?_ h2, fun h => absurd h hz⟩
      rwa [Finsupp.support_zero, empty_union, union_empty] at h3
  · obtain ⟨b, hb, hb0⟩ := exists_primitive (R := k) (n := n) (linkFaces_down (K := K) ∅ m.support)
      (acyc_linkFaces m.support fun h =>
        absurd (Finsupp.support_eq_empty.mp (subset_empty.mp h)) hm)
      (fun ρ => (p ρ).coeff m) (fun ρ hρ hn => by
        rw [← coeff_cobdry]
        exact mem_vanishing_iff.mp hp ρ hρ.1 hn m hρ.2)
    exact ⟨b, fun ρ h1 h2 h3 => hb ρ ⟨h1, h3⟩ h2, hb0⟩

omit [Fintype ι] in
theorem mk_mem_ker_partitionMap {n : ℕ} {p : Finset ι → MvPolynomial ι k} :
    Submodule.Quotient.mk p ∈ LinearMap.ker (partitionMap k K n) ↔
      cobdry k (MvPolynomial ι k) (MvPolynomial ι k) p ∈ vanishing k K ∅ (n + 1) :=
  Submodule.Quotient.mk_eq_zero _

/-- The cohomology of the partition complex is annihilated by the linear forms. -/
theorem smul_eq_zero_of_mem_ker {n : ℕ} {z : (Finset ι → MvPolynomial ι k) ⧸ coboundaries k K ∅ n}
    (hz : z ∈ LinearMap.ker (partitionMap k K n)) {ℓ : MvPolynomial ι k}
    (hℓ : ℓ.IsHomogeneous 1) : ℓ • z = 0 := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h1 := mk_mem_ker_partitionMap.mp hz
  rw [← Submodule.Quotient.mk_smul]
  refine (Submodule.Quotient.mk_eq_zero _).mpr (mem_coboundaries_of_coeff_zero ?_
    ⟨0, fun ρ _ _ => ?_⟩)
  · rw [map_smul]
    exact Submodule.smul_mem _ _ h1
  · rw [cobdry_zero_apply, Pi.smul_apply, smul_eq_mul, ← constantCoeff_eq, map_mul,
      constantCoeff_eq, hℓ.coeff_eq_zero (by simp), zero_mul]

/-- The cohomology of the partition complex is concentrated in degree zero. -/
theorem quotMap_zero_of_mem_ker {n : ℕ} {z : (Finset ι → MvPolynomial ι k) ⧸ coboundaries k K ∅ n}
    (hz : z ∈ LinearMap.ker (partitionMap k K n)) :
    quotMap (isGradedSubmodule_coboundaries n) 0 z = z := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h1 := mk_mem_ker_partitionMap.mp hz
  rw [quotMap_mk, Submodule.Quotient.eq]
  refine mem_coboundaries_of_coeff_zero ?_ ⟨0, fun ρ _ _ => ?_⟩
  · rw [map_sub, ← compProj_cobdry]
    exact Submodule.sub_mem _ (isGradedSubmodule_vanishing _ 0 _ h1) h1
  · rw [cobdry_zero_apply, Pi.sub_apply, compProj_apply, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply,
      coeff_homogeneousComponent, ite_eq_left (map_zero _), sub_self]

theorem quotMap_succ_of_mem_ker {n : ℕ} (q : ℕ)
    {z : (Finset ι → MvPolynomial ι k) ⧸ coboundaries k K ∅ n}
    (hz : z ∈ LinearMap.ker (partitionMap k K n)) :
    quotMap (isGradedSubmodule_coboundaries n) (q + 1) z = 0 := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h1 := mk_mem_ker_partitionMap.mp hz
  rw [quotMap_mk]
  refine (Submodule.Quotient.mk_eq_zero _).mpr
    (mem_coboundaries_of_coeff_zero ?_ ⟨0, fun ρ _ _ => ?_⟩)
  · rw [← compProj_cobdry]
    exact isGradedSubmodule_vanishing _ _ _ h1
  · rw [cobdry_zero_apply, compProj_apply, coeff_homogeneousComponent,
      ite_eq_right (by rw [map_zero]; omega)]

/-! ### The cohomology of the partition complex -/

variable (k K) in
/-- The cocycles of the partition complex, as a space over the field. -/
def partitionCocycles (n : ℕ) : Submodule k (Finset ι → MvPolynomial ι k) :=
  ((vanishing k K ∅ (n + 1)).comap
    (cobdry k (MvPolynomial ι k) (MvPolynomial ι k))).restrictScalars k

omit [Fintype ι] in
theorem cobdry_coeff_zero_eq_zero {n : ℕ} {p : Finset ι → MvPolynomial ι k}
    (hp : p ∈ partitionCocycles k K n) {ρ : Finset ι} (hρ : ρ ∈ augFaces K) (hn : ρ.card = n + 1) :
    cobdry k k k (fun ρ => (p ρ).coeff 0) ρ = 0 := by
  rw [← coeff_cobdry]
  refine mem_vanishing_iff.mp hp ρ (disjoint_empty_right ρ) hn 0 ?_
  rwa [Finsupp.support_zero, empty_union, union_empty]

variable (k K) in
/-- The functional on the reduced homology of `K` that is given by the constant terms of a cocycle
of the partition complex. -/
def partitionFunctional (n : ℕ) :
    partitionCocycles k K n →ₗ[k] Module.Dual k (homologyOfCard k (augFaces K) n) where
  toFun p := ((boundariesOfCard k (augFaces K) n).liftQ
    (Finsupp.linearCombination k fun ρ => (p.1 ρ).coeff 0) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [LinearMap.mem_ker, ← linearCombination_cobdry (A := k),
        linearCombination_congr_of_supp (c' := fun _ => 0)
          (fun ρ hρ hn => cobdry_coeff_zero_eq_zero p.2 hρ hn) hy, Finsupp.linearCombination_apply]
      simp)).comp (Submodule.subtype _)
  map_add' p q := dual_homologyOfCard_ext fun z => by
    change Finsupp.linearCombination k (fun ρ => (p.1 ρ + q.1 ρ).coeff 0) z.1 =
      Finsupp.linearCombination k (fun ρ => (p.1 ρ).coeff 0) z.1 +
        Finsupp.linearCombination k (fun ρ => (q.1 ρ).coeff 0) z.1
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, ← Finsupp.sum_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_add]
  map_smul' a p := dual_homologyOfCard_ext fun z => by
    change Finsupp.linearCombination k (fun ρ => (a • p.1 ρ).coeff 0) z.1 =
      a • Finsupp.linearCombination k (fun ρ => (p.1 ρ).coeff 0) z.1
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
    simp only [coeff_smul, smul_comm a]

omit [Fintype ι] in
theorem partitionFunctional_apply {n : ℕ} (p : partitionCocycles k K n)
    (z : cyclesOfCard k (augFaces K) n) :
    partitionFunctional k K n p ((boundariesOfCard k (augFaces K) n).mkQ.submoduleMap _ z) =
      Finsupp.linearCombination k (fun ρ => (p.1 ρ).coeff 0) z.1 := rfl

omit [Fintype ι] in
theorem partitionFunctional_surjective (n : ℕ) :
    Function.Surjective (partitionFunctional k K n) := by
  intro φ
  obtain ⟨c, h1, h2⟩ := exists_cochain_of_functional φ
  refine ⟨⟨fun ρ => C (c ρ), ?_⟩, dual_homologyOfCard_ext fun z => ?_⟩
  · refine mem_vanishing_iff.mpr fun ρ _ hn m hm => ?_
    rw [coeff_cobdry]
    by_cases h0 : m = 0
    · subst h0
      rw [Finsupp.support_zero, empty_union, union_empty] at hm
      simp only [coeff_zero_C]
      exact h1 ρ hm hn fun v _ => isLowerSet_augFaces K (erase_subset v ρ) hm
    · rw [cobdry_apply]
      refine sum_eq_zero fun v _ => ?_
      rw [coeff_C, ite_eq_right (Ne.symm h0), smul_zero]
  · refine (partitionFunctional_apply _ z).trans (Eq.trans ?_ (h2 z))
    simp only [coeff_zero_C]

theorem ker_partitionFunctional (n : ℕ) : LinearMap.ker (partitionFunctional k K n) =
    ((coboundaries k K ∅ n).restrictScalars k).submoduleOf (partitionCocycles k K n) := by
  ext p
  rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
  constructor
  · intro h
    refine mem_coboundaries_of_coeff_zero p.2 (exists_cobdry_eq_of_forall_cycle
      (S := augFaces K) (j := n) (c := fun ρ => (p.1 ρ).coeff 0) fun z hz => ?_)
    exact LinearMap.congr_fun h ((boundariesOfCard k _ n).mkQ.submoduleMap _ ⟨z, hz⟩)
  · intro h
    obtain ⟨_, ⟨q, rfl⟩, e, he, hp⟩ := Submodule.mem_sup.mp h
    refine dual_homologyOfCard_ext fun z => (partitionFunctional_apply p z).trans ?_
    have hc : ∀ ρ ∈ augFaces K, ρ.card = n →
        (p.1 ρ).coeff 0 = cobdry k k k (fun η => (q η).coeff 0) ρ := by
      intro ρ hρ hn
      have h1 : p.1 = cobdry k _ _ q + e := hp.symm
      rw [h1, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_cobdry,
        mem_vanishing_iff.mp he ρ
        (disjoint_empty_right ρ) hn 0 (by rwa [Finsupp.support_zero, empty_union, union_empty]),
        add_zero]
    rw [linearCombination_congr_of_supp hc z.2.1, linearCombination_cobdry,
      show bd k z.1 = 0 from z.2.2, map_zero]
    rfl

/-- **The cohomology of the partition complex** in degree `n` is the reduced cohomology of `K` in
degree `n - 1`. -/
theorem finrank_ker_partitionMap (n : ℕ) :
    Module.finrank k (LinearMap.ker (partitionMap k K n)) =
      Module.finrank k (homologyOfCard k (augFaces K) n) := by
  let Φ : partitionCocycles k K n →ₗ[k] LinearMap.ker (partitionMap k K n) :=
    { toFun := fun p => ⟨Submodule.Quotient.mk p.1, mk_mem_ker_partitionMap.mpr p.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨⟨p, mk_mem_ker_partitionMap.mp hz⟩, rfl⟩
  have hker : LinearMap.ker Φ = LinearMap.ker (partitionFunctional k K n) := by
    rw [ker_partitionFunctional]
    ext p
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
    exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)
  rw [← (Φ.quotKerEquivOfSurjective hΦ).finrank_eq, (Submodule.quotEquivOfEq _ _ hker).finrank_eq,
    ((partitionFunctional k K n).quotKerEquivOfSurjective
      (partitionFunctional_surjective n)).finrank_eq, Subspace.dual_finrank_eq]

/-! ### The Koszul homology -/

omit [Fintype ι] [LinearOrder ι] in
/-- The Koszul homology for the members of a weakly regular sequence vanishes in positive degrees.
-/
theorem koszulCycles_le_koszulBoundaries_of_isWeaklyRegular {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {D : ℕ} {x : Fin D → A}
    (h : IsWeaklyRegular M ((List.finRange D).map x)) (j : ℕ) :
    koszulCycles x M (j + 1) ≤ koszulBoundaries x M (j + 1) := by
  by_cases hj : j + 1 ≤ D
  · refine koszulCycles_le_koszulBoundaries x (j := D - (j + 1))
      (by rw [Fintype.card_fin]; omega) (koszulExact_of_isWeaklyRegular x (fun r hr => ?_) h ?_)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      exact Ideal.subset_span ⟨i, rfl⟩
    · rw [List.length_map, List.length_finRange]
      omega
  · rintro f ⟨hf, -⟩
    have : f = 0 := funext fun τ => hf τ (by
      have := card_le_univ τ
      rw [Fintype.card_fin] at this
      omega)
    rw [this]
    exact zero_mem _

variable {D : ℕ} {x : Fin D → MvPolynomial ι k} (hx : ∀ i, (x i).IsHomogeneous 1)

variable (k K) in
/-- The grading of `Q^n`. -/
abbrev partitionGrading (n : ℕ) :
    PieceProj k x ((Finset ι → MvPolynomial ι k) ⧸ coboundaries k K ∅ n) :=
  quotProj (isGradedSubmodule_coboundaries n) x hx

/-- **The Koszul homology of the partition complex.** Let `x_1, …, x_D` be linear forms that are a
weakly regular sequence on `P^n` for all `n ≥ 1`.
For `p < s` the part of degree `s` of the Koszul homology of `Q^n` in degree `s - p` has dimension
`(D choose s) · dim H̃_{n+p-1}(K; k)`. -/
theorem finrank_strand_partition (hreg : ∀ n, IsWeaklyRegular
    ((Finset ι → MvPolynomial ι k) ⧸ vanishing k K ∅ (n + 1)) ((List.finRange D).map x))
    (n : ℕ) {p s : ℕ} (hp : p < s) :
    Module.finrank k ((strand (partitionGrading k K hx n) s).homology p) =
      D.choose s * Module.finrank k (homologyOfCard k (augFaces K) (n + p)) := by
  induction p generalizing n with
  | zero =>
    have := finite_quotProj_piece (isGradedSubmodule_coboundaries (k := k) (K := K) n) x hx 0
    rw [strand_homology_zero (GP := quotProj (isGradedSubmodule_vanishing (n + 1)) x hx)
      (φ := partitionMap k K n) (fun p m => ?_)
      (koszulCycles_le_koszulBoundaries_of_isWeaklyRegular (hreg n))
      (fun i z hz => smul_eq_zero_of_mem_ker hz (hx i)) (fun z hz => quotMap_zero_of_mem_ker hz) hp,
      finrank_ker_partitionMap, add_zero]
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact congrArg Submodule.Quotient.mk (compProj_cobdry p f).symm
  | succ p ih =>
    rw [strand_homology_succ (GP := quotProj (isGradedSubmodule_vanishing (n + 1)) x hx)
      (GN := partitionGrading k K hx (n + 1)) (φ := partitionMap k K n)
      (ψ := partitionQuot k K (n + 1)) (fun q m => ?_) (fun q m => ?_) (partitionMap_exact n)
      (partitionQuot_surjective _) (koszulCycles_le_koszulBoundaries_of_isWeaklyRegular (hreg n))
      (fun q z hz => quotMap_succ_of_mem_ker q hz) hp, ih (n + 1) (Nat.lt_of_succ_lt hp),
      show n + 1 + p = n + (p + 1) by omega]
    · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact congrArg Submodule.Quotient.mk (compProj_cobdry q f).symm
    · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rfl

/-- The contribution of the homology of `K` in the degree of the strand. -/
theorem choose_mul_finrank_le (hreg : ∀ n, IsWeaklyRegular
    ((Finset ι → MvPolynomial ι k) ⧸ vanishing k K ∅ (n + 1)) ((List.finRange D).map x))
    (n : ℕ) {s : ℕ} (hs : 0 < s) :
    D.choose s * Module.finrank k (homologyOfCard k (augFaces K) (n + s)) ≤
      Module.finrank k ((strand (partitionGrading k K hx n) s).homology s) := by
  obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
  have := finite_quotProj_piece (isGradedSubmodule_coboundaries (k := k) (K := K) n) x hx (p + 1)
  refine le_trans (le_of_eq ?_) (finrank_strand_homology_le
    (GP := quotProj (isGradedSubmodule_vanishing (n + 1)) x hx)
    (GN := partitionGrading k K hx (n + 1)) (φ := partitionMap k K n)
    (ψ := partitionQuot k K (n + 1)) (fun q m => ?_) (fun q m => ?_) (partitionMap_exact n)
    (partitionQuot_surjective _) (koszulCycles_le_koszulBoundaries_of_isWeaklyRegular (hreg n))
    (fun q z hz => quotMap_succ_of_mem_ker q hz) p)
  · rw [finrank_strand_partition hx hreg (n + 1) (Nat.lt_succ_self p),
      show n + 1 + p = n + (p + 1) by omega]
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact congrArg Submodule.Quotient.mk (compProj_cobdry q f).symm
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rfl

end Partition

end TopComb.FaceRingLocalCohomology
