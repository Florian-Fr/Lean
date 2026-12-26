module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TopComb.SubgroupComplexesWebb.HomFunctor
public import TopComb.SubgroupComplexesWebb.WebbTheorem

/-!
# Webb's alternating sum formula for group cohomology

Let `P` be a finite poset with an action of a finite group `G` such that the fixed points of all
`p`-subgroups `H ≠ 1` are contractible, for instance the poset `S_p(G)` of the nontrivial
`p`-subgroups. Let `k` be a field of characteristic `p` and let `M` be a finite-dimensional
representation of `G` over `k`. Then for all `n ≥ 1`

`dim H^n(G; M) = ∑_σ (-1)^(dim σ) dim H^n(G_σ; M)`,

where `σ` runs over representatives of the orbits of the nonempty chains in `P`, and `G_σ` is the
stabilizer of `σ`.

* `TopComb.SubgroupComplexes.finrank_cohomologyInto_permRep`: the dimension of the cohomology with
  coefficients in the linear maps from a permutation module to `M`.
* `TopComb.SubgroupComplexes.sum_neg_one_pow_mul_finrank_eq_zero`: the alternating sum of the
  dimensions of the modules in a contractible finite complex is zero.
* `TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum`: **Webb's formula** for posets.
* `TopComb.SubgroupComplexes.finrank_groupCohomology_eq_sum_pSubgroupPoset`: the case of `S_p(G)`.

## References

* P. J. Webb, *A local method in group cohomology*, Comment. Math. Helv. 62 (1987), 135–167.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits MulAction

namespace TopComb.SubgroupComplexes

/-! ### Dimensions -/

section Dimension

variable {k G : Type u} [Field k] [Group G]

/-- The cohomology groups of a finite group with finite-dimensional coefficients are
finite-dimensional. -/
theorem finite_groupCohomology [Finite G] (M : Rep.{u} k G) [Module.Finite k M.V] (n : ℕ) :
    Module.Finite k (groupCohomology M n) := by
  have h1 : Module.Finite k ((groupCohomology.inhomogeneousCochains M).X n) :=
    inferInstanceAs (Module.Finite k ((Fin n → G) → M.V))
  have h2 : Module.Finite k (groupCohomology.cocycles M n) :=
    Module.Finite.of_injective (groupCohomology.iCocycles M n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (groupCohomology.π M n).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- An additive functor on a direct sum, in terms of dimensions. -/
theorem finrank_map_eq_sum {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] (F : 𝒞 ⥤ ModuleCat.{u} k)
    [F.Additive] {Ω : Type*} [Fintype Ω] {Y : 𝒞} {Z : Ω → 𝒞} (π : ∀ ω, Y ⟶ Z ω) (ι : ∀ ω, Z ω ⟶ Y)
    (h1 : ∀ ω, ι ω ≫ π ω = 𝟙 _) (h2 : ∀ ω ω', ω ≠ ω' → ι ω ≫ π ω' = 0)
    (h3 : ∑ ω, π ω ≫ ι ω = 𝟙 _) [∀ ω, Module.Finite k (F.obj (Z ω))] :
    Module.finrank k (F.obj Y) = ∑ ω, Module.finrank k (F.obj (Z ω)) := by
  classical
  let e : F.obj Y ≃ₗ[k] ∀ ω, F.obj (Z ω) :=
    { LinearMap.pi fun ω => (F.map (π ω)).hom with
      invFun := fun v => ∑ ω, (F.map (ι ω)).hom (v ω)
      left_inv := fun v => by
        have h4 := congrArg (fun f => (ModuleCat.Hom.hom f) v) (congrArg F.map h3)
        rw [F.map_sum, F.map_id, ModuleCat.hom_sum, LinearMap.sum_apply] at h4
        refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) h4
        rw [F.map_comp]
        rfl
      right_inv := fun v => funext fun ω => by
        change (F.map (π ω)).hom (∑ ω', (F.map (ι ω')).hom (v ω')) = v ω
        have h5 (ω' : Ω) : (F.map (π ω)).hom ((F.map (ι ω')).hom (v ω')) =
            (F.map (ι ω' ≫ π ω)).hom (v ω') := by rw [F.map_comp]; rfl
        rw [map_sum, Finset.sum_congr rfl fun ω' _ => h5 ω', Finset.sum_eq_single ω]
        · rw [h1, F.map_id]
          rfl
        · intro ω' _ hne
          rw [h2 _ _ hne, F.map_zero]
          rfl
        · exact fun h => (h (Finset.mem_univ _)).elim }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

variable [Finite G] (M : Rep.{u} k G) [Module.Finite k M.V]

/-- **The cohomology with coefficients in the linear maps from a permutation module.** For a finite
`G`-set `X` the dimension of `H^n(G; Hom_k(k[X], M))` is the sum of the dimensions of the groups
`H^n(G_x; M)`, where `x` runs over representatives of the orbits. -/
theorem finrank_cohomologyInto_permRep (X : Type u) [MulAction G X] [Finite X] (n : ℕ) :
    Module.finrank k (groupCohomology ((homInto M).obj (.op (Rep.of (permRep k G X)))) n) =
      ∑ᶠ ω : orbitRel.Quotient G X,
        Module.finrank k (groupCohomology (resStabilizer M ω.out) n) := by
  classical
  have : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  have hS (x : X) : groupCohomology (coindStabilizer M x) n ≅
      groupCohomology (resStabilizer M x) n :=
    groupCohomology.coindIso (resStabilizer M x) n
  have hfin (x : X) : Module.Finite k
      ((groupCohomology.functor k G n).obj (coindStabilizer M x)) :=
    have : Module.Finite k (resStabilizer M x).V := ‹Module.Finite k M.V›
    have := finite_groupCohomology (resStabilizer M x) n
    Module.Finite.equiv (hS x).symm.toLinearEquiv
  have h := finrank_map_eq_sum (groupCohomology.functor k G n)
    (fun ω : orbitRel.Quotient G X => homPermToCoind M ω.out) (fun ω => coindToHomPerm M ω.out)
    (fun ω => coindToHomPerm_comp_self M _) (fun ω ω' hne => coindToHomPerm_comp_of_notMem M
      fun h => hne ?_) (sum_homPermToCoind_comp M X)
  · rw [finsum_eq_sum_of_fintype]
    exact h.trans (Finset.sum_congr rfl fun ω _ => (hS ω.out).toLinearEquiv.finrank_eq)
  · rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
    exact (Quotient.sound h).symm

end Dimension

/-! ### Alternating sums of dimensions -/

/-- **The Euler characteristic of a contractible complex.** Let `D⁰ → D¹ → ⋯` be a complex of
finite-dimensional vector spaces with a contraction, such that `Dⁿ = 0` for `n = N + 1`. Then the
alternating sum of the dimensions of `D⁰, …, D^N` is zero. -/
theorem sum_neg_one_pow_mul_finrank_eq_zero {k : Type*} [Field k] {D : ℕ → Type*}
    [∀ n, AddCommGroup (D n)] [∀ n, Module k (D n)] [∀ n, Module.Finite k (D n)]
    (δ : ∀ n, D n →ₗ[k] D (n + 1)) (s : ∀ n, D (n + 1) →ₗ[k] D n)
    (hδ : ∀ n x, δ (n + 1) (δ n x) = 0) (h0 : ∀ x, s 0 (δ 0 x) = x)
    (hs : ∀ n x, δ n (s n x) + s (n + 1) (δ (n + 1) x) = x) (N : ℕ)
    (hN : Subsingleton (D (N + 1))) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (D n) = 0 := by
  have key (m : ℕ) : ∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * Module.finrank k (D n) =
      (-1) ^ m * Module.finrank k (LinearMap.range (δ m)) := by
    induction m with
    | zero =>
      rw [Finset.sum_range_one, LinearMap.finrank_range_of_inj (Function.LeftInverse.injective h0)]
    | succ m ih =>
      have h1 : LinearMap.ker (δ (m + 1)) = LinearMap.range (δ m) := by
        refine le_antisymm ?_ ?_
        · intro x hx
          have := hs m x
          rw [LinearMap.mem_ker.1 hx, map_zero, add_zero] at this
          exact ⟨s m x, this⟩
        · rintro _ ⟨x, rfl⟩
          exact hδ m x
      have h2 := (δ (m + 1)).finrank_range_add_finrank_ker
      rw [h1] at h2
      rw [Finset.sum_range_succ, ih, ← h2]
      push_cast
      ring
  have h1 : LinearMap.range (δ N) = ⊥ := Subsingleton.elim _ _
  rw [key, h1, finrank_bot, Nat.cast_zero, mul_zero]

/-! ### Webb's formula -/

section Formula

variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [Group G] [Finite G]
  {P : Type u} [PartialOrder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]

/-- The sum of the dimensions of the groups `H^n(G_σ; M)`, where `σ` runs over representatives of
the orbits of the chains with `m` elements in the poset `P`, and `G_σ` is the stabilizer. -/
def chainStabilizerDim (P : Type u) [PartialOrder P] [MulAction G P]
    [CovariantClass G P (· • ·) (· ≤ ·)] (M : Rep.{u} k G) (n m : ℕ) : ℕ :=
  ∑ᶠ ω : orbitRel.Quotient G (PosetChain P m),
    Module.finrank k (groupCohomology (resStabilizer M ω.out) n)

omit [Finite G] in
/-- The linear maps from the permutation module of a point to `M` are the elements of `M`. -/
theorem nonempty_homPerm_iso (M : Rep.{u} k G) (X : Type u) [MulAction G X] [Unique X] :
    Nonempty ((homInto M).obj (.op (Rep.of (permRep k G X))) ≅ M) := by
  have hext {φ ψ : (X →₀ k) →ₗ[k] M.V}
      (h : φ (Finsupp.single default 1) = ψ (Finsupp.single default 1)) : φ = ψ :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by rw [Subsingleton.elim x default]; exact h)
  let r (v : M.V) : (X →₀ k) →ₗ[k] M.V := Finsupp.linearCombination k fun _ => v
  have hr (v : M.V) : r v (Finsupp.single default 1) = v :=
    (Finsupp.linearCombination_single ..).trans (one_smul _ _)
  let f : (homInto M).obj (.op (Rep.of (permRep k G X))) ⟶ M :=
    Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (LinearMap.applyₗ (Finsupp.single default 1) : ((X →₀ k) →ₗ[k] M.V) →ₗ[k] M.V) fun g φ => by
        change M.ρ g (φ (permRep k G X g⁻¹ (Finsupp.single default 1))) = M.ρ g (φ _)
        rw [permRep_single, Subsingleton.elim (g⁻¹ • (default : X)) default])
  let b : M ⟶ (homInto M).obj (.op (Rep.of (permRep k G X))) :=
    Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      ({ toFun := r
         map_add' := fun v w => hext (by rw [hr, LinearMap.add_apply, hr, hr])
         map_smul' := fun c v => hext (by rw [hr, LinearMap.smul_apply, hr]; rfl) } :
        M.V →ₗ[k] ((X →₀ k) →ₗ[k] M.V)) fun g v => hext (by
          refine (hr _).trans ?_
          change M.ρ g v = M.ρ g (r v (permRep k G X g⁻¹ (Finsupp.single default 1)))
          rw [permRep_single, Subsingleton.elim (g⁻¹ • (default : X)) default, hr]))
  exact ⟨⟨f, b, Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (LinearMap.ext fun φ => hext (hr _))), Rep.hom_ext
      (Representation.IntertwiningMap.toLinearMap_injective _ _ (LinearMap.ext fun v => hr v))⟩⟩

/-- The empty chain contributes the cohomology of `G`. -/
theorem chainStabilizerDim_zero (M : Rep.{u} k G) [Module.Finite k M.V] (n : ℕ) :
    chainStabilizerDim P M n 0 = Module.finrank k (groupCohomology M n) := by
  let _ : Unique (PosetChain P 0) :=
    { default := ⟨∅, by simp [IsChain], rfl⟩
      uniq := fun s => Subtype.ext (Finset.card_eq_zero.1 s.2.2) }
  obtain ⟨e⟩ := nonempty_homPerm_iso M (PosetChain P 0)
  exact (finrank_cohomologyInto_permRep M (PosetChain P 0) n).symm.trans
    ((groupCohomology.functor k G n).mapIso e).toLinearEquiv.finrank_eq

variable [Finite P]

/-- **Webb's formula, symmetric form.** The sum over representatives of the orbits of all chains,
including the empty chain with the stabilizer `G`. -/
theorem sum_neg_one_pow_mul_chainStabilizerDim (hk : IsPLocal p k)
    (hP : HasContractibleFixedPoints p G P) (M : Rep.{u} k G) [Module.Finite k M.V] (n : ℕ) :
    ∑ m ∈ Finset.range (Nat.card P + 1), (-1 : ℤ) ^ m * chainStabilizerDim P M (n + 1) m = 0 := by
  classical
  obtain ⟨h⟩ := exists_homotopy_map_posetChainComplex_zero hk hP (cohomologyInto M (n + 1))
    fun A hA => cohomologyInto_projective M n A hA
  set K := ((cohomologyInto M (n + 1)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (posetChainComplex k G P) with hK
  have hKX (m : ℕ) : (K.X m).unop = groupCohomology ((homInto M).obj
    (.op (Rep.of (permRep k G (PosetChain P m))))) (n + 1) := rfl
  have hfin (m : ℕ) : Module.Finite k (K.X m).unop := by
    have h1 : Module.Finite k (((homInto M).obj
        (.op (Rep.of (permRep k G (PosetChain P m)))) : Rep.{u} k G)).V :=
      inferInstanceAs (Module.Finite k ((PosetChain P m →₀ k) →ₗ[k] M.V))
    exact @finite_groupCohomology _ _ _ _ _ ((homInto M).obj
      (.op (Rep.of (permRep k G (PosetChain P m))))) h1 (n + 1)
  have hdim (m : ℕ) : Module.finrank k (K.X m).unop = chainStabilizerDim P M (n + 1) m :=
    finrank_cohomologyInto_permRep M (PosetChain P m) (n + 1)
  have hN : Subsingleton (K.X (Nat.card P + 1)).unop := by
    have h1 : IsEmpty (PosetChain P (Nat.card P + 1)) := ⟨fun s => by
      have h2 := Nat.card_le_card_of_injective (Subtype.val : s.1 → P) Subtype.val_injective
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, s.2.2] at h2
      omega⟩
    have h3 : IsEmpty (orbitRel.Quotient G (PosetChain P (Nat.card P + 1))) :=
      ⟨fun ω => h1.elim ω.out⟩
    rw [← Module.finrank_zero_iff (R := k), hdim, chainStabilizerDim, finsum_of_isEmpty]
  have := sum_neg_one_pow_mul_finrank_eq_zero (k := k) (D := fun m => (K.X m).unop)
    (fun m => (K.d (m + 1) m).unop.hom) (fun m => (h.hom m (m + 1)).unop.hom) ?_ ?_ ?_
    (Nat.card P) hN
  · simpa only [hdim] using this
  · intro m x
    have h1 := congrArg (fun f => f.unop.hom x) (K.d_comp_d (m + 2) (m + 1) m)
    exact h1
  · intro x
    have h1 := h.comm 0
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
      HomologicalComplex.zero_f, add_zero] at h1
    exact (congrArg (fun f => f.unop.hom x) h1).symm
  · intro m x
    have h1 := h.comm (m + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
      HomologicalComplex.zero_f, add_zero] at h1
    exact (congrArg (fun f => f.unop.hom x) h1).symm

/-- **Webb's formula** (P. J. Webb, *A local method in group cohomology*, 1987). Let `P` be a finite
poset with an action of a finite group `G` such that the fixed points of all `p`-subgroups `H ≠ 1`
are contractible. Let `k` be a field of characteristic `p` and let `M` be a finite-dimensional
representation of `G` over `k`. For all `n ≥ 1` the dimension of `H^n(G; M)` is the sum of
`(-1)^(dim σ) dim H^n(G_σ; M)`, where `σ` runs over representatives of the orbits of the nonempty
chains of `P`. The chains `σ` with `m + 1` elements have dimension `m`. -/
theorem finrank_groupCohomology_eq_sum [CharP k p] (hP : HasContractibleFixedPoints p G P)
    (M : Rep.{u} k G) [Module.Finite k M.V] {n : ℕ} (hn : 1 ≤ n) :
    (Module.finrank k (groupCohomology M n) : ℤ) =
      ∑ m ∈ Finset.range (Nat.card P), (-1 : ℤ) ^ m * chainStabilizerDim P M n (m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := sum_neg_one_pow_mul_chainStabilizerDim (isPLocal_of_charP p k) hP M n
  rw [Finset.sum_range_succ', chainStabilizerDim_zero, pow_zero, one_mul] at h
  rw [eq_neg_of_add_eq_zero_right h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **Webb's formula for the poset of `p`-subgroups.** For all `n ≥ 1` the dimension of `H^n(G; M)`
is the alternating sum of the dimensions of the groups `H^n(G_σ; M)`, where `σ` runs over
representatives of the orbits of the nonempty chains of nontrivial `p`-subgroups of `G`, and `G_σ`
is the stabilizer of `σ`, that is, the intersection of the normalizers of the elements of `σ`. -/
theorem finrank_groupCohomology_eq_sum_pSubgroupPoset [CharP k p] (M : Rep.{u} k G)
    [Module.Finite k M.V] {n : ℕ} (hn : 1 ≤ n) :
    (Module.finrank k (groupCohomology M n) : ℤ) =
      ∑ m ∈ Finset.range (Nat.card (PSubgroupPoset p G)),
        (-1 : ℤ) ^ m * chainStabilizerDim (PSubgroupPoset p G) M n (m + 1) :=
  finrank_groupCohomology_eq_sum (hasContractibleFixedPoints_pSubgroupPoset p G) M hn

end Formula

end TopComb.SubgroupComplexes
