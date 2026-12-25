module

public import TopComb.Index.SphereSubsetGenus
public import TopComb.Index.SphericalConeChains

/-!
# Chapter 5, §5.2. Genus of some subsets of `G`-spheres

Let a compact Lie group `G` act freely on a metric space `M`. The genus `gen(M)` in the sense of
Švarc is the least number of open sets covering `M/G` over which the orbit map `M → M/G` is a
trivial bundle. Theorem 5.2 gives a lower bound for the genus of the free part `Sⁿ ∖ A` of a sphere
with a smooth action of `G`, where `A` is a closed invariant set which is the image of a compact
`k`-dimensional manifold under a smooth map:

`gen(Sⁿ ∖ A) ≥ (n - k) / (1 + m)`, `m = dim G`.

Corollary 5.1 is the same bound for the Lusternik–Schnirelmann category of `(Sⁿ ∖ A)/G`, which
counts open sets, so that a point has category one. For `A = ∅` one takes `k = -1`; this case is
stated separately (`theorem_5_2_empty`, `corollary_5_1_empty`, `lemma_5_2_empty`).

Remarks on the statements:

* The bounds are stated as `⌈(n - k) / (1 + m)⌉₊ ≤ gen(Sⁿ ∖ A)`, which is equivalent since the genus
  is a natural number or `∞`. The hypothesis `k < n` of the book is not needed, since the bound is
  trivial for `k ≥ n`.
* The group `G` is assumed to be nontrivial. For the trivial group the orbit map is a homeomorphism,
  and the genus of every nonempty space is one (`gen_eq_one_of_subsingleton`), while
  `(n - k) / (1 + m) = n - k` may be larger than one, for example for `A = ∅` and `n ≥ 1`.
* Lemma 5.2 is stated for all `p < ⌈(n - k) / (1 + m)⌉`, that is, for all `p` with
  `k + p (1 + m) < n`, which is the condition used in the construction of the chain. For
  `p = ⌈(n - k) / (1 + m)⌉` a chain need not exist: for the antipodal action of the group with two
  elements on `S⁰` and `A = ∅` one has `n = 0`, `k = -1`, `m = 0`, and there is no chain with
  `p = 1` (`lemma_5_2_antipodal`), because `B₀` is not empty and `G · B₀ = S⁰`.
* In Proposition 5.1 the condition `-x₀ ∉ B` from the definition of the cone is used, and the
  condition `x₀ ∉ B` is not needed.

The proof of Theorem 5.2 in the library uses general position, by which `Sⁿ ∖ A` is
`(n - k - 2)`-connected, and Dold's theorem for a subgroup of prime order, instead of Lemma 5.2 and
Corollary 2.1.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction TopComb Topology
open scoped Manifold ContDiff Pointwise

namespace KushkuleyBalanov

/-! ### The genus -/

section Genus

/-- §5.2.1, Definition: the **genus** `gen(M)` of a free `G`-space `M`, the least number of open
sets covering the orbit space `M/G` such that the orbit map is a trivial bundle with fibre `G` over
each of them, or `∞` if there is no finite cover of this kind. -/
abbrev gen (G M : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M] : ℕ∞ :=
  PrincipalGenus.genus G M

/-- The definition of the genus, written out: `gen(M) ≤ r` if and only if `M/G` is covered by `r`
open sets `U` with homeomorphisms `p⁻¹(U) ≅ U × G` over `U`. -/
theorem gen_le_iff {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M]
    {r : ℕ} : gen G M ≤ r ↔ ∃ U : Fin r → Set (orbitRel.Quotient G M), (∀ i, IsOpen (U i)) ∧
      (∀ i, ∃ e : Quotient.mk (orbitRel G M) ⁻¹' U i ≃ₜ U i × G,
        ∀ x, ((e x).1 : orbitRel.Quotient G M) = Quotient.mk _ (x : M)) ∧ ⋃ i, U i = univ := by
  refine PrincipalGenus.genus_le_iff.trans (exists_congr fun U => and_congr_right fun _ =>
    and_congr_left fun _ => forall_congr' fun i => exists_congr fun e => forall_congr' fun x => ?_)
  exact Subtype.ext_iff

/-- The genus of a nonempty space with an action of the trivial group is one. -/
theorem gen_eq_one_of_subsingleton {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Subsingleton G] [TopologicalSpace M] [T2Space M]
    [Nonempty M] [MulAction G M] [ContinuousSMul G M] : gen G M = 1 :=
  PrincipalGenus.genus_eq_one_of_subsingleton

end Genus

/-! ### Theorem 5.2 and Corollary 5.1 -/

private theorem ceil_div_le {a b m : ℕ} {q : ℚ} {g : ℕ∞} (h : (a : ℕ∞) ≤ g * (m + 1 : ℕ) + b)
    (hq : q = a - b) : (⌈q / (1 + m)⌉₊ : ℕ∞) ≤ g := by
  induction g using ENat.recTopCoe with
  | top => exact le_top
  | coe r =>
    have h1 : a ≤ r * (m + 1) + b := by exact_mod_cast h
    have h2 : (a : ℚ) ≤ r * (m + 1) + b := by exact_mod_cast h1
    refine Nat.cast_le.2 (Nat.ceil_le.2 ?_)
    rw [div_le_iff₀ (by positivity), hq]
    linarith

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n + 1)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace H G] [LieGroup J ∞ G]
  [MulAction G (sphere (0 : V) 1)] [ContMDiffSMul J (𝓡 n) ∞ G (sphere (0 : V) 1)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N] [CompactSpace N]
  {f : N → sphere (0 : V) 1}

omit [CompactSpace N] in
/-- The linear cone over the image of a `k`-dimensional manifold has dimension `k + 1`. -/
private theorem isDiffImage_cone [LindelofSpace N] (hf : ContMDiff J' (𝓡 n) ∞ f) :
    IsDiffImage (finrank ℝ E' + 1) (linearCone (range f)) := by
  have : IsManifold J' 1 N := IsManifold.of_le (n := ∞) (by simp)
  refine IsDiffImage.linearCone ?_
  rw [← range_comp]
  exact isDiffImage_range (I := J')
    (((contMDiff_coe_sphere (E := V) (n := n) (m := ∞)).comp hf).mdifferentiable (by simp))

variable (n)

include J in
/-- **Theorem 5.2.** Let a nontrivial compact Lie group `G` of dimension `m` act smoothly on `Sⁿ`,
and let `A` be a closed invariant subset such that `G` acts freely on `Sⁿ ∖ A`. If `A` is the image
of a compact `k`-dimensional manifold `N` under a smooth map `f`, then
`gen(Sⁿ ∖ A) ≥ (n - k) / (1 + m)`. The manifold `N` may have a boundary or corners. -/
theorem theorem_5_2 [Nontrivial G] (hf : ContMDiff J' (𝓡 n) ∞ f)
    (A : SubMulAction G (sphere (0 : V) 1)) (hA : (A : Set (sphere (0 : V) 1)) = range f)
    (hfree : IsFreeAction G ↥Aᶜ) :
    (⌈((n : ℚ) - finrank ℝ E') / (1 + finrank ℝ E)⌉₊ : ℕ∞) ≤ gen G ↥Aᶜ := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ContMDiffSMul.continuousSMul (I := J) (I' := 𝓡 n) (n := ∞)
  have h := PrincipalGenus.finrank_le_genus_of_sphere J (C := Aᶜ) rfl hfree
    (hA ▸ (isCompact_range hf.continuous).isClosed) (hA ▸ isDiffImage_cone hf)
  rw [show finrank ℝ V = n + 1 from Fact.out] at h
  exact ceil_div_le h (by push_cast; ring)

include J in
/-- **Corollary 5.1.** Under the conditions of Theorem 5.2 the Lusternik–Schnirelmann category of
`(Sⁿ ∖ A)/G`, which counts open sets, is at least `(n - k) / (1 + m)`. -/
theorem corollary_5_1 [Nontrivial G] (hf : ContMDiff J' (𝓡 n) ∞ f)
    (A : SubMulAction G (sphere (0 : V) 1)) (hA : (A : Set (sphere (0 : V) 1)) = range f)
    (hfree : IsFreeAction G ↥Aᶜ) : (⌈((n : ℚ) - finrank ℝ E') / (1 + finrank ℝ E)⌉₊ : ℕ∞) ≤
      TauCeti.lsCategoryCount (orbitRel.Quotient G ↥Aᶜ) univ :=
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ContMDiffSMul.continuousSMul (I := J) (I' := 𝓡 n) (n := ∞)
  (theorem_5_2 n J hf A hA hfree).trans
    (PrincipalGenus.genus_le_lsCategoryCount_of_lieGroup J hfree)

include J in
/-- **Theorem 5.2 for `A = ∅`**, where `k = -1`: if a nontrivial compact Lie group `G` of dimension
`m` acts smoothly and freely on `Sⁿ`, then `gen(Sⁿ) ≥ (n + 1) / (1 + m)`. -/
theorem theorem_5_2_empty [Nontrivial G] (hfree : IsFreeAction G (sphere (0 : V) 1)) :
    (⌈((n : ℚ) - (-1)) / (1 + finrank ℝ E)⌉₊ : ℕ∞) ≤ gen G (sphere (0 : V) 1) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ContMDiffSMul.continuousSMul (I := J) (I' := 𝓡 n) (n := ∞)
  let i : EquivariantMap G ↥(⊤ : SubMulAction G (sphere (0 : V) 1)) (sphere (0 : V) 1) :=
    { toFun := Subtype.val
      continuous_toFun := continuous_subtype_val
      map_smul' := fun _ _ => rfl }
  have h := PrincipalGenus.finrank_le_genus_of_sphere J (C := (⊤ : SubMulAction G _))
    (A := ∅) (compl_empty.symm ▸ rfl) (fun _ _ h => hfree (congrArg Subtype.val h)) isClosed_empty
    isDiffImage_linearCone_empty
  rw [show finrank ℝ V = n + 1 from Fact.out] at h
  exact (ceil_div_le h (by push_cast; ring)).trans (PrincipalGenus.genus_le_of_map hfree i)

include J in
/-- **Corollary 5.1 for `A = ∅`**, where `k = -1`: `cat(Sⁿ/G) ≥ (n + 1) / (1 + m)`. -/
theorem corollary_5_1_empty [Nontrivial G] (hfree : IsFreeAction G (sphere (0 : V) 1)) :
    (⌈((n : ℚ) - (-1)) / (1 + finrank ℝ E)⌉₊ : ℕ∞) ≤
      TauCeti.lsCategoryCount (orbitRel.Quotient G (sphere (0 : V) 1)) univ :=
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ContMDiffSMul.continuousSMul (I := J) (I' := 𝓡 n) (n := ∞)
  (theorem_5_2_empty n J hfree).trans
    (PrincipalGenus.genus_le_lsCategoryCount_of_lieGroup J hfree)

/-! ### Cones and chains -/

variable {n}

omit [Fact (finrank ℝ V = n + 1)] in
/-- §5.2.1, Definition: the (spherical) cone `Con(x₀, B)` over a nonempty set `B` with vertex `x₀`,
where `-x₀ ∉ B`, consists of the points `φ⁻¹((1 - t) φ(x) + t φ(x₀))` with `x ∈ B` and `t ∈ [0, 1]`,
where `φ` is the stereographic projection of `Sⁿ ∖ {-x₀}`. -/
theorem con_eq (x₀ : sphere (0 : V) 1) {B : Set (sphere (0 : V) 1)} (hB : B.Nonempty) :
    sphericalCone x₀ B = (stereoAt x₀).symm '' {z | ∃ x ∈ B, ∃ t ∈ Icc (0 : ℝ) 1,
      z = (1 - t) • stereoAt x₀ x + t • stereoAt x₀ x₀} :=
  sphericalCone_of_nonempty x₀ hB

omit [Fact (finrank ℝ V = n + 1)] in
/-- §5.2.1, Definition: `Con(x₀, ∅) = {x₀}`. -/
theorem con_empty (x₀ : sphere (0 : V) 1) : sphericalCone x₀ ∅ = {x₀} := sphericalCone_empty x₀

/-- **Proposition 5.1.** Let `B` be a compact subset of `Sⁿ` with `-x₀ ∉ B`. Every neighbourhood `U`
of `Con(x₀, B)` contains a compact, contractible and locally contractible set `K` with `B ⊆ Int K`
and `Con(x₀, B) ⊆ K`. The set `K` is a neighbourhood of the whole cone, and every point of `K` has a
neighbourhood basis of contractible sets. -/
theorem proposition_5_1 [FiniteDimensional ℝ V] {x₀ : sphere (0 : V) 1}
    {B U : Set (sphere (0 : V) 1)} (hB : IsCompact B) (h : -x₀ ∉ B)
    (hU : U ∈ 𝓝ˢ (sphericalCone x₀ B)) :
    ∃ K, IsCompact K ∧ ContractibleSpace K ∧ StronglyLocallyContractibleSpace K ∧ K ⊆ U ∧
      B ⊆ interior K ∧ sphericalCone x₀ B ⊆ interior K :=
  let ⟨K, hK, hc, hl, hBK, hKU⟩ := exists_contractible_nhds_sphericalCone hB h isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  ⟨K, hK, hc, hl, hKU.trans interior_subset, (subset_sphericalCone h).trans hBK, hBK⟩

private theorem add_mul_le {k m p : ℕ}
    (hp : p < ⌈((n : ℚ) - k) / (1 + m)⌉₊) : k + 1 + p * (m + 1) ≤ n := by
  have h := Nat.lt_ceil.1 hp
  rw [lt_div_iff₀ (by positivity), lt_sub_iff_add_lt] at h
  have h1 : p * (1 + m) + k < n := by exact_mod_cast h
  rw [add_comm m 1]
  omega

include J in
/-- **Lemma 5.2.** Under the conditions of Theorem 5.2 on the action and on `A`, for every
`p < ⌈(n - k) / (1 + m)⌉` there is a chain of compact sets
`A ⊆ A₀ ⊆ B₀ ⊆ A₁ ⊆ B₁ ⊆ ⋯ ⊆ B_{p-1} ⊆ A_p ⊆ Sⁿ` such that `A_p ≠ Sⁿ`, the sets `B_i` are
contractible and locally contractible, `A_{i+1}` is the union of the orbits through the points of
`B_i`, and `A₀` is an invariant neighbourhood of `A`; see `TopComb.IsConeChain`. Freeness of the
action on `Sⁿ ∖ A` is not needed. For the range of `p` see the introduction of this file and
`lemma_5_2_antipodal`. -/
theorem lemma_5_2 (hf : ContMDiff J' (𝓡 n) ∞ f) (A : SubMulAction G (sphere (0 : V) 1))
    (hA : (A : Set (sphere (0 : V) 1)) = range f) {p : ℕ}
    (hp : p < ⌈((n : ℚ) - finrank ℝ E') / (1 + finrank ℝ E)⌉₊) :
    ∃ A' B' : ℕ → Set (sphere (0 : V) 1), IsConeChain G (A : Set (sphere (0 : V) 1)) p A' B' :=
  exists_isConeChain J p (hA ▸ (isCompact_range hf.continuous).isClosed) (fun g _ => A.smul_mem g)
    (hA ▸ isDiffImage_cone hf) (add_mul_le hp)

include J in
/-- **Lemma 5.2 for `A = ∅`**, where `k = -1`: the chain exists for `p < ⌈(n + 1) / (1 + m)⌉`. -/
theorem lemma_5_2_empty {p : ℕ} (hp : p < ⌈((n : ℚ) - (-1)) / (1 + finrank ℝ E)⌉₊) :
    ∃ A' B' : ℕ → Set (sphere (0 : V) 1),
      IsConeChain G (∅ : Set (sphere (0 : V) 1)) p A' B' := by
  refine exists_isConeChain J (n := n) p isClosed_empty (fun _ _ h => h.elim)
    isDiffImage_linearCone_empty ?_
  have h := Nat.lt_ceil.1 hp
  rw [lt_div_iff₀ (by positivity), sub_neg_eq_add] at h
  have h1 : p * (1 + finrank ℝ E) < n + 1 := by exact_mod_cast h
  rw [add_comm (finrank ℝ E) 1]
  omega

end Sphere

/-- For the antipodal action of the group `{1, -1}` on the sphere `S⁰` and `A = ∅`, where `n = 0`,
`k = -1`, `m = 0` and `⌈(n - k) / (1 + m)⌉ = 1`, there is no chain as in Lemma 5.2 with `p = 1`. -/
theorem lemma_5_2_antipodal :
    ¬ ∃ A' B' : ℕ → Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1),
      IsConeChain (sphere (0 : ℝ) 1) (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) 1
        A' B' := by
  rintro ⟨A', B', h⟩
  have : IsPretransitive (sphere (0 : ℝ) 1) (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    refine ⟨fun x y => ?_⟩
    have hs (z : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
        |(z : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      have := norm_eq_of_mem_sphere z
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at this
    refine ⟨⟨(y : EuclideanSpace ℝ (Fin 1)) 0 * (x : EuclideanSpace ℝ (Fin 1)) 0, ?_⟩,
      Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hs, hs, one_mul]
    · ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change ((y : EuclideanSpace ℝ (Fin 1)) 0 * (x : EuclideanSpace ℝ (Fin 1)) 0) *
        (x : EuclideanSpace ℝ (Fin 1)) 0 = _
      rw [mul_assoc, ← abs_mul_abs_self, hs, one_mul, mul_one]
  exact one_ne_zero h.eq_zero_of_isPretransitive

end KushkuleyBalanov
