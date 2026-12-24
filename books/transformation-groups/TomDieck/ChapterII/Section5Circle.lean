module

public import TopComb.TransformationGroups.CircleDegrees.FixedDimensions
public import TopComb.TransformationGroups.CircleDegrees.InvolutionDegree
public import TopComb.TransformationGroups.CircleDegrees.OrientedEquivalence
public import TopComb.TransformationGroups.CircleDegrees.OrthogonalJoin

/-!
# Chapter II, Section 5: degrees for the circle and for tori

T. tom Dieck, *Transformation Groups*, Section II.5, pp. 136–139:

* (5.12), maps `S^{U ⊕ W} → S^W` for the antipodal involution on `U`;
* (5.15), `d(f) = ∏ (lᵢ / kᵢ) d(f^C)` for the circle `C`, with the consequences on pp. 137 and 138;
* (5.19), Exercise 1, the "if" part, and Exercise 2 for a torus.

Complex representations are finite-dimensional complex inner product spaces with a homomorphism
`ρ` to the group of linear isometries, such that `z ↦ ρ z v` is continuous for all `v`. The unit
sphere `S(V)` with its action is `UnitaryRep.Sphere ρ`, the space `V^H` is `UnitaryRep.fixed ρ H`,
and `V_C` is its orthogonal complement `UnitaryRep.moved ρ` for `H = C`. The degree `d(f)` is
`UnitaryRep.degree f` and the degree of `f^H : S(V^H) → S(W^H)` is `UnitaryRep.fixedDegree f H`,
both for the orientations given by the complex structures.
-/

public section

noncomputable section

open Metric Module TopComb TopComb.UnitaryRep

namespace TomDieck

section Circle

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : Circle →* (V ≃ₗᵢ[ℂ] V)} {σ : Circle →* (W ≃ₗᵢ[ℂ] W)}

/-- **II §5, p. 137**: the complement `V_C` of the fixed space `V^C` is an orthogonal sum
`⊕ V(kᵢ)`, where `z` acts on `V(k) = ℂ` as multiplication by `z ^ k`; all `kᵢ` are nonzero. -/
theorem unnumbered_II_5_p137_weights (hρ : ∀ v, Continuous fun z ↦ ρ z v) {n : ℕ}
    (hn : finrank ℂ (moved ρ) = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (moved ρ)) (k : Fin n → ℤ),
      (∀ (z : Circle) (i : Fin n), ρ z (b i) = ((z ^ k i : Circle) : ℂ) • (b i : V)) ∧
      ∀ i, k i ≠ 0 := by
  obtain ⟨b, k, hb⟩ := exists_isWeightBasis hρ hn
  exact ⟨b, k, hb, hb.ne_zero⟩

/-- **Display II(5.15)** (p. 137). Let `f : S(V) → S(W)` be an equivariant map of unit spheres of
complex representations of the circle `C`, with `dim V^C = dim W^C`, `V_C = ⊕ V(kᵢ)` and
`W_C = ⊕ V(lᵢ)`, `i = 1, …, n`. Then `d(f) = ∏ (lᵢ / kᵢ) d(f^C)`. -/
theorem display_II_5_15 {n : ℕ} (hd : finrank ℂ (fixed ρ ⊤) = finrank ℂ (fixed σ ⊤))
    {b : OrthonormalBasis (Fin n) ℂ (moved ρ)} {k : Fin n → ℤ} (hb : IsWeightBasis ρ b k)
    {c : OrthonormalBasis (Fin n) ℂ (moved σ)} {l : Fin n → ℤ} (hc : IsWeightBasis σ c l)
    (f : EquivariantMap Circle (Sphere ρ) (Sphere σ)) :
    (degree f : ℚ) = (∏ i, (l i : ℚ) / k i) * fixedDegree f ⊤ := by
  have hk : (∏ i, (k i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Int.cast_ne_zero.2 (hb.ne_zero i)
  have h := congrArg (Int.cast (R := ℚ)) (degree_mul_prod_weights hd hb hc f)
  push_cast at h
  rw [Finset.prod_div_distrib, div_mul_eq_mul_div, eq_div_iff hk, h, mul_comm]

/-- **II §5, p. 138**: since the degrees are integers, (5.15) gives divisibility properties. If the
product of the `kᵢ` is prime to the product of the `lᵢ`, then `∏ kᵢ` divides `d(f^C)` and `∏ lᵢ`
divides `d(f)`. -/
theorem unnumbered_II_5_p138_divisibility {n : ℕ}
    (hd : finrank ℂ (fixed ρ ⊤) = finrank ℂ (fixed σ ⊤))
    {b : OrthonormalBasis (Fin n) ℂ (moved ρ)} {k : Fin n → ℤ} (hb : IsWeightBasis ρ b k)
    {c : OrthonormalBasis (Fin n) ℂ (moved σ)} {l : Fin n → ℤ} (hc : IsWeightBasis σ c l)
    (hkl : IsCoprime (∏ i, k i) (∏ i, l i)) (f : EquivariantMap Circle (Sphere ρ) (Sphere σ)) :
    ∏ i, k i ∣ fixedDegree f ⊤ ∧ ∏ i, l i ∣ degree f :=
  have h := degree_mul_prod_weights hd hb hc f
  ⟨hkl.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _),
    hkl.symm.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)⟩

/-- **II §5, p. 138**: if the fixed point dimensions of `V` and `W` agree for all subgroups of the
circle, then `∏ lᵢ / ∏ kᵢ = ± 1`. -/
theorem unnumbered_II_5_p138_prod {n : ℕ}
    (h : ∀ H : Subgroup Circle, IsClosed (H : Set Circle) →
      finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    {b : OrthonormalBasis (Fin n) ℂ (moved ρ)} {k : Fin n → ℤ} (hb : IsWeightBasis ρ b k)
    {c : OrthonormalBasis (Fin n) ℂ (moved σ)} {l : Fin n → ℤ} (hc : IsWeightBasis σ c l) :
    (∏ i, (l i : ℚ)) / ∏ i, (k i : ℚ) = 1 ∨ (∏ i, (l i : ℚ)) / ∏ i, (k i : ℚ) = -1 := by
  have hk : (∏ i, (k i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Int.cast_ne_zero.2 (hb.ne_zero i)
  have hp := natAbs_prod_eq_of_card_dvd hb.ne_zero hc.ne_zero fun m hm ↦ by
    have := finite_cyclicSubgroup hm.ne_zero
    have h1 := h (cyclicSubgroup m) (Set.toFinite _).isClosed
    rwa [hb.finrank_fixed_cyclicSubgroup hm.ne_zero, hc.finrank_fixed_cyclicSubgroup hm.ne_zero,
      h ⊤ isClosed_univ, Nat.add_left_cancel_iff] at h1
  rw [div_eq_iff hk, div_eq_iff hk, one_mul, neg_one_mul]
  rcases Int.natAbs_eq_natAbs_iff.1 hp with h1 | h1
  · exact Or.inl (by exact_mod_cast h1.symm)
  · refine Or.inr ?_
    rw [eq_neg_iff_add_eq_zero, ← Int.cast_prod, ← Int.cast_prod, h1]
    push_cast
    ring

end Circle

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
  {σ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **II §5, p. 137**: let `K ◁ L` be closed subgroups of `G` such that `L/K` is a torus. If
`dim V^H = dim W^H` for all closed subgroups `H` of `G`, then `d(f^K) = ± d(f^L)` for every
equivariant map `f : S(V) → S(W)`. -/
theorem unnumbered_II_5_p137_torus (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w)
    (h : ∀ H : Subgroup G, IsClosed (H : Set G) → finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    {K L : Subgroup G} [(K.subgroupOf L).Normal] (hKL : K ≤ L) (hK : IsClosed (K : Set G))
    (hL : IsClosed (L : Set G)) {r : ℕ} (e : (Fin r → Circle) ≃ₜ* L ⧸ K.subgroupOf L)
    (f : EquivariantMap G (Sphere ρ) (Sphere σ)) :
    fixedDegree f K = fixedDegree f L ∨ fixedDegree f K = -fixedDegree f L :=
  Int.natAbs_eq_natAbs_iff.1
    (natAbs_fixedDegree_eq_of_torus_quotient hρ hσ hKL hK hL e (fun H hH _ _ ↦ h H hH) f)

end Quotient

/-- **Example II(5.12)** (p. 136), for `l ≥ 1`. Let `U` and `W` be complex vector spaces of
dimensions `l ≥ 1` and `k`, let the group of order two act on `V = U ⊕ W` by the antipodal map on
`U` and trivially on `W`, and let `f : S^V → S^W` be a map. Then the degree of
`f^G = f | S^W : S^W → S^W` is divisible by `2 ^ (l + 1)`; indeed it is zero. Equivariance of `f`
and the base point are not needed. The degree is taken after an identification `h` of `S^W` with the
unit sphere of a Euclidean space. -/
theorem example_II_5_12 {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (hl : 1 ≤ finrank ℂ U) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] (h : OnePoint W ≃ₜ sphere (0 : X) 1)
    (f : C(OnePoint (U × W), OnePoint W)) :
    (2 : ℤ) ^ (finrank ℂ U + 1) ∣
      (((h : C(OnePoint W, sphere (0 : X) 1)).comp (f.comp (onePointInr U W))).comp
        (h.symm : C(sphere (0 : X) 1, OnePoint W))).sphereDegree := by
  have : Nontrivial U := nontrivial_of_finrank_pos (R := ℂ) hl
  rw [sphereDegree_comp_onePointInr_eq_zero h f]
  exact dvd_zero _

/-- **Exercise II(5.19), 1** (p. 139), the "if" part. Let `G` be a finite abelian group. For `H ⊆ G`
such that `G / H` is cyclic, let `V(H)` be the direct summand of the representation `V` which
contains the irreducible submodules with kernel `H`. If for each such `H` the spheres `S V(H)` and
`S W(H)` are `G`-homotopy equivalent, then `S V` and `S W` are `G`-homotopy equivalent. -/
theorem exercise_II_5_19_1_if {G : Type*} [CommGroup G] [Finite G] {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
    {σ : G →* (W ≃ₗᵢ[ℂ] W)}
    (h : ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
      ∃ f : C(partSphere ρ (kernelPart ρ H) (map_mem_kernelPart H),
        partSphere σ (kernelPart σ H) (map_mem_kernelPart H)),
        MilnorJoin.IsEquivariantHomotopyEquiv G f) :
    ∃ f : C(Sphere ρ, Sphere σ), MilnorJoin.IsEquivariantHomotopyEquiv G f :=
  exists_homotopyEquiv_of_kernelPart h

/-- **Exercise II(5.19), 2** (p. 139), for a torus `T`. Let `V`, `W`, `U` be complex representations
of `T`. If `S(V ⊕ U)` and `S(W ⊕ U)` are oriented homotopy equivalent, that is, if there is an
equivariant map `f` between them such that all `f^H` have degree one for the canonical orientations,
then the same holds for `S(V)` and `S(W)`. -/
theorem exercise_II_5_19_2_torus {r : ℕ} {V W U : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {ρ : (Fin r → Circle) →* (V ≃ₗᵢ[ℂ] V)} {σ : (Fin r → Circle) →* (W ≃ₗᵢ[ℂ] W)}
    {τ : (Fin r → Circle) →* (U ≃ₗᵢ[ℂ] U)} (hρ : ∀ v, Continuous fun z ↦ ρ z v)
    (hσ : ∀ w, Continuous fun z ↦ σ z w) (hτ : ∀ u, Continuous fun z ↦ τ z u)
    (hf : ∃ f : EquivariantMap (Fin r → Circle) (Sphere (sumRep ρ τ)) (Sphere (sumRep σ τ)),
      ∀ H, fixedDegree f H = 1) :
    ∃ g : EquivariantMap (Fin r → Circle) (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = 1 :=
  let ⟨f, h⟩ := hf
  exists_degree_one_of_sum hρ hσ hτ f h

end TomDieck
