module

public import TopComb.EquivariantHopf.RealSpheres.ConjugateComponents

/-!
# Chapter 5, §5.5. The Atiyah–Tall theorem

Let `V` and `W` be orthogonal or unitary representations of a finite `p`-group `G`. Theorem 5.7
states that there is an equivariant map `S(V) → S(W)` of degree prime to `p` if and only if the
irreducible components of `V` and `W` are conjugate in pairs. Two representations are conjugate if
an element of the Galois group of `ℚ(ω)` over `ℚ` carries one character to the other, where `ω` is
a primitive root of unity of order `|G|`; see `TopComb.IsGaloisConjugate`.

The degree of a map `S(V) → S(W)` of spheres of the same dimension is defined up to sign for
orthogonal representations, and by the orientations of the complex structures for unitary
representations. It is `1` for empty spheres. It is `0`, by convention, if the dimensions of `V` and
`W` are different, so that the assumption `dim V = dim W` of Theorem 5.7 is not needed in the
statements below. `theorem_5_7_real_oriented` is the statement for the degree of maps of oriented
manifolds and arbitrary orientations.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction TopComb TauCeti

namespace KushkuleyBalanov

section Real

variable {G V W : Type} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)} {p : ℕ} [Fact p.Prime]

/-- Lemma 5.3 for orthogonal representations of a finite `p`-group: there is an equivariant map
`f : S(V) → S(W)` with `deg f ≢ 0 (mod p)` if and only if `dim V^H = dim W^H` for all subgroups
`H`. -/
theorem lemma_5_3_real (hG : IsPGroup p G) :
    (∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ RepSphere.degree f) ↔
      ∀ H : Subgroup G, RepSphere.dim ρ H = RepSphere.dim σ H :=
  RepSphere.exists_not_dvd_degree_iff hG

/-- Remark 5.12 for orthogonal representations: under the conditions of Lemma 5.3 the stationary
subgroups of `S(V)` and `S(W)` are the same. -/
theorem remark_5_12_real (hG : IsPGroup p G)
    (h : ∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ RepSphere.degree f)
    (H : Subgroup G) :
    (∃ x : RepSphere ρ, stabilizer G x = H) ↔ ∃ y : RepSphere σ, stabilizer G y = H :=
  Set.ext_iff.mp (RepSphere.isotropyTypes_eq ((lemma_5_3_real hG).mp h)) H

omit [Fact p.Prime] in
/-- Lemma 5.4 for orthogonal representations of a finite group: if `V` and `W` are direct sums of
pairwise conjugate irreducible representations, then `dim V^H = dim W^H` for all subgroups `H`. -/
theorem lemma_5_4_real (h : IsometryRep.ConjugateInPairs ρ σ) (H : Subgroup G) :
    RepSphere.dim ρ H = RepSphere.dim σ H :=
  RepSphere.conjugateInPairs_iff.mp h H

/-- Lemma 5.5 for orthogonal representations; see `lemma_5_5`. -/
theorem lemma_5_5_real (hG : IsPGroup p G)
    (h : ∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ RepSphere.degree f) :
    ∃ (n : ℕ) (A : Fin n → Subrepresentation (IsometryRep.toRep ρ))
      (B : Fin n → Subrepresentation (IsometryRep.toRep σ)) (N : Fin n → Subgroup G),
      (OrthogonalFamily ℝ (fun i => (A i).toSubmodule)
          (fun i => (A i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (A i).toSubmodule) ∧
      (OrthogonalFamily ℝ (fun i => (B i).toSubmodule)
          (fun i => (B i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (B i).toSubmodule) ∧
      ∀ i, finrank ℝ (A i).toSubmodule = finrank ℝ (B i).toSubmodule ∧
        (∃ f : GMap G (RepSphere (IsometryRep.restrict (A i)))
          (RepSphere (IsometryRep.restrict (B i))), ¬ (p : ℤ) ∣ RepSphere.degree f) ∧
        (N i).Normal ∧ fixedPoints (N i) (RepSphere (IsometryRep.restrict (A i))) = univ ∧
        fixedPoints (N i) (RepSphere (IsometryRep.restrict (B i))) = univ ∧
        ∀ M : Subgroup G, M.Normal → ¬ M ≤ N i →
          fixedPoints M (RepSphere (IsometryRep.restrict (A i))) = ∅ ∧
          fixedPoints M (RepSphere (IsometryRep.restrict (B i))) = ∅ :=
  RepSphere.exists_decomposition_maps hG h

/-- Lemma 5.6 for orthogonal representations; see `lemma_5_6`. -/
theorem lemma_5_6_real {G : Type} [CommGroup G] [Finite G] (hG : IsPGroup p G)
    {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)}
    (h : ∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ RepSphere.degree f)
    (hN : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → fixedPoints N (RepSphere ρ) = ∅) :
    (∀ (g : G) (x : RepSphere ρ), g • x = x → g = 1) ∧
      (∀ (g : G) (y : RepSphere σ), g • y = y → g = 1) ∧ (Nontrivial V → IsCyclic G) ∧
      IsometryRep.ConjugateInPairs ρ σ := by
  have hd := (lemma_5_3_real hG).mp h
  have hN' (N : Subgroup G) (hn : N.Normal) (h0 : N ≠ ⊥) : fixedPoints N (RepSphere σ) = ∅ := by
    refine RepSphere.fixedPoints_eq_empty_iff.mpr (Submodule.finrank_eq_zero.mp ?_)
    refine (hd N).symm.trans (Submodule.finrank_eq_zero.mpr ?_)
    exact RepSphere.fixedPoints_eq_empty_iff.mp (hN N hn h0)
  exact ⟨fun _ _ => RepSphere.eq_one_of_smul_eq hN, fun _ _ => RepSphere.eq_one_of_smul_eq hN',
    fun _ => RepSphere.isCyclic_of_fixedPoints_eq_empty hN, RepSphere.conjugateInPairs_iff.mpr hd⟩

/-- **Theorem 5.7R** (Atiyah–Tall). Let `V` and `W` be orthogonal representations of a finite
`p`-group `G`. There is an equivariant map `f : S(V) → S(W)` with `deg f ≢ 0 (mod p)` if and only if
the irreducible components of `V` and `W` are conjugate in pairs by (possibly different) elements of
the Galois group. The book assumes `p > 2`; the statement holds for `p = 2` too. -/
theorem theorem_5_7_real (hG : IsPGroup p G) :
    (∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ RepSphere.degree f) ↔
      IsometryRep.ConjugateInPairs ρ σ :=
  RepSphere.exists_not_dvd_degree_iff_conjugateInPairs hG

/-- Theorem 5.7R for given decompositions of `V` and `W` into irreducible components. -/
theorem theorem_5_7_real_components (hG : IsPGroup p G) {m n : ℕ}
    (A : IrreducibleDecomposition (IsometryRep.toRep ρ) (Fin m))
    (B : IrreducibleDecomposition (IsometryRep.toRep σ) (Fin n)) :
    (∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ RepSphere.degree f) ↔
      ∃ e : Fin m ≃ Fin n, ∀ i, IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component (e i)).toRepresentation.character :=
  RepSphere.exists_not_dvd_degree_iff_exists_equiv hG A B

/-- Theorem 5.7R for spheres of positive dimension, with the degree of maps of oriented manifolds
for arbitrary orientations of `S(V)` and `S(W)`. -/
theorem theorem_5_7_real_oriented (hG : IsPGroup p G) {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
    [Fact (finrank ℝ W = m + 1 + 1)]
    (o : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (o' : HomologicalOrientation (sphere (0 : W) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    (∃ f : GMap G (RepSphere ρ) (RepSphere σ),
        ¬ o.degree o' finrank_euclideanSpace_fin f.1 ≡ 0 [ZMOD p]) ↔
      IsometryRep.ConjugateInPairs ρ σ := by
  rw [← theorem_5_7_real hG]
  refine exists_congr fun f => not_congr (Int.modEq_zero_iff_dvd.trans ?_)
  have h : (o.degree o' finrank_euclideanSpace_fin f.1).natAbs = (RepSphere.degree f).natAbs :=
    natAbs_degree_eq o o' f.1
  rw [← Int.natAbs_dvd_natAbs, h, Int.natAbs_dvd_natAbs]

/-- Remark 5.13 for orthogonal representations; see `remark_5_13`. -/
theorem remark_5_13_real (hG : IsPGroup p G) :
    [IsometryRep.ConjugateInPairs ρ σ,
      ∀ H : Subgroup G, RepSphere.dim ρ H = RepSphere.dim σ H,
      ∃ f : GMap G (RepSphere ρ) (RepSphere σ), ¬ (p : ℤ) ∣ RepSphere.degree f].TFAE := by
  tfae_have 1 ↔ 2 := RepSphere.conjugateInPairs_iff
  tfae_have 3 ↔ 2 := lemma_5_3_real hG
  tfae_finish

end Real

section Complex

variable {G V W : Type} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)} {p : ℕ} [Fact p.Prime]

open UnitaryRep (Sphere fixed)

/-- **Lemma 5.3**. Let `V` and `W` be unitary representations of a finite `p`-group. There is an
equivariant map `f : S(V) → S(W)` with `deg f ≢ 0 (mod p)` if and only if `dim V^H = dim W^H` for
all subgroups `H`. -/
theorem lemma_5_3 (hG : IsPGroup p G) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ UnitaryRep.degree f) ↔
      ∀ H : Subgroup G, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) :=
  UnitaryRep.exists_not_dvd_degree_iff hG

/-- **Remark 5.12**. Under the conditions of Lemma 5.3 the orbit structures of `S(V)` and `S(W)` are
the same: a subgroup is a stationary subgroup for `S(V)` if and only if it is a stationary subgroup
for `S(W)`. -/
theorem remark_5_12 (hG : IsPGroup p G)
    (h : ∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ UnitaryRep.degree f)
    (H : Subgroup G) :
    (∃ x : Sphere ρ, stabilizer G x = H) ↔ ∃ y : Sphere σ, stabilizer G y = H :=
  Set.ext_iff.mp (UnitaryRep.isotropyTypes_eq ((lemma_5_3 hG).mp h)) H

omit [Fact p.Prime] in
/-- **Lemma 5.4**. If the unitary representations `V` and `W` of a finite group are direct sums of
pairwise conjugate irreducible representations, then `dim V^H = dim W^H` for all subgroups `H`. -/
theorem lemma_5_4 (h : IsometryRep.ConjugateInPairs ρ σ) (H : Subgroup G) :
    finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H) :=
  UnitaryRep.conjugateInPairs_iff.mp h H

/-- **Lemma 5.5**. Suppose that there is an equivariant map `S(V) → S(W)` of degree prime to `p`.
Then `V = V₁ ⊕ ⋯ ⊕ Vₙ` and `W = W₁ ⊕ ⋯ ⊕ Wₙ` for subrepresentations with the following properties:

* `dim Vᵢ = dim Wᵢ`;
* there is an equivariant map `S(Vᵢ) → S(Wᵢ)` of degree prime to `p`;
* `Vᵢ` and `Wᵢ` are representations of a quotient group `G/Nᵢ`, and `S(Vᵢ^M)` and `S(Wᵢ^M)` are
  empty for every normal subgroup `M` of `G` which is not contained in `Nᵢ`.

The last property states that the nontrivial normal subgroups of `G/Nᵢ` have no fixed points on the
spheres of `Vᵢ` and `Wᵢ`. This is the reduction to representations `V` such that `S(V^N)` is empty
for all nontrivial normal subgroups `N` of the group. -/
theorem lemma_5_5 (hG : IsPGroup p G)
    (h : ∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ UnitaryRep.degree f) :
    ∃ (n : ℕ) (A : Fin n → Subrepresentation (IsometryRep.toRep ρ))
      (B : Fin n → Subrepresentation (IsometryRep.toRep σ)) (N : Fin n → Subgroup G),
      (OrthogonalFamily ℂ (fun i => (A i).toSubmodule)
          (fun i => (A i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (A i).toSubmodule) ∧
      (OrthogonalFamily ℂ (fun i => (B i).toSubmodule)
          (fun i => (B i).toSubmodule.subtypeₗᵢ) ∧
        DirectSum.IsInternal fun i => (B i).toSubmodule) ∧
      ∀ i, finrank ℂ (A i).toSubmodule = finrank ℂ (B i).toSubmodule ∧
        (∃ f : EquivariantMap G (Sphere (IsometryRep.restrict (A i)))
          (Sphere (IsometryRep.restrict (B i))), ¬ (p : ℤ) ∣ UnitaryRep.degree f) ∧
        (N i).Normal ∧ fixedPoints (N i) (Sphere (IsometryRep.restrict (A i))) = univ ∧
        fixedPoints (N i) (Sphere (IsometryRep.restrict (B i))) = univ ∧
        ∀ M : Subgroup G, M.Normal → ¬ M ≤ N i →
          fixedPoints M (Sphere (IsometryRep.restrict (A i))) = ∅ ∧
          fixedPoints M (Sphere (IsometryRep.restrict (B i))) = ∅ :=
  UnitaryRep.exists_decomposition_maps hG h

/-- **Lemma 5.6**. Let `G` be an abelian `p`-group. Suppose that there is an equivariant map
`S(V) → S(W)` of degree prime to `p` and that `S(V^N)` is empty for all nontrivial subgroups
`N`. Then `G` acts freely on `S(V)` and on `S(W)`, the group `G` is cyclic if `V ≠ 0`, and the
irreducible components of `V` and `W` are conjugate in pairs. -/
theorem lemma_5_6 {G : Type} [CommGroup G] [Finite G] (hG : IsPGroup p G)
    {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {σ : G →* (W ≃ₗᵢ[ℂ] W)}
    (h : ∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ UnitaryRep.degree f)
    (hN : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → fixedPoints N (Sphere ρ) = ∅) :
    (∀ (g : G) (x : Sphere ρ), g • x = x → g = 1) ∧
      (∀ (g : G) (y : Sphere σ), g • y = y → g = 1) ∧ (Nontrivial V → IsCyclic G) ∧
      IsometryRep.ConjugateInPairs ρ σ := by
  have hd := (lemma_5_3 hG).mp h
  have hN' (N : Subgroup G) (hn : N.Normal) (h0 : N ≠ ⊥) : fixedPoints N (Sphere σ) = ∅ := by
    refine UnitaryRep.fixedPoints_eq_empty_iff.mpr (Submodule.finrank_eq_zero.mp ?_)
    refine (hd N).symm.trans (Submodule.finrank_eq_zero.mpr ?_)
    exact UnitaryRep.fixedPoints_eq_empty_iff.mp (hN N hn h0)
  exact ⟨fun _ _ => UnitaryRep.eq_one_of_smul_eq hN, fun _ _ => UnitaryRep.eq_one_of_smul_eq hN',
    fun _ => UnitaryRep.isCyclic_of_fixedPoints_eq_empty hN,
    UnitaryRep.conjugateInPairs_iff.mpr hd⟩

omit [Finite G] [Fact p.Prime] in
/-- The last step of the proof of Lemma 5.6: two faithful irreducible representations of a finite
cyclic group are conjugate. -/
theorem lemma_5_6_faithful {G : Type} [CommGroup G] [Finite G] {ρ : G →* (V ≃ₗᵢ[ℂ] V)}
    {σ : G →* (W ≃ₗᵢ[ℂ] W)} (hρ : (IsometryRep.toRep ρ).IsIrreducible)
    (hσ : (IsometryRep.toRep σ).IsIrreducible) (h : Function.Injective ρ)
    (h' : Function.Injective σ) :
    IsGaloisConjugate (IsometryRep.toRep ρ).character (IsometryRep.toRep σ).character :=
  IsometryRep.isGaloisConjugate_of_faithful hρ hσ h h'

/-- **Theorem 5.7C** (Atiyah–Tall, Snaith). Let `V` and `W` be unitary representations of a finite
`p`-group `G`. There is an equivariant map `f : S(V) → S(W)` with `deg f ≢ 0 (mod p)` if and only if
the irreducible components of `V` and `W` are conjugate in pairs by (possibly different) elements of
the Galois group. -/
theorem theorem_5_7_complex (hG : IsPGroup p G) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ UnitaryRep.degree f) ↔
      IsometryRep.ConjugateInPairs ρ σ :=
  UnitaryRep.exists_not_dvd_degree_iff_conjugateInPairs hG

/-- Theorem 5.7C for given decompositions of `V` and `W` into irreducible components. -/
theorem theorem_5_7_complex_components (hG : IsPGroup p G) {m n : ℕ}
    (A : IrreducibleDecomposition (IsometryRep.toRep ρ) (Fin m))
    (B : IrreducibleDecomposition (IsometryRep.toRep σ) (Fin n)) :
    (∃ f : EquivariantMap G (Sphere ρ) (Sphere σ), ¬ (p : ℤ) ∣ UnitaryRep.degree f) ↔
      ∃ e : Fin m ≃ Fin n, ∀ i, IsGaloisConjugate (A.component i).toRepresentation.character
        (B.component (e i)).toRepresentation.character :=
  UnitaryRep.exists_not_dvd_degree_iff_exists_equiv hG A B

/-- **Remark 5.13**. For unitary representations `V` and `W` of a finite `p`-group the following
statements are equivalent:

* the irreducible components of `V` and `W` are conjugate in pairs;
* `dim V^H = dim W^H` for all subgroups `H`;
* there is an equivariant map `f : S(V) → S(W)` with `deg f ≢ 0 (mod p)`. -/
theorem remark_5_13 (hG : IsPGroup p G) :
    [IsometryRep.ConjugateInPairs ρ σ,
      ∀ H : Subgroup G, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H),
      ∃ f : EquivariantMap G (Sphere ρ) (Sphere σ),
        ¬ (p : ℤ) ∣ UnitaryRep.degree f].TFAE := by
  tfae_have 1 ↔ 2 := UnitaryRep.conjugateInPairs_iff
  tfae_have 3 ↔ 2 := lemma_5_3 hG
  tfae_finish

end Complex

end KushkuleyBalanov
