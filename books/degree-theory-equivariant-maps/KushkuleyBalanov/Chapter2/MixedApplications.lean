module

public import KushkuleyBalanov.Chapter1.FixedExtension
public import KushkuleyBalanov.Chapter2.Mixed
public import Mathlib.GroupTheory.PGroup
public import TopComb.Dimension.ManifoldDimension

/-!
# Chapter 2, §2.2. Applications of comparison for several orbit types

For a finite p-group every nontrivial orbit has cardinality divisible by p.
For equivariant maps from a sphere to a manifold, an equivariant map in the
opposite direction gives an inverse degree modulo the gcd of the orbit sizes.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace Module Metric TauCeti unitInterval MulAction TopComb

namespace KushkuleyBalanov

variable {G : Type*} [Group G] [Finite G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- **Corollary 2.1** (p. 36). A sphere self-map equivariantly homotopic
to the identity on N has degree one modulo the gcd of the orbit sizes off N.
If a fixed point lies outside N, the modulus is one. -/
theorem corollary_2_1_mixed (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {N : Set (sphere (0 : V) 1)} (hi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hi g x x.2⟩, t) = g • H (x, t))
    (h₀ : ∀ x : N, H (x, 0) = f x) (h₁ : ∀ x : N, H (x, 1) = x)
    (hc : IsClosed N) (n : Subgroup G → ℕ)
    (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L (sphere (0 : V) 1)) (n L))
    (hy : ∀ x ∉ N, let L := stabilizer G x
      IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
      IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1))) :
    oS.degree oS finrank_euclideanSpace_fin f ≡ 1 [ZMOD (orbitModulus G N : ℤ)] := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have h := theorem_2_1_mixed finrank_euclideanSpace_fin f (ContinuousMap.id _) hf
    (fun _ _ => rfl) hi H hH h₀ h₁ oS oS hc n hd hy
  rwa [HomologicalOrientation.degree_id] at h

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [MulAction G M] (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)

/-- **Corollary 2.2** (p. 36). For a finite p-group the comparison holds modulo
p whenever N contains every global fixed point. Effectivity is unnecessary. -/
theorem corollary_2_2 [ContinuousConstSMul G M] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (φ ψ : C(M, sphere (0 : V) 1))
    (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
    {N : Set M} (hi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (hfix : fixedPoints G M ⊆ N)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hi g x x.2⟩, t) = g • H (x, t))
    (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
    (hc : IsClosed N) (n : Subgroup G → ℕ)
    (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L M) (n L))
    (hy : ∀ x ∉ N, let L := stabilizer G x
      IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
      IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1))) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (p : ℤ)] := by
  refine theorem_2_1_mixed_dvd hE φ ψ hφ hψ hi H hH h₀ h₁ o oS hc n hd hy p ?_
  intro x hx
  obtain ⟨k, hk⟩ := hG.index (stabilizer G x)
  cases k with
  | zero =>
    rw [pow_zero, Subgroup.index_eq_one] at hk
    exact (hx (hfix (fun g => mem_stabilizer_iff.mp (hk.symm ▸ Subgroup.mem_top g)))).elim
  | succ k =>
    rw [hk, pow_succ]
    exact dvd_mul_left _ _

variable (f : C(sphere (0 : V) 1, M)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
  (nS : Subgroup G → ℕ)
  (hdS : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L (sphere (0 : V) 1)) (nS L))
  (hyS : ∀ x : sphere (0 : V) 1, let L := stabilizer G x
    IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
    IsConnBelow (nS L) (fixedSubMulAction L (sphere (0 : V) 1)))

include hf hdS hyS

/-- An equivariant map carries each orbit onto an orbit whose size divides
the original orbit size. Thus comparison on the sphere gives an inverse
modulo the orbit gcd of M. -/
theorem degree_mul_degree_modEq_one_mixed (F : C(M, sphere (0 : V) 1))
    (hF : ∀ (g : G) x, F (g • x) = g • F x) :
    o.degree oS hE F * oS.degree o finrank_euclideanSpace_fin f ≡ 1
      [ZMOD (orbitModulus G (∅ : Set M) : ℤ)] := by
  have h := corollary_2_1_mixed oS (F.comp f)
    (fun g x => by simp only [ContinuousMap.comp_apply, hf, hF]) (N := ∅) (by simp)
    ⟨isEmptyElim, continuous_of_discreteTopology⟩ (fun _ x => x.property.elim)
    (fun x => x.property.elim) (fun x => x.property.elim) isClosed_empty nS hdS (fun x _ => hyS x)
  rw [oS.degree_comp o oS finrank_euclideanSpace_fin hE finrank_euclideanSpace_fin
    F.continuous.isProperMap f.continuous.isProperMap] at h
  exact h.of_dvd (Int.natCast_dvd_natCast.mpr
    (orbitModulus_dvd_of_equivariant f hf (fun _ _ => notMem_empty _)))

variable [ContinuousConstSMul G M] (n : Subgroup G → ℕ)
  (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L M) (n L))
  (hy : ∀ x : M, let L := stabilizer G x
    IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
    IsConnBelow (n L) (fixedSubMulAction L (sphere (0 : V) 1)))

include hE hd hy

/-- Under the fixed-set bounds for extension from M and comparison on the
sphere, the degree of an equivariant map from the sphere to M is coprime
to the gcd of the orbit sizes of M. -/
theorem isCoprime_degree_of_fixed :
    IsCoprime (oS.degree o finrank_euclideanSpace_fin f) (orbitModulus G (∅ : Set M) : ℤ) := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  obtain ⟨F, hF⟩ := exists_equivariant_map_of_fixed (Y := sphere (0 : V) 1) n hd
    (fun x => ⟨compactSpace_fixedSubMulAction _ _, hy x⟩)
  have h := degree_mul_degree_modEq_one_mixed oS o hE f hf nS hdS hyS F hF
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨o.degree oS hE F, c, ?_⟩
  rw [mul_comm c, ← hc, add_sub_cancel]

/-- **Corollary 2.8** (p. 38). If the gcd of the orbit sizes of M exceeds
one, the degree of every equivariant map from the sphere to M is nonzero
modulo that gcd. -/
theorem corollary_2_8 (hs : 1 < orbitModulus G (∅ : Set M)) :
    ¬ oS.degree o finrank_euclideanSpace_fin f ≡ 0
      [ZMOD (orbitModulus G (∅ : Set M) : ℤ)] := by
  have h := isCoprime_degree_of_fixed oS o hE f hf nS hdS hyS n hd hy
  intro he
  rw [Int.modEq_iff_dvd, zero_sub, dvd_neg] at he
  have hu := h.symm.isUnit_of_dvd he
  rw [Int.isUnit_iff] at hu
  omega

end KushkuleyBalanov
