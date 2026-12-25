module

public import KushkuleyBalanov.Chapter2.Orthogonal
public import KushkuleyBalanov.Chapter2.Topological
import TopComb.TransformationGroups.HaarIntegral

/-!
# Chapter 4, §4.1.2. Almost equivariant maps

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
§4.1.2, pp. 75–76.

Let a compact group `G` act on `M` and orthogonally on the unit sphere of a Euclidean space `V`. For
an `ε`-equivariant map `μ` from `M` to the sphere, `ε < 1`, the Haar average
`μ₁(x) = ∫ g⁻¹ μ(g x) dg` satisfies `‖μ(x) - μ₁(x)‖ < 1`. The normalized average is an equivariant
map homotopic to `μ`. The same construction applies to homotopies. The comparison theorems for
equivariant maps thus extend to `ε`-equivariant maps (Lemma 4.1).

Lemma 4.1 refers to the relative variants of Theorems 3.1 and 3.2. The reduction
`exists_equivariant_of_almost_equivariant` contains the whole argument of the lemma for an arbitrary
compact group. It is combined here with the comparison theorems of Chapter 2, for a free complement
and for several orbit types.
-/

@[expose] public section

noncomputable section

open Set Module Metric MeasureTheory TauCeti unitInterval TopComb

namespace KushkuleyBalanov

section Average

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The average `∫ g⁻¹ f(g) dg` of a function on a compact group with values in an orthogonal
representation, for the normalized Haar measure. -/
def orthogonalAverage (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (f : G → V) : V :=
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  ∫ g, ρ g⁻¹ (f g) ∂haarProb G

variable (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hρ : Continuous fun p : G × V => ρ p.1 p.2)

omit [FiniteDimensional ℝ V] in
/-- Translating the argument on the right corresponds to the action on the average. -/
theorem orthogonalAverage_mul_right (f : G → V) (h : G) :
    orthogonalAverage ρ (fun g => f (g * h)) = ρ h (orthogonalAverage ρ f) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  change ∫ g, ρ g⁻¹ (f (g * h)) ∂haarProb G = ρ h (∫ g, ρ g⁻¹ (f g) ∂haarProb G)
  rw [← integral_mul_right_eq_self (fun g => ρ g⁻¹ (f g)) h]
  have h1 := (ρ h).toContinuousLinearEquiv.integral_comp_comm (μ := haarProb G)
    fun g => ρ (g * h)⁻¹ (f (g * h))
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)) h1
  change ρ g⁻¹ (f (g * h)) = (ρ h * ρ (g * h)⁻¹) (f (g * h))
  rw [← map_mul, mul_inv_rev, mul_inv_cancel_left]

/-- If `f g` is `ε`-close to `g v` for every `g`, the average of `f` is `ε`-close to `v`. -/
theorem norm_sub_orthogonalAverage_le {f : G → V} (hρ : Continuous fun p : G × V => ρ p.1 p.2)
    (hf : Continuous f) {v : V} {ε : ℝ} (h : ∀ g, ‖f g - ρ g v‖ ≤ ε) :
    ‖v - orthogonalAverage ρ f‖ ≤ ε := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  change ‖v - ∫ g, ρ g⁻¹ (f g) ∂haarProb G‖ ≤ ε
  have hc : Continuous fun g => ρ g⁻¹ (f g) := hρ.comp (continuous_inv.prodMk hf)
  have hi : Integrable (fun g => ρ g⁻¹ (f g)) (haarProb G) := by
    simpa only [integrableOn_univ] using
      hc.continuousOn.integrableOn_compact' (μ := haarProb G) isCompact_univ MeasurableSet.univ
  have h1 : v - ∫ g, ρ g⁻¹ (f g) ∂haarProb G = ∫ g, (v - ρ g⁻¹ (f g)) ∂haarProb G := by
    rw [integral_sub (integrable_const v) hi, integral_const, probReal_univ, one_smul]
  rw [h1]
  refine (norm_integral_le_of_norm_le_const (C := ε)
    (Filter.Eventually.of_forall fun g => ?_)).trans_eq (by rw [probReal_univ, mul_one])
  have h2 : v = ρ g⁻¹ (ρ g v) := by
    change v = (ρ g⁻¹ * ρ g) v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [norm_sub_rev]
  conv_lhs => rw [h2, ← map_sub, LinearIsometryEquiv.norm_map]
  exact h g

omit [FiniteDimensional ℝ V] in
/-- The averages of a continuous family of functions depend continuously on the parameter. -/
theorem continuous_orthogonalAverage {X : Type*} [TopologicalSpace X]
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) {F : G × X → V} (hF : Continuous F) :
    Continuous fun x => orthogonalAverage ρ fun g => F (g, x) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact continuous_integral_of_compactSpace (μ := haarProb G)
    (fun p : G × X => ρ p.1⁻¹ (F p)) (hρ.comp (continuous_fst.inv.prodMk hF))

/-- The normalized averages of a family `F` whose members are `ε`-close to orbits of unit vectors,
`ε < 1`, form a map to the unit sphere that is homotopic to the family of these unit vectors. -/
theorem exists_normalized_average {X : Type*} [TopologicalSpace X]
    (hρ : Continuous fun p : G × V => ρ p.1 p.2) {F : G × X → V} (hF : Continuous F)
    (u : C(X, sphere (0 : V) 1)) {ε : ℝ} (hε : ε < 1)
    (h : ∀ g x, ‖F (g, x) - ρ g (u x)‖ ≤ ε) :
    ∃ v : C(X, sphere (0 : V) 1), (∀ x, (v x : V) =
      ‖orthogonalAverage ρ fun g => F (g, x)‖⁻¹ • orthogonalAverage ρ fun g => F (g, x)) ∧
        u.Homotopic v := by
  set a : X → V := fun x => orthogonalAverage ρ fun g => F (g, x) with ha
  have hac : Continuous a := continuous_orthogonalAverage ρ hρ hF
  have hd (x : X) : ‖(u x : V) - a x‖ < 1 :=
    (norm_sub_orthogonalAverage_le ρ hρ (by fun_prop) fun g => h g x).trans_lt hε
  have hu (x : X) : ‖(u x : V)‖ = 1 := mem_sphere_zero_iff_norm.1 (u x).2
  let L (p : I × X) : V := (u p.2 : V) + (p.1 : ℝ) • (a p.2 - u p.2)
  have hL (p : I × X) : L p ≠ 0 := fun h0 => by
    have h1 : (u p.2 : V) = (p.1 : ℝ) • ((u p.2 : V) - a p.2) := by
      refine sub_eq_zero.1 (Eq.trans ?_ h0)
      simp only [L]
      module
    have h2 : ‖(u p.2 : V)‖ ≤ ‖(u p.2 : V) - a p.2‖ := by
      conv_lhs => rw [h1, norm_smul, Real.norm_of_nonneg p.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) p.1.2.2
    rw [hu] at h2
    exact absurd (hd p.2) (not_lt.2 h2)
  have hLc : Continuous L := by fun_prop
  have hLn (p : I × X) : ‖L p‖⁻¹ • L p ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hL p))]
  let S : C(I × X, sphere (0 : V) 1) := ⟨fun p => ⟨‖L p‖⁻¹ • L p, hLn p⟩,
    ((hLc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hL p)).smul hLc).subtype_mk _⟩
  refine ⟨S.comp ⟨fun x => (1, x), by fun_prop⟩, fun x => ?_, ⟨⟨S, fun x => ?_, fun x => rfl⟩⟩⟩
  · have h1 : L (1, x) = a x := by simp [L]
    change ‖L (1, x)‖⁻¹ • L (1, x) = _
    rw [h1]
  · have h1 : L (0, x) = u x := by simp [L]
    refine Subtype.ext ?_
    change ‖L (0, x)‖⁻¹ • L (0, x) = _
    rw [h1, hu, inv_one, one_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ V] in
/-- The restriction of an orthogonal representation to the unit sphere acts by homeomorphisms. -/
theorem orthogonalSphere_continuousConstSMul [MulAction G (sphere (0 : V) 1)]
    (hs : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x) :
    ContinuousConstSMul G (sphere (0 : V) 1) := ⟨fun g => by
  refine continuous_induced_rng.2 (((ρ g).continuous.comp continuous_subtype_val).congr ?_)
  exact fun x => (hs g x).symm⟩

/-- An orthogonal representation as a representation by continuous linear equivalences. -/
def orthogonalToLinear {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : G →* (V ≃L[ℝ] V) where
  toFun g := (ρ g).toContinuousLinearEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

variable {M : Type*} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]
  [MulAction G (sphere (0 : V) 1)]

/-- **Reduction to equivariant maps** (Lemma 4.1, pp. 75–76). Let a compact group `G` act on `M` and
orthogonally on the unit sphere of `V`, and let `N` be an invariant subset. Let `φ` and `ψ` be
`ε`-equivariant maps from `M` to the sphere, `ε < 1`, and `H` an `ε`-equivariant homotopy between
their restrictions to `N`. There are equivariant maps `φ'` and `ψ'` homotopic to `φ` and `ψ`, and an
equivariant homotopy between the restrictions of `φ'` and `ψ'` to `N`. -/
theorem exists_equivariant_of_almost_equivariant
    (hρ : Continuous fun p : G × V => ρ p.1 p.2)
    (hs : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x) {ε : ℝ} (hε : ε < 1)
    (φ ψ : C(M, sphere (0 : V) 1)) (hφ : ∀ (g : G) x, ‖(φ (g • x) : V) - ρ g (φ x)‖ < ε)
    (hψ : ∀ (g : G) x, ‖(ψ (g • x) : V) - ρ g (ψ x)‖ < ε) {N : Set M}
    (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t,
      ‖(H (⟨g • x.val, hN g x x.2⟩, t) : V) - ρ g (H (x, t))‖ < ε)
    (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x) :
    ∃ (φ' ψ' : C(M, sphere (0 : V) 1)) (H' : C(N × I, sphere (0 : V) 1)),
      φ.Homotopic φ' ∧ ψ.Homotopic ψ' ∧ (∀ (g : G) x, φ' (g • x) = g • φ' x) ∧
        (∀ (g : G) x, ψ' (g • x) = g • ψ' x) ∧
          (∀ (g : G) (x : N) t, H' (⟨g • x.val, hN g x x.2⟩, t) = g • H' (x, t)) ∧
            (∀ x : N, H' (x, 0) = φ' x) ∧ ∀ x : N, H' (x, 1) = ψ' x := by
  have hsm : Continuous fun p : G × M => p.1 • p.2 := continuous_smul
  -- The average of an `ε`-equivariant map.
  have key (μ : C(M, sphere (0 : V) 1)) (hμ : ∀ (g : G) x, ‖(μ (g • x) : V) - ρ g (μ x)‖ < ε) :=
    exists_normalized_average ρ hρ (F := fun p : G × M => (μ (p.1 • p.2) : V)) (by fun_prop) μ hε
      fun g x => (hμ g x).le
  have heq {X : Type _} (F : G × X → V) (g : G) (x y : X) (hF : ∀ k, F (k, y) = F (k * g, x))
      {v w : sphere (0 : V) 1}
      (hv : (v : V) = ‖orthogonalAverage ρ fun k => F (k, y)‖⁻¹ •
        orthogonalAverage ρ fun k => F (k, y))
      (hw : (w : V) = ‖orthogonalAverage ρ fun k => F (k, x)‖⁻¹ •
        orthogonalAverage ρ fun k => F (k, x)) : v = g • w := by
    refine Subtype.ext ?_
    rw [hs, hv, hw]
    simp only [hF]
    rw [orthogonalAverage_mul_right ρ (fun k => F (k, x)) g, LinearIsometryEquiv.norm_map, map_smul]
  obtain ⟨φ', hφ', hφh⟩ := key φ hφ
  obtain ⟨ψ', hψ', hψh⟩ := key ψ hψ
  have hFc : Continuous fun p : G × (N × I) =>
      (H (⟨p.1 • p.2.1.val, hN p.1 _ p.2.1.2⟩, p.2.2) : V) := by
    refine continuous_subtype_val.comp (H.continuous.comp ?_)
    exact ((hsm.comp (by fun_prop : Continuous fun p : G × (N × I) =>
      (p.1, p.2.1.val))).subtype_mk _).prodMk (by fun_prop)
  obtain ⟨H', hH', -⟩ := exists_normalized_average ρ hρ hFc H hε fun g x => (hH g x.1 x.2).le
  refine ⟨φ', ψ', H', hφh, hψh, fun g x => ?_, fun g x => ?_, fun g x t => ?_, fun x => ?_,
    fun x => ?_⟩
  · exact heq (fun p : G × M => (φ (p.1 • p.2) : V)) g x (g • x) (fun k => by simp only [mul_smul])
      (hφ' _) (hφ' x)
  · exact heq (fun p : G × M => (ψ (p.1 • p.2) : V)) g x (g • x) (fun k => by simp only [mul_smul])
      (hψ' _) (hψ' x)
  · exact heq (fun p : G × (N × I) =>
      (H (⟨p.1 • p.2.1.val, hN p.1 _ p.2.1.2⟩, p.2.2) : V)) g (x, t)
        (⟨g • x.val, hN g x x.2⟩, t) (fun k => by simp only [mul_smul]) (hH' _) (hH' _)
  · refine Subtype.ext ?_
    rw [hH', hφ']
    simp only [h₀]
  · refine Subtype.ext ?_
    rw [hH', hψ']
    simp only [h₁]

end Average

section Comparison

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MulAction G M] [ContinuousSMul G M] [MulAction G (sphere (0 : V) 1)]
  (hE : finrank ℝ E = m + 1) (ρ : G →* (V ≃ₗᵢ[ℝ] V))
  (hρ : Continuous fun p : G × V => ρ p.1 p.2)
  (hs : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x) {ε : ℝ} (hε : ε < 1)
  (φ ψ : C(M, sphere (0 : V) 1)) (hφ : ∀ (g : G) x, ‖(φ (g • x) : V) - ρ g (φ x)‖ < ε)
  (hψ : ∀ (g : G) x, ‖(ψ (g • x) : V) - ρ g (ψ x)‖ < ε) {N : Set M}
  (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, ‖(H (⟨g • x.val, hN g x x.2⟩, t) : V) - ρ g (H (x, t))‖ < ε)
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
  (o : HomologicalOrientation M E (m + 1))
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

include hρ hs hε hφ hψ hH h₀ h₁

/-- **Lemma 4.1** (pp. 75–76), free complement. Let a compact Lie group `G` act on a closed
connected oriented manifold `M` and orthogonally on a sphere of the same dimension. Let `φ` and `ψ`
be `ε`-equivariant maps, `ε < 1`, that are `ε`-equivariantly homotopic on an invariant set `N` with
a free action on the complement. The degrees are congruent modulo the order of the group, and they
are equal if the group is infinite, where the modulus is zero. -/
theorem lemma_4_1 (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hf : ∀ x ∉ N, ∀ g : G, g • x = x → g = 1) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (Nat.card G : ℤ)] := by
  have : IsTopologicalGroup G := hG.isTopologicalGroup
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : ContinuousConstSMul G (sphere (0 : V) 1) := orthogonalSphere_continuousConstSMul ρ hs
  obtain ⟨φ', ψ', H', hφh, hψh, hφ', hψ', hH', h₀', h₁'⟩ :=
    exists_equivariant_of_almost_equivariant ρ hρ hs hε φ ψ hφ hψ hN H hH h₀ h₁
  rw [o.degree_eq_of_homotopy oS hE finrank_euclideanSpace_fin hφh.some
      hφh.some.continuous.isProperMap,
    o.degree_eq_of_homotopy oS hE finrank_euclideanSpace_fin hψh.some
      hψh.some.continuous.isProperMap]
  exact corollary_2_4_topological hE φ' ψ' hφ' hψ' hN hf H' hH' h₀' h₁' o oS hG

/-- **Lemma 4.1** (pp. 75–76), several orbit types. For a finite group and a closed invariant set
`N`, bound the covering dimension of the fixed set of `L` in `M` by `n L`. If the fixed subspace of
the stabilizer `L` of every point outside `N` has rank greater than `n L`, the degrees of two maps
that are `ε`-equivariant, `ε < 1`, and `ε`-equivariantly homotopic on `N` are congruent modulo the
gcd of the sizes of the orbits outside `N`. -/
theorem lemma_4_1_orbit_types [Finite G] [IsTopologicalGroup G] (hc : IsClosed N)
    (n : Subgroup G → ℕ) (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L M) (n L))
    (hr : ∀ x ∉ N, n (MulAction.stabilizer G x) < finrank ℝ
      (representationFixed (orthogonalToLinear ρ) (MulAction.stabilizer G x))) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (orbitModulus G N : ℤ)] := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : ContinuousConstSMul G (sphere (0 : V) 1) := orthogonalSphere_continuousConstSMul ρ hs
  obtain ⟨φ', ψ', H', hφh, hψh, hφ', hψ', hH', h₀', h₁'⟩ :=
    exists_equivariant_of_almost_equivariant ρ hρ hs hε φ ψ hφ hψ hN H hH h₀ h₁
  rw [o.degree_eq_of_homotopy oS hE finrank_euclideanSpace_fin hφh.some
      hφh.some.continuous.isProperMap,
    o.degree_eq_of_homotopy oS hE finrank_euclideanSpace_fin hψh.some
      hψh.some.continuous.isProperMap]
  exact theorem_2_1_orthogonal (orthogonalToLinear ρ) hs oS o hE n hd φ' ψ' hφ' hψ' hN H' hH' h₀'
    h₁' hc hr

end Comparison

end KushkuleyBalanov
