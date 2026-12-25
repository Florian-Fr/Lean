module

public import TopComb.EquivariantRetracts.LocallyConnected
public import TopComb.TransformationGroups.ComparisonLocallyConnected.Degree

/-!
# Comparison of degrees with conditions on fixed sets

The comparison of the degrees of equivariant maps to a sphere, with a condition at the isotropy
group `H` of each point outside `N` which relates the dimension of the fixed set `M^H`, or of the
set of the points of type `(H)`, to the connectivity of `S^H`. This is the form of Theorem 2.1 of A.
Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 32.

* `TopComb.LocallyConnectedComparison.nonempty_homeomorph_fixed`: fixed sets of conjugate subgroups.
* `TopComb.LocallyConnectedComparison.hasCoveringDimLE_pointsOfType`: the set of the points of type
  `(H)` has at most the dimension of the fixed set of `H`.
* `TopComb.LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_forall`,
  `TopComb.LocallyConnectedComparison.degree_modEq_of_forall`: the comparison theorem.
* `TopComb.LocallyConnectedComparison.exists_equivariant_map_of_forall`: existence of equivariant
  maps.
* `TopComb.LocallyConnectedComparison.isCoprime_degree`: the degree of an equivariant map from a
  sphere to a manifold.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval

namespace TopComb.LocallyConnectedComparison

section Fixed

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The fixed sets of conjugate subgroups are homeomorphic. -/
theorem nonempty_homeomorph_fixed {H K : Subgroup G} (h : OrbitType.mk H = OrbitType.mk K) :
    Nonempty (fixedSubMulAction H X ≃ₜ fixedSubMulAction K X) := by
  obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.mp h
  have h1 (x : X) (hx : ∀ k ∈ H, k • x = x) (k : G)
      (hk : k ∈ H.map (MulAut.conj g).toMonoidHom) : k • g • x = g • x := by
    obtain ⟨l, hl, rfl⟩ := hk
    change (g * l * g⁻¹) • g • x = g • x
    rw [mul_smul, inv_smul_smul, mul_smul, hx l hl]
  have h2 (x : X) (hx : ∀ k ∈ H.map (MulAut.conj g).toMonoidHom, k • x = x) (k : G) (hk : k ∈ H) :
      k • g⁻¹ • x = g⁻¹ • x := by
    have h := hx _ ⟨k, hk, rfl⟩
    change (g * k * g⁻¹) • x = x at h
    rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]
    exact h
  exact ⟨{
    toFun := fun x => ⟨g • x.1, h1 x.1 x.2⟩
    invFun := fun x => ⟨g⁻¹ • x.1, h2 x.1 x.2⟩
    left_inv := fun x => Subtype.ext (inv_smul_smul g _)
    right_inv := fun x => Subtype.ext (smul_inv_smul g _)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

/-- For a finite group the points of type `(H)` form a set of at most the dimension of `X^H`. -/
theorem hasCoveringDimLE_pointsOfType [Finite G] [MetrizableSpace X] {H : Subgroup G} {n : ℕ}
    (h : HasCoveringDimLE (fixedSubMulAction H X) n) (N : Set X) :
    HasCoveringDimLE (pointsOfType G H \ N : Set X) n := by
  have hc : IsClosed (fixedSubMulAction H X : Set X) := by
    have he : (fixedSubMulAction H X : Set X) = ⋂ k ∈ H, {x | k • x = x} := by
      ext x
      simp only [mem_iInter]
      rfl
    rw [he]
    exact isClosed_biInter fun k _ => isClosed_eq (continuous_const_smul k) continuous_id
  have hd := hasCoveringDimLE_inter_of_subset_saturation (G := G) (B := pointsOfType G H)
    (F := Nᶜ) (A := fun _ : Unit => (fixedSubMulAction H X : Set X))
    (fun _ => hc) (fun x hx => ?_)
    (fun _ g => (IsEmbedding.inclusion inter_subset_left).hasCoveringDimLE h)
  · exact hd
  · obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (show OrbitType.mk H = _ from hx.symm)
    refine mem_iUnion.mpr ⟨(), g, mem_univ _, g⁻¹ • x, fun k hk => ?_, smul_inv_smul g x⟩
    have hm : (MulAut.conj g) k ∈ stabilizer G x := hg ▸ ⟨k, hk, rfl⟩
    have h := mem_stabilizer_iff.mp hm
    rw [MulAut.conj_apply] at h
    rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]
    exact h

omit [ContinuousConstSMul G X] in
/-- Bounds which are given for the isotropy group of each point outside `N` can be chosen for each
orbit type. -/
theorem exists_bound_orbitType {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] {N : Set X}
    (h : ∀ x ∉ N, ∃ n : ℕ, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set X) n ∧
      IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow n (fixedSubMulAction (stabilizer G x) Y)) :
    ∃ n : OrbitType G → ℕ,
      (∀ x ∉ N, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set X)
        (n (orbitTypeOf G x))) ∧
      ∀ x ∉ N, IsLocallyConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) Y) ∧
        IsConnBelow (n (orbitTypeOf G x)) (fixedSubMulAction (stabilizer G x) Y) := by
  classical
  have hn (t : OrbitType G) : ∃ n : ℕ, ∀ x ∉ N, orbitTypeOf G x = t →
      HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set X) n ∧
      IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow n (fixedSubMulAction (stabilizer G x) Y) := by
    by_cases ht : ∃ x ∉ N, orbitTypeOf G x = t
    · obtain ⟨x, hx, rfl⟩ := ht
      obtain ⟨n, h1, h2, h3⟩ := h x hx
      refine ⟨n, fun y _ hy => ?_⟩
      obtain ⟨e⟩ := nonempty_homeomorph_fixed (X := Y)
        (show OrbitType.mk (stabilizer G x) = OrbitType.mk (stabilizer G y) from hy.symm)
      refine ⟨?_, h2.of_homeomorph e, (IsConnBelow.homeomorph_iff e _).mp h3⟩
      rwa [← pointsOfType_eq_of_mem (show y ∈ pointsOfType G (stabilizer G x) from hy)]
    · exact ⟨0, fun x hx he => (ht ⟨x, hx, he⟩).elim⟩
  choose n hn using hn
  exact ⟨n, fun x hx => (hn _ x hx rfl).1, fun x hx => (hn _ x hx rfl).2⟩

/-- **Existence of equivariant maps** (Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Theorem 1.3, for finite groups). For the isotropy group `H` of each point of
the metrizable space `X` let the points of type `(H)` form a set of dimension at most `n`, and let
`Y^H` be locally and globally `k`-connected for each `k < n`. Then there is an equivariant map `X →
Y`. -/
theorem exists_equivariant_map_of_forall [Finite G] [MetrizableSpace X] {Y : Type*}
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (h : ∀ x : X, ∃ n : ℕ, HasCoveringDimLE (pointsOfType G (stabilizer G x) : Set X) n ∧
      IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow n (fixedSubMulAction (stabilizer G x) Y)) :
    ∃ F : C(X, Y), ∀ (g : G) x, F (g • x) = g • F x := by
  obtain ⟨n, hd, hy⟩ := exists_bound_orbitType (X := X) (Y := Y) (N := ∅)
    (fun x _ => by rw [sdiff_empty]; exact h x)
  obtain ⟨hu, F, hF, -⟩ := exists_equivariant_extension_union (X := X) (Y := Y) (A := ∅) (B := univ)
    isClosed_empty (fun _ _ h => h.elim) (by rw [empty_union]; exact isClosed_univ)
    (fun _ _ _ => mem_univ _) n (fun x hx => by rw [univ_inter]; exact hd x hx.2)
    (fun x hx => hy x hx.2) ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩
    (fun _ x => x.2.elim)
  exact ⟨F.comp ⟨fun x => ⟨x, Or.inr (mem_univ x)⟩, by fun_prop⟩,
    fun g x => hF g ⟨x, Or.inr (mem_univ x)⟩⟩

/-- A Euclidean neighborhood retract is locally connected in all dimensions. -/
theorem isLocallyConnBelow_of_isENR {Y : Type*} [TopologicalSpace Y] (h : IsENR Y) (n : ℕ) :
    IsLocallyConnBelow n Y :=
  .of_locallyContractibleSpace h.locallyContractibleSpace n

end Fixed

section Degree

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)] {G : Type*} [Group G] [Finite G] [MulAction G M]
  [ContinuousConstSMul G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]

section Comparison

variable (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hc : IsClosed N) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
  (hy : ∀ x ∉ N, ∃ n : ℕ, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set M) n ∧
    IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
    IsConnBelow n (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))

include hφ hψ hc hH h₀ h₁ hy

/-- **The difference of the degrees** (Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Theorem 2.1′, p. 32), with a separate condition at each isotropy group. -/
theorem exists_degree_sub_eq_sum_index_of_forall :
    ∃ (k : ℕ) (a : Fin k → M) (c : Fin k → ℤ), (∀ i, a i ∉ N) ∧
      o.degree oS hE ψ - o.degree oS hE φ = ∑ i, c i * (stabilizer G (a i)).index := by
  obtain ⟨n, hd, hy⟩ := exists_bound_orbitType hy
  exact exists_degree_sub_eq_sum_index o hE oS φ ψ hφ hψ hc hN H hH h₀ h₁ n hd hy

/-- **Comparison of degrees** (Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, Theorem 2.1, p. 32), with a separate condition at each isotropy group. -/
theorem degree_modEq_of_forall (d : ℕ) (hdiv : ∀ x ∉ N, d ∣ (stabilizer G x).index) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (d : ℤ)] := by
  obtain ⟨n, hd, hy⟩ := exists_bound_orbitType hy
  exact degree_modEq_of_dvd_index o hE oS φ ψ hφ hψ hc hN H hH h₀ h₁ n hd hy d hdiv

end Comparison

variable (f : C(sphere (0 : V) 1, M)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
  (hyS : ∀ x : sphere (0 : V) 1, ∃ n : ℕ,
    HasCoveringDimLE (pointsOfType G (stabilizer G x) : Set (sphere (0 : V) 1)) n ∧
    IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
    IsConnBelow n (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
  (hyM : ∀ x : M, ∃ n : ℕ, HasCoveringDimLE (pointsOfType G (stabilizer G x) : Set M) n ∧
    IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) ∧
    IsConnBelow n (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))

include hE hf hyS hyM

/-- **Maps from a sphere to a manifold** (Kushkuley and Balanov, *Geometric Methods in Degree Theory
for Equivariant Maps*, Corollary 2.8, p. 38). Let the fixed sets in the sphere satisfy the
conditions of the comparison theorem at the isotropy groups of the points of `M` and of the sphere.
The degree of an equivariant map from the sphere to `M` is prime to every common divisor of the
sizes of the orbits of the sphere. -/
theorem isCoprime_degree (d : ℕ)
    (hdiv : ∀ x : sphere (0 : V) 1, d ∣ (stabilizer G x).index) :
    IsCoprime (oS.degree o finrank_euclideanSpace_fin f) (d : ℤ) := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  obtain ⟨F, hF⟩ := exists_equivariant_map_of_forall (Y := sphere (0 : V) 1) hyM
  have h := degree_modEq_of_forall oS finrank_euclideanSpace_fin oS (F.comp f)
    (ContinuousMap.id _) (fun g x => by simp only [ContinuousMap.comp_apply, hf, hF])
    (fun _ _ => rfl) (N := ∅) isClosed_empty (by simp)
    ⟨isEmptyElim, continuous_of_discreteTopology⟩ (fun _ x => x.property.elim)
    (fun x => x.property.elim) (fun x => x.property.elim)
    (fun x _ => by rw [sdiff_empty]; exact hyS x) d (fun x _ => hdiv x)
  rw [HomologicalOrientation.degree_id, oS.degree_comp o oS finrank_euclideanSpace_fin hE
    finrank_euclideanSpace_fin F.continuous.isProperMap f.continuous.isProperMap] at h
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨o.degree oS hE F, c, by rw [mul_comm c, ← hc, add_sub_cancel]⟩

end Degree

end TopComb.LocallyConnectedComparison
