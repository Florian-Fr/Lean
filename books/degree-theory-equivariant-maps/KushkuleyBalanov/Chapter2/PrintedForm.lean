module

public import KushkuleyBalanov.Chapter2.OrbitModulus
public import Mathlib.GroupTheory.PGroup
public import TopComb.Dimension.ManifoldDimension
public import TopComb.TransformationGroups.ComparisonLocallyConnected.FixedSets

/-!
# Chapter 2, §§2.1–2.2. Comparison with locally and globally connected fixed sets

Theorem 2.1 (p. 32) and its equivalent form Theorem 2.1′ for the condition on the fixed sets stated
in the text: for the isotropy group `H` of each point of `M` outside `N`, the set `S^H` is locally
and globally `k`-connected for `k = 0, 1, …, dim M^H - 1`. The dimension is the covering dimension,
and the fixed sets need not be Euclidean neighborhood retracts. Corollaries 2.1, 2.2 and 2.8 follow
with the same condition. The library proves the comparison with an extension of the homotopy which
is prescribed on translates of slices, `TopComb.LocallyConnectedComparison`.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval TopComb

namespace KushkuleyBalanov

/-- The condition of Theorem 2.1 (p. 32) for a subgroup `H`: the fixed set `Y^H` is locally and
globally `k`-connected for `k = 0, 1, …, dim X^H - 1`. -/
def ConnectedUpToDim {G : Type*} [Group G] (H : Subgroup G) (X Y : Type*) [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∀ k : ℕ, (k : WithBot ℕ∞) < coveringDim (fixedSubMulAction H X) →
    IsLocallyConnBelow (k + 1) (fixedSubMulAction H Y) ∧ IsConnBelow (k + 1) (fixedSubMulAction H Y)

section Condition

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] {H : Subgroup G}

/-- The condition holds if `Y^H` is a Euclidean neighborhood retract which is connected below a
bound for the dimension of `X^H`. -/
theorem ConnectedUpToDim.of_isENR {n : ℕ} (hd : HasCoveringDimLE (fixedSubMulAction H X) n)
    (hY : IsENR (fixedSubMulAction H Y)) (hc : IsConnBelow n (fixedSubMulAction H Y)) :
    ConnectedUpToDim H X Y := by
  intro k hk
  have h : k < n := by exact_mod_cast hk.trans_le (coveringDim_le_iff.mpr hd)
  exact ⟨LocallyConnectedComparison.isLocallyConnBelow_of_isENR hY _,
    hc.1, fun y j hj => hc.2 y j (by omega)⟩

/-- If `X^H` has finite dimension and `Y^H` is nonempty, the condition provides a bound for the
dimension of `X^H` below which `Y^H` is locally and globally connected. -/
theorem ConnectedUpToDim.exists_bound (h : ConnectedUpToDim H X Y) {d : ℕ}
    (hd : HasCoveringDimLE (fixedSubMulAction H X) d) (hne : Nonempty (fixedSubMulAction H Y)) :
    ∃ n : ℕ, HasCoveringDimLE (fixedSubMulAction H X) n ∧
      IsLocallyConnBelow n (fixedSubMulAction H Y) ∧ IsConnBelow n (fixedSubMulAction H Y) := by
  classical
  have he : ∃ n, HasCoveringDimLE (fixedSubMulAction H X) n := ⟨d, hd⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  rcases hn : Nat.find he with _ | k
  · exact ⟨fun y U hU => ⟨U, Subset.rfl, hU, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩, hne,
      fun _ _ hk => (Nat.not_lt_zero _ hk).elim⟩
  · refine h k (lt_of_not_ge fun hk => ?_)
    exact Nat.find_min he (hn ▸ Nat.lt_succ_self k) (coveringDim_le_iff.mp hk)

end Condition

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  {G : Type*} [Group G] [Finite G] [MulAction G M] [ContinuousConstSMul G M]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]

omit [Finite G] in
/-- An equivariant map carries a point into the fixed set of its isotropy group. -/
theorem nonempty_fixed_stabilizer {X Y : Type*} [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] (φ : X → Y) (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (x : X) :
    Nonempty (fixedSubMulAction (stabilizer G x) Y) :=
  ⟨⟨φ x, fun g hg => by rw [← hφ, mem_stabilizer_iff.mp hg]⟩⟩

include E in
/-- The condition at the isotropy group of a point of `M` provides the bounds which enter the
comparison theorem of the library. -/
theorem exists_bound_of_connectedUpToDim {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (N : Set M) (x : M) (hne : Nonempty (fixedSubMulAction (stabilizer G x) Y))
    (h : ConnectedUpToDim (stabilizer G x) M Y) :
    ∃ n : ℕ, HasCoveringDimLE (pointsOfType G (stabilizer G x) \ N : Set M) n ∧
      IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow n (fixedSubMulAction (stabilizer G x) Y) := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  have : SecondCountableTopology E := secondCountable_of_proper
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : Nonempty M := ⟨x⟩
  have hM : HasCoveringDimLE M (finrank ℝ E) :=
    coveringDim_le_iff.mp (coveringDim_eq_of_chartedSpace (E := E)).le
  obtain ⟨n, hn, h1⟩ := h.exists_bound (IsEmbedding.subtypeVal.hasCoveringDimLE hM) hne
  exact ⟨n, LocallyConnectedComparison.hasCoveringDimLE_pointsOfType hn N, h1⟩

section Comparison

variable [ConnectedSpace M] (hE : finrank ℝ E = m + 1)
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x)
  (o : HomologicalOrientation M E (m + 1))
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  (hc : IsClosed N)
  (hy : ∀ x ∉ N, ConnectedUpToDim (stabilizer G x) M (sphere (0 : V) 1))

include hφ hψ hH h₀ h₁ hc hy

/-- **Theorem 2.1′** (p. 32). Let `(H₁), …, (H_m)` be the orbit types in `M \ N`, and let each
`S^Hᵢ` be locally and globally `k`-connected for `k = 0, 1, …, dim M^Hᵢ - 1`. The difference of the
degrees of two equivariant maps which are equivariantly homotopic on `N` is an integer combination
of the orbit sizes `|G/Hᵢ|`. -/
theorem theorem_2_1_prime_connected :
    ∃ a : OrbitType G → ℤ, o.degree oS hE ψ - o.degree oS hE φ =
      ∑ L ∈ orbitTypesOff G N, a L * (orbitSize L : ℤ) := by
  obtain ⟨k, x, c, hx, he⟩ :=
    LocallyConnectedComparison.exists_degree_sub_eq_sum_index_of_forall o hE oS φ ψ hφ hψ hc hN H
      hH h₀ h₁ (fun x hx => exists_bound_of_connectedUpToDim (E := E) N x
      (nonempty_fixed_stabilizer φ hφ x) (hy x hx))
  obtain ⟨a, ha⟩ := exists_sum_orbitTypesOff (N := N) (fun i => stabilizer G (x i))
    (fun i => ⟨x i, hx i, rfl⟩) c
  exact ⟨a, he.trans ha⟩

/-- The comparison modulo a common divisor of the orbit sizes in `M \ N`. -/
theorem theorem_2_1_connected_dvd (d : ℕ) (hdiv : ∀ x ∉ N, d ∣ (stabilizer G x).index) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (d : ℤ)] :=
  LocallyConnectedComparison.degree_modEq_of_forall o hE oS φ ψ hφ hψ hc hN H hH h₀ h₁
    (fun x hx => exists_bound_of_connectedUpToDim (E := E) N x
      (nonempty_fixed_stabilizer φ hφ x) (hy x hx)) d hdiv

/-- **Theorem 2.1** (p. 32). Let `(H₁), …, (H_m)` be the orbit types in `M \ N`, and let each `S^Hᵢ`
be locally and globally `k`-connected for `k = 0, 1, …, dim M^Hᵢ - 1`. The degrees of two
equivariant maps which are equivariantly homotopic on `N` agree modulo the gcd of the orbit sizes
`|G/Hᵢ|`. -/
theorem theorem_2_1_connected :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (orbitModulus G N : ℤ)] :=
  theorem_2_1_connected_dvd hE φ ψ hφ hψ hN H hH h₀ h₁ o oS hc hy _
    fun _ hx => orbitModulus_dvd G hx

/-- **Corollary 2.2** (p. 36) with the condition of Theorem 2.1 on the fixed sets: for a finite
`p`-group the degrees agree modulo `p` if `N` contains the fixed points of `G`. The action need not
be effective. -/
theorem corollary_2_2_connected {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hfix : fixedPoints G M ⊆ N) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (p : ℤ)] := by
  refine theorem_2_1_connected_dvd hE φ ψ hφ hψ hN H hH h₀ h₁ o oS hc hy p fun x hx => ?_
  obtain ⟨k, hk⟩ := hG.index (stabilizer G x)
  cases k with
  | zero =>
    rw [pow_zero, Subgroup.index_eq_one] at hk
    exact (hx (hfix (fun g => mem_stabilizer_iff.mp (hk.symm ▸ Subgroup.mem_top g)))).elim
  | succ k =>
    rw [hk, pow_succ]
    exact dvd_mul_left _ _

end Comparison

variable (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- **Corollary 2.1** (p. 36) with the condition of Theorem 2.1 on the fixed sets: an equivariant
map of the sphere to itself which is equivariantly homotopic to the identity on `N` has degree one
modulo the gcd of the orbit sizes outside `N`. -/
theorem corollary_2_1_connected (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {N : Set (sphere (0 : V) 1)} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
    (h₀ : ∀ x : N, H (x, 0) = f x) (h₁ : ∀ x : N, H (x, 1) = x) (hc : IsClosed N)
    (hy : ∀ x ∉ N, ConnectedUpToDim (stabilizer G x) (sphere (0 : V) 1) (sphere (0 : V) 1)) :
    oS.degree oS finrank_euclideanSpace_fin f ≡ 1 [ZMOD (orbitModulus G N : ℤ)] := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have h := theorem_2_1_connected finrank_euclideanSpace_fin f (ContinuousMap.id _) hf
    (fun _ _ => rfl) hN H hH h₀ h₁ oS oS hc hy
  rwa [HomologicalOrientation.degree_id] at h

section Reverse

variable [ConnectedSpace M] (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (f : C(sphere (0 : V) 1, M)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
  (hyS : ∀ x : sphere (0 : V) 1,
    ConnectedUpToDim (stabilizer G x) (sphere (0 : V) 1) (sphere (0 : V) 1))
  (hyM : ∀ x : M, ConnectedUpToDim (stabilizer G x) M (sphere (0 : V) 1))
  (hne : ∀ x : M, Nonempty (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))

include hE hf hyS hyM hne

/-- The degree of an equivariant map from the sphere to `M` is prime to the gcd of the orbit sizes
of the sphere. The gcd of the orbit sizes of `M` divides this number. -/
theorem isCoprime_degree_connected :
    IsCoprime (oS.degree o finrank_euclideanSpace_fin f)
      (orbitModulus G (∅ : Set (sphere (0 : V) 1)) : ℤ) := by
  have h1 (x : sphere (0 : V) 1) := exists_bound_of_connectedUpToDim
    (E := EuclideanSpace ℝ (Fin (m + 1))) (G := G) ∅ x
    (nonempty_fixed_stabilizer id (fun _ _ => rfl) x) (hyS x)
  have h2 (x : M) := exists_bound_of_connectedUpToDim (E := E) ∅ x (hne x) (hyM x)
  exact LocallyConnectedComparison.isCoprime_degree o hE oS f hf
    (fun x => by have h := h1 x; rwa [sdiff_empty] at h)
    (fun x => by have h := h2 x; rwa [sdiff_empty] at h) _
    fun x => orbitModulus_dvd G (notMem_empty x)

/-- **Corollary 2.8** (p. 38). Let each `S^H`, for the isotropy groups `H` of `M`, be locally and
globally `k`-connected for `k < dim M^H`, and, for the isotropy groups `H` of `S`, for `k < dim
S^H`. If the gcd `s` of the orbit sizes of `M` exceeds one, the degree of every equivariant map `S →
M` is nonzero modulo `s`. -/
theorem corollary_2_8_connected (hs : 1 < orbitModulus G (∅ : Set M)) :
    ¬ oS.degree o finrank_euclideanSpace_fin f ≡ 0 [ZMOD (orbitModulus G (∅ : Set M) : ℤ)] := by
  have h := (isCoprime_degree_connected oS o hE f hf hyS hyM hne).of_isCoprime_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (orbitModulus_dvd_of_equivariant f hf
      (N := ∅) (A := ∅) fun _ _ => notMem_empty _))
  intro he
  rw [Int.modEq_iff_dvd, zero_sub, dvd_neg] at he
  have hu := h.symm.isUnit_of_dvd he
  rw [Int.isUnit_iff] at hu
  omega

end Reverse

end KushkuleyBalanov
