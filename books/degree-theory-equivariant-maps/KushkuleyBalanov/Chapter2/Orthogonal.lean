module

public import KushkuleyBalanov.Chapter1.Sphere
public import KushkuleyBalanov.Chapter2.MixedApplications

/-!
# Chapter 2, §§2.1–2.2. Orthogonal actions on the target sphere

For the restriction of a linear action to the unit sphere, the fixed sets are
unit spheres in the fixed subspaces. Their ranks control both the dimension
bound and the connectivity in comparison, even when orbit types vary.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval TopComb

namespace KushkuleyBalanov

section Fixed

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃L[ℝ] V)) (L : Subgroup G)

/-- The subspace of vectors fixed by all elements of L. -/
def representationFixed : Submodule ℝ V where
  carrier := {v | ∀ g ∈ L, ρ g v = v}
  zero_mem' g _ := map_zero _
  add_mem' {u v} hu hv g hg := by rw [map_add, hu g hg, hv g hg]
  smul_mem' c v hv g hg := by rw [map_smul, hv g hg]

/-- Test membership in the fixed subspace on each element of the subgroup. -/
theorem mem_representationFixed {v : V} :
    v ∈ representationFixed ρ L ↔ ∀ g ∈ L, ρ g v = v := Iff.rfl

variable [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x)

include hρ

/-- The unit sphere in the fixed subspace identifies with the fixed set on the
representation sphere. This includes the empty sphere of a zero-dimensional subspace. -/
def sphereRepresentationFixedHomeomorph :
    sphere (0 : representationFixed ρ L) 1 ≃ₜ fixedSubMulAction L (sphere (0 : V) 1) where
  toFun x :=
    let y : sphere (0 : V) 1 := ⟨x.1, mem_sphere_zero_iff_norm.mpr
      (mem_sphere_zero_iff_norm.mp x.2)⟩
    ⟨y, fun g hg => Subtype.ext ((hρ g y).trans (x.1.2 g hg))⟩
  invFun y :=
    let x : representationFixed ρ L :=
      ⟨y.1, fun g hg => (hρ g y.1).symm.trans (congrArg Subtype.val (y.2 g hg))⟩
    ⟨x, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp y.1.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by dsimp only; fun_prop
  continuous_invFun := by dsimp only; fun_prop

variable [FiniteDimensional ℝ V]

/-- A rank bound supplies both hypotheses on the fixed target in Theorem 2.1. -/
theorem fixed_sphere_of_lt_finrank {n : ℕ} (hr : n < finrank ℝ (representationFixed ρ L)) :
    IsENR (fixedSubMulAction L (sphere (0 : V) 1)) ∧
      IsConnBelow n (fixedSubMulAction L (sphere (0 : V) 1)) := by
  let e := sphereRepresentationFixedHomeomorph ρ L hρ
  have he := (isEuclideanNeighborhoodRetract_sphere _ (Nat.zero_lt_of_lt hr)).of_homeomorph e
  have := he.nonempty
  exact ⟨isENR_iff.mpr he, (IsConnBelow.homeomorph_iff e n).mp
    (isConnBelow_sphere_of_finrank hr)⟩

/-- A nonempty fixed sphere forces the fixed subspace to have positive rank. -/
theorem finrank_representationFixed_pos (x : fixedSubMulAction L (sphere (0 : V) 1)) :
    0 < finrank ℝ (representationFixed ρ L) := by
  let y := (sphereRepresentationFixedHomeomorph ρ L hρ).symm x
  exact finrank_pos_iff.mpr ⟨⟨y.val, 0, ne_zero_of_mem_sphere one_ne_zero y⟩⟩

/-- The covering dimension of the fixed sphere is bounded by the rank of the
fixed subspace minus one, with truncated subtraction for the empty sphere. -/
theorem hasCoveringDimLE_fixed_sphere :
    HasCoveringDimLE (fixedSubMulAction L (sphere (0 : V) 1))
      (finrank ℝ (representationFixed ρ L) - 1) := by
  let e := sphereRepresentationFixedHomeomorph ρ L hρ
  apply coveringDim_le_iff.mp
  rcases isEmpty_or_nonempty (fixedSubMulAction L (sphere (0 : V) 1)) with h | h
  · rw [coveringDim_of_isEmpty]
    exact bot_le
  obtain ⟨x⟩ := h
  have hr := finrank_representationFixed_pos ρ L hρ x
  let k := finrank ℝ (representationFixed ρ L) - 1
  have : Fact (finrank ℝ (representationFixed ρ L) = k + 1) := ⟨by unfold k; omega⟩
  have : Nonempty (sphere (0 : representationFixed ρ L) 1) := ⟨e.symm x⟩
  rw [← e.coveringDim_congr, coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin k)),
    finrank_euclideanSpace_fin]

omit L in
/-- At a stabilizer of a point on the sphere the fixed subspace contains that
point, so the dimension bound for self-comparison always lies below the rank. -/
theorem fixed_sphere_at_stabilizer (x : sphere (0 : V) 1) :
    let K := stabilizer G x
    IsENR (fixedSubMulAction K (sphere (0 : V) 1)) ∧
      IsConnBelow (finrank ℝ (representationFixed ρ K) - 1)
        (fixedSubMulAction K (sphere (0 : V) 1)) := by
  have hr := finrank_representationFixed_pos ρ (stabilizer G x) hρ
    ⟨x, fun _ hg => mem_stabilizer_iff.mp hg⟩
  exact fixed_sphere_of_lt_finrank ρ (stabilizer G x) hρ (Nat.sub_lt hr one_pos)

end Fixed

variable {G : Type*} [Group G] [Finite G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (ρ : G →* (V ≃L[ℝ] V))
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

include hρ

/-- Corollary 2.1 for orthogonal sphere actions. No dimension or connectivity
conditions on fixed sets remain. The homotopy set need not be closed. -/
theorem corollary_2_1_orthogonal (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x)
    {N : Set (sphere (0 : V) 1)} (hi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (H : C(N × I, sphere (0 : V) 1))
    (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hi g x x.2⟩, t) = g • H (x, t))
    (h₀ : ∀ x : N, H (x, 0) = f x) (h₁ : ∀ x : N, H (x, 1) = x) :
    oS.degree oS finrank_euclideanSpace_fin f ≡ 1 [ZMOD (orbitModulus G N : ℤ)] := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have h := theorem_2_1_mixed_of_dvd_index finrank_euclideanSpace_fin f (ContinuousMap.id _) hf
    (fun _ _ => rfl) hi H hH h₀ h₁ oS oS (fun L => finrank ℝ (representationFixed ρ L) - 1)
    (fun L => hasCoveringDimLE_fixed_sphere ρ L hρ)
    (fun x _ => fixed_sphere_at_stabilizer ρ hρ x)
  rwa [HomologicalOrientation.degree_id] at h

/-- Every equivariant self-map of a representation sphere has degree one
modulo the gcd of all orbit sizes, even when the action has several orbit types. -/
theorem degree_modEq_one_orthogonal (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    oS.degree oS finrank_euclideanSpace_fin f ≡ 1
      [ZMOD (orbitModulus G (∅ : Set (sphere (0 : V) 1)) : ℤ)] :=
  corollary_2_1_orthogonal ρ hρ oS f hf (N := ∅) (by simp)
    ⟨isEmptyElim, continuous_of_discreteTopology⟩ (fun _ x => x.property.elim)
    (fun x => x.property.elim) (fun x => x.property.elim)

/-- An equivariant self-map of a representation sphere for a finite p-group
has degree one modulo p if the representation has no nonzero fixed vector.
Individual nonidentity elements may still have fixed points on the sphere. -/
theorem degree_modEq_one_pGroup {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hfix : representationFixed ρ ⊤ = ⊥) (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    oS.degree oS finrank_euclideanSpace_fin f ≡ 1 [ZMOD (p : ℤ)] := by
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have hempty : fixedPoints G (sphere (0 : V) 1) ⊆ ∅ := by
    intro x hx
    have hv : (x : V) ∈ representationFixed ρ ⊤ :=
      fun g _ => (hρ g x).symm.trans (congrArg Subtype.val (hx g))
    rw [hfix, Submodule.mem_bot] at hv
    exact False.elim (ne_zero_of_mem_sphere one_ne_zero x hv)
  have h := corollary_2_2 oS oS finrank_euclideanSpace_fin hG f (ContinuousMap.id _) hf
    (fun _ _ => rfl) (by simp) hempty
    ⟨isEmptyElim, continuous_of_discreteTopology⟩ (fun _ x => x.property.elim)
    (fun x => x.property.elim) (fun x => x.property.elim) isClosed_empty
    (fun L => finrank ℝ (representationFixed ρ L) - 1)
    (fun L => hasCoveringDimLE_fixed_sphere ρ L hρ)
    (fun x _ => fixed_sphere_at_stabilizer ρ hρ x)
  rwa [HomologicalOrientation.degree_id] at h

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [MulAction G M] [ContinuousConstSMul G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (n : Subgroup G → ℕ)
  (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L M) (n L))

include hE hd

section Comparison

variable (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
  (H : C(N × I, sphere (0 : V) 1))
  (hH : ∀ (g : G) (x : N) t, H (⟨g • x.val, hN g x x.2⟩, t) = g • H (x, t))
  (h₀ : ∀ x : N, H (x, 0) = φ x) (h₁ : ∀ x : N, H (x, 1) = ψ x) (hc : IsClosed N)
  (hr : ∀ x ∉ N, n (stabilizer G x) < finrank ℝ (representationFixed ρ (stabilizer G x)))

include hφ hψ hH h₀ h₁ hc hr

/-- Theorem 2.1′ for orthogonal sphere actions. The target hypothesis is a
strict rank bound at each stabilizer outside N. -/
theorem theorem_2_1_prime_orthogonal :
    ∃ c : OrbitType G → ℤ, o.degree oS hE ψ - o.degree oS hE φ =
      ∑ L ∈ orbitTypesOff G N, c L * (orbitSize L : ℤ) :=
  theorem_2_1_prime_mixed hE φ ψ hφ hψ hN H hH h₀ h₁ o oS hc n hd
    (fun x hx => fixed_sphere_of_lt_finrank ρ (stabilizer G x) hρ (hr x hx))

/-- Theorem 2.1 for a representation sphere as target. If each fixed subspace
has rank greater than the dimension bound for the corresponding source fixed
set off N, the two degrees agree modulo the gcd of orbit sizes off N. -/
theorem theorem_2_1_orthogonal :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (orbitModulus G N : ℤ)] :=
  theorem_2_1_mixed hE φ ψ hφ hψ hN H hH h₀ h₁ o oS hc n hd
    (fun x hx => fixed_sphere_of_lt_finrank ρ (stabilizer G x) hρ (hr x hx))

/-- Corollary 2.2 for a p-group acting on a representation sphere. -/
theorem corollary_2_2_orthogonal {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hfix : fixedPoints G M ⊆ N) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (p : ℤ)] :=
  corollary_2_2 oS o hE hG φ ψ hφ hψ hN hfix H hH h₀ h₁ hc n hd
    (fun x hx => fixed_sphere_of_lt_finrank ρ (stabilizer G x) hρ (hr x hx))

end Comparison

variable (f : C(sphere (0 : V) 1, M)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
  (hr : ∀ x : M, n (stabilizer G x) < finrank ℝ (representationFixed ρ (stabilizer G x)))

include hf hr

/-- The degree of a map out of a representation sphere is coprime to the orbit
gcd of the target when the reverse extension satisfies the rank bound. -/
theorem isCoprime_degree_orthogonal :
    IsCoprime (oS.degree o finrank_euclideanSpace_fin f) (orbitModulus G (∅ : Set M) : ℤ) :=
  isCoprime_degree_of_fixed oS o hE f hf (fun L => finrank ℝ (representationFixed ρ L) - 1)
    (fun L => hasCoveringDimLE_fixed_sphere ρ L hρ) (fixed_sphere_at_stabilizer ρ hρ) n hd
    (fun x => fixed_sphere_of_lt_finrank ρ (stabilizer G x) hρ (hr x))

/-- Corollary 2.8 for maps from a representation sphere, with the fixed-set
hypotheses reduced to ranks of fixed subspaces and dimensions in M. -/
theorem corollary_2_8_orthogonal (hs : 1 < orbitModulus G (∅ : Set M)) :
    ¬ oS.degree o finrank_euclideanSpace_fin f ≡ 0
      [ZMOD (orbitModulus G (∅ : Set M) : ℤ)] :=
  corollary_2_8 oS o hE f hf (fun L => finrank ℝ (representationFixed ρ L) - 1)
    (fun L => hasCoveringDimLE_fixed_sphere ρ L hρ) (fixed_sphere_at_stabilizer ρ hρ) n hd
    (fun x => fixed_sphere_of_lt_finrank ρ (stabilizer G x) hρ (hr x)) hs

end KushkuleyBalanov
