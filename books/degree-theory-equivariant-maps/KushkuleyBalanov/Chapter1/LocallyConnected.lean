module

public import TopComb.TransformationGroups.LocallyConnectedExtension
public import TopComb.TransformationGroups.HomotopyDimension
public import TopComb.TransformationGroups.TrivialFixed

/-!
# Chapter 1, §1.3. Extension into locally connected metric spaces

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorems 1.2 and 1.3, Lemma 1.17 and Corollaries 1.1 and 1.2 (pp. 25–27), for metric targets.
The targets are metrizable spaces that are locally `k`-connected through the dimension required
by the source. They need not be compact, locally compact or finite-dimensional.

`TopComb.IsLocallyConnBelow n Y` means that `Y` is locally `k`-connected for each `k < n`, and
`TopologicalSpace.IsConnBelow n Y` that `Y` is nonempty and `k`-connected for each `k < n`. So
"locally and globally `k`-connected for each `k = 0, 1, …, n`" reads
`IsLocallyConnBelow (n + 1) Y` and `IsConnBelow (n + 1) Y`. In the results on orbit types the number
`n` attached to an isotropy group bounds the dimension of the corresponding stratum in the orbit
space, and the fixed point set is locally and globally `k`-connected for each `k < n`. It is the
number `nᵢ + 1` of the book, and the value `n = 0` is allowed.

The neighbourhood statements do not require that the cone over the target is metrizable.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb unitInterval

namespace KushkuleyBalanov

section Borsuk

variable {F T : Type*} [TopologicalSpace F] [MetrizableSpace F] [TopologicalSpace T]
  [MetrizableSpace T] {B : Set F} {n : ℕ}

/-- **Theorem 1.2** (p. 25), local statement. If the metric space `T` is locally `k`-connected for
each `k = 0, 1, …, n` and `B` is a closed subset of a metric space `F` with `dim (F ∖ B) ≤ n + 1`,
then every map from `B` to `T` extends to an open neighbourhood of `B`. -/
theorem theorem_1_2_metric_local (hT : IsLocallyConnBelow (n + 1) T) (hB : IsClosed B)
    (hdim : HasCoveringDimLE (Bᶜ : Set F) (n + 1)) (f : C(B, T)) :
    ∃ (V : Set F) (_ : IsOpen V) (h : B ⊆ V) (φ : C(V, T)), ∀ b : B, φ (inclusion h b) = f b :=
  hT.exists_extension_neighborhood hB hdim f

/-- **Theorem 1.2** (p. 25), global statement. If the metric space `T` is locally and globally
`k`-connected for each `k = 0, 1, …, n` and `B` is a closed subset of a metric space `F` with
`dim (F ∖ B) ≤ n + 1`, then every map from `B` to `T` extends to `F`. -/
theorem theorem_1_2_metric (hT : IsLocallyConnBelow (n + 1) T) (hc : IsConnBelow (n + 1) T)
    (hB : IsClosed B) (hdim : HasCoveringDimLE (Bᶜ : Set F) (n + 1)) (f : C(B, T)) :
    ∃ φ : C(F, T), ∀ b : B, φ b = f b :=
  hT.exists_extension hc hB hdim f

end Borsuk

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MetrizableSpace Y] [MulAction G Y] [ContinuousSMul G Y] {A : Set X}
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (ha : IsClosed A)
  (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)

include hG ha

section Extension

variable (hfin : (orbitTypeOf G '' Aᶜ).Finite)

include hfin

/-- **Theorem 1.3** (p. 25), global statement. Let the compact Lie group `G` act on the metric
spaces `X` and `Y`, let `A ⊆ X` be closed and invariant, and let `X ∖ A` have finitely many orbit
types. Suppose that for the isotropy group `H` of each point outside `A` there is a number `n` with
`dim (X_(H) ∖ A)/G ≤ n` such that `Y^H` is locally and globally `k`-connected for each `k < n`. Then
every equivariant map `A → Y` has an equivariant extension over `X`. -/
theorem theorem_1_3_metric
    (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)) n ∧
      IsLocallyConnBelow n (fixedSubMulAction H Y) ∧ IsConnBelow n (fixedSubMulAction H Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, Y), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a :=
  exists_equivariant_extension_of_isLocallyConnBelow hG ha hi hfin hd f hf

/-- **Theorem 1.3** (p. 25), local statement. Let the compact Lie group `G` act on the metric
spaces `X` and `Y`, let `A ⊆ X` be closed and invariant, and let `X ∖ A` have finitely many orbit
types. Suppose that for the isotropy group `H` of each point outside `A` there is a number `n` with
`dim (X_(H) ∖ A)/G ≤ n` such that `Y^H` is locally `k`-connected for each `k < n`. Then every
equivariant map `A → Y` has an equivariant extension over an invariant neighbourhood of `A`. -/
theorem theorem_1_3_metric_local
    (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)) n ∧
      IsLocallyConnBelow n (fixedSubMulAction H Y))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ (U : Set X) (_ : IsOpen U) (hu : A ⊆ U) (hiu : ∀ g : G, ∀ a ∈ U, g • a ∈ U)
      (F : C(U, Y)), (∀ g : G, ∀ x : U, F ⟨g • (x : X), hiu g x x.2⟩ = g • F x) ∧
      ∀ a : A, F (inclusion hu a) = f a :=
  exists_equivariant_extension_neighborhood_of_isLocallyConnBelow hG ha hi hfin hd f hf

end Extension

/-- **Lemma 1.17** (p. 26). Let `G` act freely on `X ∖ A` with `dim (X ∖ A)/G ≤ n + 1`, and let the
metric space `Y` be locally and globally `k`-connected for each `k = 0, 1, …, n`. Then every
equivariant map `A → Y` has an equivariant extension over `X`. -/
theorem lemma_1_17_metric {n : ℕ} (hfree : ∀ x ∉ A, stabilizer G x = ⊥)
    (hY : IsLocallyConnBelow (n + 1) Y) (hc : IsConnBelow (n + 1) Y)
    (hdim : HasCoveringDimLE (Quotient.mk (orbitRel G X) '' Aᶜ : Set (orbitRel.Quotient G X))
      (n + 1))
    (f : C(A, Y)) (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    ∃ F : C(X, Y), (∀ g : G, ∀ x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have ht (x : X) (hx : x ∉ A) : orbitTypeOf G x = OrbitType.mk ⊥ :=
    congrArg OrbitType.mk (hfree x hx)
  have hfin : (orbitTypeOf G '' Aᶜ).Finite :=
    (finite_singleton (OrbitType.mk (⊥ : Subgroup G))).subset
      (image_subset_iff.mpr fun x hx => ht x hx)
  refine theorem_1_3_metric hG ha hi hfin ?_ f hf
  rintro H ⟨x, hx, rfl⟩
  rw [hfree x hx]
  have he : pointsOfType G (⊥ : Subgroup G) \ A = Aᶜ := by
    ext y
    exact ⟨fun h => h.2, fun hy => ⟨ht y hy, hy⟩⟩
  let e := fixedSubMulActionBotHomeomorph G Y
  exact ⟨n + 1, he.symm ▸ hdim, hY.of_homeomorph e.symm, (IsConnBelow.homeomorph_iff e _).mpr hc⟩

/-! ### Homotopies -/

attribute [local instance] homotopyAction

variable (hfin : (orbitTypeOf G '' Aᶜ).Finite)

include hfin

section Global

variable (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
    HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A) :
      Set (orbitRel.Quotient G X)) n ∧ IsLocallyConnBelow (n + 1) (fixedSubMulAction H Y) ∧
      IsConnBelow (n + 1) (fixedSubMulAction H Y))

include hd

/-- **Corollary 1.1** (p. 26), global statement, with prescribed maps at a closed set of times.
For the isotropy group `H` of each point outside `A` let `dim (X_(H) ∖ A)/G ≤ n`, where `Y^H` is
locally and globally `k`-connected for each `k ≤ n`. Every equivariant homotopy on `A` extends to an
equivariant homotopy on `X` that agrees with a prescribed equivariant map at the times in `B`. -/
theorem corollary_1_1_metric_closed_times {B : Set I} (hb : IsClosed B)
    (H : C(A × I, Y)) (hH : ∀ (g : G) (a : A) t, H (⟨g • a.val, hi g a a.2⟩, t) = g • H (a, t))
    (f : X × I → Y) (hc : ContinuousOn f (univ ×ˢ B))
    (he : ∀ (g : G) x t, t ∈ B → f (g • x, t) = g • f (x, t))
    (hf : ∀ (a : A) t, t ∈ B → H (a, t) = f (a.val, t)) :
    ∃ K : C(X × I, Y), (∀ (g : G) x t, K (g • x, t) = g • K (x, t)) ∧
      (∀ (a : A) t, K (a.val, t) = H (a, t)) ∧ ∀ x t, t ∈ B → K (x, t) = f (x, t) := by
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  obtain ⟨F, hF, hA, hB⟩ := exists_equivariant_homotopy_data ha hi hb H hH f hc he hf
  obtain ⟨K, hK, heq⟩ := theorem_1_3_metric hG (isClosed_homotopyDomain ha hb)
    (smul_mem_homotopyDomain hi B) (finite_orbitType_homotopyDomain hfin)
    (fun L ⟨p, hp, he'⟩ => by
      obtain ⟨n, hn, hl, hcon⟩ := hd L ⟨p.1, fun h => hp (Or.inl ⟨h, mem_univ _⟩),
        (stabilizer_homotopyAction G p).symm.trans he'⟩
      exact ⟨n + 1, hasCoveringDimLE_homotopyDomain L hn, hl, hcon⟩) F hF
  exact ⟨K, fun g x t => hK g (x, t),
    fun a t => (heq ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩).trans (hA a t),
    fun x t ht => (heq ⟨(x, t), Or.inr ⟨mem_univ _, ht⟩⟩).trans (hB x t ht)⟩

/-- **Corollary 1.1** (p. 26), global statement. For the isotropy group `H` of each point outside
`A` let `dim (X_(H) ∖ A)/G ≤ n`, where `Y^H` is locally and globally `k`-connected for each `k ≤ n`.
Every equivariant homotopy `A × [0, 1] → Y` extends to an equivariant homotopy `X × [0, 1] → Y`. -/
theorem corollary_1_1_metric (H : C(A × I, Y))
    (hH : ∀ (g : G) (a : A) t, H (⟨g • a.val, hi g a a.2⟩, t) = g • H (a, t)) :
    ∃ K : C(X × I, Y), (∀ (g : G) x t, K (g • x, t) = g • K (x, t)) ∧
      ∀ (a : A) t, K (a.val, t) = H (a, t) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨⟨fun p => hX.elim p.1, continuous_of_const fun p => hX.elim p.1⟩,
      fun _ x => hX.elim x, fun a => hX.elim a⟩
  obtain ⟨y₀⟩ : Nonempty Y := by
    by_cases h : x₀ ∈ A
    · exact ⟨H (⟨x₀, h⟩, 0)⟩
    · obtain ⟨n, -, -, hc⟩ := hd _ ⟨x₀, h, rfl⟩
      exact ⟨hc.1.some⟩
  obtain ⟨K, hK, hKA, -⟩ := corollary_1_1_metric_closed_times hG ha hi hfin hd isClosed_empty H hH
    (fun _ => y₀) continuous_const.continuousOn (fun _ _ _ h => h.elim) fun _ _ h => h.elim
  exact ⟨K, hK, hKA⟩

/-- **Corollary 1.1** (p. 26) for homotopies with prescribed ends. An equivariant homotopy on `A`
between the restrictions of two equivariant maps `φ, ψ : X → Y` extends to an equivariant homotopy
from `φ` to `ψ`. -/
theorem corollary_1_1_metric_ends (φ ψ : C(X, Y))
    (hφ : ∀ g : G, ∀ x, φ (g • x) = g • φ x) (hψ : ∀ g : G, ∀ x, ψ (g • x) = g • ψ x)
    (H : C(A × I, Y)) (hH : ∀ (g : G) (a : A) t, H (⟨g • a.val, hi g a a.2⟩, t) = g • H (a, t))
    (h0 : ∀ a : A, H (a, 0) = φ a) (h1 : ∀ a : A, H (a, 1) = ψ a) :
    ∃ K : C(X × I, Y), (∀ (g : G) x t, K (g • x, t) = g • K (x, t)) ∧
      (∀ x, K (x, 0) = φ x) ∧ (∀ x, K (x, 1) = ψ x) ∧ ∀ (a : A) t, K (a.val, t) = H (a, t) := by
  let f (p : X × I) := if p.2 = 0 then φ p.1 else ψ p.1
  let B := ({0, 1} : Set I)
  have hc : ContinuousOn f (univ ×ˢ B) := by
    rw [show B = {0} ∪ {1} by rfl, prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod isClosed_singleton) (isClosed_univ.prod isClosed_singleton)
    · exact (φ.continuous.comp continuous_fst).continuousOn.congr fun p hp => ite_eq_left hp.2
    · exact (ψ.continuous.comp continuous_fst).continuousOn.congr fun p hp =>
        ite_eq_right (by rw [show p.2 = 1 from hp.2]; exact one_ne_zero)
  have he (g : G) (x : X) (t : I) (_ : t ∈ B) : f (g • x, t) = g • f (x, t) := by
    by_cases ht : t = 0 <;> simp [f, ht, hφ, hψ]
  have hf (a : A) (t : I) (ht : t ∈ B) : H (a, t) = f (a.val, t) := by
    rcases show t = 0 ∨ t = 1 from ht with rfl | rfl <;> simp [f, h0, h1]
  obtain ⟨K, hK, hA, hB⟩ := corollary_1_1_metric_closed_times hG ha hi hfin hd
    (B := B) (show IsClosed B from isClosed_singleton.union isClosed_singleton)
    H hH f hc he hf
  exact ⟨K, hK, fun x => (hB x 0 (Or.inl rfl)).trans (ite_eq_left rfl),
    fun x => (hB x 1 (Or.inr rfl)).trans (ite_eq_right one_ne_zero), hA⟩

end Global

variable (hl : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
    HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A) :
      Set (orbitRel.Quotient G X)) n ∧ IsLocallyConnBelow (n + 1) (fixedSubMulAction H Y))

include hl

/-- The local statement of Theorem 1.3 on the union of the side `A × [0, 1]` of the cylinder and
the slices at the times in a closed set `B`. -/
theorem exists_extension_over_homotopyDomain_metric {B : Set I} (hb : IsClosed B)
    (F : C(homotopyDomain A B, Y)) (he : ∀ (g : G) (p : homotopyDomain A B),
      F ⟨g • p.val, smul_mem_homotopyDomain hi B g p p.2⟩ = g • F p) :
    ∃ (U : Set (X × I)) (_ : IsOpen U) (hu : homotopyDomain A B ⊆ U)
      (hiu : ∀ g : G, ∀ p ∈ U, g • p ∈ U) (L : C(U, Y)),
      (∀ (g : G) (p : U), L ⟨g • p.val, hiu g p p.2⟩ = g • L p) ∧
      ∀ p : homotopyDomain A B, L (inclusion hu p) = F p := by
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  refine theorem_1_3_metric_local hG (isClosed_homotopyDomain ha hb)
    (smul_mem_homotopyDomain hi B) (finite_orbitType_homotopyDomain hfin) ?_ F he
  rintro L ⟨p, hp, he⟩
  obtain ⟨n, hn, h⟩ := hl L ⟨p.1, fun h => hp (Or.inl ⟨h, mem_univ _⟩),
    (stabilizer_homotopyAction G p).symm.trans he⟩
  exact ⟨n + 1, hasCoveringDimLE_homotopyDomain L hn, h⟩

/-- **Corollary 1.1** (p. 26), local statement, with prescribed maps at a closed set of times. For
the isotropy group `H` of each point outside `A` let `dim (X_(H) ∖ A)/G ≤ n`, where `Y^H` is locally
`k`-connected for each `k ≤ n`. Every equivariant homotopy on `A` extends to an equivariant homotopy
on an invariant open neighbourhood `V` of `A` that agrees with a prescribed equivariant map at the
times in `B`. For `B = ∅` this is the statement of the book. -/
theorem corollary_1_1_metric_local {B : Set I} (hb : IsClosed B)
    (H : C(A × I, Y)) (hH : ∀ (g : G) (a : A) t, H (⟨g • a.val, hi g a a.2⟩, t) = g • H (a, t))
    (f : X × I → Y) (hc : ContinuousOn f (univ ×ˢ B))
    (he : ∀ (g : G) x t, t ∈ B → f (g • x, t) = g • f (x, t))
    (hf : ∀ (a : A) t, t ∈ B → H (a, t) = f (a.val, t)) :
    ∃ (V : Set X) (_ : IsOpen V) (hs : A ⊆ V) (hiV : ∀ g : G, ∀ x ∈ V, g • x ∈ V)
      (K : C(V × I, Y)),
      (∀ (g : G) (x : V) t, K (⟨g • x.val, hiV g x x.2⟩, t) = g • K (x, t)) ∧
      (∀ (a : A) t, K (inclusion hs a, t) = H (a, t)) ∧
      ∀ (x : V) t, t ∈ B → K (x, t) = f (x.val, t) := by
  obtain ⟨F, hF, hA, hB⟩ := exists_equivariant_homotopy_data ha hi hb H hH f hc he hf
  obtain ⟨U, ho, hu, hiu, L, hL, hLF⟩ :=
    exists_extension_over_homotopyDomain_metric hG ha hi hfin hl hb F hF
  obtain ⟨W, hw, haw, hiw, hm⟩ := exists_invariant_tube_of_homotopyDomain ho hu hiu
  let j : C(W × I, U) := ⟨fun p => ⟨(p.1.val, p.2), hm p.1 p.1.2 p.2⟩, by fun_prop⟩
  exact ⟨W, hw, haw, hiw, L.comp j, fun g x t => hL g (j (x, t)),
    fun a t => (hLF ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩).trans (hA a t),
    fun x t ht => (hLF ⟨(x.val, t), Or.inr ⟨mem_univ _, ht⟩⟩).trans (hB x t ht)⟩

/-- **Corollary 1.2** (p. 26). For the isotropy group `H` of each point outside `A` let
`dim (X_(H) ∖ A)/G ≤ n`, where `Y^H` is locally `k`-connected for each `k ≤ n`. Let `f : X → Y` be
equivariant and let `φ : A × [0, 1] → Y` be an equivariant homotopy with `φ (a, 0) = f a`. Then `φ`
extends to an equivariant homotopy `X × [0, 1] → Y` that starts at `f`. The homotopy can be chosen
to be stationary outside a prescribed neighbourhood `V` of `A`. -/
theorem corollary_1_2_metric (f : C(X, Y)) (hf : ∀ g : G, ∀ x, f (g • x) = g • f x)
    (φ : C(A × I, Y)) (hφ : ∀ (g : G) (a : A) t, φ (⟨g • a.val, hi g a a.2⟩, t) = g • φ (a, t))
    (h0 : ∀ a : A, φ (a, 0) = f a) {V : Set X} (ho : IsOpen V) (hs : A ⊆ V) :
    ∃ μ : C(X × I, Y), (∀ (g : G) x t, μ (g • x, t) = g • μ (x, t)) ∧
      (∀ x, μ (x, 0) = f x) ∧ (∀ (a : A) t, μ (a.val, t) = φ (a, t)) ∧
      ∀ x ∉ V, ∀ t, μ (x, t) = f x := by
  obtain ⟨F, he, hA, hF0⟩ := exists_equivariant_homotopy_data ha hi
    (isClosed_singleton (x := (0 : I))) φ hφ (fun p => f p.1)
    (f.continuous.comp continuous_fst).continuousOn
    (fun g x _ _ => hf g x) (fun a t ht => by
      rw [show t = 0 from ht]; exact h0 a)
  obtain ⟨U, hU, hu, hiu, L, hL, hLF⟩ :=
    exists_extension_over_homotopyDomain_metric hG ha hi hfin hl isClosed_singleton F he
  obtain ⟨K, hK, hk, hKA, hKV⟩ :=
    exists_equivariant_homotopy_expansion ha hi ho hs hU hu hiu L hL
  have hK0 (x : X) : K (x, 0) = f x :=
    (hk x).trans ((hLF ⟨(x, 0), Or.inr ⟨mem_univ _, rfl⟩⟩).trans (hF0 x 0 rfl))
  exact ⟨K, hK, hK0, fun a t =>
    (hKA a t).trans ((hLF ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩).trans (hA a t)),
    fun x hx t => (hKV x hx t).trans (hK0 x)⟩

end KushkuleyBalanov
