module

public import KushkuleyBalanov.Chapter1.Homotopy
public import TopComb.TransformationGroups.HomotopyDimension
public import KushkuleyBalanov.Chapter1.Kuratowski

/-!
# Chapter 1, §1.3. Equivariant homotopy extension with fixed endpoints

On the orbit spaces of strata in the cylinder one additional dimension suffices.
The prescribed data may include maps on the whole space at any closed set of times.
-/

@[expose] public section

open TopComb Set TopologicalSpace unitInterval MulAction

namespace KushkuleyBalanov

attribute [local instance] homotopyAction

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MetrizableSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {A : Set X} (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (ha : IsClosed A) (hi : ∀ g : G, ∀ a ∈ A, g • a ∈ A)
  (hfin : (orbitTypeOf G '' Aᶜ).Finite)
  (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
    HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A) :
      Set (orbitRel.Quotient G X)) n ∧ CompactSpace (fixedSubMulAction H Y) ∧
      IsENR (fixedSubMulAction H Y) ∧ IsKConnected n (fixedSubMulAction H Y))

include hG ha hfin hd

/-- **Corollary 1.1** (p. 26), allowing a closed set of prescribed times. Each fixed set
is a compact ENR connected through the dimension of the corresponding quotient stratum
outside the domain of the partial homotopy. -/
theorem corollary_1_1_closed_times {B : Set I} (hb : IsClosed B)
    (H : C(A × I, Y)) (hH : ∀ (g : G) (a : A) t, H (⟨g • a.val, hi g a a.2⟩, t) = g • H (a, t))
    (f : X × I → Y) (hc : ContinuousOn f (univ ×ˢ B))
    (he : ∀ (g : G) x t, t ∈ B → f (g • x, t) = g • f (x, t))
    (hf : ∀ (a : A) t, t ∈ B → H (a, t) = f (a.val, t)) :
    ∃ K : C(X × I, Y), (∀ (g : G) x t, K (g • x, t) = g • K (x, t)) ∧
      (∀ (a : A) t, K (a.val, t) = H (a, t)) ∧ ∀ x t, t ∈ B → K (x, t) = f (x, t) := by
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  obtain ⟨F, hF, hA, hB⟩ := exists_equivariant_homotopy_data ha hi hb H hH f hc he hf
  obtain ⟨K, hK, heq⟩ := theorem_1_3 hG (isClosed_homotopyDomain ha hb)
    (smul_mem_homotopyDomain hi B) (finite_orbitType_homotopyDomain hfin)
    (fun L ⟨p, hp, he'⟩ => by
      obtain ⟨n, hn, hco, henr, hcon⟩ := hd L ⟨p.1, fun h => hp (Or.inl ⟨h, mem_univ _⟩),
        (stabilizer_homotopyAction G p).symm.trans he'⟩
      exact ⟨n + 1, hasCoveringDimLE_homotopyDomain L hn, hco, henr, hcon⟩) F hF
  exact ⟨K, fun g x t => hK g (x, t),
    fun a t => (heq ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩).trans (hA a t),
    fun x t ht => (heq ⟨(x, t), Or.inr ⟨mem_univ _, ht⟩⟩).trans (hB x t ht)⟩

/-- **Corollary 1.1** (p. 26). Extend a prescribed equivariant homotopy between
the restrictions of two equivariant maps, keeping both endpoints. -/
theorem corollary_1_1 (φ ψ : C(X, Y))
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
  obtain ⟨K, hK, hA, hB⟩ := corollary_1_1_closed_times hG ha hi hfin hd
    (B := B) (show IsClosed B from isClosed_singleton.union isClosed_singleton)
    H hH f hc he hf
  exact ⟨K, hK, fun x => (hB x 0 (Or.inl rfl)).trans (ite_eq_left rfl),
    fun x => (hB x 1 (Or.inr rfl)).trans (ite_eq_right one_ne_zero), hA⟩

omit hd

variable
    (hl : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) →
      (∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A) :
        Set (orbitRel.Quotient G X)) n) ∧ IsENR (fixedSubMulAction H Y))

include hl

/-- The local conclusion of Theorem 1.3 applied to the union of the side of the
cylinder and the prescribed time slices. -/
theorem exists_extension_over_homotopyDomain {B : Set I} (hb : IsClosed B)
    (F : C(homotopyDomain A B, Y)) (he : ∀ (g : G) (p : homotopyDomain A B),
      F ⟨g • p.val, smul_mem_homotopyDomain hi B g p p.2⟩ = g • F p) :
    ∃ (U : Set (X × I)) (_ : IsOpen U) (hu : homotopyDomain A B ⊆ U)
      (hiu : ∀ g : G, ∀ p ∈ U, g • p ∈ U) (L : C(U, Y)),
      (∀ (g : G) (p : U), L ⟨g • p.val, hiu g p p.2⟩ = g • L p) ∧
      ∀ p : homotopyDomain A B, L (inclusion hu p) = F p := by
  have : ContinuousSMul G (X × I) := continuousSMul_homotopyAction
  refine theorem_1_3_local hG (isClosed_homotopyDomain ha hb)
    (smul_mem_homotopyDomain hi B) (finite_orbitType_homotopyDomain hfin) ?_ F he
  rintro L ⟨p, hp, he⟩
  obtain ⟨⟨n, hn⟩, henr⟩ := hl L ⟨p.1, fun h => hp (Or.inl ⟨h, mem_univ _⟩),
    (stabilizer_homotopyAction G p).symm.trans he⟩
  exact ⟨⟨n + 1, hasCoveringDimLE_homotopyDomain L hn⟩, henr⟩

/-- **Corollary 1.1**, neighbourhood conclusion (p. 26). Extend the homotopy to
an invariant open neighbourhood preserving the prescribed slices, for instance
both endpoints, without a global connectivity assumption on the fixed sets. -/
theorem corollary_1_1_local {B : Set I} (hb : IsClosed B)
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
    exists_extension_over_homotopyDomain hG ha hi hfin hl hb F hF
  obtain ⟨W, hw, haw, hiw, hm⟩ := exists_invariant_tube_of_homotopyDomain ho hu hiu
  let j : C(W × I, U) := ⟨fun p => ⟨(p.1.val, p.2), hm p.1 p.1.2 p.2⟩, by fun_prop⟩
  exact ⟨W, hw, haw, hiw, L.comp j, fun g x t => hL g (j (x, t)),
    fun a t => (hLF ⟨(a.val, t), Or.inl ⟨a.2, mem_univ _⟩⟩).trans (hA a t),
    fun x t ht => (hLF ⟨(x.val, t), Or.inr ⟨mem_univ _, ht⟩⟩).trans (hB x t ht)⟩

/-- **Corollary 1.2** (Borsuk, pp. 26–27). Each fixed point set for an orbit type
in the complement is an ENR. Finite covering dimension of the corresponding quotient
stratum suffices, with no common dimension bound specified in advance. -/
theorem corollary_1_2
    (f : C(X, Y)) (H : C(A × I, Y)) (h : IsPartialHomotopy hi f H)
    {V : Set X} (ho : IsOpen V) (hs : A ⊆ V) :
    ∃ K : C(X × I, Y), IsExpansion f H G K ∧ ∀ x ∉ V, ∀ t, K (x, t) = f x := by
  exact exists_expansion_of_neighborhood_extension hi f H ha h
    (exists_extension_over_homotopyDomain hG ha hi hfin hl isClosed_singleton) ho hs

end KushkuleyBalanov
