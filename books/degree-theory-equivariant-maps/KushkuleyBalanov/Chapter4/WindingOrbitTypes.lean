module

public import KushkuleyBalanov.Chapter3.Normalizer
public import KushkuleyBalanov.Chapter4.Winding
public import TopComb.EulerCharacteristic.Basic
public import TopComb.LeraySchauder.FixedWinding
public import Mathlib.RingTheory.PrincipalIdealDomain
import TopComb.BurnsideRingLie.MaximalTorusOrbits
import TopComb.LeraySchauder.TorusWinding

/-!
# Chapter 4, §4.2. Winding numbers and several orbit types

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
§4.2.2, Theorem 4.2 and Remark 4.1, pp. 83–84.

A group `G` acts by linear isometries on a Euclidean space `E` of arbitrary dimension, `Ω` is a
bounded open invariant region that contains zero, and `Φ` is an equivariant compact vector field on
the closure of `Ω` without zeros on the boundary. The winding number `γ(Φ)` is
`TopComb.LeraySchauder.windingNumber Φ Ω`, and the winding number of the restriction of `Φ` to the
vectors fixed by `H` is `TopComb.LeraySchauder.fixedWinding G₁ H Φ Ω`.

Theorem 4.2 is proved for compact Lie groups. For finite groups there are separate statements, where
the Euler characteristic of `G / K` is the index of `K`. The space `E` is an inner product space. No
completeness is needed, and no hypothesis on the boundary of `Ω`. The source and the target of `Φ`
are the same representation, so no condition on the dimensions of the fixed spaces is needed.

Remark 4.1 is proved for finite groups, in the form of the formula of Theorem 3.1 and of the
congruence modulo the gcd of the orbit sizes. The two representations `V` and `W` are different, and
there is the condition of Chapter 3 on the dimensions of the fixed spaces.
-/

@[expose] public section

noncomputable section

open Set Module TopComb TopComb.Cech TopComb.LeraySchauder TopComb.OrbitDegree

namespace KushkuleyBalanov

section Gcd

variable {G : Type*} [Group G]

/-- The gcd of the numbers `m K` for the subgroups `K` of the set `S`. The gcd of the empty family
is zero, and a congruence modulo zero is an equality. -/
def subgroupGcd (S : Set (Subgroup G)) (m : Subgroup G → ℤ) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span (m '' S))).natAbs

theorem dvd_subgroupGcd_iff {S : Set (Subgroup G)} {m : Subgroup G → ℤ} {d : ℤ} :
    d ∣ subgroupGcd S m ↔ ∀ K ∈ S, d ∣ m K := by
  rw [subgroupGcd, Int.dvd_natAbs, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_generator, Ideal.span_le,
    image_subset_iff]
  exact forall₂_congr fun K _ => Ideal.mem_span_singleton

theorem subgroupGcd_dvd {S : Set (Subgroup G)} {m : Subgroup G → ℤ} {K : Subgroup G} (hK : K ∈ S) :
    (subgroupGcd S m : ℤ) ∣ m K :=
  dvd_subgroupGcd_iff.1 dvd_rfl K hK

end Gcd

/-- The isotropy groups of the points of the boundary of `Ω`. This set is a union of conjugacy
classes, the orbit types `Or(∂Ω)` (p. 83). -/
def boundaryTypes {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G₁ : G →* (E ≃ₗᵢ[ℝ] E)) (Ω : Set E) : Set (Subgroup G) :=
  {K | ∃ x ∈ frontier Ω, isotropyGroup G₁ x = K}

/-- The subgroup contains a maximal torus of the compact Lie group. For a finite group every
subgroup has this property. -/
def IsOfMaximalRank {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  ∃ T : Subgroup G, TauCeti.Lie.IsMaximalTorus T ∧ T ≤ K

section Finite

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (G₁ : G →* (E ≃ₗᵢ[ℝ] E)) {Ω : Set E} {Φ : E → E}
  (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, G₁ g '' Ω = Ω) (h0 : 0 ∈ Ω)
  (hΦ : IsCompactField Φ (closure Ω)) (hΦe : IsEquivariantOn G₁ G₁ Φ (closure Ω))
  (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0)

include hΩ hb hΩi h0 hΦ hΦe hΦ0

/-- **Theorem 4.2(c)** (pp. 83–84) for finite groups. The winding numbers of `Φ` and of its
restriction to `E^G` are congruent modulo the gcd of the indices `|G / K|`, for the orbit types
`(K) ≠ (G)` of the boundary. -/
theorem theorem_4_2_c_finite [Finite G] :
    windingNumber Φ Ω ≡ fixedWinding G₁ ⊤ Φ Ω
      [ZMOD (subgroupGcd (boundaryTypes G₁ Ω \ {⊤}) fun K => K.index : ℕ)] :=
  (Int.modEq_iff_dvd.2 (dvd_windingNumber_sub_fixedWinding_top hΩ hb h0
    (fun g _ hx => hΩi g ▸ mem_image_of_mem _ hx) hΦ hΦe hΦ0 fun x hx hT =>
      subgroupGcd_dvd (S := boundaryTypes G₁ Ω \ {⊤}) (m := fun K => K.index)
        ⟨⟨x, hx, rfl⟩, hT⟩)).symm

/-- **Theorem 4.2(a)** (p. 83) for finite groups. If `G` fixes no point of the boundary, the winding
number is congruent to one modulo the gcd of the indices `|G / K|`, for the orbit types `(K)` of the
boundary. -/
theorem theorem_4_2_a_finite [Finite G] (hG : ∀ x ∈ frontier Ω, ∃ g, G₁ g x ≠ x) :
    windingNumber Φ Ω ≡ 1 [ZMOD (subgroupGcd (boundaryTypes G₁ Ω) fun K => K.index : ℕ)] := by
  have h1 := theorem_4_2_c_finite G₁ hΩ hb hΩi h0 hΦ hΦe hΦ0
  rwa [fixedWinding_eq_one ⊤ hΩ hb h0 fun x hx h => (hG x hx).elim fun g hg =>
    hg (h g (Subgroup.mem_top g)), sdiff_singleton_eq_self] at h1
  rintro ⟨x, hx, h⟩
  obtain ⟨g, hg⟩ := hG x hx
  exact hg (h.ge (Subgroup.mem_top g))

/-- **Theorem 4.2(d)** (p. 84) for finite groups. The winding numbers of the restrictions of `Φ` to
`E^H` and `E^G` are congruent modulo the gcd of the numbers of points of `G / K` fixed by `H`, for
the orbit types `(K) ≠ (G)` of the boundary. This number is the sum of the numbers `|N(H, K')|` over
representatives `K' ≥ H` of the classes under conjugation by `N(H)` of the conjugates of `K` that
contain `H`. It depends only on the conjugacy class of `K`, and it is zero unless `(K) ≥ (H)`. If
there is one class, it is the number `|N(H, K)|` of the book. The congruence holds for all subgroups
`H`. -/
theorem theorem_4_2_d_finite [Finite G] (H : Subgroup G) :
    fixedWinding G₁ H Φ Ω ≡ fixedWinding G₁ ⊤ Φ Ω
      [ZMOD (subgroupGcd (boundaryTypes G₁ Ω \ {⊤})
        fun K => Nat.card (MulAction.fixedPoints H (G ⧸ K)) : ℕ)] :=
  (Int.modEq_iff_dvd.2 (dvd_fixedWinding_sub H hΩ hb h0
    (fun g _ hx => hΩi g ▸ mem_image_of_mem _ hx) hΦ hΦe hΦ0 fun x hx hT =>
      subgroupGcd_dvd (S := boundaryTypes G₁ Ω \ {⊤})
        (m := fun K => Nat.card (MulAction.fixedPoints H (G ⧸ K)))
        ⟨⟨x, hx, rfl⟩, hT⟩)).symm

/-- **Theorem 4.2(d)** (p. 84) for a subgroup `H` of an arbitrary group such that the Weyl group
`N(H) / H` is finite. The winding numbers of the restrictions of `Φ` to `E^H` and `E^G` are
congruent modulo the gcd of the numbers `|N(H, K)|`, for all isotropy groups `K ≥ H`, `K ≠ G`, of
points of the boundary. All subgroups `K ≥ H` of an orbit type are used, not only one
representative, since the number `|N(H, K)|` can depend on the representative. -/
theorem theorem_4_2_d_weyl (H : Subgroup G) [Finite (WeylGroup H)] :
    fixedWinding G₁ H Φ Ω ≡ fixedWinding G₁ ⊤ Φ Ω
      [ZMOD (subgroupGcd {K ∈ boundaryTypes G₁ Ω | H ≤ K ∧ K ≠ ⊤}
        fun K => Nat.card (normalizerCosets H K) : ℕ)] :=
  (Int.modEq_iff_dvd.2 (dvd_fixedWinding_sub_relIndex hΩ hb h0
    (fun g _ hx => hΩi g ▸ mem_image_of_mem _ hx) hΦ hΦe hΦ0 H
    (Nat.card_pos (α := WeylGroup H)).ne' fun x hx hH hT =>
      subgroupGcd_dvd (S := {K ∈ boundaryTypes G₁ Ω | H ≤ K ∧ K ≠ ⊤})
        (m := fun K => Nat.card (normalizerCosets H K))
        ⟨⟨x, hx, rfl⟩, hH, hT⟩)).symm

end Finite

section CompactLie

variable {G : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (G₁ : G →* (E ≃ₗᵢ[ℝ] E)) {Ω : Set E} {Φ : E → E}

theorem isClosed_isotropyGroup {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G₁ : G →* (E ≃ₗᵢ[ℝ] E)} (hG₁ : ∀ x, Continuous fun g => G₁ g x)
    (x : E) : IsClosed (isotropyGroup G₁ x : Set G) :=
  isClosed_eq (hG₁ x) continuous_const

theorem exists_isMaximalTorus {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ T : Subgroup G, TauCeti.Lie.IsMaximalTorus T := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨T, hT, -⟩ := exists_isMaximalTorusOf_le_of_isTorus hG isClosed_univ
    (K := ⊤) TauCeti.Lie.isTorus_bot bot_le
  exact ⟨T, isMaximalTorusOf_top_iff.1 hT⟩

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hG₁ : ∀ x, Continuous fun g => G₁ g x)
  (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, G₁ g '' Ω = Ω) (h0 : 0 ∈ Ω)
  (hΦ : IsCompactField Φ (closure Ω)) (hΦe : IsEquivariantOn G₁ G₁ Φ (closure Ω))
  (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0)

include hG hG₁ hΩ hb hΩi h0 hΦ hΦe hΦ0

/-- **Theorem 4.2(c)** (pp. 83–84). Let a compact Lie group act continuously by linear isometries.
The winding numbers of `Φ` and of its restriction to `E^G` are congruent modulo the gcd `q'` of the
Euler characteristics `χ(G / K)`, for the orbit types `(K) ≠ (G)` of the boundary such that `K` has
maximal rank. If `E^G` contains no point of the boundary, this is part (a). -/
theorem theorem_4_2_c :
    windingNumber Φ Ω ≡ fixedWinding G₁ ⊤ Φ Ω
      [ZMOD (subgroupGcd {K ∈ boundaryTypes G₁ Ω | IsOfMaximalRank K ∧ K ≠ ⊤}
        fun K => eulerChar (G ⧸ K) ∅ : ℕ)] := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨T, hT⟩ := exists_isMaximalTorus hG
  have hi : ∀ g, ∀ x ∈ Ω, G₁ g x ∈ Ω := fun g x hx => hΩi g ▸ mem_image_of_mem _ hx
  rw [windingNumber_eq_fixedWinding_of_isTorus hΩ hb h0 hi hΦ hΦe hΦ0 hG hG₁ hT.isTorus]
  refine (Int.modEq_iff_dvd.2 (dvd_fixedWinding_sub_relIndex hΩ hb h0 hi hΦ hΦe hΦ0 T
    (relIndex_normalizer_maximalTorus_ne_zero hG hT) fun x hx hTx hx1 => ?_)).symm
  rw [← eulerChar_quotient_eq_relIndex hG hT (isClosed_isotropyGroup hG₁ x) hTx]
  exact subgroupGcd_dvd (m := fun K => eulerChar (G ⧸ K) ∅) ⟨⟨x, hx, rfl⟩, ⟨T, hT, hTx⟩, hx1⟩

/-- The second assertion of **Theorem 4.2(c)** (p. 84). If the winding number of the restriction of
`Φ` to `E^G` is `1` or `-1`, and `q' ≠ 1`, then `γ(Φ) ≠ 0`. -/
theorem theorem_4_2_c_ne_zero (h1 : IsUnit (fixedWinding G₁ ⊤ Φ Ω))
    (hq : subgroupGcd {K ∈ boundaryTypes G₁ Ω | IsOfMaximalRank K ∧ K ≠ ⊤}
      (fun K => eulerChar (G ⧸ K) ∅) ≠ 1) : windingNumber Φ Ω ≠ 0 := fun h => by
  have h2 := (theorem_4_2_c G₁ hG hG₁ hΩ hb hΩi h0 hΦ hΦe hΦ0).dvd
  rw [h, sub_zero] at h2
  exact hq (Int.ofNat_isUnit.1 (isUnit_of_dvd_unit h2 h1) |> Nat.isUnit_iff.1)

/-- **Theorem 4.2(a)** (p. 83). Let a compact Lie group act continuously by linear isometries and
let it fix no point of the boundary of `Ω`. The winding number of `Φ` is congruent to one modulo the
gcd `q` of the Euler characteristics `χ(G / K)`, for the orbit types `(K)` of the boundary such that
`K` has maximal rank. -/
theorem theorem_4_2_a (hfix : ∀ x ∈ frontier Ω, ∃ g, G₁ g x ≠ x) :
    windingNumber Φ Ω ≡ 1 [ZMOD (subgroupGcd {K ∈ boundaryTypes G₁ Ω | IsOfMaximalRank K}
      fun K => eulerChar (G ⧸ K) ∅ : ℕ)] := by
  have h1 := theorem_4_2_c G₁ hG hG₁ hΩ hb hΩi h0 hΦ hΦe hΦ0
  have h2 : {K ∈ boundaryTypes G₁ Ω | IsOfMaximalRank K ∧ K ≠ ⊤} =
      {K ∈ boundaryTypes G₁ Ω | IsOfMaximalRank K} := by
    refine Subset.antisymm (fun K hK => ⟨hK.1, hK.2.1⟩) fun K hK => ⟨hK.1, hK.2, ?_⟩
    rintro rfl
    obtain ⟨⟨x, hx, h⟩, -⟩ := hK
    obtain ⟨g, hg⟩ := hfix x hx
    exact hg (h.ge (Subgroup.mem_top g))
  rwa [h2, fixedWinding_eq_one ⊤ hΩ hb h0 fun x hx h => (hfix x hx).elim fun g hg =>
    hg (h g (Subgroup.mem_top g))] at h1

/-- The second assertion of **Theorem 4.2(a)** (p. 83). If `q ≠ 1` then `γ(Φ) ≠ 0`. This includes
`q = 0`, the case without orbit types of maximal rank. -/
theorem theorem_4_2_a_ne_zero (hfix : ∀ x ∈ frontier Ω, ∃ g, G₁ g x ≠ x)
    (hq : subgroupGcd {K ∈ boundaryTypes G₁ Ω | IsOfMaximalRank K}
      (fun K => eulerChar (G ⧸ K) ∅) ≠ 1) : windingNumber Φ Ω ≠ 0 := fun h => by
  have h2 := (theorem_4_2_a G₁ hG hG₁ hΩ hb hΩi h0 hΦ hΦe hΦ0 hfix).dvd
  rw [h, sub_zero] at h2
  exact hq (Int.ofNat_isUnit.1 (isUnit_of_dvd_one h2) |> Nat.isUnit_iff.1)

/-- **Theorem 4.2(b)** (p. 83). Let a compact Lie group act continuously by linear isometries. If no
isotropy group of a point of the boundary has maximal rank, the winding number of `Φ` is one. For a
finite group the hypothesis says that the boundary is empty. -/
theorem theorem_4_2_b (hrank : ∀ K ∈ boundaryTypes G₁ Ω, ¬ IsOfMaximalRank K) :
    windingNumber Φ Ω = 1 := by
  obtain ⟨T, hT⟩ := exists_isMaximalTorus hG
  rw [windingNumber_eq_fixedWinding_of_isTorus hΩ hb h0
    (fun g x hx => hΩi g ▸ mem_image_of_mem _ hx) hΦ hΦe hΦ0 hG hG₁ hT.isTorus]
  exact fixedWinding_eq_one T hΩ hb h0 fun x hx h => hrank _ ⟨x, hx, rfl⟩ ⟨T, hT, h⟩

/-- **Theorem 4.2(d)** (p. 84). Let a compact Lie group act continuously by linear isometries and
let `H` be the isotropy group of a point of the boundary. Let `H` have maximal rank. The winding
numbers of the restrictions of `Φ` to `E^H` and `E^G` are congruent modulo the gcd `q_H` of the
numbers `|N(H, K)|`, for all isotropy groups `K ≥ H`, `K ≠ G`, of points of the boundary. All
subgroups `K ≥ H` of an orbit type are used, since the number `|N(H, K)|` can depend on the
representative. -/
theorem theorem_4_2_d {H : Subgroup G} (hH : H ∈ boundaryTypes G₁ Ω) (hr : IsOfMaximalRank H) :
    fixedWinding G₁ H Φ Ω ≡ fixedWinding G₁ ⊤ Φ Ω
      [ZMOD (subgroupGcd {K ∈ boundaryTypes G₁ Ω | H ≤ K ∧ K ≠ ⊤}
        fun K => Nat.card (normalizerCosets H K) : ℕ)] := by
  obtain ⟨x, -, rfl⟩ := hH
  obtain ⟨T, hT, hTH⟩ := hr
  have := remark_3_1_maximalRank hG hT (isClosed_isotropyGroup hG₁ x) hTH
  exact theorem_4_2_d_weyl G₁ hΩ hb hΩi h0 hΦ hΦe hΦ0 _

end CompactLie

section Product

/-- The data of **Remark 4.1** (p. 84). The map `A = (f₁, f₂)` from `V × E` to `W × E` is compact on
the closure of `Ω`, it is equivariant, and the map `f (x, y) = (f₁ (x, y), y - f₂ (x, y))` has no
zeros on the boundary. The space `W` has finite dimension, so compactness of `f₁` means that `f₁` is
continuous and bounded. -/
structure IsProductField {G V W E : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (σ : G →* (E ≃ₗᵢ[ℝ] E)) (A : V × E → W × E)
    (Ω : Set (V × E)) : Prop where
  isCompactMapOn : IsCompactMapOn A (closure Ω)
  equivariant : ∀ g, ∀ p ∈ closure Ω, A (τ g p.1, σ g p.2) = (ρ g (A p).1, σ g (A p).2)
  ne_zero : ∀ p ∈ frontier Ω, ((A p).1, p.2 - (A p).2) ≠ 0

/-- **Equivariant homotopy on a pair** (p. 74) for the maps of Remark 4.1. The maps are homotopic on
`N ∩ ∂Ω` through equivariant maps of the same form without zeros. -/
def ProductFieldsHomotopicOn {G V W E : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W))
    (σ : G →* (E ≃ₗᵢ[ℝ] E)) (A B : V × E → W × E) (S : Set (V × E)) : Prop :=
  ∃ Λ : ℝ × (V × E) → W × E, IsCompactMapOn Λ (Icc 0 1 ×ˢ S) ∧
    (∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S,
      Λ (t, τ g p.1, σ g p.2) = (ρ g (Λ (t, p)).1, σ g (Λ (t, p)).2)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, ((Λ (t, p)).1, p.2 - (Λ (t, p)).2) ≠ 0) ∧
    (∀ p ∈ S, Λ (0, p) = A p) ∧ ∀ p ∈ S, Λ (1, p) = B p

variable {G E : Type*} {V W : Type} [Group G] [Finite G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  (τ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (σ : G →* (E ≃ₗᵢ[ℝ] E)) {Ω N : Set (V × E)}
  (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ p ∈ Ω, (τ g p.1, σ g p.2) ∈ Ω)
  (hN : IsClosed N) (hNi : ∀ g, ∀ p ∈ N, (τ g p.1, σ g p.2) ∈ N)
  (hd : ∀ p ∈ Ω, p ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
    finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))

include hΩ hb hΩi hN hNi hd

/-- **Remark 4.1** (p. 84), the formula of Theorem 3.1. Let a finite group act by isometries on the
Euclidean spaces `V`, `W` of finite dimension and `E` of arbitrary dimension. Let `Ω` be a bounded
open invariant subset of `V × E`, let `N` be a closed invariant set, and let `dim V^K ≤ dim W^K` for
the isotropy groups `K` of points of `Ω \ N`. There are equivariant local models for the types `(K)`
of `Ω \ N` for which the dimensions are equal, that depend only on the representations. For two maps
`f`, `f'` as in the remark that are equivariantly homotopic on `N ∩ ∂Ω`, there are integers `b K`
such that for all subgroups `H`, and all isomorphisms `L` of `V^H` with `W^H`, the difference of the
winding numbers of the restrictions to the vectors fixed by `H` is `∑ b K * α (K, H, L)`. The
coefficient `α (K, H, L)` is the sum of the degrees of the translated models over the points of
`G / K` fixed by `H`. The isotropy groups are used instead of representatives of their classes. -/
theorem remark_4_1_formula :
    ∃ D : ∀ K : regionTypes τ ρ σ Ω N, IsotropyModel τ ρ K.1, ∀ A B : V × E → W × E,
      IsProductField τ ρ σ A Ω → IsProductField τ ρ σ B Ω →
      ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω) →
      ∃ b : regionTypes τ ρ σ Ω N → ℤ, ∀ (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H),
        rowWinding σ L A Ω - rowWinding σ L B Ω = ∑ᶠ K, b K * (D K).orbitCoeff L := by
  classical
  have := Fintype.ofFinite (regionTypes τ ρ σ Ω N)
  refine ⟨fun K => (nonempty_isotropyModel_of_mem_regionTypes hΩ hN hd K.2).some,
    fun A B hA hB h => ?_⟩
  obtain ⟨Λ, hΛ, hΛe, hΛ0, hΛA, hΛB⟩ := h
  obtain ⟨b, h⟩ := exists_rowWinding_sub_eq_sum
    (fun K : regionTypes τ ρ σ Ω N =>
      (nonempty_isotropyModel_of_mem_regionTypes hΩ hN hd K.2).some) hΩ hb hΩi hN hNi hd
    (fun p hp hpN he => ⟨⟨_, p, hp, hpN, rfl, he⟩, 1,
      (TopComb.map_conj_one _).symm⟩) hA.1 hB.1 hA.2 hB.2
    hA.3 hB.3 hΛ hΛe hΛ0 hΛA hΛB
  exact ⟨b, fun H L => by rw [h, finsum_eq_sum_of_fintype]⟩

/-- **Remark 4.1** (p. 84), congruence of the winding numbers. Under the assumptions of
`remark_4_1_formula` let `T` be a linear isomorphism of `V` and `W`, not necessarily equivariant.
The winding numbers of the maps `(x, y) ↦ (T⁻¹ (f₁ (x, y)), y - f₂ (x, y))` for the two maps are
congruent modulo the gcd of the indices `|G / K|`, for the isotropy groups `K` of points of `Ω \ N`
with `dim V^K = dim W^K`. This is Corollary 3.12 for these maps. -/
theorem remark_4_1 (T : V ≃L[ℝ] W) {A B : V × E → W × E} (hA : IsProductField τ ρ σ A Ω)
    (hB : IsProductField τ ρ σ B Ω)
    (hAB : ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω)) :
    windingNumber (fun p => (T.symm (A p).1, p.2 - (A p).2)) Ω ≡
      windingNumber (fun p => (T.symm (B p).1, p.2 - (B p).2)) Ω
        [ZMOD (subgroupGcd (regionTypes τ ρ σ Ω N) fun K => K.index : ℕ)] := by
  obtain ⟨Λ, hΛ, hΛe, hΛ0, hΛA, hΛB⟩ := hAB
  exact (Int.modEq_iff_dvd.2 (dvd_windingNumber_prod_sub hΩ hb hΩi hN hNi hd hA.1 hB.1 hA.2 hB.2
    hA.3 hB.3 hΛ hΛe hΛ0 hΛA hΛB T fun K hK => subgroupGcd_dvd (m := fun K => K.index) hK)).symm

/-- **Remark 4.1** (p. 84), the first part of Corollary 3.2 for `p`-groups. Let `G` be a `p`-group,
and let `G` fix no point of `Ω \ N`, or let `dim V^G < dim W^G`. The two winding numbers of
`remark_4_1` are congruent modulo `p`. -/
theorem remark_4_1_of_isPGroup {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hfix : (∀ q ∈ Ω, q ∉ N → ∃ g, (τ g q.1, σ g q.2) ≠ q) ∨
      finrank ℝ (fixedVec τ ⊤) < finrank ℝ (fixedVec ρ ⊤))
    (T : V ≃L[ℝ] W) {A B : V × E → W × E} (hA : IsProductField τ ρ σ A Ω)
    (hB : IsProductField τ ρ σ B Ω)
    (hAB : ProductFieldsHomotopicOn τ ρ σ A B (N ∩ frontier Ω)) :
    windingNumber (fun p => (T.symm (A p).1, p.2 - (A p).2)) Ω ≡
      windingNumber (fun p => (T.symm (B p).1, p.2 - (B p).2)) Ω [ZMOD (p : ℤ)] := by
  refine (remark_4_1 τ ρ σ hΩ hb hΩi hN hNi hd T hA hB hAB).of_dvd
    (dvd_subgroupGcd_iff.2 fun K hK => ?_)
  have hK1 : K ≠ ⊤ := by
    rintro rfl
    obtain ⟨q, hq, hqN, h1, h2⟩ := hK
    rcases hfix with h3 | h3
    · obtain ⟨g, hg⟩ := h3 q hq hqN
      have h4 := h1.ge (Subgroup.mem_top g)
      exact hg (Prod.ext h4.1 h4.2)
    · exact h3.ne h2
  obtain ⟨n, hn⟩ := hG.index K
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hK1 (Subgroup.index_eq_one.1 (by rw [hn, pow_zero]))
  rw [hn]
  exact_mod_cast dvd_pow_self p hn0

end Product

end KushkuleyBalanov
