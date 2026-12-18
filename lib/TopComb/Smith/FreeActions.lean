module

public import TopComb.Smith.Naturality
public import TopComb.Smith.Acyclic
public import TopComb.Smith.Realization
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Free actions on homology spheres

Bredon, *Introduction to Compact Transformation Groups*, Section III.8 (pp. 148–149), for
finite-dimensional regular `G`-complexes `K` (`IsRegularAction K G`, faces of bounded size) and
simplicial homology.

**Freeness.** For a complex with condition (A′), in particular a regular complex, `G` acts
freely on the realization `|K|` iff it acts freely on the vertices (`Smith.free_realization_iff`):
the support of a point fixed by `g` is a face mapped to itself by `g`, hence fixed pointwise. The
results are stated for the vertices, and the main ones also for the realization.

**Main results.**
* `Smith.not_free_of_card_eq_prime_sq` (Theorem III.8.1): a noncyclic group of order `p²`, that
  is `ℤ_p ⊕ ℤ_p` (`Smith.card_zmod_prod`, `Smith.not_isCyclic_zmod_prod`), cannot act freely on a
  finite-dimensional regular complex that is a mod `p` homology `n`-sphere;
  `Smith.not_free_realization_of_card_eq_prime_sq` is the form for the realization.
* `Smith.isCyclic_of_free_of_isIntHomologySphere` (Theorem III.8.2): if a finite group acts
  freely on a finite-dimensional regular complex that is an integral homology `n`-sphere
  (`Smith.IsIntHomologySphere`), then its abelian subgroups are cyclic; `Smith.isCyclic_of_free`
  assumes mod `p` homology spheres for all primes `p` instead, and
  `Smith.isCyclic_of_free_realization_of_isIntHomologySphere` is the form for the realization.
* `Smith.card_le_two_of_free_of_even` and `Smith.card_le_two_of_free_of_isIntHomologySphere`
  (remark on p. 148): for even `n` such a group has order at most `2`.

**Proof of III.8.1.** The book compares the orbit space with a product of lens spaces through
equivariant maps; the proof here uses the Smith sequences of Section III.3 and their naturality
(`TopComb.Smith.Naturality`). Let `A ⊴ G` have order `p`, `b ∉ A` with `bᵖ = 1`, `B = ⟨b⟩` and
`Y = K/A`, on which `B` acts through `G/A` (`Smith.exists_tower_of_card_eq_prime_sq`).
* `H_j(Y; 𝔽_p) = 0` for `j > n` (Theorem III.4.1 with (3.4);
  `Smith.subsingleton_homology_quotient`).
* The orbit map `π : K → Y` is zero on `H_n(K; 𝔽_p)`: it factors through `σ_* : H_n(K) → H^σ_n(K)`
  (`Smith.smithProjection_comp_sigmaChainIso_inv`), and `σ_* = 0` because `A` acts trivially on
  `H_n(K) ≅ 𝔽_p` and `i_* : H^σ_n(K) → H_n(K)` is injective (`Smith.homologyMap_quotient_eq_zero`).
* For `B`, with `ρ_m = σ` for even `m` and `ρ_m = τ` for odd `m`, the connecting maps
  `H^{ρ_{m+1}}_{m+1}(K) → H^{ρ_m}_m(K)` are onto for `m < n`; they commute with `π`, and
  `π_* : H^σ_0(K) → H^σ_0(Y) ≅ H_0(Y/B) ≠ 0` is onto. Hence `π_*` is not zero on
  `H^{ρ_n}_n(K)`, while `i_* : H^{ρ_n}_n(Y) → H_n(Y)` is injective (as `H_{n+1}(Y) = 0`) and
  `i_* π_* = π_* i_* = 0` (`Smith.false_of_free_of_one_le_of_isOrbitOrder`).
* For even `n`, `2 = χ(K) = p χ(K/A) = p² χ((K/A)/(G/A))` (Theorem III.4.3 with empty fixed point
  sets; `Smith.false_of_free_of_even_of_isOrbitOrder`).

The vertex orders are adapted to the tower `G ⊇ A`: the `A`-orbits are ordered compatibly with
the action of `G/A` (`Smith.orbitLinearOrder`), the vertices by their `A`-orbits
(`Smith.liftLinearOrder`); then every element of `G` is increasing on faces
(`Smith.smulStrictMonoOnFaces_of_tower`). The homology of `K` does not depend on the order
(`Smith.isModHomologySphere_of_order`).

**III.8.2.** A finite abelian noncyclic group contains a subgroup `S` with a normal subgroup `A`
of prime order `p`, `|S/A| = p` and `b ∈ S \ A` with `bᵖ = 1`
(`Smith.exists_tower_of_not_isCyclic`), so the argument above applies to `S`. An integral
homology sphere is a mod `p` homology sphere for every `p`, by the coefficient sequence
(`Smith.IsIntHomologySphere.isModHomologySphere`).
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u

section Free

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι]

/-- **Without fixed vertices, `K^G ∪ ∅ = ∅`.** -/
theorem fixedSupSubcomplex_bot_eq_bot {K : AbstractSimplicialComplex ι}
    (h : ∀ v : ι, ∃ g : G, g • v ≠ v) : fixedSupSubcomplex G K ⊥ = ⊥ :=
  eq_bot_iff.mpr fun s hs => by
    rcases hs with ⟨hsK, hfix⟩ | hbot
    · obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hsK).1
      obtain ⟨g, hg⟩ := h v
      exact absurd (hfix v hv g) hg
    · exact hbot

/-- A free action of a nontrivial group has no fixed vertex. -/
theorem exists_smul_ne_of_free (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) {g : G}
    (hg : g ≠ 1) (v : ι) : ∃ g : G, g • v ≠ v :=
  ⟨g, fun h => hg (hfree g v h)⟩

/-- A free action of a nontrivial group has no fixed points. -/
theorem isEmpty_fixedPoints_of_free (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) {g : G}
    (hg : g ≠ 1) : IsEmpty (MulAction.fixedPoints G ι) :=
  ⟨fun v => hg (hfree g v (v.2 g))⟩

/-- A free action restricts to a free action of a subgroup. -/
theorem free_subgroup (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (H : Subgroup G) :
    ∀ (h : H) (v : ι), h • v = v → h = 1 :=
  fun h v hv => Subtype.ext (hfree (h : G) v hv)

/-- **`G/A` acts freely on the `A`-orbits** if `G` acts freely. -/
theorem free_quotient (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (A : Subgroup G)
    [A.Normal] :
    ∀ (q : G ⧸ A) (y : MulAction.orbitRel.Quotient A ι), q • y = y → q = 1 := by
  intro q y
  induction q using QuotientGroup.induction_on with
  | H g =>
  induction y using Quotient.inductionOn' with
  | h v =>
  intro h
  change (g : G ⧸ A) • orbitQuotMk A v = orbitQuotMk A v at h
  rw [quotientGroup_smul_orbitQuotMk] at h
  obtain ⟨a, ha⟩ := (orbitQuotMk_eq_iff A).mp h
  have h1 : (g⁻¹ * (a : G)) • v = v := by
    rw [mul_smul, show (a : G) • v = g • v from ha, inv_smul_smul]
  have h2 : g = a := by
    have := hfree _ v h1
    rw [inv_mul_eq_one] at this
    exact this
  rw [h2]
  exact (QuotientGroup.eq_one_iff _).mpr a.2

end Free

section Spheres

variable {p : ℕ} [Fact p.Prime]

/-- Mod `p` homology spheres do not depend on the vertex order. -/
theorem isModHomologySphere_of_order {κ : Type u} (o₁ o₂ : LinearOrder κ)
    (K : AbstractSimplicialComplex κ) (n : ℕ)
    (h : @IsModHomologySphere p κ o₁ K n) : @IsModHomologySphere p κ o₂ K n := by
  let e := @relChainComplexIsoOfEquiv κ κ o₁ o₂ (ZMod p) _ K ⊥ K ⊥ (Equiv.refl κ)
    (fun s => by simp) (fun s => by simp)
  exact @IsModHomologySphere.of_iso p _ κ κ o₁ o₂ K K e n h

variable {κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex κ}

/-- The finite rank of a homology group of a homology sphere. -/
theorem finrank_of_isModHomologySphere {n : ℕ} (hsph : IsModHomologySphere p K n) (j : ℕ) :
    FiniteDimensional (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) ∧
      Module.finrank (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) =
        (if j = 0 then 1 else 0) + (if j = n then 1 else 0) := by
  have h := hsph j
  have hfd : FiniteDimensional (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) :=
    finiteDimensional_of_rankENat_lt_top (by rw [h]; exact ENat.natCast_lt_top _)
  refine ⟨hfd, ?_⟩
  rw [rankENat_eq_finrank] at h
  exact_mod_cast h

/-- `H_j = 0` above the dimension of a homology sphere. -/
theorem subsingleton_of_isModHomologySphere {n : ℕ} (hsph : IsModHomologySphere p K n) {j : ℕ}
    (hj : n < j) : Subsingleton ((relChainComplex K ⊥ (ZMod p)).homology j) := by
  refine subsingleton_of_rankENat_eq_zero (k := ZMod p) ?_
  rw [hsph j]
  simp [show j ≠ 0 by omega, show j ≠ n by omega]

/-- `∑_{j ≥ m} rk H_j = 0` above the dimension of a homology sphere. -/
theorem tsum_rank_eq_zero_of_isModHomologySphere {n : ℕ} (hsph : IsModHomologySphere p K n)
    {m : ℕ} (hm : n < m) :
    ∑' j : Set.Ici m, rankENat (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) = 0 := by
  refine (tsum_congr fun j : Set.Ici m => ?_).trans tsum_zero
  have := subsingleton_of_isModHomologySphere hsph (lt_of_lt_of_le hm j.2)
  exact rankENat_eq_zero

/-- The total rank of a homology sphere is finite. -/
theorem tsum_rank_lt_top_of_isModHomologySphere {n : ℕ} (hsph : IsModHomologySphere p K n) :
    ∑' j, rankENat (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) < ⊤ := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => by
    have := subsingleton_of_isModHomologySphere hsph (j := j) (by simpa using hj)
    exact rankENat_eq_zero]
  exact ENat.sum_lt_top.mpr fun j _ => by rw [hsph j]; exact ENat.natCast_lt_top _

/-- **The Euler characteristic of a mod `p` homology `n`-sphere is `1 + (−1)ⁿ`.** -/
theorem homologyEulerChar_of_isModHomologySphere {n : ℕ} (hsph : IsModHomologySphere p K n) :
    homologyEulerChar (relChainComplex K ⊥ (ZMod p)) = 1 + (-1) ^ n := by
  rw [homologyEulerChar_eq_sum _ (n + 1) fun j hj =>
    subsingleton_of_isModHomologySphere hsph (by omega)]
  rw [Finset.sum_congr rfl fun j _ => by rw [(finrank_of_isModHomologySphere hsph j).2]]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  simp

/-- A complex without vertices has Euler characteristic `0`. -/
theorem homologyEulerChar_of_isEmpty {κ' : Type u} [LinearOrder κ'] [IsEmpty κ']
    (K' : AbstractSimplicialComplex κ') (L' : PreAbstractSimplicialComplex κ') :
    homologyEulerChar (relChainComplex K' L' (ZMod p)) = 0 := by
  rw [homologyEulerChar_eq_sum _ 0 fun j _ => subsingleton_homology_of_isEmpty K' L' j]
  rfl

end Spheres

section Generators

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- A group of prime order is generated by one element. -/
theorem exists_generator_of_card_eq_prime (hG : Nat.card G = p) :
    ∃ g : G, ∀ h : G, h ∈ Subgroup.zpowers g := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  exact (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator

/-- A generator of a group of prime order is not `1`. -/
theorem ne_one_of_generator (hG : Nat.card G = p) {g : G}
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) : g ≠ 1 := by
  rintro rfl
  have hsub : Subsingleton G := ⟨fun a b => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
    simp⟩
  have : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩
  exact (Fact.out : p.Prime).one_lt.ne' (hG ▸ this)

/-- In a group of prime order every element `≠ 1` is a generator. -/
theorem mem_zpowers_of_card_eq_prime (hG : Nat.card G = p) {g : G} (hg : g ≠ 1) (h : G) :
    h ∈ Subgroup.zpowers g := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  rcases Subgroup.eq_bot_or_eq_top_of_prime_card (Subgroup.zpowers g) with hb | ht
  · exact absurd ((Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers g))) hg
  · rw [ht]; exact Subgroup.mem_top h

/-- `b` generates the cyclic subgroup `⟨b⟩`. -/
theorem mem_zpowers_self_zpowers (b : G) (h : Subgroup.zpowers b) :
    h ∈ Subgroup.zpowers (⟨b, Subgroup.mem_zpowers b⟩ : Subgroup.zpowers b) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp [hk])⟩

end Generators

section EulerFree

variable {ι : Type u} [LinearOrder ι] {G : Type*} [Group G] [MulAction G ι]
  {K : AbstractSimplicialComplex ι} [IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]

/-- **Floyd's Euler formula for a free action of prime order** (Theorem III.4.3 with
`K^G = ∅`): `χ(K) = p χ(K/G)`, and `H(K/G; 𝔽_p)` has finite total rank. -/
theorem homologyEulerChar_eq_mul_of_free (hG : Nat.card G = p)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hfin : ∑' j, rankENat (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology j) < ⊤) :
    ∑' j, rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology j) < ⊤ ∧
      homologyEulerChar (relChainComplex K ⊥ (ZMod p)) =
        (p : ℤ) * homologyEulerChar (relChainComplex (K.quotient G) ⊥ (ZMod p)) := by
  obtain ⟨g, hg⟩ := exists_generator_of_card_eq_prime hG
  have hS : SmithHypotheses K p g := SmithHypotheses.of_isRegularAction hG hg
  have hg1 := ne_one_of_generator hG hg
  have he := isEmpty_fixedPoints_of_free hfree hg1
  obtain ⟨-, h2, h3⟩ := floyd_euler (L := ⊥) hS bot_le hK hfin
  rw [homologyEulerChar_of_isEmpty (fixedComplex G K) (preFixedComplex G ⊥), mul_zero, add_zero,
    preQuotient_bot] at h3
  rw [preQuotient_bot] at h2
  exact ⟨h2, h3⟩

end EulerFree


section SigmaProjection

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]
  {g : G}

/-- **The map `C(K, L) → C(K*, K^G ∪ L*)` factors through `σ C(K, L)`**: it is the projection
`C(K, L) → σ C(K, L)` followed by the inverse of the isomorphism (3.4) of Bredon, p. 124. -/
theorem smithProjection_comp_sigmaChainIso_inv (hLK : L ≤ K.toPreAbstractSimplicialComplex)
    (hS : SmithHypotheses K p g) :
    smithProjection (K := K) (L := L) (p := p) g (p - 1) ≫ (sigmaChainIso hLK hS).inv =
      quotientFixedChainComplexMap (G := G) (ZMod p) := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  exact sigmaChainEquiv_symm_sigma hLK hS x

end SigmaProjection

section Tower

variable {ι : Type u} [LinearOrder ι] {G : Type*} [Group G] [MulAction G ι]
  {K : AbstractSimplicialComplex ι} [IsRegularAction K G] (A : Subgroup G) [A.Normal]
  [LinearOrder (MulAction.orbitRel.Quotient A ι)] [IsOrbitOrder A ι]
  [LinearOrder (MulAction.orbitRel.Quotient (G ⧸ A) (MulAction.orbitRel.Quotient A ι))]
  [IsOrbitOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)] {p : ℕ} [Fact p.Prime]

/-- **A group of order `p²` with a normal subgroup `A` of order `p` and `|G/A| = p` cannot act
freely on a mod `p` homology sphere of even dimension** (for vertex orders adapted to `G ⊇ A`), by
Euler characteristics:
`χ(K) = 2` and `χ(K) = p χ(K/A) = p² χ((K/A)/(G/A))`. -/
theorem false_of_free_of_even_of_isOrbitOrder (hA : Nat.card A = p)
    (hGA : Nat.card (G ⧸ A) = p)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hsph : IsModHomologySphere p K n) (hn : Even n) : False := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨N, hN⟩ := hK
  obtain ⟨h1, h2⟩ := homologyEulerChar_eq_mul_of_free (G := A) hA (free_subgroup hfree A)
    ⟨N, hN⟩ (tsum_rank_lt_top_of_isModHomologySphere hsph)
  obtain ⟨-, h3⟩ := homologyEulerChar_eq_mul_of_free (K := K.quotient A) (G := G ⧸ A) hGA
    (free_quotient hfree A) ⟨N, card_le_of_mem_quotient hN⟩ h1
  rw [homologyEulerChar_of_isModHomologySphere hsph, hn.neg_one_pow, h3] at h2
  have hp : (2 : ℤ) ≤ p := by exact_mod_cast hp2
  set c := homologyEulerChar (relChainComplex ((K.quotient A).quotient (G ⧸ A)) ⊥ (ZMod p))
  have hpp : (4 : ℤ) ≤ p * p := by nlinarith
  have h4 : (2 : ℤ) = (p * p) * c := by rw [mul_assoc, ← h2]; norm_num
  rcases le_or_gt c 0 with hc | hc
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ p * p) hc
    omega
  · have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ p * p) (by omega : (1 : ℤ) ≤ c)
    omega

omit [IsOrbitOrder A ι] [IsOrbitOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)]
  [LinearOrder ι] [IsRegularAction K G] [A.Normal]
  [LinearOrder (MulAction.orbitRel.Quotient (G ⧸ A) (MulAction.orbitRel.Quotient A ι))] in
/-- The orbit map `K → K/A` sends `∅` to `∅`. -/
theorem quotientProj_mapsTo_bot :
    ∀ ⦃s : Finset ι⦄, s ∈ (⊥ : PreAbstractSimplicialComplex ι) →
      s.image (K.quotientProjSimplicialMap A) ∈
        (⊥ : PreAbstractSimplicialComplex (MulAction.orbitRel.Quotient A ι)) :=
  fun _ hs => hs.elim

include A in
/-- **Every element of `G` is increasing on the faces of `K`** for vertex orders adapted to the
tower `G ⊇ A`: `v ↦ vA` is increasing on faces, and `G/A` is increasing on the faces of `K/A`. -/
theorem smulStrictMonoOnFaces_of_tower : SmulStrictMonoOnFaces K G := by
  intro g s hs v hv w hw hvw
  have hA' : ConditionA' K A := IsRegularAction.conditionA'
  have h1 : orbitQuotMk A v < orbitQuotMk A w := strictMonoOn_mk hA' hs hv hw hvw
  have hY : s.image (orbitQuotMk A) ∈ K.quotient A := mem_quotient_iff_image.mpr ⟨s, hs, rfl⟩
  have hmY : SmulStrictMonoOnFaces (K.quotient A) (G ⧸ A) :=
    smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA'
  have h2 := hmY (g : G ⧸ A) hY (Finset.mem_image_of_mem _ hv) (Finset.mem_image_of_mem _ hw) h1
  change orbitQuotMk A (g • v) < orbitQuotMk A (g • w) at h2
  by_contra h
  exact absurd (IsOrbitOrder.monotone_mk (G := A) (not_lt.mp h)) (not_le.mpr h2)

omit [A.Normal] [IsOrbitOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)]
  [LinearOrder (MulAction.orbitRel.Quotient (G ⧸ A) (MulAction.orbitRel.Quotient A ι))] in
/-- **`H_j(K/A; 𝔽_p) = 0` above `n`** for a free action of `A` of order `p` on a mod `p`
homology `n`-sphere (Theorem III.4.1 with (3.4)). -/
theorem subsingleton_homology_quotient (hA : Nat.card A = p)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hsph : IsModHomologySphere p K n) {j : ℕ} (hj : n < j) :
    Subsingleton ((relChainComplex (K.quotient A) ⊥ (ZMod p)).homology j) := by
  obtain ⟨a, ha⟩ := exists_generator_of_card_eq_prime hA
  have hSA : SmithHypotheses K p a := SmithHypotheses.of_isRegularAction hA ha
  have hbot : fixedSupSubcomplex A K ⊥ = ⊥ := fixedSupSubcomplex_bot_eq_bot
    (exists_smul_ne_of_free (free_subgroup hfree A) (ne_one_of_generator hA ha))
  have h := (rank_quotientSupHomology_le (L := ⊥) hSA bot_le hK (n := n + 1) (j := j) hj).trans
    (tsum_rank_eq_zero_of_isModHomologySphere hsph (m := n + 1) (by omega)).le
  rw [hbot, preQuotient_bot] at h
  exact subsingleton_of_rankENat_eq_zero (k := ZMod p) (le_antisymm h (by simp))

omit [A.Normal] [IsOrbitOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)]
  [LinearOrder (MulAction.orbitRel.Quotient (G ⧸ A) (MulAction.orbitRel.Quotient A ι))] in
/-- **The orbit map `K → K/A` is zero on `H_n(K; 𝔽_p)`** for a free action of `A` of order `p`
on a mod `p` homology `n`-sphere, `n ≥ 1`: it factors through `σ_* : H_n(K) → H^σ_n(K)` (3.4),
and `σ_* = 0` since `A` acts trivially on `H_n(K) ≅ 𝔽_p` and `i_* : H^σ_n(K) → H_n(K)` is
injective (`H^τ_{n+1}(K) = 0` by Theorem III.4.1). -/
theorem homologyMap_quotient_eq_zero (hA : Nat.card A = p)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hn : 1 ≤ n) (hsph : IsModHomologySphere p K n) (x : relHomology K ⊥ p n) :
    (homologyMap (relChainComplexMap (ZMod p) (K.quotientProjSimplicialMap A)
      (quotientProj_mapsTo_bot (K := K) A)) n).hom x = 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨a, ha⟩ := exists_generator_of_card_eq_prime hA
  have hSA : SmithHypotheses K p a := SmithHypotheses.of_isRegularAction hA ha
  have hbot : fixedSupSubcomplex A K ⊥ = ⊥ := fixedSupSubcomplex_bot_eq_bot
    (exists_smul_ne_of_free (free_subgroup hfree A) (ne_one_of_generator hA ha))
  have hsub : Subsingleton (smithHomology K ⊥ p a 1 (n + 1)) := by
    have h := (rank_smithHomology_le (L := ⊥) hSA hK le_rfl (by omega) (n + 1)).trans
      (tsum_rank_eq_zero_of_isModHomologySphere hsph (m := n + 1) (by omega)).le
    exact subsingleton_of_rankENat_eq_zero (k := ZMod p) (le_antisymm h (by simp))
  have hinj := injective_homologyMap_smithInclusion (L := ⊥) hSA (i := 1) le_rfl (by omega) n
    hsub
  have hrank : rankENat (ZMod p) (relHomology K ⊥ p n) = 1 := by
    rw [hsph n]
    simp [show n ≠ 0 by omega]
  have htriv := homologyMap_relChainComplexSmul_eq_id (K := K) (L := ⊥) (g := a)
    (by rw [← hA]; exact pow_card_eq_one') hrank
  have hproj := homologyMap_smithProjection_eq_zero_of_injective (i := p - 1) (by omega) n
    htriv hinj x
  have key : ∀ (M : PreAbstractSimplicialComplex (MulAction.orbitRel.Quotient A ι))
      (hM : ∀ ⦃s : Finset ι⦄, s ∈ (⊥ : PreAbstractSimplicialComplex ι) →
        s.image (K.quotientProjSimplicialMap A) ∈ M),
      M = preQuotient A (fixedSupSubcomplex A K ⊥) →
      (homologyMap (relChainComplexMap (ZMod p) (K.quotientProjSimplicialMap A) hM) n).hom x =
        0 := by
    intro M hM hMeq
    subst hMeq
    have E := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (homologyMap · n)
      (smithProjection_comp_sigmaChainIso_inv (L := ⊥) bot_le hSA))) x
    change (homologyMap (quotientFixedChainComplexMap (G := A) (ZMod p)) n).hom x = 0
    rw [← E]
    simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hproj, map_zero]
  exact key ⊥ _ (by rw [hbot, preQuotient_bot])

/-- **A group of order `p²` with a normal subgroup `A` of order `p` and `|G/A| = p` cannot act
freely on a mod `p` homology `n`-sphere, `n ≥ 1`** (for vertex orders adapted to `G ⊇ A`).

Let `b ∉ A` have order `p`, `B = ⟨b⟩` and `Y = K/A`, on which `B` acts through `G/A`. With
`ρ_m = σ` for even `m` and `ρ_m = τ` for odd `m`:
* the connecting maps `H^{ρ_{m+1}}_{m+1}(K) → H^{ρ_m}_m(K)` of the Smith sequences of `B` are
  onto for `m < n`, since `H_m(K) = 0` for `0 < m < n` and `i_* = 0` on `H^{ρ_0}_0(K)`;
* they commute with the orbit map `π : K → Y` (`Smith.smithConnecting_naturality`), and
  `π_* : H^σ_0(K) → H^σ_0(Y)` is onto with `H^σ_0(Y) ≅ H_0(Y/B) ≠ 0`, so that
  `π_* : H^{ρ_n}_n(K) → H^{ρ_n}_n(Y)` is not zero;
* `i_* : H^{ρ_n}_n(Y) → H_n(Y)` is injective since `H_{n+1}(Y) = 0`, while
  `i_* π_* = π_* i_* = 0` (`Smith.homologyMap_quotient_eq_zero`). -/
theorem false_of_free_of_one_le_of_isOrbitOrder (hA : Nat.card A = p)
    (hGA : Nat.card (G ⧸ A) = p) {b : G}
    (hbA : b ∉ A) (hbp : b ^ p = 1) (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hn : 1 ≤ n) (hsph : IsModHomologySphere p K n) :
    False := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨N, hN⟩ := hK
  have hb1 : b ≠ 1 := fun h => hbA (h ▸ A.one_mem)
  -- the subgroup `B = ⟨b⟩`, acting on `K` and, through `G/A`, on `Y = K/A`
  let B := Subgroup.zpowers b
  let b' : ↥B := ⟨b, Subgroup.mem_zpowers b⟩
  have hBcard : Nat.card ↥B = p := by rw [Nat.card_zpowers, orderOf_eq_prime hbp hb1]
  let φ : ↥B →* G ⧸ A := (QuotientGroup.mk' A).comp B.subtype
  have hφb : φ b' ≠ 1 := fun h => hbA ((QuotientGroup.eq_one_iff b).mp h)
  have hSB : SmithHypotheses K p b' :=
    ⟨hBcard, mem_zpowers_self_zpowers b, IsRegularAction.conditionA',
      (smulStrictMonoOnFaces_of_tower A).subgroup B⟩
  have hSY : SmithHypotheses (K.quotient A) p (φ b') :=
    SmithHypotheses.of_isRegularAction hGA (mem_zpowers_of_card_eq_prime hGA hφb)
  let f := K.quotientProjSimplicialMap A
  have hf := quotientProj_mapsTo_bot (K := K) A
  have hfe : ∀ (h : ↥B) (v : ι), f (h • v) = φ h • f v := fun _ _ => rfl
  have hfix : ∀ v : ι, v ∈ MulAction.fixedPoints (↥B) ι →
      f v ∈ MulAction.fixedPoints (G ⧸ A) (MulAction.orbitRel.Quotient A ι) :=
    fun v hv => absurd (congrArg Subtype.val (free_subgroup hfree B b' v (hv b'))) hb1
  -- `K` has a vertex
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := subsingleton_homology_of_isEmpty K (⊥ : PreAbstractSimplicialComplex ι)
      (k := ZMod p) 0
    have h0 := hsph 0
    rw [rankENat_eq_zero] at h0
    simp [show (0 : ℕ) ≠ n by omega] at h0
  obtain ⟨v⟩ := hι
  -- `H^σ_0(Y) ≅ H_0(Y/B) ≠ 0`
  have hbotY : fixedSupSubcomplex (G ⧸ A) (K.quotient A) ⊥ = ⊥ :=
    fixedSupSubcomplex_bot_eq_bot (exists_smul_ne_of_free (free_quotient hfree A) hφb)
  have hnt : Nontrivial (smithHomology (K.quotient A) ⊥ p (φ b') (p - 1) 0) := by
    have h1 := one_le_rankENat_homology_zero (k := ZMod p) ((K.quotient A).quotient (G ⧸ A))
      (orbitQuotMk (G ⧸ A) (orbitQuotMk A v))
    have h2 := rankENat_congr (smithHomologySigmaIso (L := ⊥) bot_le hSY 0).toLinearEquiv
    rw [hbotY, preQuotient_bot] at h2
    by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    rw [← h2, rankENat_eq_zero] at h1
    exact absurd h1 (by norm_num)
  -- `π` is onto in degree `0`
  have hsurj0 : Function.Surjective (RelChain.map (ZMod p) f hf 0) := by
    have key : ∀ (M : PreAbstractSimplicialComplex (MulAction.orbitRel.Quotient A ι))
        (hM : ∀ ⦃s : Finset ι⦄, s ∈ (⊥ : PreAbstractSimplicialComplex ι) → s.image f ∈ M),
        M = preQuotient A ⊥ → Function.Surjective (RelChain.map (ZMod p) f hM 0) := by
      intro M hM hMeq
      subst hMeq
      exact quotientChainMap_surjective (G := A) (L := ⊥) bot_le (ZMod p) 0
    exact key ⊥ hf preQuotient_bot.symm
  have hsurjσ :
      Function.Surjective (homologyMap (smithChainMap (p := p) hf hfe b' (p - 1)) 0).hom := by
    refine surjective_homologyMap_zero _ fun z => ?_
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp z.2
    obtain ⟨c, rfl⟩ := hsurj0 y
    refine ⟨⟨(tauChain p b' 0 ^ (p - 1)) c, c, rfl⟩, Subtype.ext ?_⟩
    rw [smithChainMap_f_apply]
    exact (map_tauChain_pow hf hfe b' 0 (p - 1) c).trans hy
  -- `B` acts trivially on `H_0(K)`
  have hb'p : b' ^ p = 1 := Subtype.ext (by simp [b', hbp])
  have htriv0 : homologyMap (relChainComplexSmul (K := K) (L := ⊥) (ZMod p) b') 0 = 𝟙 _ :=
    homologyMap_relChainComplexSmul_eq_id hb'p (by
      rw [hsph 0]
      simp [show (0 : ℕ) ≠ n by omega])
  -- the chain of connecting maps
  have claim : ∀ m, m ≤ n → ∀ i, i = (if Even m then p - 1 else 1) →
      ∃ x : smithHomology K ⊥ p b' i m,
        (homologyMap (smithChainMap (p := p) hf hfe b' i) m).hom x ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _ i hi
      simp only [Even.zero, ↓reduceIte] at hi
      subst hi
      obtain ⟨z, hz⟩ := exists_ne (0 : smithHomology (K.quotient A) ⊥ p (φ b') (p - 1) 0)
      obtain ⟨x, rfl⟩ := hsurjσ z
      exact ⟨x, hz⟩
    | succ m ih =>
      intro hm i hi
      have hi1 : 1 ≤ i := by split_ifs at hi <;> omega
      have hip : i ≤ p - 1 := by split_ifs at hi <;> omega
      have hpi : p - i = if Even m then p - 1 else 1 := by
        rcases Nat.even_or_odd m with h | h
        · have h' : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr h.add_one
          simp only [h, h', ↓reduceIte] at hi ⊢
          omega
        · have h' : Even (m + 1) := h.add_one
          have h'' : ¬ Even m := Nat.not_even_iff_odd.mpr h
          simp only [h', h'', ↓reduceIte] at hi ⊢
          omega
      obtain ⟨x', hx'⟩ := ih (by omega) (p - i) hpi
      have h0 : ∀ y : smithHomology K ⊥ p b' (p - i) m,
          (homologyMap (smithInclusion (K := K) (L := ⊥) (p := p) b' (p - i)) m).hom y = 0 := by
        intro y
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact homologyMap_smithInclusion_eq_zero_of_surjective (by omega) 0 htriv0
            (surjective_homologyMap_smithProjection_zero _) y
        · have : Subsingleton (relHomology K ⊥ p m) :=
            subsingleton_of_rankENat_eq_zero (k := ZMod p) (by
              rw [hsph m]
              simp [show m ≠ 0 by omega, show m ≠ n by omega])
          exact Subsingleton.elim _ _
      obtain ⟨x, hx⟩ := surjective_fst_smithConnecting hSB hi1 hip m h0 x'
      subst hx
      refine ⟨x, fun hzero => hx' ?_⟩
      have E := smithConnecting_naturality hf hfe hfix hSB hSY hi1 hip m x
      rw [hzero, map_zero] at E
      have E1 := congrArg Prod.fst E
      rw [Prod.fst_zero] at E1
      exact E1.symm
  obtain ⟨e, he⟩ : ∃ e, e = if Even n then p - 1 else 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := claim n le_rfl e he
  have he1 : 1 ≤ e := by rw [he]; split_ifs <;> omega
  have hep : e ≤ p - 1 := by rw [he]; split_ifs <;> omega
  -- `i_* : H^{ρ_n}_n(Y) → H_n(Y)` is injective
  have hY : ∃ N, ∀ s ∈ K.quotient A, s.card ≤ N := ⟨N, card_le_of_mem_quotient hN⟩
  have hsubY : Subsingleton (smithHomology (K.quotient A) ⊥ p (φ b') (p - e) (n + 1)) := by
    have h := rank_smithHomology_le (L := ⊥) hSY hY (i := p - e) (by omega) (by omega) (n + 1)
    have h0 : ∑' j : Set.Ici (n + 1),
        rankENat (ZMod p) (relHomology (K.quotient A) ⊥ p j) = 0 :=
      (tsum_congr fun j : Set.Ici (n + 1) => by
        have := subsingleton_homology_quotient A hA hfree ⟨N, hN⟩ hsph (j := j)
          (by have := Set.mem_Ici.mp j.2; omega)
        exact rankENat_eq_zero).trans tsum_zero
    exact subsingleton_of_rankENat_eq_zero (k := ZMod p) (le_antisymm (h.trans h0.le) (by simp))
  have hinj : ∀ j, j = p - (p - e) → Function.Injective
      (homologyMap (smithInclusion (K := K.quotient A) (L := ⊥) (p := p) (φ b') j) n).hom := by
    intro j hj
    subst hj
    exact injective_homologyMap_smithInclusion hSY (i := p - e) (by omega) (by omega) n hsubY
  have hnat := homologyMap_smithInclusion_naturality hf hfe b' e n x
  rw [homologyMap_quotient_eq_zero A hA hfree ⟨N, hN⟩ hn hsph] at hnat
  exact hx (hinj e (by omega) (hnat.symm.trans (map_zero _).symm))

end Tower

section Orders

variable {ι : Type u} [LinearOrder ι] {G : Type*} [Group G] [MulAction G ι]
  {K : AbstractSimplicialComplex ι} [IsRegularAction K G] (A : Subgroup G) [A.Normal]
  {p : ℕ} [Fact p.Prime]

/-- **A group with a normal subgroup `A` of order `p` and `|G/A| = p` cannot act freely on a
finite-dimensional regular complex that is a mod `p` homology sphere of even dimension**, for any
vertex order (`Smith.false_of_free_of_even_of_isOrbitOrder`). -/
theorem false_of_free_of_even (hA : Nat.card A = p) (hGA : Nat.card (G ⧸ A) = p)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hsph : IsModHomologySphere p K n) (hn : Even n) : False := by
  have hsph' : ∀ o : LinearOrder ι, @IsModHomologySphere p ι o K n :=
    fun o => isModHomologySphere_of_order _ o K n hsph
  let _ := orbitQuotientLinearOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)
  let _ := orbitLinearOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)
  have := isOrbitOrder_orbitLinearOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)
  let oι := liftLinearOrder (orbitQuotMk A : ι → MulAction.orbitRel.Quotient A ι)
  have : IsOrbitOrder A ι := ⟨monotone_liftLinearOrder _⟩
  exact false_of_free_of_even_of_isOrbitOrder A hA hGA hfree hK (hsph' oι) hn

/-- **A group with a normal subgroup `A` of order `p`, `|G/A| = p` and an element `b ∉ A` with
`bᵖ = 1` cannot act freely on a finite-dimensional regular complex that is a mod `p` homology
`n`-sphere, `n ≥ 1`**, for any vertex order (`Smith.false_of_free_of_one_le_of_isOrbitOrder`). -/
theorem false_of_free_of_one_le (hA : Nat.card A = p) (hGA : Nat.card (G ⧸ A) = p) {b : G}
    (hbA : b ∉ A) (hbp : b ^ p = 1) (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hn : 1 ≤ n) (hsph : IsModHomologySphere p K n) :
    False := by
  have hsph' : ∀ o : LinearOrder ι, @IsModHomologySphere p ι o K n :=
    fun o => isModHomologySphere_of_order _ o K n hsph
  let _ := orbitQuotientLinearOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)
  let _ := orbitLinearOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)
  have := isOrbitOrder_orbitLinearOrder (G ⧸ A) (MulAction.orbitRel.Quotient A ι)
  let oι := liftLinearOrder (orbitQuotMk A : ι → MulAction.orbitRel.Quotient A ι)
  have : IsOrbitOrder A ι := ⟨monotone_liftLinearOrder _⟩
  exact false_of_free_of_one_le_of_isOrbitOrder A hA hGA hbA hbp hfree hK hn (hsph' oι)

end Orders

section Realization

variable {V : Type*} {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

/-- **Under (A′) an element fixing a point of `|K|` fixes a vertex**: the support of the point is
a face mapped to itself, hence fixed pointwise. -/
theorem exists_smul_eq_of_smul_realization_eq (hA : ConditionA' K G) {g : G}
    {x : K.Realization} (hx : (letI := realizationMulAction K G; g • x) = x) :
    ∃ v : V, g • v = v := by
  classical
  let _ := realizationMulAction K G
  have hsupp : x.1.support.map ⟨(g • ·), MulAction.injective g⟩ = x.1.support := by
    have := congrArg (fun z : K.Realization => z.1.support) hx
    simp only [smul_realization_val, Finsupp.support_mapDomain_of_nonneg
      (fun i => Realization.nonneg K x i)] at this
    rw [Finset.map_eq_image]; exact this
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
  exact ⟨v, hA.smul_eq_of_map_eq (support_mem K x) hsupp v hv⟩

/-- **For a complex with (A′) (e.g. a regular complex), `G` acts freely on `|K|` iff it acts
freely on the vertices.** -/
theorem free_realization_iff (hA : ConditionA' K G) :
    (letI := realizationMulAction K G; ∀ (g : G) (x : K.Realization), g • x = x → g = 1) ↔
      ∀ (g : G) (v : V), g • v = v → g = 1 := by
  let _ := realizationMulAction K G
  constructor
  · intro h g v hv
    refine h g (vertex K v) (Subtype.ext ?_)
    rw [smul_realization_val, vertex_val, Finsupp.mapDomain_single, hv]
  · intro h g x hx
    obtain ⟨v, hv⟩ := exists_smul_eq_of_smul_realization_eq hA hx
    exact h g v hv

end Realization

section PrimeSquare

variable {p : ℕ} [Fact p.Prime]

/-- **A noncyclic group of order `p²`** has a normal subgroup `A` of order `p` with `|G/A| = p`
and an element `b ∉ A` with `bᵖ = 1`. -/
theorem exists_tower_of_card_eq_prime_sq {G : Type*} [Group G] (hG : Nat.card G = p ^ 2)
    (hcyc : ¬ IsCyclic G) :
    ∃ A : Subgroup G, A.Normal ∧ Nat.card A = p ∧ Nat.card (G ⧸ A) = p ∧
      ∃ b : G, b ∉ A ∧ b ^ p = 1 := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have hpG : IsPGroup p G := IsPGroup.of_card hG
  have : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; nlinarith)
  obtain ⟨A, hAn, hA⟩ := exists_normal_subgroup_card_eq_prime hpG
  have hGA : Nat.card (G ⧸ A) = p := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hA, hG, sq] at h
    exact (Nat.eq_of_mul_eq_mul_right hp.pos h).symm
  obtain ⟨b, hbA⟩ : ∃ b : G, b ∉ A := by
    by_contra h
    push Not at h
    have hAt : A = ⊤ := eq_top_iff.mpr fun b _ => h b
    rw [hAt, Subgroup.card_top, hG] at hA
    nlinarith
  refine ⟨A, hAn, hA, hGA, b, hbA, ?_⟩
  have hdvd : orderOf b ∣ p ^ 2 := hG ▸ orderOf_dvd_natCard b
  obtain ⟨k, hk, hkb⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk2 : k ≠ 2 := fun h2 => hcyc (isCyclic_of_orderOf_eq_card b (by rw [hkb, h2, hG]))
  refine orderOf_dvd_iff_pow_eq_one.mp ?_
  rw [hkb]
  interval_cases k
  · simp
  · simp
  · exact absurd rfl hk2

/-- **Theorem III.8.1 for regular complexes** (Bredon, p. 148): a noncyclic group of order `p²`
(that is, `ℤ_p ⊕ ℤ_p`) cannot act freely on the vertices of a finite-dimensional regular complex
that is a mod `p` homology `n`-sphere. -/
theorem not_free_of_card_eq_prime_sq {G : Type*} [Group G] (hG : Nat.card G = p ^ 2)
    (hcyc : ¬ IsCyclic G) {ι : Type u} [LinearOrder ι] [MulAction G ι]
    (K : AbstractSimplicialComplex ι) [IsRegularAction K G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {n : ℕ} (hsph : IsModHomologySphere p K n) :
    ¬ ∀ (g : G) (v : ι), g • v = v → g = 1 := by
  intro hfree
  obtain ⟨A, hAn, hA, hGA, b, hbA, hbp⟩ := exists_tower_of_card_eq_prime_sq hG hcyc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact false_of_free_of_even A hA hGA hfree hK hsph ⟨0, rfl⟩
  · exact false_of_free_of_one_le A hA hGA hbA hbp hfree hK hn hsph

/-- **Theorem III.8.1 for regular complexes, on the realization** (Bredon, p. 148): a noncyclic
group of order `p²` cannot act freely on the realization `|K|` of a finite-dimensional regular
complex that is a mod `p` homology `n`-sphere. -/
theorem not_free_realization_of_card_eq_prime_sq {G : Type*} [Group G] (hG : Nat.card G = p ^ 2)
    (hcyc : ¬ IsCyclic G) {ι : Type u} [LinearOrder ι] [MulAction G ι]
    (K : AbstractSimplicialComplex ι) [IsRegularAction K G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {n : ℕ} (hsph : IsModHomologySphere p K n) :
    ¬ (letI := realizationMulAction K G; ∀ (g : G) (x : K.Realization), g • x = x → g = 1) :=
  fun h => not_free_of_card_eq_prime_sq hG hcyc K hK hsph
    ((free_realization_iff IsRegularAction.conditionA').mp h)

/-- `ℤ_p ⊕ ℤ_p` has order `p²`. -/
theorem card_zmod_prod : Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, sq]

/-- `ℤ_p ⊕ ℤ_p` is not cyclic. -/
theorem not_isCyclic_zmod_prod : ¬ IsCyclic (Multiplicative (ZMod p × ZMod p)) := by
  intro h
  have hp := (Fact.out : p.Prime)
  have hpow : ∀ g : Multiplicative (ZMod p × ZMod p), g ^ p = 1 := fun g => by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    ext <;> simp
  have hexp := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
  rw [IsCyclic.exponent_eq_card, card_zmod_prod] at hexp
  have := Nat.le_of_dvd hp.pos hexp
  nlinarith [hp.two_le]

end PrimeSquare

section Abelian

/-- **A finite abelian group that is not cyclic contains elements `a`, `y` of prime order `p`
with `y ∉ ⟨a⟩`.** Let `g` have order the exponent `e`; as the group is not cyclic, `⟨g⟩` is a
proper subgroup. Take `x` whose class in `H/⟨g⟩` has prime order `p`, so `xᵖ = g^k`; then
`p ∣ e` and `g^{k e/p} = x^e = 1` give `p ∣ k`, and `y = x g^{-k/p}`, `a = g^{e/p}` work. -/
theorem exists_independent_of_not_isCyclic {H : Type*} [Group H] [Finite H]
    (hcomm : ∀ a b : H, a * b = b * a) (hcyc : ¬ IsCyclic H) :
    ∃ p : ℕ, p.Prime ∧ ∃ a y : H, orderOf a = p ∧ y ^ p = 1 ∧ y ∉ Subgroup.zpowers a := by
  let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := H))
  set e := Monoid.exponent H with he
  have he0 : e ≠ 0 := Monoid.exponent_ne_zero_of_finite
  let C := Subgroup.zpowers g
  have hCcard : Nat.card C = e := by rw [Nat.card_zpowers, hg]
  have hne : e ≠ Nat.card H := fun h => hcyc (IsCyclic.of_exponent_eq_card h)
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup C
  rw [hCcard] at hcard
  have hQ : Nat.card (H ⧸ C) ≠ 1 := fun h => hne (by rw [hcard, h, one_mul])
  obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hQ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨xq, hxq⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ C) p hpQ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective xq
  -- `xᵖ ∈ ⟨g⟩`
  have hxp : x ^ p ∈ C := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hxq, pow_orderOf_eq_one]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxp
  -- `p ∣ e`
  have hpe : p ∣ e := by
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := H) p
      (hpQ.trans ⟨e, by rw [hcard]⟩)
    rw [← hz]
    exact Monoid.order_dvd_exponent z
  obtain ⟨m, hm⟩ := hpe
  have hm0 : m ≠ 0 := by rintro rfl; exact he0 (by rw [hm, mul_zero])
  -- `p ∣ k`
  have hpk : (p : ℤ) ∣ k := by
    have h1 : g ^ (k * m) = 1 := by
      rw [zpow_mul, hk, zpow_natCast, ← pow_mul, ← hm, he, Monoid.pow_exponent_eq_one]
    have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hg, hm, Nat.cast_mul] at h2
    exact (mul_dvd_mul_iff_right (by exact_mod_cast hm0)).mp h2
  obtain ⟨j, hj⟩ := hpk
  refine ⟨p, hp, g ^ m, x * g ^ (-j), ?_, ?_, ?_⟩
  · rw [orderOf_pow_of_dvd hm0 (by rw [hg, hm]; exact dvd_mul_left m p), hg, hm,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  · rw [mul_pow, ← hk, ← zpow_natCast (g ^ (-j)), ← zpow_mul, hj, ← zpow_add,
      show (p : ℤ) * j + -j * p = 0 by ring, zpow_zero]
  · intro hy
    have hyC : x * g ^ (-j) ∈ C :=
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) m)) hy
    have hxC : x ∈ C := by
      have := C.mul_mem hyC (C.zpow_mem (Subgroup.mem_zpowers g) j)
      rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at this
    have h1 : (x : H ⧸ C) = 1 := (QuotientGroup.eq_one_iff x).mpr hxC
    rw [h1, orderOf_one] at hxq
    exact hp.one_lt.ne' hxq.symm

/-- **The tower in a noncyclic finite abelian group**: a subgroup `S` with a normal subgroup `A`
of prime order `p`, `|S/A| = p`, and `b ∈ S \ A` with `bᵖ = 1` (`S = ⟨a⟩ ⊔ ⟨y⟩` for `a`, `y` as
in `Smith.exists_independent_of_not_isCyclic`, `A = ⟨a⟩`, `b = y`). -/
theorem exists_tower_of_not_isCyclic {H : Type*} [Group H] [Finite H]
    (hcomm : ∀ a b : H, a * b = b * a) (hcyc : ¬ IsCyclic H) :
    ∃ p : ℕ, p.Prime ∧ ∃ S : Subgroup H, ∃ A : Subgroup S, A.Normal ∧ Nat.card A = p ∧
      Nat.card (S ⧸ A) = p ∧ ∃ b : S, b ∉ A ∧ b ^ p = 1 := by
  obtain ⟨p, hp, a, y, ha, hy, hya⟩ := exists_independent_of_not_isCyclic hcomm hcyc
  have : Fact p.Prime := ⟨hp⟩
  let S := Subgroup.zpowers a ⊔ Subgroup.zpowers y
  let A := (Subgroup.zpowers a).subgroupOf S
  have hcommS : ∀ u v : S, u * v = v * u := fun u v => Subtype.ext (hcomm u v)
  have hAn : A.Normal := ⟨fun n _ s => by rwa [hcommS s n, mul_inv_cancel_right]⟩
  let b : S := ⟨y, Subgroup.mem_sup_right (Subgroup.mem_zpowers y)⟩
  have hbA : b ∉ A := fun h => hya (Subgroup.mem_subgroupOf.mp h)
  have hbp : b ^ p = 1 := Subtype.ext (by simp [b, hy])
  refine ⟨p, hp, S, A, hAn, ?_, ?_, b, hbA, hbp⟩
  · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv, Nat.card_zpowers,
      ha]
  · have hgen : ∀ q : S ⧸ A, q ∈ Subgroup.zpowers (b : S ⧸ A) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H s =>
      let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
      obtain ⟨u, hu, w, hw, huw⟩ := Subgroup.mem_sup.mp s.2
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hs : s = ⟨u, Subgroup.mem_sup_left hu⟩ * b ^ k := Subtype.ext (by simp [b, huw])
      have hu' : ((⟨u, Subgroup.mem_sup_left hu⟩ : S) : S ⧸ A) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hu)
      rw [hs, QuotientGroup.mk_mul, hu', one_mul, QuotientGroup.mk_zpow]
      exact Subgroup.zpow_mem_zpowers _ k
    have hb1 : (b : S ⧸ A) ≠ 1 := fun h => hbA ((QuotientGroup.eq_one_iff b).mp h)
    have hbq : (b : S ⧸ A) ^ p = 1 := by rw [← QuotientGroup.mk_pow, hbp, QuotientGroup.mk_one]
    have htop : Subgroup.zpowers (b : S ⧸ A) = ⊤ := eq_top_iff.mpr fun q _ => hgen q
    rw [← Subgroup.card_top (G := S ⧸ A), ← htop, Nat.card_zpowers, orderOf_eq_prime hbq hb1]

end Abelian

section FreeAbelian

/-- **Theorem III.8.2 for regular complexes, with mod `p` hypotheses** (Bredon, p. 149): if a finite
group `G` acts freely on the vertices of a finite-dimensional regular complex `K` that is a mod `p`
homology `n`-sphere for every prime `p`, then every abelian subgroup of `G` is cyclic. -/
theorem isCyclic_of_free {G : Type*} [Group G] [Finite G] {ι : Type u} [LinearOrder ι]
    [MulAction G ι] (K : AbstractSimplicialComplex ι) [IsRegularAction K G]
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hsph : ∀ p : ℕ, p.Prime → IsModHomologySphere p K n)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (H : Subgroup G)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H := by
  by_contra hcyc
  obtain ⟨p, hp, S, A, hAn, hA, hSA, b, hbA, hbp⟩ :=
    exists_tower_of_not_isCyclic (H := H) (fun a b => Subtype.ext (hH _ a.2 _ b.2)) hcyc
  have : Fact p.Prime := ⟨hp⟩
  have hfreeS := free_subgroup (free_subgroup hfree H) S
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact false_of_free_of_even A hA hSA hfreeS hK (hsph p hp) ⟨0, rfl⟩
  · exact false_of_free_of_one_le A hA hSA hbA hbp hfreeS hK hn (hsph p hp)

end FreeAbelian

section Integral

/-- `K` is an **integral homology `n`-sphere**: `H_i(K; ℤ)` is free of rank `1` for `i = 0` and
`i = n` (of rank `2` in degree `0` if `n = 0`) and vanishes otherwise. -/
def IsIntHomologySphere {κ : Type u} [LinearOrder κ] (K : AbstractSimplicialComplex κ) (n : ℕ) :
    Prop :=
  ∀ i, Nonempty ((relChainComplex K ⊥ ℤ).homology i ≃ₗ[ℤ]
    (Fin ((if i = 0 then 1 else 0) + (if i = n then 1 else 0)) → ℤ))

/-- **Reduction mod `p` of a free abelian group of rank `a`**: if `π : Z → M` is onto with kernel
`p Z` and `Z ≅ ℤ^a`, then `M ≅ (ℤ/p)^a`. -/
theorem nonempty_addEquiv_of_free {Z M : Type*} [AddCommGroup Z] [AddCommGroup M] {a p : ℕ}
    (hp : p ≠ 0) (e : Z ≃+ (Fin a → ℤ)) (π : Z →+ M) (hπ : Function.Surjective π)
    (hker : ∀ z, π z = 0 ↔ ∃ x, p • x = z) : Nonempty (M ≃+ (Fin a → ZMod p)) := by
  have : NeZero p := ⟨hp⟩
  let ρ : Z →+ (Fin a → ZMod p) :=
    (AddMonoidHom.compLeft (Int.castAddHom (ZMod p)) (Fin a)).comp e.toAddMonoidHom
  have hρ : Function.Surjective ρ := fun w =>
    ⟨e.symm fun j => ((w j).val : ℤ), funext fun j => by simp [ρ]⟩
  have hkerρ : π.ker = ρ.ker := by
    ext z
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hker]
    constructor
    · rintro ⟨x, rfl⟩
      funext j
      simp [ρ, map_nsmul]
    · intro hz
      have hdvd : ∀ j, (p : ℤ) ∣ e z j := fun j => by
        have := congrFun hz j
        simpa [ρ, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
      refine ⟨e.symm fun j => e z j / p, e.injective ?_⟩
      rw [map_nsmul, AddEquiv.apply_symm_apply]
      funext j
      simp only [Pi.smul_apply, nsmul_eq_mul]
      exact Int.mul_ediv_cancel' (hdvd j)
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hkerρ).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ))⟩

variable {κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex κ}

/-- **An integral homology sphere is a mod `p` homology sphere for every prime `p`**, by the
coefficient sequence `0 → C(K; ℤ) → C(K; ℤ) → C(K; 𝔽_p) → 0`: since `H(K; ℤ)` is free,
`H_i(K; 𝔽_p) ≅ H_i(K; ℤ) ⊗ 𝔽_p`. -/
theorem IsIntHomologySphere.isModHomologySphere {n : ℕ} (h : IsIntHomologySphere K n)
    (p : ℕ) [Fact p.Prime] : IsModHomologySphere p K n := by
  intro i
  have hp0 := (Fact.out : p.Prime).ne_zero
  have hex := coefficientShortComplex_shortExact (K := K) (L := ⊥) p
  have hmap : ∀ j, HomologicalComplex.homologyMap (p • 𝟙 (relChainComplex K ⊥ ℤ)) j =
      p • 𝟙 _ := fun j => by
    change (HomologicalComplex.homologyFunctor _ _ j).map (p • 𝟙 _) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  -- `p` is injective on `H_j(K; ℤ)`
  have hinj : ∀ j, Function.Injective (HomologicalComplex.homologyMap
      (coefficientShortComplex K ⊥ p).f j).hom := by
    intro j
    change Function.Injective
      (HomologicalComplex.homologyMap (p • 𝟙 (relChainComplex K ⊥ ℤ)) j).hom
    rw [hmap]
    obtain ⟨e⟩ := h j
    refine (injective_iff_map_eq_zero _).mpr fun x hx => e.injective ?_
    change p • x = 0 at hx
    rw [map_zero]
    funext k
    have := congrFun (congrArg e hx) k
    rw [map_nsmul, map_zero] at this
    simpa [hp0] using this
  -- reduction is onto in homology
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap
      (coefficientShortComplex K ⊥ p).g i).hom := by
    rcases i with _ | j
    · exact surjective_homologyMap_zero _ (reduction_surjective (K := K) (L := ⊥) p 0)
    · have hδ := ((hex.homology_exact₁ (j + 1) j rfl).mono_g_iff).mp
        ((ModuleCat.mono_iff_injective _).mpr (hinj j))
      exact (ModuleCat.epi_iff_surjective _).mp
        ((hex.homology_exact₃ (j + 1) j rfl).epi_f hδ)
  obtain ⟨e⟩ := h i
  have hexact := (ShortComplex.moduleCat_exact_iff _).mp (hex.homology_exact₂ i)
  have hfp : ∀ x, (HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).f i).hom x =
      p • x := fun x => by
    change (HomologicalComplex.homologyMap (p • 𝟙 (relChainComplex K ⊥ ℤ)) i).hom x = _
    rw [hmap]
    rfl
  have hfg : HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).f i ≫
      HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).g i = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, (coefficientShortComplex K ⊥ p).zero,
      HomologicalComplex.homologyMap_zero]
  have hker : ∀ z, (HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).g i).hom z =
      0 ↔ ∃ x, p • x = z := by
    intro z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := hexact z hz
      exact ⟨x, (hfp x).symm.trans hx⟩
    · rintro ⟨x, rfl⟩
      let x₁ : (coefficientShortComplex K ⊥ p).X₁.homology i := x
      have h0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) x₁
      change (HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).g i).hom
        ((HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).f i).hom x₁) = 0 at h0
      rw [hfp] at h0
      exact h0
  obtain ⟨E⟩ := nonempty_addEquiv_of_free hp0 e.toAddEquiv
    (HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).g i).hom.toAddMonoidHom
    hsurj hker
  let E₁ : (relChainComplex K ⊥ (ZMod p)).homology i ≃+ _ :=
    ((modPHomologyIso (K := K) (L := ⊥) p i).toLinearEquiv.toAddEquiv.symm.trans E)
  let E' : (relChainComplex K ⊥ (ZMod p)).homology i ≃ₗ[ZMod p] _ :=
    LinearEquiv.ofBijective (E₁.toAddMonoidHom.toZModLinearMap p) E₁.bijective
  have hr := E'.lift_rank_eq
  rw [rank_fin_fun, Cardinal.lift_natCast] at hr
  rw [rankENat, Cardinal.lift_eq_nat_iff.mp hr]
  simp

end Integral

section IntegralFree

variable {G : Type*} [Group G] {ι : Type u} [LinearOrder ι] [MulAction G ι]
  (K : AbstractSimplicialComplex ι) [IsRegularAction K G]

/-- **Theorem III.8.2 for regular complexes** (Bredon, p. 149): if a finite group `G` acts freely on
the vertices of a finite-dimensional regular complex that is an integral homology `n`-sphere, then
every abelian subgroup of `G` is cyclic. -/
theorem isCyclic_of_free_of_isIntHomologySphere [Finite G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {n : ℕ} (hsph : IsIntHomologySphere K n) (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    (H : Subgroup G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H :=
  isCyclic_of_free K hK (fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    exact hsph.isModHomologySphere p) hfree H hH

/-- **Theorem III.8.2 for regular complexes, on the realization** (Bredon, p. 149): if a
finite group `G` acts
freely on the realization `|K|` of a finite-dimensional regular complex that is an integral
homology `n`-sphere, then every abelian subgroup of `G` is cyclic. -/
theorem isCyclic_of_free_realization_of_isIntHomologySphere [Finite G]
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ} (hsph : IsIntHomologySphere K n)
    (hfree : letI := realizationMulAction K G; ∀ (g : G) (x : K.Realization), g • x = x → g = 1)
    (H : Subgroup G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H :=
  isCyclic_of_free_of_isIntHomologySphere K hK hsph
    ((free_realization_iff IsRegularAction.conditionA').mp hfree) H hH

/-- **A free action of prime order `p` on a mod `p` homology sphere of even dimension forces
`p = 2`**: `2 = χ(K) = p χ(K/G)`. -/
theorem eq_two_of_free_of_even {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hsph : IsModHomologySphere p K n) (hn : Even n) : p = 2 := by
  have hsph' : ∀ o : LinearOrder ι, @IsModHomologySphere p ι o K n :=
    fun o => isModHomologySphere_of_order _ o K n hsph
  let _ := orbitQuotientLinearOrder G ι
  let oι := orbitLinearOrder G ι
  have := isOrbitOrder_orbitLinearOrder G ι
  obtain ⟨-, h⟩ := homologyEulerChar_eq_mul_of_free (K := K) hG hfree hK
    (tsum_rank_lt_top_of_isModHomologySphere (hsph' oι))
  rw [homologyEulerChar_of_isModHomologySphere (hsph' oι), hn.neg_one_pow] at h
  have hdvd : (p : ℤ) ∣ 2 := ⟨_, by rw [← h]; norm_num⟩
  have hdvd' : p ∣ 2 := by exact_mod_cast hdvd
  exact (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd'

/-- **Remark on p. 148 for regular complexes** (Bredon, p. 148): if a finite group `G` acts freely
on the vertices of a finite-dimensional regular complex that is a mod `p` homology `n`-sphere for
every prime `p` dividing `|G|`, and `n` is even, then `|G| ≤ 2`. For each prime `p ∣ |G|` an element
of order `p` gives `p = 2` (`Smith.eq_two_of_free_of_even`); a subgroup of order `4` would contain a
normal subgroup of order `2`, which `Smith.false_of_free_of_even` excludes. -/
theorem card_le_two_of_free_of_even [Finite G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) {n : ℕ}
    (hn : Even n) (hsph : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsModHomologySphere p K n)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) : Nat.card G ≤ 2 := by
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h2 : ∀ {d : ℕ}, d.Prime → d ∣ Nat.card G → d = 2 := by
    intro d hd hdG
    have : Fact d.Prime := ⟨hd⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) d hdG
    exact eq_two_of_free_of_even K (G := Subgroup.zpowers z) (by rw [Nat.card_zpowers, hz])
      (free_subgroup hfree _) hK (hsph d hd hdG) hn
  have hcard := Nat.eq_prime_pow_of_unique_prime_dvd hpos h2
  set k := (Nat.card G).primeFactorsList.length
  by_contra hlt
  push Not at hlt
  have hk : 2 ≤ k := by
    by_contra hk
    push Not at hk
    interval_cases k <;> omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := 2) (G := G)
    (by rw [hcard]; exact pow_dvd_pow 2 hk)
  have hpH : IsPGroup 2 H := IsPGroup.of_card hH
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH]; norm_num)
  obtain ⟨A, hAn, hA⟩ := exists_normal_subgroup_card_eq_prime hpH
  have hHA : Nat.card (H ⧸ A) = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hA, hH] at h
    omega
  exact false_of_free_of_even A hA hHA (free_subgroup hfree H) hK
    (hsph 2 Nat.prime_two (hcard ▸ dvd_pow_self 2 (by omega))) hn

/-- **Remark on p. 148 for regular complexes, integral form** (Bredon, p. 148): a finite group
acting freely on the vertices of a finite-dimensional regular complex that is an integral homology
`n`-sphere with `n` even has order at most `2`. -/
theorem card_le_two_of_free_of_isIntHomologySphere [Finite G] (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    {n : ℕ} (hn : Even n) (hsph : IsIntHomologySphere K n)
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1) : Nat.card G ≤ 2 :=
  card_le_two_of_free_of_even K hK hn (fun p hp _ => by
    have : Fact p.Prime := ⟨hp⟩
    exact hsph.isModHomologySphere p) hfree

end IntegralFree

end TopComb.Smith
