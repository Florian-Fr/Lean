module

public import TopComb.Smith.Transfer
public import TopComb.Smith.Sequence

@[expose] public section

/-!
# The Smith sequence for free cyclic actions, with arbitrary coefficients

Bredon, *Introduction to Compact Transformation Groups*, Exercise III.4 (p. 167): the sequence
`0 → ρ̄ C(K, L) → C(K, L) → ρ C(K, L) → 0` of Theorem III.3.1 is exact for arbitrary
coefficients when `K^G ⊆ L` and `{ρ, ρ̄} = {σ, τ}`, and also for an arbitrary finite cyclic
group `G = ⟨g⟩` acting freely on the simplices of `K` not in `L`. Here `σ = ∑_{h ∈ G} h` and
`τ = 1 − g`, and the coefficients are any commutative ring `R`.

**Ring identities.** For a homomorphism `P : G → S` into a ring, `σ = ∑_h P h`
(`Smith.normElt`) and `τ = 1 − P g` satisfy `τ σ = σ τ = 0`; if `π₀ ∈ S` satisfies
`∑_h P h π₀ P h⁻¹ = 1` and `G = ⟨g⟩` is finite, then `τ W = 1 − π₀ σ` for
`W = ∑_{j < m} ∑_{i < m − j} P(g^{j+i}) π₀ P(g^j)⁻¹`, `m = ord g`
(`Smith.one_sub_mul_contractionElt`).

**Permutation modules.** For a free action of `G` on a type `X`, on `X →₀ R` (`Smith.permHom`),
with `π₀` the projection onto one chosen point of each orbit (`Smith.repEnd`),
`∑_h h π₀ h⁻¹ = 1` (`Smith.sum_permHom_repEnd_permHom_inv`). Hence `ker τ = σ (X →₀ R)` and
`ker σ = τ (X →₀ R)` (`Smith.ker_one_sub_permHom_eq_range`, `Smith.ker_normElt_eq_range`); on
an orbit `W` takes partial sums along the cycle.

**Chains.** For a vertex order making every element of `G` increasing on every face, the action
on `C_n(K, L; R)` is the permutation module of the cells (`Smith.chainRep_eq_permHom`); hence
Exercise III.4: `Smith.smithSequence_exact_of_free` (both choices of `ρ`) and, for a group of
prime order with `K^G ⊆ L`, `Smith.smithSequence_exact_of_fixed_le`.
-/

noncomputable section

open Finsupp TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section RingIdentities

variable {G S : Type*} [Group G] [Ring S] (P : G →* S)

/-- The norm `σ = ∑_{h ∈ G} P h` in a ring `S`. -/
def normElt [Fintype G] : S :=
  ∑ h : G, P h

theorem mul_normElt [Fintype G] (h : G) : P h * normElt P = normElt P := by
  rw [normElt, Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => (map_mul P h k).symm

theorem normElt_mul [Fintype G] (h : G) : normElt P * P h = normElt P := by
  rw [normElt, Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => (map_mul P k h).symm

/-- `τ σ = 0`. -/
theorem one_sub_mul_normElt [Fintype G] (g : G) : (1 - P g) * normElt P = 0 := by
  rw [sub_mul, one_mul, mul_normElt, sub_self]

/-- `σ τ = 0`. -/
theorem normElt_mul_one_sub [Fintype G] (g : G) : normElt P * (1 - P g) = 0 := by
  rw [mul_sub, mul_one, normElt_mul, sub_self]

variable {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hg in
/-- Sums over a finite cyclic group `⟨g⟩` are sums over the powers `g^k`, `k < ord g`. -/
theorem sum_range_orderOf_pow [Fintype G] {M : Type*} [AddCommMonoid M] (f : G → M) :
    ∑ k ∈ Finset.range (orderOf g), f (g ^ k) = ∑ h : G, f h := by
  classical
  rw [← Finset.sum_image (f := f) (g := fun k => g ^ k)
    (fun a ha b hb hab => pow_injOn_Iio_orderOf (by simpa using ha) (by simpa using hb) hab),
    IsCyclic.image_range_orderOf hg]

/-- The sum `∑_{h ∈ G} P h π₀ P h⁻¹` of the conjugates of `π₀`. -/
def conjSum [Fintype G] (π₀ : S) : S :=
  ∑ h : G, P h * π₀ * P h⁻¹

variable (g) in
/-- The contraction `W = ∑_{j < m} ∑_{i < m − j} P(g^{j+i}) π₀ P(g^j)⁻¹`, `m = ord g`. -/
def contractionElt (π₀ : S) : S :=
  ∑ j ∈ Finset.range (orderOf g),
    (∑ i ∈ Finset.range (orderOf g - j), P (g ^ (j + i))) * π₀ * P (g ^ j)⁻¹

include hg in
/-- **`τ W = 1 − π₀ σ`** when `∑_h P h π₀ P h⁻¹ = 1`. -/
theorem one_sub_mul_contractionElt [Fintype G] (π₀ : S)
    (hπ₀ : conjSum P π₀ = 1) :
    (1 - P g) * contractionElt P g π₀ = 1 - π₀ * normElt P := by
  have htel : ∀ j ∈ Finset.range (orderOf g),
      (1 - P g) * ∑ i ∈ Finset.range (orderOf g - j), P (g ^ (j + i)) = P (g ^ j) - 1 :=
    fun j hj => by
      have hj' : j ≤ orderOf g := (Finset.mem_range.mp hj).le
      rw [Finset.mul_sum]
      have hterm : ∀ i, (1 - P g) * P (g ^ (j + i)) = P (g ^ (j + i)) - P (g ^ (j + (i + 1))) :=
        fun i => by rw [sub_mul, one_mul, ← map_mul, ← pow_succ', add_assoc]
      rw [Finset.sum_congr rfl fun i _ => hterm i,
        Finset.sum_range_sub' (fun i => P (g ^ (j + i))), add_zero, Nat.add_sub_cancel' hj',
        pow_orderOf_eq_one, map_one]
  rw [contractionElt, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j hj => by rw [← mul_assoc, ← mul_assoc, htel j hj]]
  simp_rw [sub_mul, one_mul]
  rw [Finset.sum_sub_distrib,
    sum_range_orderOf_pow hg (fun h => P h * π₀ * P h⁻¹), ← conjSum, hπ₀, ← Finset.mul_sum,
    sum_range_orderOf_pow hg (fun h => P h⁻¹), normElt]
  congr 2
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => rfl

end RingIdentities

section Permutation

variable {G X : Type*} [Group G] [MulAction G X] (R : Type*) [Ring R]

theorem lmapDomain_smul_apply (h : G) (v : X →₀ R) (x : X) :
    Finsupp.lmapDomain R R (h • ·) v x = v (h⁻¹ • x) := by
  rw [lmapDomain_apply]
  conv_lhs => rw [← smul_inv_smul h x]
  exact mapDomain_apply_of_injective (MulAction.injective h) v (h⁻¹ • x)

/-- The permutation representation of `G` on `X →₀ R`, `[x] ↦ [h x]`. -/
def permHom : G →* Module.End R (X →₀ R) where
  toFun h := Finsupp.lmapDomain R R (h • ·)
  map_one' := lhom_ext fun x r => by
    rw [lmapDomain_apply, mapDomain_single, one_smul, one_apply_eq_self]
  map_mul' h k := lhom_ext fun x r => by
    rw [mul_apply_eq_comp, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply,
      mapDomain_single, mapDomain_single, mapDomain_single, mul_smul]

theorem permHom_single (h : G) (x : X) (r : R) :
    permHom R h (single x r) = single (h • x) r :=
  mapDomain_single

theorem permHom_apply (h : G) (v : X →₀ R) (x : X) : permHom R h v x = v (h⁻¹ • x) :=
  lmapDomain_smul_apply R h v x

variable (G) in
/-- The norm `σ = ∑_{h ∈ G} h` on `X →₀ R`. -/
abbrev permNorm [Fintype G] : Module.End R (X →₀ R) :=
  normElt (permHom (G := G) R)

variable (G X) in
/-- A chosen point in the orbit of `x`. -/
def orbitRep (x : X) : X :=
  (Quotient.mk (MulAction.orbitRel G X) x).out

theorem exists_smul_eq_orbitRep (x : X) : ∃ h : G, h • x = orbitRep G X x := by
  obtain ⟨h, hh⟩ := Quotient.mk_out (s := MulAction.orbitRel G X) x
  exact ⟨h, hh⟩

theorem orbitRep_smul (h : G) (x : X) : orbitRep G X (h • x) = orbitRep G X x := by
  simp only [orbitRep]
  congr 1
  exact Quotient.sound ⟨h, rfl⟩

variable (G) in
/-- The projection `π₀` of `X →₀ R` onto the chosen points of the orbits. -/
def repEnd : Module.End R (X →₀ R) where
  toFun v := by
    classical
    exact v.filter fun x => x = orbitRep G X x
  map_add' v w := by
    classical
    exact Finsupp.filter_add
  map_smul' r v := by
    classical
    exact Finsupp.filter_smul

open Classical in
theorem repEnd_apply (v : X →₀ R) (x : X) :
    repEnd G R v x = if x = orbitRep G X x then v x else 0 := by
  change (v.filter _) x = _
  rw [Finsupp.filter_apply]

variable {R}

/-- **Every point is a translate of its chosen point in exactly one way**:
`∑_{h ∈ G} h π₀ h⁻¹ = 1` on `X →₀ R` for a free action of a finite group. -/
theorem sum_permHom_repEnd_permHom_inv [Fintype G]
    (hfree : ∀ (h : G) (x : X), h • x = x → h = 1) :
    conjSum (S := Module.End R (X →₀ R)) (permHom (G := G) R) (repEnd G R) = 1 := by
  classical
  refine LinearMap.ext fun v => Finsupp.ext fun x => ?_
  rw [conjSum]
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply, one_apply_eq_self]
  obtain ⟨a, ha⟩ := exists_smul_eq_orbitRep (G := G) x
  have key : ∀ h : G,
      (permHom (X := X) R h * repEnd G R * permHom R h⁻¹ : Module.End R (X →₀ R)) v x =
      if h = a⁻¹ then v x else 0 := fun h => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, permHom_apply, repEnd_apply, permHom_apply,
      inv_inv, smul_inv_smul, orbitRep_smul]
    by_cases hh : h = a⁻¹
    · rw [ite_eq_left hh, ite_eq_left (by rw [hh, inv_inv, ha])]
    · rw [ite_eq_right hh, ite_eq_right fun heq => hh ?_]
      have : (a * h) • (h⁻¹ • x) = h⁻¹ • x := by rw [mul_smul, smul_inv_smul, ha, heq]
      exact eq_inv_of_mul_eq_one_right (hfree _ _ this)
  rw [Finset.sum_congr rfl fun h _ => key h, Finset.sum_ite_eq' Finset.univ a⁻¹,
    ite_eq_left (Finset.mem_univ _)]

variable {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hg in
/-- **`ker τ = σ (X →₀ R)`** for a free action of a finite cyclic group `⟨g⟩`. -/
theorem ker_one_sub_permHom_eq_range [Fintype G]
    (hfree : ∀ (h : G) (x : X), h • x = x → h = 1) :
    LinearMap.ker (1 - permHom (X := X) R g) = LinearMap.range (permNorm G R) := by
  apply le_antisymm
  · intro v hv
    have hgv : permHom R g v = v := by
      have h0 : v - permHom R g v = 0 := hv
      exact (sub_eq_zero.mp h0).symm
    have hinv : ∀ h : G, permHom R h v = v := fun h => by
      obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg h)
      dsimp only
      induction k with
      | zero => rw [pow_zero, map_one, one_apply_eq_self]
      | succ k ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hgv, ih]
    refine ⟨repEnd G R v, ?_⟩
    have h1 := LinearMap.congr_fun (sum_permHom_repEnd_permHom_inv (R := R) hfree) v
    rw [one_apply_eq_self, conjSum, LinearMap.sum_apply] at h1
    rw [permNorm, normElt, LinearMap.sum_apply]
    conv_rhs => rw [← h1]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hinv]
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    have h := one_sub_mul_normElt (S := Module.End R (X →₀ R)) (permHom (X := X) R) g
    exact LinearMap.congr_fun h w

include hg in
/-- **`ker σ = τ (X →₀ R)`** for a free action of a finite cyclic group `⟨g⟩`. -/
theorem ker_normElt_eq_range [Fintype G] (hfree : ∀ (h : G) (x : X), h • x = x → h = 1) :
    LinearMap.ker (permNorm G R) = LinearMap.range (1 - permHom (X := X) R g) := by
  apply le_antisymm
  · intro v hv
    have hπ := sum_permHom_repEnd_permHom_inv (R := R) hfree
    have h := one_sub_mul_contractionElt (S := Module.End R (X →₀ R)) (permHom (X := X) R) hg
      (repEnd G R) (by exact hπ)
    refine ⟨contractionElt (S := Module.End R (X →₀ R)) (permHom (X := X) R) g (repEnd G R) v, ?_⟩
    have hv' : normElt (S := Module.End R (X →₀ R)) (permHom (X := X) R) v = 0 := hv
    have h2 := LinearMap.congr_fun h v
    rw [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp, mul_apply_eq_comp, hv',
      map_zero, sub_zero] at h2
    exact h2
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    have h := normElt_mul_one_sub (S := Module.End R (X →₀ R)) (permHom (X := X) R) g
    exact LinearMap.congr_fun h w

end Permutation

section Chains

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [K.IsSimplicialAction G] [IsInvariant L G] (R : Type v) [CommRing R] {n : ℕ}

/-- For a vertex order making every element increasing on every face, `G` permutes the cells of
`C_n(K, L; R)` without signs: the action on chains is the permutation module of the cells. -/
theorem chainRep_eq_permHom (hmono : SmulStrictMonoOnFaces K G) (h : G) (n : ℕ) :
    chainRep (K := K) (L := L) R n h = permHom R h := by
  refine lhom_ext fun c r => ?_
  have hm : StrictMonoOn (K.smulSimplicialMap h) (↑c.cell.1.1 : Set ι) := hmono h c.cell.1.2
  rw [permHom_single, chainRep_apply, RelChain.map_single_of_strictMonoOn _ _ c hm]
  have hcell : c.cell.map (K.smulSimplicialMap h) hm.injOn = (h • c).cell := by
    apply Subtype.ext; apply Subtype.ext
    rw [RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
      RelCell.smul_cell_val, Finset.map_eq_image]
    rfl
  rw [hcell, RelChain.proj_single_of_notMem (h • c).notMem]

/-- The norm `σ` on `C_n(K, L; R)` is the norm of the permutation module of the cells. -/
theorem normMap_eq_normElt [Fintype G] (hmono : SmulStrictMonoOnFaces K G) :
    normMap (K := K) (L := L) (G := G) R n = permNorm G R := by
  rw [normMap, permNorm, normElt]
  exact Finset.sum_congr rfl fun h _ => chainRep_eq_permHom R hmono h n

variable {R}

/-- The sequence `0 → ρ̄ C → C → ρ C → 0` for endomorphisms `ρ, ρ̄` of a module `C`, with the
inclusion of `ρ̄ C` and the map `ρ : C → ρ C`, is exact exactly when `ker ρ = ρ̄ C`. -/
theorem shortExact_range_iff {M : Type*} [AddCommGroup M] [Module R M] (ρ ρ' : Module.End R M) :
    (Function.Injective (LinearMap.range ρ').subtype ∧
        Function.Exact (LinearMap.range ρ').subtype ρ.rangeRestrict ∧
        Function.Surjective ρ.rangeRestrict) ↔
      LinearMap.ker ρ = LinearMap.range ρ' := by
  refine ⟨fun ⟨_, h, _⟩ => ?_, fun h => ⟨Subtype.val_injective, fun x => ?_,
    ρ.surjective_rangeRestrict⟩⟩
  · ext x
    rw [← LinearMap.ker_rangeRestrict, LinearMap.mem_ker, h x, Set.mem_range,
      LinearMap.mem_range]
    exact ⟨fun ⟨y, hy⟩ => y.2.imp fun z hz => hz.trans hy, fun ⟨z, hz⟩ => ⟨⟨_, z, rfl⟩, hz⟩⟩
  · rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict, h, Set.mem_range, LinearMap.mem_range]
    exact ⟨fun ⟨z, hz⟩ => ⟨⟨_, z, rfl⟩, hz⟩, fun ⟨y, hy⟩ => y.2.imp fun z hz => hz.trans hy⟩

variable {g : G} (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

include hg in
/-- **Exercise III.4, free cyclic actions.** Bredon, *Introduction to Compact Transformation
Groups*, Exercise III.4 (p. 167): for a finite cyclic group `G = ⟨g⟩` acting
freely on the simplices of `K` not in `L` (with a vertex order making every element increasing on
every face), the sequence `0 → ρ̄ C_n(K, L; R) → C_n(K, L; R) → ρ C_n(K, L; R) → 0` of
Theorem III.3.1 is exact for every commutative coefficient ring `R`, both for `ρ = σ, ρ̄ = τ` and
for `ρ = τ, ρ̄ = σ`; here `σ = ∑_{h ∈ G} h` and `τ = 1 − g`. -/
theorem smithSequence_exact_of_free [Fintype G] (hmono : SmulStrictMonoOnFaces K G)
    (hfree : ∀ (h : G) (c : RelCell K L n), h • c = c → h = 1) :
    (Function.Injective (LinearMap.range (1 - chainRep (K := K) (L := L) R n g)).subtype ∧
        Function.Exact (LinearMap.range (1 - chainRep (K := K) (L := L) R n g)).subtype
          (normMap (K := K) (L := L) (G := G) R n).rangeRestrict ∧
        Function.Surjective (normMap (K := K) (L := L) (G := G) R n).rangeRestrict) ∧
      (Function.Injective (LinearMap.range (normMap (K := K) (L := L) (G := G) R n)).subtype ∧
        Function.Exact (LinearMap.range (normMap (K := K) (L := L) (G := G) R n)).subtype
          (1 - chainRep (K := K) (L := L) R n g).rangeRestrict ∧
        Function.Surjective (1 - chainRep (K := K) (L := L) R n g).rangeRestrict) := by
  rw [shortExact_range_iff, shortExact_range_iff, normMap_eq_normElt R hmono,
    chainRep_eq_permHom R hmono]
  exact ⟨ker_normElt_eq_range hg hfree, ker_one_sub_permHom_eq_range hg hfree⟩

omit [LinearOrder ι] in
/-- For a group of prime order with `K^G ⊆ L` and condition (A′), `G` acts freely on the cells of
`(K, L)`. -/
theorem smul_eq_one_of_fixed_le [Finite G] (hp : (Nat.card G).Prime) (hA : ConditionA' K G)
    (hKL : fixedSubcomplex G K.toPreAbstractSimplicialComplex ≤ L) (h : G) (c : RelCell K L n)
    (hc : h • c = c) : h = 1 := by
  by_contra hne
  have hfix : ∀ v ∈ c.cell.1.1, h • v = v := hA.smul_eq_of_map_eq c.cell.1.2 (by
    have := congrArg (fun c : RelCell K L n => c.cell.1.1) hc
    simpa only [RelCell.smul_cell_val] using this)
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have htop : Subgroup.zpowers h = ⊤ :=
    (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left fun hbot =>
      hne (Subgroup.zpowers_eq_bot.mp hbot)
  refine c.notMem (hKL ⟨c.cell.1.2, fun v hv k => ?_⟩)
  have hle : Subgroup.zpowers h ≤ MulAction.stabilizer G v :=
    (Subgroup.zpowers_le (H := MulAction.stabilizer G v)).mpr (hfix v hv)
  exact hle (htop ▸ Subgroup.mem_top k)

include hg in
/-- **Exercise III.4, groups of prime order.** Bredon, *Introduction to Compact Transformation
Groups*, Exercise III.4 (p. 167): for a group `G = ⟨g⟩` of prime order acting
with condition (A′) (e.g. regularly) and `K^G ⊆ L` (with a vertex order making every element
increasing on every face), the sequence `0 → ρ̄ C_n(K, L; R) → C_n(K, L; R) → ρ C_n(K, L; R) → 0`
of Theorem III.3.1 is exact for every commutative coefficient ring `R`, both for
`ρ = σ, ρ̄ = τ` and for `ρ = τ, ρ̄ = σ`. -/
theorem smithSequence_exact_of_fixed_le [Fintype G] (hp : (Nat.card G).Prime)
    (hA : ConditionA' K G) (hmono : SmulStrictMonoOnFaces K G)
    (hKL : fixedSubcomplex G K.toPreAbstractSimplicialComplex ≤ L) :
    (Function.Injective (LinearMap.range (1 - chainRep (K := K) (L := L) R n g)).subtype ∧
        Function.Exact (LinearMap.range (1 - chainRep (K := K) (L := L) R n g)).subtype
          (normMap (K := K) (L := L) (G := G) R n).rangeRestrict ∧
        Function.Surjective (normMap (K := K) (L := L) (G := G) R n).rangeRestrict) ∧
      (Function.Injective (LinearMap.range (normMap (K := K) (L := L) (G := G) R n)).subtype ∧
        Function.Exact (LinearMap.range (normMap (K := K) (L := L) (G := G) R n)).subtype
          (1 - chainRep (K := K) (L := L) R n g).rangeRestrict ∧
        Function.Surjective (1 - chainRep (K := K) (L := L) R n g).rangeRestrict) :=
  smithSequence_exact_of_free hg hmono (smul_eq_one_of_fixed_le hp hA hKL)

end Chains

end TopComb.Smith
