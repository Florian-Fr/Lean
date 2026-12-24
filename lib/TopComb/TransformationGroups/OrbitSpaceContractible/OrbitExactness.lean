module

public import TopComb.Smith.Acyclic
public import TopComb.TransformationGroups.OrbitSpaceContractible.IncidenceSystem

/-!
# Exactness of orbit systems

Let a finite group `G` act cellularly on an incidence system `S` with cells in finitely many
dimensions. If the integral chain complex of `S` is exact, then the integral chain complex of the
system of the orbits is exact (`IncidenceSystem.IsExact.orbit`). This is the cellular form of
T. tom Dieck, *Transformation Groups*, III (6.12); the proof is the one of the book, with the Smith
theorems replaced by the elementary exact sequences of G. E. Bredon, *Introduction to Compact
Transformation Groups*, III.3:

* for a group of prime order `p` and coefficients `ℤ/p`, the complexes `τⁱ C` and the complex of the
  chains on the fixed cells are exact (`IncidenceSystem.IsExact.pow_tauOp`,
  `IncidenceSystem.IsExact.fixedChains`), by descending induction over the dimension, and hence the
  complex of the orbits is exact (`IncidenceSystem.IsExact.orbit_of_card_eq_prime`);
* `p`-groups are treated by induction (`IncidenceSystem.IsExact.orbit_of_isPGroup`);
* a finite group is compared with its Sylow subgroups and with the trivial subgroup by the transfer
  (`IncidenceSystem.exists_smul_index_eq`).
-/

@[expose] public section

noncomputable section

open Finsupp MulAction TopComb.Smith

universe u v

namespace TopComb.IncidenceSystem

variable {S : IncidenceSystem.{u}}

section PrimeOrder

variable {C : Type*} [Group C] [∀ n, MulAction C (S.cell n)] (h : S.IsEquivariant C) {p : ℕ}

include h

theorem d_permOp (g : C) (n : ℕ) (x : S.cell (n + 1) →₀ ZMod p) :
    S.d (ZMod p) n (permOp p g x) = permOp p g (S.d (ZMod p) n x) :=
  (h.smulHom g).d_chain n x

theorem d_tauOp_pow (g : C) (i n : ℕ) (x : S.cell (n + 1) →₀ ZMod p) :
    S.d (ZMod p) n ((tauOp p g ^ i) x) = (tauOp p g ^ i) (S.d (ZMod p) n x) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    refine congrArg (tauOp p g ^ i) ?_
    simp only [tauOp, LinearMap.sub_apply, one_apply_eq_self, map_sub, d_permOp h]

/-- The boundaries of chains on the fixed cells are chains on the fixed cells. -/
theorem d_mem_fixedChains {n : ℕ} {x : S.cell (n + 1) →₀ ZMod p}
    (hx : x ∈ fixedChains C (S.cell (n + 1)) p) :
    S.d (ZMod p) n x ∈ fixedChains C (S.cell n) p := by
  rw [d, linearCombination_apply]
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
  refine (mem_supported _ _).2 fun b hb g => ?_
  refine h.smul_eq_of_mem g n a ((mem_supported _ _).1 hx ha g) b ?_
  exact support_mapRange (hf := map_zero (Int.castAddHom (ZMod p))) hb

/-- The projection onto the chains of the orbits vanishes on the image of `τ = 1 - g`. -/
theorem orbitMk_chain_tauOp (g : C) (n : ℕ) (x : S.cell n →₀ ZMod p) :
    (orbitMk h).chain (ZMod p) n (tauOp p g x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single a r =>
    rw [tauOp, LinearMap.sub_apply, one_apply_eq_self, permOp_single, map_sub,
      Hom.chain_single, Hom.chain_single, sub_eq_zero]
    exact congrArg (single · r) (Quotient.sound
      ((orbitRel C (S.cell n)).symm ⟨g, rfl⟩))

variable [Fact p.Prime] (hC : Nat.card C = p) {g : C} (hg : ∀ x : C, x ∈ Subgroup.zpowers g)
  (hS : S.IsBounded) (hex : S.IsExact (ZMod p))

include hC hg hS hex

private theorem exists_of_mem_cycles (n : ℕ) : ∀ i, 1 ≤ i → i ≤ p - 1 →
    ∀ (x : S.cell n →₀ ZMod p), ∀ f ∈ fixedChains C (S.cell n) p,
      (tauOp p g ^ i) x + f ∈ S.cycles (ZMod p) n →
      ∃ y, ∃ e ∈ fixedChains C (S.cell (n + 1)) p,
        S.d (ZMod p) n ((tauOp p g ^ i) y) = (tauOp p g ^ i) x ∧ S.d (ZMod p) n e = f := by
  obtain ⟨m, hm⟩ := hS
  suffices H : ∀ k n, m ≤ n + k → ∀ i, 1 ≤ i → i ≤ p - 1 →
      ∀ (x : S.cell n →₀ ZMod p), ∀ f ∈ fixedChains C (S.cell n) p,
      (tauOp p g ^ i) x + f ∈ S.cycles (ZMod p) n →
      ∃ y, ∃ e ∈ fixedChains C (S.cell (n + 1)) p,
        S.d (ZMod p) n ((tauOp p g ^ i) y) = (tauOp p g ^ i) x ∧ S.d (ZMod p) n e = f from
    H m n (Nat.le_add_left m n)
  intro k
  induction k with
  | zero =>
    intro n hn i _ _ x f _ _
    have := hm n hn
    exact ⟨0, 0, Submodule.zero_mem _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ k ih =>
    intro n hn i hi hip x f hf hc
    obtain ⟨y, hy⟩ := hex n _ hc
    have hj : 1 ≤ p - i := by have := (Fact.out : p.Prime).two_le; omega
    have hjp : p - i ≤ p - 1 := by omega
    have hpij : p - (p - i) = i := by omega
    have hτ : (tauOp p g ^ (p - i)) ((tauOp p g ^ i) x + f) = 0 := by
      rw [map_add, ← mul_apply_eq_comp, ← pow_add, show p - i + i = p by omega,
        tauOp_pow_prime (pow_prime_eq_one hC), LinearMap.zero_apply, zero_add]
      obtain ⟨j, hj'⟩ := Nat.exists_eq_add_of_le' hj
      rw [hj', pow_succ, mul_apply_eq_comp, tauOp_of_mem_fixedChains hf, map_zero]
    obtain ⟨w, -, -, hw, -⟩ := ih (n + 1) (by omega) (p - i) hj hjp y 0 (Submodule.zero_mem _) (by
      rw [add_zero, mem_cycles_succ, d_tauOp_pow h, hy, hτ])
    have hker : y - S.d (ZMod p) (n + 1) w ∈ LinearMap.ker (tauOp (X := S.cell (n + 1)) p g ^
        (p - i)) := by
      rw [LinearMap.mem_ker, map_sub, ← d_tauOp_pow h, hw, sub_self]
    rw [ker_tauOp_pow hg hC hj hjp, hpij] at hker
    obtain ⟨_, ⟨a, rfl⟩, e, he, hae⟩ := Submodule.mem_sup.1 hker
    have hd : (tauOp p g ^ i) (S.d (ZMod p) n a) + S.d (ZMod p) n e = (tauOp p g ^ i) x + f := by
      rw [← hy, ← d_tauOp_pow h, ← map_add, hae, map_sub, d_d, sub_zero]
    have hmem : S.d (ZMod p) n e - f ∈ LinearMap.range (tauOp (X := S.cell n) p g ^ i) ⊓
        fixedChains C (S.cell n) p :=
      ⟨⟨x - S.d (ZMod p) n a, by rw [map_sub, sub_eq_sub_iff_add_eq_add, ← hd, add_comm]⟩,
        Submodule.sub_mem _ (d_mem_fixedChains h he) hf⟩
    rw [range_tauOp_pow_inf_fixedChains hi, Submodule.mem_bot, sub_eq_zero] at hmem
    refine ⟨a, e, he, ?_, hmem⟩
    rw [hmem] at hd
    rw [d_tauOp_pow h]
    exact add_right_cancel hd

/-- **Smith theory, prime order**: if a group of prime order `p` with generator `g` acts on a
bounded incidence system with exact complex `C` of `ℤ/p`-chains, then the complex `τⁱ C`,
`τ = 1 - g`, is exact for `1 ≤ i ≤ p - 1`. -/
theorem IsExact.pow_tauOp {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p - 1) {n : ℕ} {x : S.cell n →₀ ZMod p}
    (hx : (tauOp p g ^ i) x ∈ S.cycles (ZMod p) n) :
    ∃ y, S.d (ZMod p) n ((tauOp p g ^ i) y) = (tauOp p g ^ i) x := by
  obtain ⟨y, -, -, hy, -⟩ := exists_of_mem_cycles h hC hg hS hex n i hi hip x 0
    (Submodule.zero_mem _) (by rwa [add_zero])
  exact ⟨y, hy⟩

omit hg in
/-- **Smith theory, prime order**: if a group of prime order `p` acts on a bounded incidence system
with exact complex of `ℤ/p`-chains, then the complex of the chains on the fixed cells is exact. -/
theorem IsExact.fixedChains {n : ℕ} {f : S.cell n →₀ ZMod p}
    (hf : f ∈ Smith.fixedChains C (S.cell n) p) (hc : f ∈ S.cycles (ZMod p) n) :
    ∃ e ∈ Smith.fixedChains C (S.cell (n + 1)) p, S.d (ZMod p) n e = f := by
  have : Fact (Nat.card C).Prime := hC ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card C) rfl).exists_generator
  obtain ⟨-, e, he, -, hef⟩ := exists_of_mem_cycles h hC hg hS hex n 1 le_rfl
    (by have := (Fact.out : p.Prime).two_le; omega) 0 f hf (by rwa [map_zero, zero_add])
  exact ⟨e, he, hef⟩

omit hS hex in
/-- The kernel of the projection onto the chains of the orbits is the image of `τ = 1 - g`. -/
theorem exists_tauOp_eq_of_orbitMk_chain_eq_zero {n : ℕ} {x : S.cell n →₀ ZMod p}
    (hx : (orbitMk h).chain (ZMod p) n x = 0) : ∃ y, tauOp p g y = x := by
  have hp2 := (Fact.out : p.Prime).two_le
  have : Finite C := Nat.finite_of_card_ne_zero (hC ▸ (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite C
  -- `σ` factors through the orbits
  let L : (orbitRel.Quotient C (S.cell n) →₀ ZMod p) →ₗ[ZMod p] (S.cell n →₀ ZMod p) :=
    linearCombination (ZMod p) (Quotient.lift
      (fun a => (tauOp p g ^ (p - 1)) (single a (1 : ZMod p))) (by
        rintro a b ⟨c, rfl⟩
        dsimp only
        rw [← permOp_single, tauOp_pow_pred_permOp hg hC]))
  have hL : L ∘ₗ (orbitMk h).chain (ZMod p) n = tauOp p g ^ (p - 1) := by
    refine lhom_ext' fun a => LinearMap.ext_ring ?_
    refine (congrArg L ((orbitMk h).chain_single n a (1 : ZMod p))).trans ?_
    exact (linearCombination_single _ _ _).trans (one_smul _ _)
  have hσ : x ∈ LinearMap.ker (tauOp (X := S.cell n) p g ^ (p - 1)) := by
    rw [LinearMap.mem_ker, ← hL, LinearMap.comp_apply, hx, map_zero]
  rw [ker_tauOp_pow hg hC (by omega) le_rfl, show p - (p - 1) = 1 by omega, pow_one] at hσ
  obtain ⟨_, ⟨a, rfl⟩, f, hf, rfl⟩ := Submodule.mem_sup.1 hσ
  rw [map_add, orbitMk_chain_tauOp, zero_add] at hx
  have hinj : Set.InjOn (Quotient.mk (orbitRel C (S.cell n))) (fixedPoints C (S.cell n)) := by
    intro a _ b hb hab
    obtain ⟨c, hc⟩ : orbitRel C _ a b := Quotient.exact hab
    exact hc.symm.trans (hb c)
  have hf0 : f = 0 := mapDomain_injOn _ hinj ((mem_supported _ _).1 hf) (by simp)
    (hx.trans mapDomain_zero.symm)
  exact ⟨a, by rw [hf0, add_zero]⟩

omit hg in
/-- **Exactness of the orbit system, prime order**: if a group of prime order `p` acts on a bounded
incidence system with exact complex of `ℤ/p`-chains, then the complex of `ℤ/p`-chains of the orbit
system is exact. -/
theorem IsExact.orbit_of_card_eq_prime : (S.orbit h).IsExact (ZMod p) := by
  have hp2 := (Fact.out : p.Prime).two_le
  have : Fact (Nat.card C).Prime := hC ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card C) rfl).exists_generator
  intro n x hx
  obtain ⟨x, rfl⟩ := orbitMk_surjective h n x
  suffices H : ∃ y, x - tauOp p g y ∈ S.cycles (ZMod p) n by
    obtain ⟨y, hy⟩ := H
    obtain ⟨z, hz⟩ := hex n _ hy
    exact ⟨(orbitMk h).chain (ZMod p) _ z, by
      rw [Hom.d_chain, hz, map_sub, orbitMk_chain_tauOp, sub_zero]⟩
  cases n with
  | zero => exact ⟨0, S.mem_cycles_zero _⟩
  | succ n =>
    rw [mem_cycles_succ, Hom.d_chain] at hx
    obtain ⟨a, ha⟩ := exists_tauOp_eq_of_orbitMk_chain_eq_zero h hC hg hx
    obtain ⟨y, hy⟩ := hex.pow_tauOp h hC hg hS (i := 1) le_rfl (by omega) (x := a)
      (by rw [pow_one, ha]; exact S.d_mem_cycles n x)
    exact ⟨y, by rw [mem_cycles_succ, map_sub, ← pow_one (tauOp p g), hy, pow_one, ha, sub_self]⟩

omit hg in
/-- **Fixed cells.** If a group of prime order `p` acts on a bounded incidence system with a single
`0`-cell and with exact complex of `ℤ/p`-chains, then some `1`-cell is fixed. (For the augmented
chain complex of a CW complex this is a fixed vertex.) -/
theorem IsExact.exists_smul_eq [Nonempty (S.cell 0)] [Subsingleton (S.cell 0)] :
    ∃ a : S.cell 1, ∀ x : C, x • a = a := by
  obtain ⟨b⟩ : Nonempty (S.cell 0) := inferInstance
  obtain ⟨e, he, hd⟩ := hex.fixedChains h hC hS (f := single b (1 : ZMod p))
    ((mem_supported _ _).2 fun _ _ _ => Subsingleton.elim _ _) (S.mem_cycles_zero _)
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, single_eq_zero] at hd
    exact one_ne_zero hd
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 he0
  exact ⟨a, (mem_supported _ _).1 he ha⟩

end PrimeOrder

section Quotient

variable {G : Type v} [Group G] [∀ n, MulAction G (S.cell n)] (h : S.IsEquivariant G)
  (N : Subgroup G) [N.Normal]

/-- The action of `G/N` on the `N`-orbits of cells. -/
instance orbitQuotientAction (n : ℕ) : MulAction (G ⧸ N) ((S.orbit (h.subgroup N)).cell n) :=
  inferInstanceAs (MulAction (G ⧸ N) (orbitRel.Quotient N (S.cell n)))

theorem mk_smul_orbitMk (g : G) (n : ℕ) (a : S.cell n) :
    (g : G ⧸ N) • (orbitMk (h.subgroup N)).toFun n a = (orbitMk (h.subgroup N)).toFun n (g • a) :=
  rfl

/-- The quotient `G/N` acts cellularly on the system of the `N`-orbits. -/
theorem IsEquivariant.quotient : (S.orbit (h.subgroup N)).IsEquivariant (G ⧸ N) where
  smul_boundary q n a := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    change (S.orbit (h.subgroup N)).boundary n
      ((orbitMk (h.subgroup N)).toFun (n + 1) (g • a)) = mapDomain _
        ((S.orbit (h.subgroup N)).boundary n ((orbitMk (h.subgroup N)).toFun (n + 1) a))
    rw [Hom.map_boundary, Hom.map_boundary, h.smul_boundary, ← mapDomain_comp, ← mapDomain_comp]
    rfl
  smul_eq_of_mem q n a ha b hb := by
    classical
    induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    change b ∈ (mapDomain (Quotient.mk (orbitRel N (S.cell n))) (S.boundary n a)).support at hb
    obtain ⟨b, hb₁, rfl⟩ := Finset.mem_image.1 (mapDomain_support hb)
    obtain ⟨m, hm⟩ : orbitRel N _ (g • a) a := Quotient.exact ha
    have hfix : ((m : G)⁻¹ * g) • a = a := by
      rw [mul_smul, ← hm]
      exact inv_smul_smul (m : G) a
    have hb' := h.smul_eq_of_mem _ n a hfix b hb₁
    refine Quotient.sound (⟨m, ?_⟩ : orbitRel N _ (g • b) b)
    rw [mul_smul, inv_smul_eq_iff] at hb'
    exact hb'.symm

/-- The orbits of `G/N` on the `N`-orbits of cells are the `G`-orbits of cells. -/
def orbitOrbitHom : Hom ((S.orbit (h.subgroup N)).orbit (h.quotient N)) (S.orbit h) where
  toFun n := quotientQuotientEquiv (S.cell n) N
  map_boundary n a := by
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    change mapDomain _ (S.boundary n a) = mapDomain _ (mapDomain _ (mapDomain _ (S.boundary n a)))
    rw [← mapDomain_comp, ← mapDomain_comp]
    rfl

theorem isExact_orbit_iff_quotient (R : Type*) [CommRing R] :
    ((S.orbit (h.subgroup N)).orbit (h.quotient N)).IsExact R ↔ (S.orbit h).IsExact R :=
  (orbitOrbitHom h N).isExact_iff fun n => (quotientQuotientEquiv (S.cell n) N).bijective

end Quotient

section PGroup

variable {p : ℕ} [Fact p.Prime]

private theorem orbit_of_card (m : ℕ) :
    ∀ {G : Type v} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {S : IncidenceSystem.{u}} [∀ n, MulAction G (S.cell n)] (h : S.IsEquivariant G),
      S.IsBounded → S.IsExact (ZMod p) → (S.orbit h).IsExact (ZMod p) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG S _ h hS hex
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact hex.orbit_of_subsingleton h
  · obtain ⟨N, hN, hNp⟩ := exists_normal_subgroup_card_eq_prime hG
    have hlt : Nat.card (G ⧸ N) < m := by
      rw [← hm, Subgroup.card_eq_card_quotient_mul_card_subgroup N, hNp]
      exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
    rw [← isExact_orbit_iff_quotient h N]
    exact ih _ hlt rfl (hG.to_quotient N)
      (h.quotient N) (hS.orbit _) (hex.orbit_of_card_eq_prime (h.subgroup N) hNp hS)

/-- **Exactness of the orbit system, `p`-groups**: if a finite `p`-group acts on a bounded incidence
system with exact complex of `ℤ/p`-chains, then the complex of `ℤ/p`-chains of the orbit system is
exact. -/
theorem IsExact.orbit_of_isPGroup {G : Type v} [Group G] [Finite G] (hG : IsPGroup p G)
    [∀ n, MulAction G (S.cell n)] (h : S.IsEquivariant G) (hS : S.IsBounded)
    (hex : S.IsExact (ZMod p)) : (S.orbit h).IsExact (ZMod p) :=
  orbit_of_card _ rfl hG h hS hex

end PGroup

section Transfer

variable {G : Type v} [Group G] [Finite G] [∀ n, MulAction G (S.cell n)] (h : S.IsEquivariant G)
  (P : Subgroup G) (R : Type*) [CommRing R]

/-- The projection from the orbits of a subgroup to the orbits of the group. -/
def orbitSubgroupHom : Hom (S.orbit (h.subgroup P)) (S.orbit h) where
  toFun n := Quotient.lift (Quotient.mk (orbitRel G (S.cell n))) fun _ _ ⟨g, hg⟩ =>
    Quotient.sound ⟨(g : G), hg⟩
  map_boundary n a := by
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    change mapDomain _ (S.boundary n a) = mapDomain _ (mapDomain _ (S.boundary n a))
    rw [← mapDomain_comp]
    rfl

/-- The sum of the projections of the translates `g⁻¹ x` to the orbits of `P`, with one `g` in each
coset `g P`. -/
private def cosetSum (n : ℕ) : (S.cell n →₀ R) →ₗ[R] ((S.orbit (h.subgroup P)).cell n →₀ R) :=
  ∑ᶠ q : G ⧸ P, (orbitMk (h.subgroup P)).chain R n ∘ₗ (h.smulHom (q.out)⁻¹).chain R n

omit [Finite G] in
private theorem cosetSum_apply [Fintype (G ⧸ P)] (n : ℕ) (x : S.cell n →₀ R) :
    cosetSum h P R n x = ∑ q : G ⧸ P, (orbitMk (h.subgroup P)).chain R n
      ((h.smulHom (q.out)⁻¹).chain R n x) := by
  rw [cosetSum, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  rfl

private theorem cosetSum_single_smul (n : ℕ) (g : G) (a : S.cell n) :
    cosetSum h P R n (single (g • a) 1) = cosetSum h P R n (single a 1) := by
  have := Fintype.ofFinite (G ⧸ P)
  rw [cosetSum_apply, cosetSum_apply]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun q => ?_
  rw [Hom.chain_single, Hom.chain_single, Hom.chain_single, Hom.chain_single]
  refine congrArg (single · (1 : R)) (Quotient.sound ?_)
  have hq : ((g⁻¹ • q).out : G ⧸ P) = ((g⁻¹ * q.out : G) : G ⧸ P) := by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hmem := QuotientGroup.eq.1 hq.symm
  refine ⟨⟨_, hmem⟩, ?_⟩
  change ((g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out) • (g⁻¹ • q).out⁻¹ • a = q.out⁻¹ • g • a
  simp only [smul_smul]
  congr 1
  group

/-- **The transfer.** For a subgroup `P` of a finite group `G` acting on an incidence system, a
cycle `x` of the orbit system of `G`, multiplied by the index of `P`, is the image of a cycle of the
orbit system of `P`. -/
theorem exists_smul_index_eq {n : ℕ} {x : (S.orbit h).cell n →₀ R}
    (hx : x ∈ (S.orbit h).cycles R n) : ∃ y ∈ (S.orbit (h.subgroup P)).cycles R n,
      (orbitSubgroupHom h P).chain R n y = (P.index : R) • x := by
  have := Fintype.ofFinite (G ⧸ P)
  -- the sum over the cosets factors through the chains of the orbits
  let L : ∀ n, ((S.orbit h).cell n →₀ R) →ₗ[R] ((S.orbit (h.subgroup P)).cell n →₀ R) := fun n =>
    linearCombination R (Quotient.lift (fun a => cosetSum h P R n (single a 1)) (by
      rintro a b ⟨c, rfl⟩
      exact cosetSum_single_smul h P R n c b))
  have hL : ∀ n (z : S.cell n →₀ R), L n ((orbitMk h).chain R n z) = cosetSum h P R n z :=
    fun n z => by
      have : L n ∘ₗ (orbitMk h).chain R n = cosetSum h P R n := by
        refine lhom_ext' fun a => LinearMap.ext_ring ?_
        refine (congrArg (L n) ((orbitMk h).chain_single n a (1 : R))).trans ?_
        exact (linearCombination_single _ _ _).trans (one_smul _ _)
      exact LinearMap.congr_fun this z
  have hd : ∀ n (z : S.cell (n + 1) →₀ R), (S.orbit (h.subgroup P)).d R n
      (cosetSum h P R (n + 1) z) = cosetSum h P R n (S.d R n z) := fun n z => by
    rw [cosetSum_apply, cosetSum_apply, map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [Hom.d_chain, Hom.d_chain]
  refine ⟨L n x, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := orbitMk_surjective h n x
    cases n with
    | zero => exact mem_cycles_zero _ _
    | succ n =>
      rw [mem_cycles_succ, Hom.d_chain] at hx
      rw [mem_cycles_succ, hL, hd, ← hL, hx, map_zero]
  · obtain ⟨x, rfl⟩ := orbitMk_surjective h n x
    rw [hL, cosetSum_apply, map_sum]
    have hq : ∀ q : G ⧸ P, (orbitSubgroupHom h P).chain R n ((orbitMk (h.subgroup P)).chain R n
        ((h.smulHom (q.out)⁻¹).chain R n x)) = (orbitMk h).chain R n x := fun q => by
      have : (orbitSubgroupHom h P).chain R n ∘ₗ (orbitMk (h.subgroup P)).chain R n ∘ₗ
          (h.smulHom (q.out)⁻¹).chain R n = (orbitMk h).chain R n := by
        refine lhom_ext' fun a => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, lsingle_apply, Hom.chain_single]
        have ha : (orbitMk h).toFun n ((q.out)⁻¹ • a) = (orbitMk h).toFun n a :=
          Quotient.sound (s := orbitRel G (S.cell n)) ⟨(q.out)⁻¹, rfl⟩
        rw [Hom.chain_single, Hom.chain_single, Hom.chain_single]
        exact congrArg (single · (1 : R)) ha
      exact LinearMap.congr_fun this x
    rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, ← Nat.cast_smul_eq_nsmul R]
    rfl

/-- If the index of the subgroup `P` is invertible in `R`, then exactness of the orbit system of `P`
implies exactness of the orbit system of `G`. -/
theorem IsExact.orbit_of_isUnit_index (hP : (S.orbit (h.subgroup P)).IsExact R)
    (hu : IsUnit (P.index : R)) : (S.orbit h).IsExact R := by
  intro n x hx
  obtain ⟨y, hy, hyx⟩ := exists_smul_index_eq h P R hx
  obtain ⟨z, rfl⟩ := hP n y hy
  obtain ⟨u, hu⟩ := hu
  refine ⟨(↑u⁻¹ : R) • (orbitSubgroupHom h P).chain R (n + 1) z, ?_⟩
  rw [map_smul, Hom.d_chain, hyx, ← hu, smul_smul, Units.inv_mul, one_smul]

end Transfer

section Finite

variable {G : Type v} [Group G] [Finite G] [∀ n, MulAction G (S.cell n)] (h : S.IsEquivariant G)

/-- **Exactness of the orbit system modulo a prime**: if a finite group acts on a bounded incidence
system with exact complex of `ℤ/p`-chains, then the complex of `ℤ/p`-chains of the orbit system is
exact. -/
theorem IsExact.orbit_zmod {p : ℕ} [Fact p.Prime] (hS : S.IsBounded) (hex : S.IsExact (ZMod p)) :
    (S.orbit h).IsExact (ZMod p) := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  refine (hex.orbit_of_isPGroup P.isPGroup (h.subgroup (P : Subgroup G)) hS).orbit_of_isUnit_index
    h P _ ?_
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  exact P.not_dvd_index

/-- **Exactness of the orbit system** (T. tom Dieck, *Transformation Groups*, III (6.12), in
cellular form): if a finite group acts on a bounded incidence system with exact integral chain
complex, then the integral chain complex of the orbit system is exact. -/
theorem IsExact.orbit (hS : S.IsBounded) (hex : S.IsExact ℤ) : (S.orbit h).IsExact ℤ := by
  -- every cycle is, up to boundaries, divisible by every positive integer
  have hdiv : ∀ m : ℕ, m ≠ 0 → ∀ n, ∀ x ∈ (S.orbit h).cycles ℤ n,
      ∃ z ∈ (S.orbit h).cycles ℤ n, ∃ y, x = (m : ℤ) • z + (S.orbit h).d ℤ n y := by
    intro m
    induction m using induction_on_primes with
    | zero => exact fun h0 => absurd rfl h0
    | one => exact fun _ n x hx => ⟨x, hx, 0, by simp⟩
    | prime_mul p m hp ih =>
      intro hpm n x hx
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨z, hz, y, rfl⟩ := ih (right_ne_zero_of_mul hpm) n x hx
      obtain ⟨z', hz', y', rfl⟩ := ((hex.zmod p).orbit_zmod h hS).exists_eq_smul_add hz
      refine ⟨z', hz', (m : ℤ) • y' + y, ?_⟩
      rw [map_add, map_smul, smul_add, smul_smul, add_assoc]
      push_cast
      rw [mul_comm (p : ℤ)]
  intro n x hx
  obtain ⟨z, hz, y, rfl⟩ := hdiv (Nat.card G) Nat.card_pos.ne' n x hx
  -- the order of the group annihilates the homology, by the transfer to the trivial subgroup
  obtain ⟨w, hw, hwz⟩ := exists_smul_index_eq h ⊥ ℤ hz
  obtain ⟨v, rfl⟩ := (hex.orbit_of_subsingleton (h.subgroup ⊥)) n w hw
  rw [Subgroup.index_bot] at hwz
  exact ⟨(orbitSubgroupHom h ⊥).chain ℤ (n + 1) v + y, by rw [map_add, Hom.d_chain, hwz]⟩

end Finite

end TopComb.IncidenceSystem
