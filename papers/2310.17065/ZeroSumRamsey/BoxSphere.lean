module

public import ZeroSumRamsey.LinearBox
public import TopComb.Prime.DomainJoin
public import TopComb.Volovikov.Ozaydin
public import TopComb.Volovikov.Representation
public import TopComb.Volovikov.FreeRepresentation
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Theorem 1.1, Theorem 2.4, and the Erdős–Ginzburg–Ziv theorem for primes

* The deleted join `(Δ_M)^{*G}_Δ` is the image of the join `G^{*(M+1)}` of `M + 1` copies of the
  discrete space `G` (`groupJoinCx`, `groupJoinToJoin`), which is `(M − 1)`-connected
  (`isNConnected_groupJoinCx`); `G` acts by left multiplication on each copy.
* `theorem_2_4`: Theorem 2.4 for the elementary abelian group `(ℤ/p)^k`, from Volovikov's theorem
  (`TopComb.exists_eq_zero_of_representation`).
* `cPerpToRoots`: the equivariant linear map `ℂ^⊥[ℤ/p] → ℂ^{p−1}` given by the Fourier
  coefficients at the nonzero frequencies; it is injective on `ℂ^⊥[ℤ/p]` (`ZMod.dft`).
* `theorem_1_1`: Theorem 1.1, from the map of Theorem 3.1 (`boxMap`), composed with
  `cPerpToRoots` and normalized.
* `egz_prime`: the Erdős–Ginzburg–Ziv theorem for primes, from Theorem 1.1, since the box complex
  of the complete `p`-uniform hypergraph on `2p − 1` vertices contains the `(2p − 3)`-connected
  deleted join `(Δ_{2p−2})^{*p}_Δ`, and Dold's theorem
  (`TopComb.exists_eq_zero_of_freeRepresentation`).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-! ## The deleted join as a join of copies of `G` -/

section GroupJoin

variable {G : Type} [Group G] [Fintype G] {M : ℕ}

/-- The join `G^{*(M+1)}` of `M + 1` copies of the discrete space `G`; the vertex `⟨v, g⟩` is the
point `g` of the `v`-th copy. -/
abbrev groupJoinCx (G : Type) (M : ℕ) : AbstractSimplicialComplex (Σ _ : Fin (M + 1), G) :=
  TauCeti.indexedJoin fun _ : Fin (M + 1) => G

/-- `G` acts on the join by left multiplication in each copy. -/
instance groupJoinCx_isSimplicialAction : (groupJoinCx G M).IsSimplicialAction G := by
  refine ⟨fun g σ hσ ↦ ?_⟩
  rw [TauCeti.mem_indexedJoin_iff] at hσ ⊢
  refine ⟨hσ.1.map, fun v hv w hw hvw ↦ ?_⟩
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
  exact congrArg (g • ·) (hσ.2 hv' hw' hvw)

omit [Fintype G] in
/-- The join `G^{*(M+2)}` is `M`-connected. -/
theorem isNConnected_groupJoinCx :
    TopologicalSpace.IsNConnected M (groupJoinCx G (M + 1)).Realization := by
  have : Nonempty G := ⟨1⟩
  exact isConnBelow_succ_iff_isNConnected.mp
    (TopologicalSpace.isConnBelow_indexedJoin_realization_succ (n := M + 1)
      (fun _ : Fin (M + 2) => G))

/-- The map `G^{*(M+1)} → (Δ_M)^{*G}_Δ`, `x ↦ (g ↦ (v ↦ x_{⟨v, g⟩}))`. -/
def groupJoinToJoin (x : (groupJoinCx G M).Realization) : G → Fin (M + 1) → ℝ :=
  fun g v => x.1 ⟨v, g⟩

omit [Group G] [Fintype G] in
theorem continuous_groupJoinToJoin : Continuous (groupJoinToJoin (G := G) (M := M)) := by
  refine continuous_pi fun g => continuous_pi fun v => ?_
  exact (continuous_apply (⟨v, g⟩ : Σ _ : Fin (M + 1), G)).comp
    (AbstractSimplicialComplex.continuous_realization_coe _)

omit [Group G] in
theorem groupJoinToJoin_mem (x : (groupJoinCx G M).Realization) :
    groupJoinToJoin x ∈ groupDeletedJoin G (Fin (M + 1)) := by
  refine ⟨fun g v => AbstractSimplicialComplex.Realization.nonneg _ x _, ?_, ?_⟩
  · have h := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
    rw [Finset.sum_comm]
    exact h
  · intro g h hgh
    rw [disjoint_supp_iff]
    intro v
    rcases TauCeti.realization_apply_eq_zero_of_fst_eq (x := x)
        (v := ⟨v, g⟩) (w := ⟨v, h⟩) rfl (fun h' => hgh (eq_of_heq (Sigma.mk.inj h').2)) with
      h' | h'
    · simp [groupJoinToJoin, h']
    · simp [groupJoinToJoin, h']

omit [Fintype G] in
theorem groupJoinToJoin_smul (g : G) (x : (groupJoinCx G M).Realization) :
    let _ := (groupJoinCx G M).realizationMulAction G
    groupJoinToJoin (g • x) = partShift g (groupJoinToJoin x) := by
  intro _
  funext h v
  have hv : (⟨v, h⟩ : Σ _ : Fin (M + 1), G) = g • ⟨v, g⁻¹ * h⟩ := by
    rw [Sigma.smul_mk, smul_eq_mul, mul_inv_cancel_left]
  rw [groupJoinToJoin, AbstractSimplicialComplex.realizationMulAction_smul_val, hv,
    Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  rfl

/-- Pull an equivariant map on the deleted join back to the join `G^{*(M+2)}`. -/
theorem groupJoinToJoin_equivariant {E : Type*} (σ : G → E → E) (f : (G → Fin (M + 2) → ℝ) → E)
    (hfe : ∀ g, ∀ x ∈ groupDeletedJoin G (Fin (M + 2)), f (partShift g x) = σ g (f x))
    (g : G) (x : (groupJoinCx G (M + 1)).Realization) :
    let _ := (groupJoinCx G (M + 1)).realizationMulAction G
    f (groupJoinToJoin (g • x)) = σ g (f (groupJoinToJoin x)) := by
  intro _
  rw [groupJoinToJoin_smul, hfe g _ (groupJoinToJoin_mem x)]

/-- **Dold's theorem on the deleted join** `(Δ_{m−1})^{*G}_Δ`: for a nontrivial finite group `G`
and a representation `V` of dimension less than `m`, free away from `0`, every continuous map
from the deleted join that is equivariant there has a zero. -/
theorem exists_zero_groupDeletedJoin_of_free [Nontrivial G] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfree : ∀ (g : G) (v : V), v ≠ 0 → ρ g v = v → g = 1) {m : ℕ} (hm : 2 ≤ m)
    (hdim : Module.finrank ℝ V + 1 ≤ m) (f : (G → Fin m → ℝ) → V)
    (hf : ContinuousOn f (groupDeletedJoin G (Fin m)))
    (hfe : ∀ g, ∀ x ∈ groupDeletedJoin G (Fin m), f (partShift g x) = ρ g (f x)) :
    ∃ x ∈ groupDeletedJoin G (Fin m), f x = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 2 := ⟨m - 2, by omega⟩
  let _ := (groupJoinCx G (M + 1)).realizationMulAction G
  have : ContinuousConstSMul G (groupJoinCx G (M + 1)).Realization :=
    (groupJoinCx G (M + 1)).continuousConstSMul_realization G
  obtain ⟨x, hx⟩ := exists_eq_zero_of_freeRepresentation ρ hfree (n := M) (by omega)
    isNConnected_groupJoinCx (hf.comp_continuous continuous_groupJoinToJoin groupJoinToJoin_mem)
    (groupJoinToJoin_equivariant (fun g => ρ g) f hfe)
  exact ⟨_, groupJoinToJoin_mem x, hx⟩

end GroupJoin

/-! ## Theorem 2.4 -/

/-- **Theorem 2.4**, for the elementary abelian group `(ℤ/p)^k`, written multiplicatively. Let
`m ≥ 2`, `k ≥ 1`, `p` prime, and let `U` be a real `(m − 1)`-dimensional representation of
`(ℤ/p)^k` whose only fixed vector is the origin. Then there is no continuous equivariant map
`(Δ_{m−1})^{*p^k}_Δ → S(U)`; a map to `S(U)` is recorded as a map to `U ∖ 0` (radial
projection). -/
theorem theorem_2_4 {p m k : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) (_hk : 1 ≤ k) {U : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (ρ : Representation ℝ (Multiplicative (Fin k → ZMod p)) U)
    (hfix : ∀ u, (∀ g, ρ g u = u) → u = 0) (hdim : Module.finrank ℝ U = m - 1) :
    ¬ ∃ f : (Multiplicative (Fin k → ZMod p) → Fin m → ℝ) → U,
      ContinuousOn f (groupDeletedJoin _ (Fin m)) ∧
      (∀ x ∈ groupDeletedJoin _ (Fin m), f x ≠ 0) ∧
      ∀ g, ∀ x ∈ groupDeletedJoin _ (Fin m), f (partShift g x) = ρ g (f x) := by
  rintro ⟨f, hfc, hf0, hfe⟩
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 2 := ⟨m - 2, by omega⟩
  let G := Multiplicative (Fin k → ZMod p)
  let _ := (groupJoinCx G (M + 1)).realizationMulAction G
  have : ContinuousConstSMul G (groupJoinCx G (M + 1)).Realization :=
    (groupJoinCx G (M + 1)).continuousConstSMul_realization G
  have hexp : ∀ g : G, g ^ p = 1 := by
    intro g
    apply Multiplicative.toAdd.injective
    funext i
    change (p • Multiplicative.toAdd g) i = 0
    simp
  have hconn : TopologicalSpace.IsNConnected (Module.finrank ℝ U - 1)
      (groupJoinCx G (M + 1)).Realization := by
    rw [hdim, show M + 2 - 1 - 1 = M by omega]
    exact isNConnected_groupJoinCx
  obtain ⟨x, hx⟩ := exists_eq_zero_of_representation (p := p) (fun a b : G => mul_comm a b) hexp
    ρ hfix hconn (hfc.comp_continuous continuous_groupJoinToJoin groupJoinToJoin_mem)
    (groupJoinToJoin_equivariant (fun g => ρ g) f hfe)
  exact hf0 _ (groupJoinToJoin_mem x) hx

/-! ## From `ℂ^⊥[ℤ/p]` to `ℂ^{p−1}` -/

section Roots

variable {p : ℕ} [NeZero p]

variable (p) in
/-- The Fourier coefficients at the nonzero frequencies: `z ↦ (∑_k ζ^{k(j+1)} z_k)_j`. -/
def cPerpToRoots : (Multiplicative (ZMod p) → ℂ) →ₗ[ℝ] EuclideanSpace ℂ (Fin (p - 1)) where
  toFun z := WithLp.toLp 2 fun j =>
    ∑ k, ZMod.stdAddChar (Multiplicative.toAdd k * (((j : ℕ) + 1 : ℕ) : ZMod p)) * z k
  map_add' z w := by
    ext j
    simp [mul_add, sum_add_distrib]
  map_smul' a z := by
    ext j
    simp only [Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    ring

theorem cPerpToRoots_apply (z : Multiplicative (ZMod p) → ℂ) (j : Fin (p - 1)) :
    cPerpToRoots p z j =
      ∑ k, ZMod.stdAddChar (Multiplicative.toAdd k * (((j : ℕ) + 1 : ℕ) : ZMod p)) * z k := rfl

/-- `cPerpToRoots` is equivariant. -/
theorem cPerpToRoots_partShift (a : Multiplicative (ZMod p)) (z : Multiplicative (ZMod p) → ℂ) :
    cPerpToRoots p (partShift a z) = rootRep p a (cPerpToRoots p z) := by
  ext j
  rw [cPerpToRoots_apply, rootRep_apply, cPerpToRoots_apply, mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft a)]
  refine sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_mulLeft, partShift_apply, inv_mul_cancel_left, toAdd_mul, add_mul,
    AddChar.map_add_eq_mul]
  ring

/-- `cPerpToRoots` is injective on `ℂ^⊥[ℤ/p]`. -/
theorem eq_zero_of_cPerpToRoots_eq_zero {z : Multiplicative (ZMod p) → ℂ} (hz : z ∈ cPerp _)
    (h0 : cPerpToRoots p z = 0) : z = 0 := by
  let w : ZMod p → ℂ := fun k => z (Multiplicative.ofAdd k)
  have hdft : ZMod.dft w = 0 := by
    funext l
    by_cases hl : l = 0
    · subst hl
      rw [ZMod.dft_apply_zero, Pi.zero_apply]
      have := mem_cPerp.mp hz
      rw [← this]
      exact Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl
    · have hval : 1 ≤ (-l).val := by
        rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero, neg_eq_zero]
        exact hl
      have hlt : (-l).val - 1 < p - 1 := by
        have := ZMod.val_lt (-l)
        omega
      have hj := congrArg (fun y : EuclideanSpace ℂ (Fin (p - 1)) => y ⟨_, hlt⟩) h0
      simp only [cPerpToRoots_apply, PiLp.zero_apply] at hj
      have hcast : ((((-l).val - 1 + 1 : ℕ)) : ZMod p) = -l := by
        rw [Nat.sub_add_cancel hval, ZMod.natCast_zmod_val]
      rw [ZMod.dft_apply, Pi.zero_apply, ← hj]
      refine Fintype.sum_equiv Multiplicative.ofAdd _ _ fun k => ?_
      simp only [hcast, smul_eq_mul, toAdd_ofAdd, mul_neg, w]
  have hw : w = 0 := by
    have := congrArg (ZMod.dft.symm) hdft
    simpa using this
  funext k
  exact congrFun hw (Multiplicative.toAdd k)

end Roots

/-! ## Theorem 1.1 -/

/-- A hyperedge that is zero-sum for `ofAdd ∘ c` has color sum `0`. -/
theorem sum_eq_zero_of_isZeroSum {p : ℕ} {V : Type*} (c : V → ZMod p) {e : Finset V}
    (h : IsZeroSum (fun v => Multiplicative.ofAdd (c v)) e) : ∑ v ∈ e, c v = 0 := by
  obtain ⟨σ, hσ⟩ := h
  rw [List.prod_ofFn] at hσ
  have h1 : ∑ i, c (σ i) = 0 := by
    have := congrArg Multiplicative.toAdd hσ
    simpa [toAdd_prod] using this
  rw [← Finset.sum_coe_sort e, ← σ.sum_comp]
  exact h1

/-- **Theorem 1.1.** Let `p` be a prime and `H` a `p`-uniform hypergraph. If there is no
`ℤ/p`-equivariant map `B(H) → S^{2p−3}`, then every `ℤ/p`-coloring of `H` has a zero-sum
hyperedge. Here `ℤ/p` is written multiplicatively, and `S^{2p−3}` is the unit sphere of `ℂ^{p−1}`
with the diagonal action of the nontrivial `p`-th roots of unity (`rootRep`). -/
theorem theorem_1_1 {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] [DecidableEq V]
    (H : Set (Finset V)) (hH : ∀ e ∈ H, e.card = p)
    (hno : ¬ ∃ f : (Multiplicative (ZMod p) → V → ℝ) → EuclideanSpace ℂ (Fin (p - 1)),
      ContinuousOn f (boxCx (Multiplicative (ZMod p)) H) ∧
      Set.MapsTo f (boxCx (Multiplicative (ZMod p)) H) (Metric.sphere 0 1) ∧
      ∀ k, ∀ x ∈ boxCx (Multiplicative (ZMod p)) H, f (partShift k x) = rootRep p k (f x))
    (c : V → ZMod p) : ∃ e ∈ H, ∑ v ∈ e, c v = 0 := by
  classical
  by_contra hc
  push Not at hc
  apply hno
  let c' : V → Multiplicative (ZMod p) := fun v => Multiplicative.ofAdd (c v)
  have hH' : ∀ e ∈ H, e.card = Fintype.card (Multiplicative (ZMod p)) := by
    intro e he
    rw [Fintype.card_multiplicative, ZMod.card, hH e he]
  let L := (cPerpToRoots p).comp (boxMap c')
  have hL0 : ∀ x ∈ boxCx (Multiplicative (ZMod p)) H, L x ≠ 0 := by
    intro x hx h0
    have hb := eq_zero_of_cPerpToRoots_eq_zero (mem_cPerp.mpr (sum_boxMap c' x)) h0
    obtain ⟨e, he, hz⟩ := exists_zeroSum_of_boxMap_eq_zero c' hH' hx hb
    exact hc e he (sum_eq_zero_of_isZeroSum c hz)
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  refine ⟨fun x => ‖L x‖⁻¹ • L x, ?_, fun x hx => ?_, fun k x hx => ?_⟩
  · exact ((hLc.norm.continuousOn).inv₀ fun x hx => norm_ne_zero_iff.mpr (hL0 x hx)).smul
      hLc.continuousOn
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hL0 x hx))]
  · have hLk : L (partShift k x) = rootRep p k (L x) := by
      simp only [L, LinearMap.comp_apply, boxMap_partShift, cPerpToRoots_partShift]
    simp only [hLk, norm_rootRep, map_smul]

/-! ## The Erdős–Ginzburg–Ziv theorem for primes -/

theorem finrank_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
    Fintype.card_fin]

/-- The **Erdős–Ginzburg–Ziv theorem for primes**, as recovered from Theorem 1.1 in §1.1: the
box complex of the complete `p`-uniform hypergraph on `[2p − 1]` contains the deleted join
`(Δ_{2p−2})^{*p}_Δ`, which has no equivariant map to `S^{2p−3}` by Dold's theorem. -/
theorem egz_prime {p : ℕ} [hp : Fact p.Prime] (a : Fin (2 * p - 1) → ZMod p) :
    ∃ s : Finset (Fin (2 * p - 1)), s.card = p ∧ ∑ i ∈ s, a i = 0 := by
  classical
  have h2 := hp.out.two_le
  refine theorem_1_1 {e : Finset (Fin (2 * p - 1)) | e.card = p} (fun e he => he) ?_ a
  rintro ⟨f, hfc, hfs, hfe⟩
  have hsub : groupDeletedJoin (Multiplicative (ZMod p)) (Fin (2 * p - 1)) ⊆
      boxCx (Multiplicative (ZMod p)) {e : Finset (Fin (2 * p - 1)) | e.card = p} :=
    groupDeletedJoin_subset_boxCx fun e he => by
      simpa [Fintype.card_multiplicative, ZMod.card] using he
  obtain ⟨x, hx, hx0⟩ := exists_zero_groupDeletedJoin_of_free (rootRep p) rootRep_free
    (by omega) (by rw [finrank_euclideanSpace_complex]; omega) f (hfc.mono hsub)
    (fun g x hx => hfe g x (hsub hx))
  have := hfs (hsub hx)
  rw [hx0, mem_sphere_zero_iff_norm, norm_zero] at this
  exact zero_ne_one this

end ZeroSumRamsey
