module

public import TopComb.Index.OrbitDegreeCompact.ModelRestriction
public import TopComb.Index.OrbitDegreeCompact.TorusElements
public import TopComb.Index.OrbitDegreeCompact.WeylCoefficient
public import TopComb.Index.OrbitDegree.PGroup
public import TopComb.TransformationGroups.LocallySmoothRestrict

/-!
# Degrees of equivariant maps for torus actions

Let a compact connected commutative Lie group `A` act locally smoothly on the closed
manifold `M` and by linear isometries on `V`, where `M` and `S(V)` are connected oriented manifolds
of the same dimension. Let `φ ψ : M → S(V)` be equivariant.

* `TopComb.OrbitDegreeCompact.degree_eq_of_dim_fixed_lt`: if `dim M^A < dim S(V^A)`, the degrees of
  `φ` and `ψ` are equal;
* `TopComb.OrbitDegreeCompact.degree_sub_eq_mul_degree_fixed`: if `M^A` and `S(V^A)` are connected
  oriented manifolds of the same dimension and there is a normal model `D` for `A`, then
  `deg ψ - deg φ = α (deg ψ^A - deg φ^A)`, where `α` is the product of the two coefficients of `D`.

The proofs use subgroups of order `p` which act freely outside the fixed points of `A`, for
infinitely many primes `p`.

## References

* A. M. Kushkuley, Z. I. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
  Lecture Notes in Mathematics 1632, Springer, 1996, Corollary 3.3.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

/-! ### Fixed points of a subgroup -/

section Restrict

variable {G : Type*} [Group G] {P : Subgroup G} {M V T : Type} [TopologicalSpace M]
  [MulAction G M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup T]
  [InnerProductSpace ℝ T] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H : Subgroup G} {L : Subgroup P}

/-- The identity of `M` as a homeomorphism of the fixed sets, if `L` and `H` have the same fixed
points. -/
def sameFix (h : ∀ x : M, x ∈ fixedSubMulAction L M ↔ x ∈ fixedSubMulAction H M) :
    fixedSubMulAction L M ≃ₜ fixedSubMulAction H M :=
  (Homeomorph.refl M).subtype h

/-- The identity of `V` as an isometry of the spaces of the fixed vectors, if `L` and `H` fix the
same vectors. -/
def sameVec (h : ∀ v : V, v ∈ fixedVec (ρ.comp P.subtype) L ↔ v ∈ fixedVec ρ H) :
    fixedVec (ρ.comp P.subtype) L ≃ₗᵢ[ℝ] fixedVec ρ H :=
  isoSub LinearIsometry.id _ _ h fun b _ => ⟨b, rfl⟩

omit [TopologicalSpace M] in
theorem mem_fixed_bot (P : Subgroup G) (x : M) : x ∈ fixedSubMulAction (⊥ : Subgroup P) M ↔
    x ∈ fixedSubMulAction (⊥ : Subgroup G) M := by
  constructor <;> rintro - g hg <;> rw [Subgroup.mem_bot.mp hg, one_smul]

theorem mem_fixedVec_bot (P : Subgroup G) (v : V) :
    v ∈ fixedVec (ρ.comp P.subtype) (⊥ : Subgroup P) ↔ v ∈ fixedVec ρ (⊥ : Subgroup G) := by
  constructor <;> rintro - g hg <;> rw [Subgroup.mem_bot.mp hg, map_one] <;> rfl

omit [TopologicalSpace M] in
theorem mem_fixed_top (P : Subgroup G) (x : M) : x ∈ fixedSubMulAction (⊤ : Subgroup P) M ↔
    x ∈ fixedSubMulAction P M :=
  ⟨fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _), fun h g _ => h g g.2⟩

theorem mem_fixedVec_top (P : Subgroup G) (v : V) :
    v ∈ fixedVec (ρ.comp P.subtype) (⊤ : Subgroup P) ↔ v ∈ fixedVec ρ P :=
  ⟨fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _), fun h g _ => h g g.2⟩

/-- The degree data for the whole space as degree data for the action of a subgroup. -/
def botRow [T2Space M] (r : FixedRow ρ M (⊥ : Subgroup G)) (P : Subgroup G) :
    FixedRow (ρ.comp P.subtype) M (⊥ : Subgroup P) :=
  rowTransfer r (sameFix (mem_fixed_bot P)) (sameVec (mem_fixedVec_bot P))

/-- The degree data for the points fixed by the subgroup `P` as degree data for the action of `P`.
-/
def topRow [T2Space M] {P : Subgroup G} (r : FixedRow ρ M P) :
    FixedRow (ρ.comp P.subtype) M (⊤ : Subgroup P) :=
  rowTransfer r (sameFix (mem_fixed_top P)) (sameVec (mem_fixedVec_top P))

theorem isEquiv_subgroup {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (P : Subgroup G) :
    IsEquiv (ρ.comp P.subtype) φ := fun g x => hφ g x

/-- Equivariant maps which are related on `N` are related for each subgroup. -/
theorem related_subgroup {N : Set M} {φ ψ : C(M, sphere (0 : V) 1)} (h : Related ρ N φ ψ)
    (P : Subgroup G) : Related (ρ.comp P.subtype) N φ ψ := by
  obtain ⟨F, hF, h0, h1, hz⟩ := h
  exact ⟨F, fun g x s => hF g x s, h0, h1, hz⟩

/-- **Restriction of a normal model to a subgroup.** Let `P ≤ K` have the same fixed points in `M`
as `K` and fix the same vectors of `V`. A normal model for `K` gives a normal model for the action
of `P`, with the same coefficients in the rows of the subgroups with the same fixed points. -/
theorem exists_model_subgroup [T2Space M] [CompactSpace M] [ContinuousConstSMul G M]
    [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] {K : Subgroup G} (hPK : P ≤ K)
    (hM : ∀ x : M, x ∈ fixedSubMulAction (⊤ : Subgroup P) M ↔ x ∈ fixedSubMulAction K M)
    (hV : ∀ v : V, v ∈ fixedVec (ρ.comp P.subtype) (⊤ : Subgroup P) ↔ v ∈ fixedVec ρ K)
    {a : M} {τ : LinearTube M T K a} (D : NormalModel τ ρ) :
    ∃ (τ' : LinearTube M T (⊤ : Subgroup P) a) (D' : NormalModel τ' (ρ.comp P.subtype)),
      ∀ (H : Subgroup G) (L : Subgroup P)
        (h : ∀ x : M, x ∈ fixedSubMulAction L M ↔ x ∈ fixedSubMulAction H M)
        (h' : ∀ v : V, v ∈ fixedVec (ρ.comp P.subtype) L ↔ v ∈ fixedVec ρ H)
        (r : FixedRow ρ M H) (hg : ∀ x ∈ H, (1 : G)⁻¹ * x * 1 ∈ K),
        (rowTransfer r (sameFix h) (sameVec h')).coeff D' (g := 1)
          (fun _ _ => Subgroup.mem_top _) = r.coeff D hg := by
  let τ' : LinearTube M T (⊤ : Subgroup P) a :=
    linearTubeOfEmbedding τ.e τ.isOpenEmbedding τ.apply_zero fun g =>
      ⟨τ.rep ⟨(g : P), hPK (g : P).2⟩, fun s => τ.apply_smul _ s⟩
  let C : ChartRestriction τ ρ τ' (ρ.comp P.subtype) :=
    { j := id
      i := LinearIsometry.id
      l := LinearIsometry.id
      j_e := fun _ => rfl
      exists_mem := fun γ _ => ⟨γ, hPK γ.2, fun _ => rfl, fun _ => rfl⟩
      mem_fix := fun s => by
        rw [mem_fix_iff_smul, LinearIsometry.id_apply, mem_fix_iff_smul]
        exact hM (τ.e s)
      exists_fix := fun s _ => ⟨s, rfl⟩
      mem_fixedVec := hV
      exists_fixedVec := fun v _ => ⟨v, rfl⟩ }
  have hc (s : T) : ∃ w, C.l w = D.c (C.i s) := ⟨_, rfl⟩
  refine ⟨τ', C.model D hc, fun H L h h' r hg => ?_⟩
  refine C.coeff_model D hc r _ _ (fun _ => rfl) (fun _ => rfl) hg _ (fun s => ?_)
    fun s _ => ⟨s, rfl⟩
  rw [← τ'.smul_e_mem_iff (fun _ _ => Subgroup.mem_top _) s, ← τ.smul_e_mem_iff hg _, one_smul,
    one_smul]
  exact h (τ.e s)

/-- The dimension of the fixed directions in a chart is the dimension of the fixed set. -/
theorem _root_.TopComb.OrbitDegree.FixedRow.finrank_fix_add_one [T2Space M] {K : Subgroup G} {a : M}
    (r : FixedRow ρ M K) [FiniteDimensional ℝ T] (τ : LinearTube M T K a) :
    finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K) := by
  have h : finrank ℝ τ.fix = r.m + 1 :=
    (finrank_eq_of_isOpenEmbedding (E := r.E) τ.isOpenEmbedding_fix).trans r.finrank_eq
  rw [h, r.fact.out]

/-- The inequality of the dimensions holds at `x` if there are degree data for the isotropy group.
-/
theorem _root_.TopComb.OrbitDegree.FixedRow.dimLE [T2Space M] {x : M}
    (r : FixedRow ρ M (stabilizer G x)) : DimLE ρ x :=
  fun _ _ _ _ χ => (r.finrank_fix_add_one χ).le

end Restrict

section Torus

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A]
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction A M]
  [ContinuousSMul A M] (hM : IsLocallySmooth A M)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : A →* (V ≃ₗᵢ[ℝ] V)} (hρ : Continuous fun p : A × V => ρ p.1 p.2)
  {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) (hψ : IsEquiv ρ ψ)
  {N : Set M} (hN : IsClosed N) (hNi : ∀ g : A, ∀ x ∈ N, g • x ∈ N) (h : Related ρ N φ ψ)

include hA hM in
omit [ConnectedSpace A] [CompactSpace M] in
/-- The action of a finite subgroup is locally linear. -/
private theorem isLocallyLinear_subgroup (P : Subgroup A) [Finite P] : IsLocallyLinear P M := by
  have := hA.t2Space
  have hP : IsClosed (P : Set A) := (Set.toFinite _).isClosed
  exact (hM.subgroup hA P hP).isLocallyLinear

omit [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A] [T2Space M]
  [CompactSpace M] [ContinuousSMul A M] [TopologicalSpace M] in
/-- In a group of prime order generated by `t`, the isotropy group of a point which is not fixed by
`t` is trivial. -/
private theorem stabilizer_zpowers {p : ℕ} (hp : p.Prime) {t : A} (ht : t ^ p = 1) (x : M) :
    stabilizer (Subgroup.zpowers t) x = ⊥ ∨
      stabilizer (Subgroup.zpowers t) x = ⊤ ∧ t • x = x := by
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one ht) with ht | ht
  · obtain rfl := orderOf_eq_one_iff.mp ht
    refine Or.inr ⟨top_le_iff.mp fun g _ => ?_, one_smul A x⟩
    obtain ⟨g, hg⟩ := g
    obtain rfl : g = 1 := by simpa using hg
    exact mem_stabilizer_iff.mpr (one_smul A x)
  have hc : Nat.card (Subgroup.zpowers t) = p := by rw [Nat.card_zpowers, ht]
  have : Fact (Nat.card (Subgroup.zpowers t)).Prime := ⟨hc ▸ hp⟩
  refine (Subgroup.eq_bot_or_eq_top_of_prime_card (stabilizer (Subgroup.zpowers t) x)).imp_right
    fun h => ⟨h, ?_⟩
  have h' : (⟨t, Subgroup.mem_zpowers t⟩ : Subgroup.zpowers t) ∈
      stabilizer (Subgroup.zpowers t) x := h ▸ Subgroup.mem_top _
  exact h'

omit [TopologicalSpace A] [CompactSpace A] [ConnectedSpace A] in
private theorem finite_zpowers_isPGroup {p : ℕ} (hp : p.Prime) {t : A} (ht : t ^ p = 1) :
    Finite (Subgroup.zpowers t) ∧ IsPGroup p (Subgroup.zpowers t) := by
  have h : orderOf t ∣ p := orderOf_dvd_of_pow_eq_one ht
  have := Fact.mk hp
  refine ⟨Nat.finite_of_card_ne_zero ?_, ?_⟩
  · rw [Nat.card_zpowers]
    exact ne_zero_of_dvd_ne_zero hp.ne_zero h
  · obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp (m := 1)).mp (h.trans (pow_one p).symm.dvd)
    exact IsPGroup.of_card (n := k) ((Nat.card_zpowers t).trans hk)

/-- An integer which is divisible by arbitrarily large primes is zero. -/
private theorem eq_zero_of_primes {a : ℤ} (h : ∀ n : ℕ, ∃ p : ℕ, n < p ∧ (p : ℤ) ∣ a) : a = 0 := by
  obtain ⟨p, hp, hd⟩ := h a.natAbs
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hp)

include hA hM hρ hN hNi h

/-- **Equality of the degrees for a torus.** Suppose that the dimension of `M^A` is smaller than
that of the unit sphere of `V^A`, or that all points of `M^A` are contained in the closed invariant
set `N`. Two equivariant maps which are related on `N` have the same degree. -/
theorem degree_eq_of_dim_fixed_lt (r : FixedRow ρ M (⊥ : Subgroup A))
    (hd : ∀ x ∉ N, x ∈ fixedSubMulAction (⊤ : Subgroup A) M → ∀ n : ℕ,
      (n : WithBot ℕ∞) ≤ coveringDim (fixedSubMulAction (⊤ : Subgroup A) M) →
        n + 1 < finrank ℝ (fixedVec ρ (⊤ : Subgroup A))) :
    r.deg φ hφ = r.deg ψ hψ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_primes fun n => ?_
  obtain ⟨p, t, hp, hn, ht, htM, -⟩ := exists_element_of_prime_order hA hM hρ n
  have := Fact.mk hp
  let P := Subgroup.zpowers t
  obtain ⟨hfin, hP⟩ := finite_zpowers_isPGroup hp ht
  have hL := isLocallyLinear_subgroup hA hM P
  have : MetrizableSpace M := metrizableSpace_of_isLocallySmooth hA hM
  -- the strict inequality at the fixed points
  have hlt (x : M) (hxN : x ∉ N) (hx : t • x = x) (S : Type) (_ : NormedAddCommGroup S)
      (_ : InnerProductSpace ℝ S) (_ : FiniteDimensional ℝ S)
      (χ : LinearTube M S (stabilizer P x) x) (hst : stabilizer P x = ⊤) :
      finrank ℝ χ.fix + 1 < finrank ℝ (fixedVec (ρ.comp P.subtype) (stabilizer P x)) := by
    have hxA : x ∈ fixedSubMulAction (⊤ : Subgroup A) M := fun g _ => htM x hx g
    let e := (toEuclidean (E := χ.fix)).symm
    let f : fixedSubMulAction (stabilizer P x) M → fixedSubMulAction (⊤ : Subgroup A) M :=
      fun y => ⟨y, fun g _ => htM y (y.2 ⟨t, Subgroup.mem_zpowers t⟩
        (hst ▸ Subgroup.mem_top _)) g⟩
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
    have h₁ := IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding hf (m := finrank ℝ χ.fix)
      ⟨_, χ.isOpenEmbedding_fix.comp e.toHomeomorph.isOpenEmbedding, mem_range_self 0⟩
    refine (hd x hxN hxA _ h₁).trans_le (Submodule.finrank_mono fun v hv g _ => ?_)
    exact hv g (Subgroup.mem_top _)
  have hdle (x : M) (hxN : x ∉ N) : DimLE (ρ.comp P.subtype) x := by
    rcases stabilizer_zpowers hp ht x with hx | ⟨hx, hx'⟩
    · have r' := botRow r P
      rw [← hx] at r'
      exact r'.dimLE
    · intro S i₁ i₂ i₃ χ
      exact (hlt x hxN hx' S i₁ i₂ i₃ χ hx).le
  have key := degree_modEq_of_not_dimEq hP hL (isEquiv_subgroup hφ P) (isEquiv_subgroup hψ P) hN
    (fun g => hNi g) (related_subgroup h P) hdle (fun x hxN hx => by
      rintro ⟨S, i₁, i₂, i₃, χ, hχ⟩
      have hx' : (⟨t, Subgroup.mem_zpowers t⟩ : P) ∈ stabilizer P x := hx ▸ Subgroup.mem_top _
      exact (hlt x hxN hx' S i₁ i₂ i₃ χ hx).ne hχ) (botRow r P)
  have hdeg {χ : C(M, sphere (0 : V) 1)} (hχ : IsEquiv ρ χ) :
      (botRow r P).deg χ (isEquiv_subgroup hχ P) = r.deg χ hχ :=
    rowTransfer_deg r _ _ hχ _ fun _ => rfl
  rw [hdeg hφ, hdeg hψ] at key
  exact ⟨p, hn, key.symm.dvd⟩

/-- **The degree formula for a torus.** Let `D` be a normal model for `A` in a chart of `M`, let `r`
be the degree data of `M`, and let `r'` be the degree data of the fixed set `M^A`. For equivariant
maps `φ` and `ψ` which are related on the closed invariant set `N`, the difference of the degrees is
the difference of the degrees on `M^A` multiplied by the coefficients of `D`. -/
theorem degree_sub_eq_mul_degree_fixed (r : FixedRow ρ M (⊥ : Subgroup A))
    (r' : FixedRow ρ M (⊤ : Subgroup A)) {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {a : M} {τ : LinearTube M T (⊤ : Subgroup A) a}
    (D : NormalModel τ ρ) :
    r.deg ψ hψ - r.deg φ hφ =
      r'.coeff D (g := 1) (fun _ _ => Subgroup.mem_top _) *
        r.coeff D (g := 1) (fun _ _ => Subgroup.mem_top _) * (r'.deg ψ hψ - r'.deg φ hφ) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_primes fun n => ?_
  obtain ⟨p, t, hp, hn, ht, htM, htV⟩ := exists_element_of_prime_order hA hM hρ n
  have := Fact.mk hp
  let P := Subgroup.zpowers t
  have htP : (⟨t, Subgroup.mem_zpowers t⟩ : P) ∈ (⊤ : Subgroup P) := Subgroup.mem_top _
  obtain ⟨hfin, hP⟩ := finite_zpowers_isPGroup hp ht
  have hL := isLocallyLinear_subgroup hA hM P
  have hfM (x : M) : x ∈ fixedSubMulAction (⊤ : Subgroup P) M ↔
      x ∈ fixedSubMulAction (⊤ : Subgroup A) M :=
    ⟨fun hx g _ => htM x (hx _ htP) g, fun hx g _ => hx g (Subgroup.mem_top _)⟩
  have hfV (v : V) : v ∈ fixedVec (ρ.comp P.subtype) (⊤ : Subgroup P) ↔
      v ∈ fixedVec ρ (⊤ : Subgroup A) :=
    ⟨fun hv g _ => htV v (hv _ htP) g, fun hv g _ => hv g (Subgroup.mem_top _)⟩
  let R := botRow r P
  let R' : FixedRow (ρ.comp P.subtype) M (⊤ : Subgroup P) :=
    rowTransfer r' (sameFix hfM) (sameVec hfV)
  have hdle (x : M) : DimLE (ρ.comp P.subtype) x := by
    rcases stabilizer_zpowers hp ht x with hx | ⟨hx, -⟩
    · have r₁ := R
      rw [← hx] at r₁
      exact r₁.dimLE
    · have r₁ := R'
      rw [← hx] at r₁
      exact r₁.dimLE
  -- the restriction of the model
  obtain ⟨τ', D', hD'⟩ := exists_model_subgroup (fun _ _ => Subgroup.mem_top _) hfM hfV D
  have key := degree_sub_modEq_mul hP hL (isEquiv_subgroup hφ P) (isEquiv_subgroup hψ P) hN
    (fun g => hNi g) (related_subgroup h P) (fun x _ => hdle x) D' R R'
  have h₁ : R.orbitCoeff D' = r.coeff D (g := 1) (fun _ _ => Subgroup.mem_top _) := by
    rw [FixedRow.orbitCoeff_top]
    exact hD' _ _ (mem_fixed_bot P) (mem_fixedVec_bot P) r _
  have h₂ : R'.orbitCoeff D' = r'.coeff D (g := 1) (fun _ _ => Subgroup.mem_top _) := by
    rw [FixedRow.orbitCoeff_top]
    exact hD' _ _ hfM hfV r' _
  have hdeg {χ : C(M, sphere (0 : V) 1)} (hχ : IsEquiv ρ χ) :
      R.deg χ (isEquiv_subgroup hχ P) = r.deg χ hχ :=
    rowTransfer_deg r _ _ hχ _ fun _ => rfl
  have hdeg' {χ : C(M, sphere (0 : V) 1)} (hχ : IsEquiv ρ χ) :
      R'.deg χ (isEquiv_subgroup hχ P) = r'.deg χ hχ :=
    rowTransfer_deg r' _ _ hχ _ fun _ => rfl
  rw [hdeg hψ, hdeg hφ, hdeg' hψ, hdeg' hφ, h₁, h₂] at key
  exact ⟨p, hn, key.symm.dvd⟩

end Torus

end TopComb.OrbitDegreeCompact
