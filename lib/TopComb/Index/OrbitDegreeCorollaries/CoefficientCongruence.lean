module

public import TopComb.Index.OrbitDegreeCorollaries.Collapse
public import TopComb.Index.OrbitDegreeCorollaries.ModelComparison

/-!
# Congruences for the coefficients of normal models

Let `H ⊆ K` be subgroups of a finite group, let `D` be a normal model in a linear chart for `K`, and
let `Q` be a subgroup of `K` which contains `H` as a normal subgroup. A `Q`-equivariant map
`F : T^H × ℝ → V^H` which vanishes only at the origin, and which is equal to `A ∘ f` along
`T^K × ℝ`, has the local degree `α(K, H) deg f` modulo `|Q / H|`, up to the sign of the row. Here
the isotropy groups in `Q` of the vectors of `T^H` outside `T^K` are assumed to be `H`, or to have a
fixed space in `T × ℝ` of smaller dimension than in `V`. It follows that the coefficients of two
normal models satisfy the congruences of Corollary 3.8 in Kushkuley and Balanov, *Geometric Methods
in Degree Theory for Equivariant Maps* (pp. 52 and 74).

* `TopComb.OrbitDegree.FixedRow.coeff_mul_localDegree_modEq`: the congruence for `F`;
* `TopComb.OrbitDegree.FixedRow.coeff_mul_coeff_modEq`: the congruence for the products of the
  coefficients.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T K a} {H Q : Subgroup G}

/-! ### The action of a subgroup which normalizes `H` -/

section Slice

omit [FiniteDimensional ℝ V] in
/-- The elements which normalize `H` preserve the vectors fixed by `H`. -/
theorem rep_mem_fixedVec_of_normalizer (hQ : Q ≤ Subgroup.normalizer (H : Set G)) (q : Q) {v : V}
    (hv : v ∈ fixedVec ρ H) : ρ q v ∈ fixedVec ρ H := fun h hh => by
  have h₁ : (q : G)⁻¹ * h * q ∈ H := by
    have := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (H : Set G)).inv_mem (hQ q.2))
      h).mp hh
    simpa using this
  have h₂ := hv _ h₁
  conv_rhs => rw [← h₂]
  rw [← rep_mul_apply, ← rep_mul_apply]
  simp only [mul_assoc, mul_inv_cancel_left]

omit [T2Space M] [ContinuousConstSMul G M] [FiniteDimensional ℝ T] in
/-- The elements of `K` which normalize `H` preserve the `H`-fixed directions of the chart. -/
theorem LinearTube.rep_mem_fixAt (τ : LinearTube M T K a) (hQK : Q ≤ K)
    (hQ : Q ≤ Subgroup.normalizer (H : Set G)) (q : Q) {t : T} (ht : t ∈ τ.fixAt H 1) :
    τ.rep (Subgroup.inclusion hQK q) t ∈ τ.fixAt H 1 := by
  have h₀ (k : K) : (k : G) ∈ H ↔ (1 : G) * k * 1⁻¹ ∈ H := by simp
  intro k hk
  have hk' : (k : G) ∈ H := (h₀ k).mpr hk
  let q' : K := Subgroup.inclusion hQK q
  have h₁ : ((q'⁻¹ * k * q' : K) : G) ∈ H := by
    have := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (H : Set G)).inv_mem (hQ q.2))
      k).mp hk'
    simpa [q'] using this
  have h₂ := ht _ ((h₀ _).mp h₁)
  change τ.rep k (τ.rep q' t) = τ.rep q' t
  conv_rhs => rw [← h₂]
  rw [← rep_mul_apply, ← rep_mul_apply]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The action on the sum of `ℝ` and of the `H`-fixed directions of the chart. -/
def LinearTube.sliceRep (τ : LinearTube M T K a) (hQK : Q ≤ K)
    (hQ : Q ≤ Subgroup.normalizer (H : Set G)) :
    Q →* (WithLp 2 (ℝ × τ.fixAt H 1) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × τ.fixAt H 1)) :=
  suspensionRep (restrictInvariant (τ.rep.comp (Subgroup.inclusion hQK)) (τ.fixAt H 1)
    fun q _ ht => τ.rep_mem_fixAt hQK hQ q ht)

/-- The action on the vectors fixed by `H`. -/
def valueRep (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hQ : Q ≤ Subgroup.normalizer (H : Set G)) :
    Q →* (fixedVec ρ H ≃ₗᵢ[ℝ] fixedVec ρ H) :=
  restrictInvariant (ρ.comp Q.subtype) (fixedVec ρ H) fun q _ hv =>
    rep_mem_fixedVec_of_normalizer hQ q hv

omit [T2Space M] [ContinuousConstSMul G M] in
/-- The dimension of the fixed vectors in the sum of `ℝ` and of the `H`-fixed directions. -/
theorem LinearTube.finrank_fixedVec_sliceRep (τ : LinearTube M T K a) (hQK : Q ≤ K)
    (hQ : Q ≤ Subgroup.normalizer (H : Set G)) {J : Subgroup G} (hHJ : H ≤ J) (hJQ : J ≤ Q) :
    finrank ℝ (fixedVec (τ.sliceRep hQK hQ) (J.subgroupOf Q)) = finrank ℝ (τ.fixAt J 1) + 1 := by
  rw [LinearTube.sliceRep, finrank_fixedVec_suspensionRep, finrank_fixedVec_restrictInvariant]
  suffices h : τ.fixAt H 1 ⊓ fixedVec (τ.rep.comp (Subgroup.inclusion hQK)) (J.subgroupOf Q) =
      τ.fixAt J 1 by rw [h]
  ext t
  have h₀ (J : Subgroup G) (k : K) : (1 : G) * k * 1⁻¹ ∈ J ↔ (k : G) ∈ J := by simp
  constructor
  · rintro ⟨-, h₂⟩ k hk
    have hk' : (k : G) ∈ J := (h₀ J k).mp hk
    exact h₂ ⟨k, hJQ hk'⟩ hk'
  · intro ht
    exact ⟨fun k hk => ht k ((h₀ J k).mpr (hHJ ((h₀ H k).mp hk))),
      fun q hq => ht (Subgroup.inclusion hQK q) ((h₀ J _).mpr hq)⟩

omit [FiniteDimensional ℝ V] in
/-- The dimension of the fixed vectors in `V^H`. -/
theorem finrank_fixedVec_valueRep (hQ : Q ≤ Subgroup.normalizer (H : Set G)) {J : Subgroup G}
    (hHJ : H ≤ J) (hJQ : J ≤ Q) :
    finrank ℝ (fixedVec (valueRep ρ hQ) (J.subgroupOf Q)) = finrank ℝ (fixedVec ρ J) := by
  refine (finrank_fixedVec_restrictInvariant (ρ.comp Q.subtype) (fixedVec ρ H) _ _).trans ?_
  suffices h : fixedVec ρ H ⊓ fixedVec (ρ.comp Q.subtype) (J.subgroupOf Q) = fixedVec ρ J by rw [h]
  ext v
  exact ⟨fun h j hj => h.2 ⟨j, hJQ hj⟩ hj, fun h => ⟨fun k hk => h k (hHJ hk), fun q hq => h q hq⟩⟩

end Slice

/-! ### The congruences -/

namespace FixedRow

variable [CompactSpace M] (r : FixedRow ρ M H)

/-- **Congruence for a map which extends a map of `T^K × ℝ`.** Let `H ⊆ Q ⊆ K`, with `H` normal in
`Q` and `Q` finite, and let the isotropy group `J` in `Q` of a vector of `T^H` outside `T^K` be
equal to `H`, or let it satisfy `dim T^J + 1 < dim V^J`. Let `f` be a map of `T^K × ℝ` to itself,
and `F` a `Q`-equivariant map from `T^H × ℝ` to `V^H`, which both vanish only at the origin, and let
`F` be the composition of `f` with the isomorphism `A` of a normal model along `T^K × ℝ`. The local
degree of `F`, up to the sign of the row, is congruent modulo `|Q / H|` to the product of the
coefficient of the normal model and of the local degree of `f`. -/
theorem coeff_mul_localDegree_modEq [Finite Q] (D : NormalModel τ ρ)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (hQK : Q ≤ K)
    (hQ : Q ≤ Subgroup.normalizer (H : Set G)) (hHQ : H ≤ Q)
    (hst : ∀ t ∈ τ.fixAt H 1, t ∉ τ.fix → ∀ J : Subgroup G, H ≤ J → J ≤ Q →
      (∀ q (hq : q ∈ Q), q ∈ J ↔ τ.rep ⟨q, hQK hq⟩ t = t) →
      J = H ∨ finrank ℝ (τ.fixAt J 1) + 1 < finrank ℝ (fixedVec ρ J))
    {p : ℕ} (s : HomologicalOrientation (τ.fix × ℝ) (τ.fix × ℝ) p)
    (hp : finrank ℝ (τ.fix × ℝ) = p) (f : C(τ.fix × ℝ, τ.fix × ℝ)) (hf : ∀ x, f x = 0 ↔ x = 0)
    (F : C(τ.fixAt H 1 × ℝ, fixedVec ρ H)) (hF : ∀ x, F x = 0 ↔ x = 0)
    (hFe : ∀ (q : Q) (x y : τ.fixAt H 1 × ℝ), (y.1 : T) = τ.rep (Subgroup.inclusion hQK q) x.1 →
      y.2 = x.2 → (F y : V) = ρ q (F x))
    (hFf : ∀ (x : τ.fixAt H 1 × ℝ) (hx : (x.1 : T) ∈ τ.fix),
      (F x : V) = D.A (f (⟨x.1, hx⟩, x.2))) :
    letI := r.chart τ hg
    r.sign * (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod F 0 ≡
      r.coeff D hg * s.localDegree s hp f 0 [ZMOD (H.relIndex Q : ℤ)] := by
  let _ := r.chart τ hg
  have hfc : IsCompact (f ⁻¹' {0}) := by
    rw [show f ⁻¹' {0} = {0} from Set.ext hf]
    exact isCompact_singleton
  rw [← r.localDegree_comap_eq_coeff_mul D hg s hp f hfc (D.std hg f) isOpen_univ (subset_univ _)
    (subset_univ _) fun x _ => ⟨1, one_pos, (one_smul _ _).symm⟩]
  -- the value of the model
  have hstd (x : τ.fixAt H 1 × ℝ) :
      (D.std hg f x : V) = D.A (f (τ.proj x.1, x.2)) + D.c x.1 := by
    change ρ 1 _ = _
    rw [map_one]
    rfl
  have hstd0 (x : τ.fixAt H 1 × ℝ) : D.std hg f x = 0 ↔ x = 0 := by
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := D.apply_eq_zero (g := 1) (congrArg Subtype.val h)
      have h₃ := (hf _).mp h₁
      have h₄ : (x.1 : T) = 0 := (congrArg Subtype.val (τ.proj_coe ⟨x.1, h₂⟩)).symm.trans
        (congrArg (fun z : τ.fix × ℝ => (z.1 : T)) h₃)
      exact Prod.ext (Subtype.ext h₄) (congrArg Prod.snd h₃ :)
    · rintro rfl
      refine Subtype.ext ((hstd _).trans ?_)
      change (D.A (f (τ.proj 0, 0)) : V) + D.c 0 = 0
      rw [map_zero, D.c_eq_zero_iff.mpr (zero_mem _), add_zero, (hf (0, 0)).mpr rfl, map_zero]
      rfl
  -- the coordinates with an inner product
  let E := WithLp 2 (ℝ × τ.fixAt H 1)
  let i : E ≃ₜ τ.fixAt H 1 × ℝ :=
    (WithLp.homeomorphProd 2 ℝ (τ.fixAt H 1)).trans (Homeomorph.prodComm _ _)
  have hE : finrank ℝ E = r.m + 1 + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × τ.fixAt H 1)).finrank_eq, Module.finrank_prod,
      finrank_self, r.finrank_fixAt τ hg, add_comm]
  have : Fact (finrank ℝ E = r.m + 1 + 1) := ⟨hE⟩
  let _ : ChartedSpace (r.E × ℝ) E := (ContinuousLinearEquiv.ofFinrankEq
    (hE.trans r.finrank_prod.symm)).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have key (F : C(τ.fixAt H 1 × ℝ, fixedVec ρ H)) :
      (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod F 0 =
        ((r.oP.comap (τ.isOpenEmbedding_cyl hg)).comap i.isOpenEmbedding).localDegree r.oV
          r.finrank_prod (F.comp (i : C(E, _))) 0 :=
    ((r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree_comap_comp r.oV r.finrank_prod r.fact.out
      (j := (i : C(E, _))) i.isOpenEmbedding F fun x _ => by
        obtain ⟨y, hy⟩ := i.surjective x
        exact ⟨y, hy⟩).symm
  have hi (x : E) : i x = 0 ↔ x = 0 :=
    ⟨fun h => i.injective (h.trans rfl), fun h => by rw [h]; rfl⟩
  rw [key, key]
  refine Int.ModEq.mul_left _ ?_
  have hE₀ (F : C(τ.fixAt H 1 × ℝ, fixedVec ρ H)) (hF : ∀ x, F x = 0 ↔ x = 0) (x : E) :
      (F.comp (i : C(E, _))) x = 0 ↔ x = 0 := (hF _).trans (hi x)
  refine localDegree_modEq_index_of_eqOn _ r.finrank_prod r.oV (τ.sliceRep hQK hQ) (valueRep ρ hQ)
    (P := H.subgroupOf Q) (A := {x : E | (x.snd : T) ∈ τ.fix}) (fun q hq => ⟨fun x => ?_,
      fun v => Subtype.ext (v.2 q hq)⟩) ?_ (fun q x hx => ?_) (fun x hx hxA J hJ => ?_)
    (fun q x => ?_) (fun q x => ?_) ((hE₀ F hF 0).mpr rfl) ((hE₀ _ hstd0 0).mpr rfl)
    (fun x => (hE₀ F hF x).mp) (fun x => (hE₀ _ hstd0 x).mp) fun x hx => ?_
  · refine WithLp.ofLp_injective 2 (Prod.ext rfl (Subtype.ext ?_))
    exact x.snd.2 (Subgroup.inclusion hQK q) (by
      change (1 : G) * q * 1⁻¹ ∈ H
      simpa using Subgroup.mem_subgroupOf.mp hq)
  · exact (Submodule.isClosed_of_finiteDimensional τ.fix).preimage
      (continuous_subtype_val.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ _)))
  · change τ.rep (Subgroup.inclusion hQK q) x.snd ∈ τ.fix
    rw [LinearTube.mem_fix.mp hx]
    exact hx
  · -- the isotropy groups
    have hJ' (q : Q) : q ∈ J ↔ τ.rep (Subgroup.inclusion hQK q) x.snd = x.snd := by
      rw [hJ]
      exact ⟨fun h => congrArg (fun z : E => (z.snd : T)) h, fun h =>
        WithLp.ofLp_injective 2 (Prod.ext rfl (Subtype.ext h))⟩
    let J' : Subgroup G := J.map Q.subtype
    have hJQ : J' ≤ Q := Subgroup.map_subtype_le J
    have hJJ : J'.subgroupOf Q = J := by
      change (J.map Q.subtype).comap Q.subtype = J
      exact Subgroup.comap_map_eq_self_of_injective Q.subtype_injective J
    have hHJ : H ≤ J' := fun h hh => ⟨⟨h, hHQ hh⟩, (hJ' _).mpr (x.snd.2 _ (by
      change (1 : G) * h * 1⁻¹ ∈ H
      simpa using hh)), rfl⟩
    rw [← hJJ, τ.finrank_fixedVec_sliceRep hQK hQ hHJ hJQ, finrank_fixedVec_valueRep hQ hHJ hJQ]
    refine (hst x.snd x.snd.2 hxA J' hHJ hJQ fun q hq => ?_).imp (fun h => by rw [h]) id
    refine Iff.trans ?_ (hJ' ⟨q, hq⟩)
    rw [← hJJ]
    rfl
  · exact Subtype.ext (hFe q (i x) _ rfl rfl)
  · refine Subtype.ext ?_
    have h₁ : τ.proj (τ.rep (Subgroup.inclusion hQK q) x.snd) = τ.proj x.snd := τ.proj_rep _ _
    refine (hstd (i (τ.sliceRep hQK hQ q x))).trans ?_
    change (D.A (f (τ.proj (τ.rep (Subgroup.inclusion hQK q) x.snd), x.fst)) : V) +
      D.c (τ.rep (Subgroup.inclusion hQK q) x.snd) = ρ q (D.std hg f (i x))
    rw [hstd, h₁, D.c_smul, map_add, (D.A _).2 q (hQK q.2)]
    rfl
  · refine Subtype.ext ((hFf (i x) hx).trans ?_)
    refine Eq.trans ?_ (hstd (i x)).symm
    rw [D.c_eq_zero_iff.mpr (show ((i x).1 : T) ∈ τ.fix from hx), add_zero,
      show τ.proj ((i x).1 : T) = ⟨(i x).1, hx⟩ from τ.proj_coe ⟨(i x).1, hx⟩]

/-- **Congruence of the products of the coefficients.** Let `H ⊆ K ⊆ L`, and let `D` and `D'` be
normal models for `L` and for `K` in the same chart. Let `Q` be a finite subgroup of `K` which
contains `H` as a normal subgroup, and let the isotropy group `J` in `Q` of a vector of `T^H`
outside `T^K` be equal to `H`, or let it satisfy `dim T^J + 1 < dim V^J`. Then
`α(K, K) α(L, H) ≡ α(K, H) α(L, K)` modulo `|Q / H|`. For `K = L` this compares two normal models
for the same group. -/
theorem coeff_mul_coeff_modEq {L : Subgroup G} {τ : LinearTube M T L a} [Finite Q] (hKL : K ≤ L)
    (r' : FixedRow ρ M K) (D : NormalModel τ ρ) (D' : NormalModel (τ.restrict hKL) ρ)
    (hK : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ K) (hL : ∀ h ∈ K, (1 : G)⁻¹ * h * 1 ∈ L)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K) (hg' : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ L) (hQK : Q ≤ K)
    (hQ : Q ≤ Subgroup.normalizer (H : Set G)) (hHQ : H ≤ Q)
    (hst : ∀ t ∈ τ.fixAt H 1, (∃ k : L, (k : G) ∈ K ∧ τ.rep k t ≠ t) →
      ∀ J : Subgroup G, H ≤ J → J ≤ Q →
      (∀ q (hq : q ∈ Q), q ∈ J ↔ τ.rep ⟨q, hKL (hQK hq)⟩ t = t) →
      J = H ∨ finrank ℝ (τ.fixAt J 1) + 1 < finrank ℝ (fixedVec ρ J)) :
    r'.coeff D' hK * r.coeff D hg' ≡ r.coeff D' hg * r'.coeff D hL
      [ZMOD (H.relIndex Q : ℤ)] := by
  obtain ⟨s⟩ : Nonempty (HomologicalOrientation ((τ.restrict hKL).fix × ℝ)
      ((τ.restrict hKL).fix × ℝ) (finrank ℝ ((τ.restrict hKL).fix × ℝ))) :=
    HomologicalOrientation.nonempty_of_simplyConnectedSpace rfl
  have h₁ := r'.coeff_mul_localDegree_transition hKL D D' hK hL s rfl
  have h₂ : r.coeff D hg' ≡ r.coeff D' hg * s.localDegree s rfl (D.transition hKL D') 0
      [ZMOD (H.relIndex Q : ℤ)] := by
    rw [r.coeff_eq_stdRestrict hKL D hg hg']
    refine r.coeff_mul_localDegree_modEq D' hg hQK hQ hHQ (fun t ht htK J hHJ hJQ hJ => ?_) s rfl _
      (D.transition_eq_zero_iff hKL D') _ (D.stdRestrict_eq_zero_iff hKL hg)
      (fun q x y h₁ h₂ => ?_) fun x hx => ?_
    · have h₃ : (τ.restrict hKL).fixAt J 1 = τ.fixAt J 1 := Submodule.ext fun _ =>
        LinearTube.mem_fixAt_restrict hKL fun h hh => by simpa using hQK (hJQ hh)
      rw [h₃]
      refine hst t ((LinearTube.mem_fixAt_restrict hKL hg).mp ht) ?_ J hHJ hJQ hJ
      by_contra hc
      push Not at hc
      exact htK fun k _ => hc (Subgroup.inclusion hKL k) k.2
    · rw [D.coe_stdRestrict, D.coe_stdRestrict, h₁, h₂]
      change (D.A (τ.proj (τ.rep (Subgroup.inclusion (hQK.trans hKL) q) x.1), x.2) : V) +
        D.c (τ.rep (Subgroup.inclusion (hQK.trans hKL) q) x.1) = _
      rw [τ.proj_rep, D.c_smul, map_add, (D.A _).2 q (hKL (hQK q.2))]
      rfl
    · rw [D.coe_stdRestrict, D.coe_A_transition]
  rw [h₁, ← mul_assoc, mul_comm (r.coeff D' hg), mul_assoc]
  exact h₂.mul_left _

end FixedRow

end TopComb.OrbitDegree
