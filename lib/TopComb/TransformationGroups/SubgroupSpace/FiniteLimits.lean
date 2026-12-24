module

public import TopComb.TransformationGroups.SubgroupSpace.Basic
public import TopComb.TransformationGroups.ToralSubgroups
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import Mathlib.GroupTheory.Index

/-!
# Finite extensions of tori are limits of finite subgroups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(3.6) (p. 250) and
Exercise IV.(3.8) 2. Let `T` be a normal torus of finite index `n` in a compact Lie group `P`.

For every multiple `m = n k` there is a finite subgroup `P(m)` of `P` such that `P(m) ∩ T`
consists of the elements `t ∈ T` with `t^m = 1` and `P(m)` meets every coset of `T`. It is
obtained from the map `Φ : P → T`, `Φ(p) = ∏_{c ∈ P/T} p s(c) s(p c)⁻¹`, for representatives
`s(c)` of the cosets `c` (`cosetTransfer`). This is a crossed homomorphism,
`Φ(p q) = p Φ(q) p⁻¹ Φ(p)`, with `Φ(t) = tⁿ` for `t ∈ T`, and `P(m) = {p | Φ(p)^k = 1}`
(`torsionLift`). It meets every coset since `T` is divisible.

* `torsionLift`, `mem_torsionLift_iff_of_mem`, `exists_mul_mem_torsionLift`,
  `finite_torsionLift`: the subgroups `P(m)`;
* `tendsto_top_of_torsion_mem`: any closed subgroups `H_i` that meet every coset of `T` and
  contain the elements `t ∈ T` with `t^{m_i} = 1`, where `m_i → ∞`, converge to `P`;
* `exists_finite_tendsto_top`: `P` is the limit of a sequence of finite subgroups.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Pointwise

open scoped IsMulCommutative

namespace TopComb

/-! ### The subgroups `P(m)` -/

section Algebra

variable {P : Type*} [Group P] (T : Subgroup P) [T.Normal]

/-- `p s(c) s(p c)⁻¹ ∈ T` for `p ∈ P`, a coset `c ∈ P/T` and chosen representatives `s(c)`. -/
def cosetDefect (p : P) (c : P ⧸ T) : T :=
  ⟨p * c.out * (p • c).out⁻¹, by
    have h : ((p * c.out : P) : P ⧸ T) = ((p • c).out : P) := by
      rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_coe,
        QuotientGroup.out_eq']
    have h' : (p * c.out)⁻¹ * (p • c).out ∈ T := QuotientGroup.eq.1 h
    have := (inferInstance : T.Normal).conj_mem _ (T.inv_mem h') (p * c.out)
    simpa [mul_assoc] using this⟩

theorem coe_cosetDefect (p : P) (c : P ⧸ T) :
    (cosetDefect T p c : P) = p * c.out * (p • c).out⁻¹ :=
  rfl

theorem cosetDefect_mul (p q : P) (c : P ⧸ T) :
    cosetDefect T (p * q) c =
      MulAut.conjNormal p (cosetDefect T q c) * cosetDefect T p (q • c) := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, MulAut.conjNormal_apply, coe_cosetDefect, coe_cosetDefect,
    coe_cosetDefect, mul_smul]
  group

theorem cosetDefect_of_mem {t : P} (ht : t ∈ T) (c : P ⧸ T) : cosetDefect T t c = ⟨t, ht⟩ := by
  have : t • c = c := by
    induction c using QuotientGroup.induction_on with | H g => ?_
    rw [MulAction.Quotient.smul_coe, smul_eq_mul]
    refine QuotientGroup.eq.2 ?_
    have := (inferInstance : T.Normal).conj_mem _ (T.inv_mem ht) g⁻¹
    simpa [mul_assoc] using this
  refine Subtype.ext ?_
  rw [coe_cosetDefect, this]
  simp

variable [T.FiniteIndex] [IsMulCommutative T]

/-- **The crossed homomorphism** `Φ : P → T`, `Φ(p) = ∏_{c ∈ P/T} p s(c) s(p c)⁻¹`, for a normal
commutative subgroup `T` of finite index in `P` and representatives `s(c)` of the cosets. -/
def cosetTransfer (p : P) : T :=
  letI := Fintype.ofFinite (P ⧸ T)
  ∏ c : P ⧸ T, cosetDefect T p c

/-- `Φ(p q) = p Φ(q) p⁻¹ · Φ(p)`. -/
theorem cosetTransfer_mul (p q : P) :
    cosetTransfer T (p * q) = MulAut.conjNormal p (cosetTransfer T q) * cosetTransfer T p := by
  let := Fintype.ofFinite (P ⧸ T)
  change ∏ c : P ⧸ T, cosetDefect T (p * q) c =
    MulAut.conjNormal p (∏ c : P ⧸ T, cosetDefect T q c) * ∏ c : P ⧸ T, cosetDefect T p c
  rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm q) (cosetDefect T p), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => cosetDefect_mul T p q c

/-- `Φ(t) = tⁿ` for `t ∈ T`, where `n = [P : T]`. -/
theorem cosetTransfer_of_mem {t : P} (ht : t ∈ T) :
    cosetTransfer T t = (⟨t, ht⟩ : T) ^ T.index := by
  let := Fintype.ofFinite (P ⧸ T)
  change ∏ c : P ⧸ T, cosetDefect T t c = _
  rw [Finset.prod_congr rfl fun c _ => cosetDefect_of_mem T ht c, Finset.prod_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

theorem cosetTransfer_one : cosetTransfer T (1 : P) = 1 := by
  rw [cosetTransfer_of_mem T T.one_mem]
  exact one_pow _

/-- **The subgroup `P(n k)`** of the elements `p ∈ P` with `Φ(p)^k = 1`, where `n = [P : T]` (tom
Dieck, *Transformation Groups*, proof of Proposition IV.(3.6) (p. 250)). -/
def torsionLift (k : ℕ) : Subgroup P where
  carrier := {p | cosetTransfer T p ^ k = 1}
  mul_mem' {p q} hp hq := by
    change cosetTransfer T (p * q) ^ k = 1
    rw [cosetTransfer_mul, mul_pow, ← map_pow, show cosetTransfer T q ^ k = 1 from hq,
      show cosetTransfer T p ^ k = 1 from hp, map_one, one_mul]
  one_mem' := by
    change cosetTransfer T 1 ^ k = 1
    rw [cosetTransfer_one, one_pow]
  inv_mem' {p} hp := by
    change cosetTransfer T p⁻¹ ^ k = 1
    have h := cosetTransfer_mul T p p⁻¹
    rw [mul_inv_cancel, cosetTransfer_one] at h
    have h' := congrArg (· ^ k) h
    simp only [one_pow, mul_pow] at h'
    rw [show cosetTransfer T p ^ k = 1 from hp, mul_one, ← map_pow] at h'
    exact (map_eq_one_iff _ (MulAut.conjNormal p).injective).1 h'.symm

variable {T}

theorem mem_torsionLift {k : ℕ} {p : P} : p ∈ torsionLift T k ↔ cosetTransfer T p ^ k = 1 :=
  Iff.rfl

/-- `P(m) ∩ T` consists of the elements `t ∈ T` with `t^m = 1`. -/
theorem mem_torsionLift_iff_of_mem {k : ℕ} {t : P} (ht : t ∈ T) :
    t ∈ torsionLift T k ↔ t ^ (T.index * k) = 1 := by
  rw [mem_torsionLift, cosetTransfer_of_mem T ht, ← pow_mul, Subtype.ext_iff]
  rfl

/-- `P(m)` meets every coset of `T`, if every element of `T` has an `n`-th root in `T`. -/
theorem exists_mul_mem_torsionLift (hT : ∀ z : T, ∃ w : T, w ^ T.index = z) (k : ℕ) (p : P) :
    ∃ t ∈ T, t * p ∈ torsionLift T k := by
  obtain ⟨w, hw⟩ := hT (cosetTransfer T p)⁻¹
  refine ⟨w, w.2, ?_⟩
  have h1 : MulAut.conjNormal (w : P) (cosetTransfer T p) = cosetTransfer T p := by
    refine Subtype.ext ?_
    rw [MulAut.conjNormal_apply, ← Subgroup.coe_mul, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
      mul_comm w, mul_inv_cancel_right]
  rw [mem_torsionLift, cosetTransfer_mul, h1, cosetTransfer_of_mem T w.2]
  change (cosetTransfer T p * w ^ T.index) ^ k = 1
  rw [hw, mul_inv_cancel, one_pow]

/-- `P(m)` is finite if `T` has only finitely many elements with `t^m = 1`. -/
theorem finite_torsionLift {k : ℕ} (hT : {t : T | t ^ (T.index * k) = 1}.Finite) :
    Finite (torsionLift T k) := by
  have : Finite {t : T | t ^ (T.index * k) = 1} := hT
  have h1 : Finite (T.subgroupOf (torsionLift T k)) := by
    refine Finite.of_injective (fun q => (⟨⟨q.1.1, q.2⟩, Subtype.ext
      ((mem_torsionLift_iff_of_mem (T := T) q.2).1 q.1.2)⟩ : {t : T | t ^ (T.index * k) = 1})) ?_
    intro q q' h
    exact Subtype.ext (Subtype.ext (congrArg (fun t => ((t.1 : T) : P)) h))
  have h2 : Finite (torsionLift T k ⧸ T.subgroupOf (torsionLift T k)) := inferInstance
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup
    (s := T.subgroupOf (torsionLift T k))).symm

end Algebra

/-! ### Torsion elements of a torus -/

/-- For every neighborhood `V` of `1` in the circle and all large `m`, every `z` is `v t` with
`v ∈ V` and `t^m = 1`. -/
theorem eventually_exists_pow_eq_one_circle {V : Set Circle} (hV : V ∈ 𝓝 (1 : Circle)) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Circle, ∃ t : Circle, t ^ m = 1 ∧ z * t⁻¹ ∈ V := by
  have h0 : Circle.exp ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    Circle.exp.continuous.continuousAt.preimage_mem_nhds (by rwa [Circle.exp_zero])
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 h0
  have hlim : Tendsto (fun m : ℕ => 2 * Real.pi / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with m hm hm0 z
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hpi := Real.two_pi_pos
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  let a : ℝ := 2 * Real.pi / m
  have ha : 0 < a := div_pos hpi hm'
  refine ⟨Circle.exp (⌊θ / a⌋ * a), ?_, ?_⟩
  · rw [← Circle.exp_nsmul, nsmul_eq_mul, Circle.exp_eq_one]
    refine ⟨⌊θ / a⌋, ?_⟩
    simp only [a]
    field_simp
  · rw [← Circle.exp_neg, ← Circle.exp_add]
    refine hδV ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have h1 : ⌊θ / a⌋ * a ≤ θ := (le_div_iff₀ ha).1 (Int.floor_le _)
    have h2 : θ < (⌊θ / a⌋ + 1) * a := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one _)
    rw [abs_of_nonneg (by linarith)]
    calc θ + -(⌊θ / a⌋ * a) < a := by linarith
      _ < δ := hm

/-- For every neighborhood `V` of `1` in a torus `K` (a compact connected commutative Lie group)
and all large `m`, every `z ∈ K` is `v t` with `v ∈ V` and `t^m = 1`. -/
theorem eventually_exists_pow_eq_one_torus {K : Type*} [CommGroup K] [TopologicalSpace K]
    [CompactSpace K] [ConnectedSpace K] (hK : TopologicalGroup.IsFiniteDimRealLieGroup K)
    {V : Set K} (hV : V ∈ 𝓝 (1 : K)) :
    ∀ᶠ m : ℕ in atTop, ∀ z : K, ∃ t : K, t ^ m = 1 ∧ z * t⁻¹ ∈ V := by
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hK
  have h1 : e.symm ⁻¹' V ∈ 𝓝 (1 : Fin d → Circle) := by
    refine e.symm.continuous.continuousAt.preimage_mem_nhds ?_
    change V ∈ 𝓝 (e.symm 1)
    rwa [map_one]
  rw [nhds_pi, Filter.mem_pi'] at h1
  obtain ⟨I, W, hW, hWV⟩ := h1
  filter_upwards [eventually_all.2 fun i => eventually_exists_pow_eq_one_circle (hW i)]
    with m hm z
  choose t ht htW using fun i => hm i (e z i)
  refine ⟨e.symm t, ?_, ?_⟩
  · rw [← map_pow, show t ^ m = 1 from funext ht, map_one]
  · have : e z * t⁻¹ ∈ e.symm ⁻¹' V := hWV fun i _ => htW i
    simpa using this

/-! ### Convergence -/

section Limits

variable {P : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]

/-- A closed torus in a compact Lie group is a compact connected Lie group. -/
theorem isFiniteDimRealLieGroup_of_isTorus (hP : TopologicalGroup.IsFiniteDimRealLieGroup P)
    {T : Subgroup P} (hT : TauCeti.Lie.IsTorus T) : TopologicalGroup.IsFiniteDimRealLieGroup T :=
  have := hP.t2Space
  isFiniteDimRealLieGroup_subgroup_of_isClosed hP T hT.isClosed

variable [IsTopologicalGroup P]

/-- **Subgroups containing many torsion elements of a torus** (tom Dieck, *Transformation Groups*,
proof of Proposition IV.(3.6) (p. 250)). Let `T` be a torus in a compact Lie group `P` and let
`H i` be closed subgroups of `P` such that `H i` contains every `t ∈ T` with `t^{m i} = 1` and
meets every coset `T p`. If `m i → ∞`, then `H i → P` in `S(P)`. -/
theorem tendsto_top_of_torsion_mem (hP : TopologicalGroup.IsFiniteDimRealLieGroup P)
    {T : Subgroup P} (hT : TauCeti.Lie.IsTorus T) {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m l atTop) {H : ι → SubgroupSpace P}
    (hH : ∀ᶠ i in l, ∀ t ∈ T, t ^ m i = 1 → t ∈ H i)
    (hcoset : ∀ᶠ i in l, ∀ p : P, ∃ t ∈ T, t * p ∈ H i) :
    Tendsto H l (𝓝 ⊤) := by
  have := hT.isMulCommutative
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isConnected
  rw [SubgroupSpace.tendsto_top_iff]
  intro U hU
  have hUT : (Subtype.val : T → P) ⁻¹' U ∈ 𝓝 (1 : T) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hU)
  filter_upwards [hH, hcoset, hm (eventually_exists_pow_eq_one_torus
    (isFiniteDimRealLieGroup_of_isTorus hP hT) hUT)] with i hi hc ht
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨t, htT, htp⟩ := hc p
  obtain ⟨s, hs, hsU⟩ := ht ⟨t⁻¹, T.inv_mem htT⟩
  refine ⟨t⁻¹ * (s : P)⁻¹, hsU, (s : P) * (t * p),
    mul_mem (hi _ s.2 (by simpa using congrArg Subtype.val hs)) htp, ?_⟩
  simp [mul_assoc]

/-- **Finite extensions of tori are limits of finite subgroups** (tom Dieck, *Transformation
Groups*, Proposition IV.(3.6) (p. 250)). Let `T` be a normal torus of finite index `n` in a
compact Lie group `P`. For `k > 0` there are finite subgroups `H k` of `P` that meet every coset
of `T`, with `H k ∩ T = {t ∈ T | t^{n k} = 1}`, and `H k → P` in `S(P)` for `k → ∞`. -/
theorem exists_finite_tendsto_top (hP : TopologicalGroup.IsFiniteDimRealLieGroup P)
    (T : Subgroup P) [T.Normal] [T.FiniteIndex] (hT : TauCeti.Lie.IsTorus T) :
    ∃ H : ℕ → SubgroupSpace P,
      (∀ k, 0 < k → Finite (H k).toSubgroup ∧ (∀ t ∈ T, t ∈ H k ↔ t ^ (T.index * k) = 1) ∧
        ∀ p : P, ∃ t ∈ T, t * p ∈ H k) ∧
      Tendsto H atTop (𝓝 ⊤) := by
  have := hP.t2Space
  have := hT.isMulCommutative
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isConnected
  have hTL := isFiniteDimRealLieGroup_of_isTorus hP hT
  have hn : 0 < T.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hfin : ∀ k, 0 < k → Finite (torsionLift T k) := fun k hk => by
    refine finite_torsionLift ?_
    obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hTL
    refine Set.Finite.of_finite_image (f := e)
      ((finite_setOf_pow_eq_one_pi_circle (d := d) (Nat.mul_pos hn hk)).subset ?_)
      e.injective.injOn
    rintro _ ⟨t, ht, rfl⟩
    change e t ^ _ = 1
    rw [← map_pow, show t ^ _ = 1 from ht, map_one]
  have hcl : ∀ k, IsClosed (torsionLift T k : Set P) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · convert isClosed_univ (X := P)
      ext p
      simp [mem_torsionLift]
    · exact (show (torsionLift T k : Set P).Finite from hfin k hk).isClosed
  have hmeet : ∀ k, ∀ p : P, ∃ t ∈ T, t * p ∈ torsionLift T k := fun k p =>
    exists_mul_mem_torsionLift ((torus_pow_surjective_and_dense hTL).1 _ hn) k p
  refine ⟨fun k => SubgroupSpace.mk (torsionLift T k) (hcl k), fun k hk =>
    ⟨hfin k hk, fun t ht => mem_torsionLift_iff_of_mem ht, hmeet k⟩, ?_⟩
  exact tendsto_top_of_torsion_mem hP hT (m := fun k => T.index * k)
    (tendsto_id.const_mul_atTop' hn)
    (Eventually.of_forall fun k t ht h => (mem_torsionLift_iff_of_mem ht).2 h)
    (Eventually.of_forall hmeet)

end Limits

end TopComb
