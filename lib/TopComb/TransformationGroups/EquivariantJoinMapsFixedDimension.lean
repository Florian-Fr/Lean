module

public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import TauCeti.Geometry.Manifold.GroupAction.CompactLinearization
public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TopComb.TransformationGroups.EquivariantJoinMapsRefinement

@[expose] public section

/-!
# The dimensions of the fixed point set at two fixed points

Let the cyclic group `G` of prime order `p` act smoothly on the simply connected manifold `M` and
let `H^i(G; π_i(M)) = 0` for `1 ≤ i ≤ 2n - 2`. The dimension of the fixed point set at a fixed point
`x` is the dimension of the space `(T_x M)^G` of the fixed tangent vectors. We show that the
difference of these dimensions at two fixed points is divisible by `pʰ`, `h = [(n - 1)/(p - 1)]`,
and by `2 pʰ` if `p` is odd (G. E. Bredon, *Introduction to Compact Transformation Groups*, Remarks
after Corollary VI.10.4 (p. 358)).

* `TopComb.sum_trace_eq_card_mul_finrank`: the sum of the traces of a representation of a finite
  group is the product of the order and of the dimension of the space of invariant vectors;
* `TopComb.even_finrank_range_sub_one`: for a linear map `T` of a real vector space with `Tᵖ = 1`
  and `p` odd, the rank of `T - 1` is even;
* `TopComb.exists_chart_fixedPoints`: near a fixed point `x` the fixed point set is a submanifold of
  the dimension of the space of the fixed tangent vectors at `x`;
* `TopComb.prime_pow_dvd_finrank_sub`, `TopComb.two_mul_prime_pow_dvd_finrank_sub`: the two
  divisibility statements.
-/

noncomputable section

open Set Topology Function MulAction
open scoped Manifold ContDiff

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle Algebra Module

/-! ### Linear algebra -/

section Algebra

/-- **The number of trivial summands of a representation.** The sum of the traces of a
representation of a finite group is the product of the order of the group and of the dimension of
the space of invariant vectors. -/
theorem sum_trace_eq_card_mul_finrank {k G V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    ∑ g, LinearMap.trace k V (ρ g) = (Nat.card G : k) * finrank k ρ.invariants := by
  have hc : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let _ : Invertible (Fintype.card G : k) := invertibleOfNonzero hc
  have h := (Representation.isProj_averageMap ρ).trace
  have h1 : ρ.averageMap = ⅟(Fintype.card G : k) • ∑ g, ρ g := by
    simp [Representation.averageMap, GroupAlgebra.average, map_sum]
  rw [h1, map_smul, map_sum, smul_eq_mul, invOf_eq_inv] at h
  rw [← h, Nat.card_eq_fintype_card, mul_inv_cancel_left₀ hc]

/-- **The rank of `T - 1` for a real linear map of odd order is even**: on the image of `T - 1` the
map `T` has no real eigenvalue. -/
theorem even_finrank_range_sub_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] V} {p : ℕ} (hp : Odd p) (hT : T ^ p = 1) :
    Even (finrank ℝ (LinearMap.range (T - 1))) := by
  let W := LinearMap.range (T - 1)
  have hW : ∀ w ∈ W, T w ∈ W := by
    rintro _ ⟨v, rfl⟩
    exact ⟨T v, by simp [map_sub]⟩
  by_contra h
  rw [Nat.not_even_iff_odd, ← LinearMap.charpoly_natDegree (T.restrict hW)] at h
  obtain ⟨c, hc⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree h
  obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hc |>.exists_hasEigenvector
  have h1 : T w.1 = c • w.1 := congrArg Subtype.val hw.apply_eq_smul
  have h0 : w.1 ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have h2 : ∀ n : ℕ, (T ^ n) w.1 = c ^ n • w.1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h1, smul_smul, pow_succ]
  have h3 : c ^ p = 1 := by
    have h4 := h2 p
    rw [hT, one_apply_eq_self] at h4
    exact smul_left_injective ℝ h0 (h4.symm.trans (one_smul ℝ _).symm)
  have h4 : c = 1 := hp.strictMono_pow.injective (h3.trans (one_pow p).symm)
  obtain ⟨v, hv⟩ := w.2
  have hv' : T v = v + w.1 := by
    rw [← hv]
    simp
  have h5 : ∀ n : ℕ, (T ^ n) v = v + (n : ℝ) • w.1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hv', h1, h4, one_smul, add_assoc,
        Nat.cast_succ, add_smul, one_smul, add_comm w.1]
  have h6 := h5 p
  rw [hT, one_apply_eq_self, left_eq_add] at h6
  exact h0 ((smul_eq_zero.1 h6).resolve_left (Nat.cast_ne_zero.2 hp.pos.ne'))

/-- For a real representation of a finite cyclic group of odd order, the dimension of the space of
invariant vectors has the parity of the dimension of the representation. -/
theorem even_finrank_sub_finrank_invariants {G V : Type*} [Group G] [Finite G] [IsCyclic G]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hG : Odd (Nat.card G)) : Even ((finrank ℝ V : ℤ) - finrank ℝ ρ.invariants) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h1 : ρ.invariants = LinearMap.ker (ρ g - 1) := by
    refine le_antisymm (fun v hv => ?_) fun v hv h => ?_
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, hv g, sub_self]
    · have h2 : ρ g v = v := sub_eq_zero.1 hv
      have h3 : ∀ n : ℕ, ρ (g ^ n) v = v := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, h2]
      obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg h)
      exact h3 _
  have h2 := even_finrank_range_sub_one hG (T := ρ g) (by
    rw [← map_pow, pow_card_eq_one', map_one])
  have h3 := LinearMap.finrank_range_add_finrank_ker (ρ g - 1)
  rw [h1, ← h3]
  push_cast
  rw [add_sub_cancel_right]
  exact_mod_cast h2

end Algebra

/-! ### The multiplicity of the trivial representation -/

section Multiplicity

variable {G : Type} [Group G] [TopologicalSpace G] [Fintype G]

/-- The sum of the values of the character of a virtual representation is divisible by the order of
the group; the quotient is the multiplicity of the trivial representation. -/
theorem exists_sum_traceHom_eq (a : KGroup.{0, 0, 0, 0} ℂ G PUnit) :
    ∃ m : ℤ, ∑ g, traceHom g a = (Nat.card G : ℂ) * m := by
  have h : ∀ c : IsoClasses.{0, 0, 0, 0} ℂ G PUnit, ∃ m : ℤ,
      ∑ g, traceHom g (GrothendieckAddGroup.of c) = (Nat.card G : ℂ) * m := fun c => by
    obtain ⟨E, rfl⟩ := cls_surjective c
    refine ⟨finrank ℂ E.pointFiberRep.invariants, ?_⟩
    simp only [traceHom_of, pointTrace]
    rw [sum_trace_eq_card_mul_finrank E.pointFiberRep]
    norm_cast
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨m, hm⟩ := h b
  obtain ⟨n, hn⟩ := h c
  refine ⟨m - n, ?_⟩
  simp only [map_sub]
  rw [Finset.sum_sub_distrib, hm, hn]
  push_cast
  ring

end Multiplicity

/-! ### The fixed tangent vectors -/

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  {χ : G →ₜ* Circle}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)

include J hx in
omit [FiniteDimensional ℝ EM] in
/-- **The fixed point set near a fixed point.** For a smooth action of a compact Lie group there is
a smooth chart at the fixed point `x` which sends the fixed points in its domain to the vectors in
the subspace `(T_x M)^G` of the fixed tangent vectors. In particular the dimension of the fixed
point set at `x` is the dimension of this subspace. -/
theorem exists_chart_fixedPoints [CompleteSpace EM] [IM.Boundaryless] [IsTopologicalGroup G]
    [CompactSpace G] [J.Boundaryless] :
    ∃ e : OpenPartialHomeomorph M EM, x ∈ e.source ∧ e x = 0 ∧
      ContMDiffOn IM 𝓘(ℝ, EM) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, EM) IM ∞ e.symm e.target ∧
      ∀ z ∈ e.source, (∀ g : G, g • z = z) ↔
        e z ∈ (TauCeti.fixedTangentSubspace IM G x : Submodule ℝ EM) := by
  have hd : ∀ g ∈ stabilizer G x, MDifferentiableAt IM IM (fun y : M => g • y) x := fun g _ =>

    (ContMDiffSMul.contMDiff_const_smul («I» := J) (I' := IM) (n := ∞) g).mdifferentiableAt
      (by simp)
  obtain ⟨e, h1, h2, h3, h4, -, -, h5⟩ :=
    TauCeti.exists_contMDiff_chart_fixedPoints («I» := IM) J (n := ⊤) le_top hx hd
  exact ⟨e, h1, h2, h3, h4, fun z hz => (h5 z hz).trans (iff_of_eq (congrArg
    (fun W : Submodule ℝ (TangentSpace IM x) => (show TangentSpace IM x from e z) ∈ W)
      (TauCeti.invariants_tangentRepresentation_eq_fixedTangentSubspace hd)))⟩

/-- The invariant vectors of the representation `Θ_x` are the fixed tangent vectors at `x`. -/
theorem finrank_invariants_tangentRep :
    finrank ℝ (tangentRep J IM hx).pointFiberRep.invariants =
      finrank ℝ (TauCeti.fixedTangentSubspace IM G x) := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules (tangentRepEquiv J IM hx) _ _ ?_)
  ext v
  rw [TauCeti.mem_fixedTangentSubspace_iff_of_mem_fixedPoints hx, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩ g
    exact (tangentRepEquiv_smul J IM hx g w).symm.trans
      (congrArg (tangentRepEquiv J IM hx) (hw g))
  · intro hv
    exact ⟨v, fun g => (tangentRepEquiv_smul J IM hx g v).trans (hv g), rfl⟩

/-- The multiplicity of the trivial representation in `Θ_x - Θ_y`. -/
theorem sum_traceHom_tangentDifference [Fintype G] :
    ∑ g, traceHom g (tangentDifference J IM hx hy) = (Nat.card G : ℂ) *
      ((finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G y) : ℤ) := by
  have h : ∀ {z : M} (hz : ∀ g : G, g • z = z),
      ∑ g, traceHom g (GrothendieckAddGroup.of (complexRep (tangentRep J IM hz)).cls) =
        (Nat.card G : ℂ) * finrank ℝ (TauCeti.fixedTangentSubspace IM G z) := fun hz => by
    simp only [traceHom_complexRep]
    rw [← finrank_invariants_tangentRep J IM hz, ← Complex.ofReal_sum,
      sum_trace_eq_card_mul_finrank]
    push_cast
    rfl
  simp only [tangentDifference, map_sub]
  rw [Finset.sum_sub_distrib, h, h]
  push_cast
  ring

variable [Finite G] [FiniteDimensional ℝ EG] [J.Boundaryless] [SimplyConnectedSpace M]
  [ContinuousConstSMul G M]

include J hy

/-- **The dimensions of the fixed point set at two points.** In the situation of Corollary VI.10.4,
the difference of the dimensions of the fixed point set at `x` and at `y` is divisible by `pʰ`,
`h = [(n - 1)/(p - 1)]`. The dimension of the fixed point set at `x` is the dimension of the space
of the tangent vectors at `x` which are fixed by the group (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Remarks after Corollary VI.10.4 (p. 358)). -/
theorem prime_pow_dvd_finrank_sub (hp : (Nat.card G).Prime) (hχ : Injective χ) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 2 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    (Nat.card G : ℤ) ^ ((n - 1) / (Nat.card G - 1)) ∣
      (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G y) := by
  have := Fintype.ofFinite G
  obtain ⟨b, hb⟩ := prime_pow_dvd_tangentDifference J IM hx hy hp hχ n hM
  set q := (n - 1) / (Nat.card G - 1)
  obtain ⟨m, hm⟩ := exists_sum_traceHom_eq (cyclicRepEquiv χ hχ b)
  have h1 : tangentDifference J IM hx hy = (Nat.card G ^ q) • cyclicRepEquiv χ hχ b := by
    rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow, ← hb, AddEquiv.apply_symm_apply]
  have h2 := sum_traceHom_tangentDifference J IM hx hy
  rw [h1] at h2
  simp only [map_nsmul] at h2
  rw [← Finset.smul_sum, hm, nsmul_eq_mul, mul_left_comm] at h2
  have h3 := mul_left_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') h2
  exact ⟨m, by exact_mod_cast h3.symm⟩

/-- **The dimensions of the fixed point set at two points, odd primes.** In the situation of
Corollary VI.10.4 with an odd prime number `p`, the difference of the dimensions of the fixed point
set at `x` and at `y` is divisible by `2 pʰ`, `h = [(n - 1)/(p - 1)]` (G. E. Bredon, *Introduction
to Compact Transformation Groups*, Remarks after Corollary VI.10.4 (p. 358)). -/
theorem two_mul_prime_pow_dvd_finrank_sub (hp : (Nat.card G).Prime) (hp2 : Nat.card G ≠ 2)
    (hχ : Injective χ) (n : ℕ)
    (hM : ∀ i, i + 2 ≤ 2 * n - 2 → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2))) :
    2 * (Nat.card G : ℤ) ^ ((n - 1) / (Nat.card G - 1)) ∣
      (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G y) := by
  have hodd := hp.odd_of_ne_two hp2
  have : IsCyclic G := have : Fact (Nat.card G).Prime := ⟨hp⟩
    isCyclic_of_prime_card (p := Nat.card G) rfl
  refine IsCoprime.mul_dvd ?_ ?_ (prime_pow_dvd_finrank_sub J IM hx hy hp hχ n hM)
  · exact (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hodd)).pow_right
  · have h : ∀ {z : M} (hz : ∀ g : G, g • z = z), Even ((finrank ℝ EM : ℤ) -
        finrank ℝ (TauCeti.fixedTangentSubspace IM G z)) := fun hz => by
      rw [← finrank_invariants_tangentRep J IM hz]
      exact even_finrank_sub_finrank_invariants (tangentRep J IM hz).pointFiberRep hodd
    have h1 := (h hy).sub (h hx)
    rw [sub_sub_sub_cancel_left] at h1
    exact h1.two_dvd

end Tangent

end TopComb
