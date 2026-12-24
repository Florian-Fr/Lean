module

public import TopComb.TransformationGroups.ExercisesIVRotationOrbitTypes

/-!
# The rotation group on the four-sphere

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise IV.8
(p. 222). Let `SO(3)` act locally smoothly on `S⁴` with principal orbits of dimension three. Then
the principal isotropy group is `ℤ₂ ⊕ ℤ₂`, and there are precisely two singular orbits, both
projective planes.

Let `γ` be a path which meets every orbit once (`TopComb.IsOrbitPath`), let `H` be the isotropy
group at its interior points and `K₀`, `K₁` those at its end points. The group `SO(2)` has two fixed
points, and these lie on the orbits of `γ(0)` and `γ(1)`. Neither `K₀` nor `K₁` is `SO(3)`.

* `K₀` is not conjugate to `SO(2)` (`stabilizer_zero_ne_axisRotations`). Otherwise `K₁` is finite,
  and `H` has index two in it. Let `k ∈ K₁ - H` have order a power of `2`. The fixed set of `k`
  is the disjoint union of two closed sets, one of them on the orbit of `γ(1)`, the other with at
  least two points. This contradicts Smith theory.
* So `K₀` and `K₁` are conjugate to `O(2)` (`exists_stabilizer_eq_axisSymmetries`). For
  `K₀ = O(2)`, the half turn `g` about its axis lies in `H` (`rotation_pi_mem`), as otherwise the
  point `γ(0)` would be isolated in the fixed set of `g`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module Matrix
open scoped Pointwise unitInterval Real

namespace TopComb

open RotationGroup

/-- Every rotation is conjugate to a rotation about the last coordinate axis. -/
theorem exists_conj_mem_axisRotations (k : SO3) : ∃ g : SO3, g * k * g⁻¹ ∈ axisRotations := by
  obtain ⟨v, hv1, hkv⟩ := exists_unit_fixed k
  obtain ⟨g, hg⟩ := exists_mulVec_eq_e₃ hv1
  refine ⟨g, ?_⟩
  rw [mem_axisRotations, ← hg]
  exact conj_mulVec hkv

/-- `k` fixes `u x` exactly when `u⁻¹ k u` fixes `x`. -/
theorem smul_smul_eq_iff_conj_mem {G X : Type*} [Group G] [MulAction G X] (k u : G) (x : X) :
    k • u • x = u • x ↔ u⁻¹ * k * u ∈ stabilizer G x := by
  rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

universe u

variable {X : Type u} [TopologicalSpace X] [MulAction SO3 X] [ContinuousSMul SO3 X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] [PreconnectedSpace (orbitRel.Quotient SO3 X)]
  {H : Subgroup SO3} {γ : C(I, X)}
  (hX : IsLocallySmooth SO3 X)
  (hD : Dense {q : orbitRel.Quotient SO3 X | IsLocallyEuclideanAt q 1})
  (hXn : Cech.IsLocallyEuclidean 4 X) (ho : Cech.IsOrientable ℤ 4 X)
  (hS : Cech.IsIntCohomologySphere X 4)
  (hH : IsPrincipalIsotropy SO3 X H) (hd : coveringDim (SO3 ⧸ H) = 3) (hγ : IsOrbitPath H γ)

include hX hD hXn ho hS hH hd hγ

/-- **There are no orbits of type `SO(3)/SO(2)`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise IV.8, p. 222). -/
theorem stabilizer_zero_ne_axisRotations : stabilizer SO3 (γ 0) ≠ axisRotations := by
  intro hN
  have hG := isFiniteDimRealLieGroup_SO3
  have hHfin : Finite H := finite_of_coveringDim_quotient_eq_three hH.isClosed hd
  obtain ⟨a, b, -, hF⟩ := exists_two_fixedPoints hX hXn ho hS hHfin hγ
  have h0 : axisRotations ≤ stabilizer SO3 (γ 0) := hN.ge
  have hflip : ∀ A ∈ axisRotations, RotationGroup.flip⁻¹ * A * RotationGroup.flip ∈ axisRotations :=
    fun A hA => by
      rw [mem_axisRotations, mul_mulVec, mul_mulVec, flip_mulVec_e₃, mulVec_neg, mulVec_neg,
        mem_axisRotations.1 hA, flip_inv, flip_mulVec_e₃, neg_neg]
  have h0' : axisRotations ≤ stabilizer SO3 (RotationGroup.flip • γ 0) := fun A hA =>
    (smul_smul_eq_iff_conj_mem A _ _).2 (h0 (hflip A hA))
  have hne : RotationGroup.flip • γ 0 ≠ γ 0 := fun h =>
    flip_notMem_axisRotations (hN ▸ mem_stabilizer_iff.2 h)
  -- the other isotropy group is finite
  have h1 : ∀ g : SO3, ¬axisRotations ≤ stabilizer SO3 (g • γ 1) := by
    intro g hg
    have hg0 : g • γ 1 ≠ γ 0 := fun h => one_ne_zero (hγ.eq_of_smul_eq g 1 0 h)
    have hg1 : g • γ 1 ≠ RotationGroup.flip • γ 0 := fun h =>
      one_ne_zero (hγ.eq_of_smul_eq (RotationGroup.flip⁻¹ * g) 1 0 (by
        rw [mul_smul, h, inv_smul_smul]))
    have e1 := (hF _).1 h0
    have e2 := (hF _).1 h0'
    have e3 := (hF _).1 hg
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
    · exact hne (e2.trans e1.symm)
    · exact hne (e2.trans e1.symm)
    · exact hg0 (e3.trans e1.symm)
    · exact hg1 (e3.trans e2.symm)
    · exact hg1 (e3.trans e2.symm)
    · exact hg0 (e3.trans e1.symm)
    · exact hne (e2.trans e1.symm)
    · exact hne (e2.trans e1.symm)
  have hKfin : Finite (stabilizer SO3 (γ 1)) := by
    rcases finite_or_conj_of_isClosed (K := stabilizer SO3 (γ 1))
      (isClosed_stabilizer_of_continuousSMul _) with h | ⟨g, hg⟩ | ⟨g, hg⟩ | h
    · exact h
    · rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
      exact absurd hg.ge (h1 g)
    · rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
      exact absurd (axisRotations_le_axisSymmetries.trans hg.ge) (h1 g)
    · exact absurd (by rw [one_smul, h]; exact le_top) (h1 1)
  have hsymm0 : (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, X)) 0 = γ 1 :=
    congrArg γ unitInterval.symm_zero
  obtain ⟨hidx, hnorm⟩ := inv_mul_mem_of_finite hX hD hH hd hγ.symm (by rwa [hsymm0])
  rw [hsymm0] at hidx hnorm
  -- an element `k` of `K₁ - H` of order a power of two
  obtain ⟨x, hx, hxH⟩ : ∃ x ∈ stabilizer SO3 (γ 1), x ∉ H := by
    by_contra! hcon
    exact hγ.not_isPrincipalOrbit_one ((isPrincipalOrbit_iff_eq hH (hγ.le_stabilizer 1)).2
      (le_antisymm (hγ.le_stabilizer 1) hcon))
  obtain ⟨k, j, hk, hkH, hkj⟩ : ∃ (k : SO3) (j : ℕ), k ∈ stabilizer SO3 (γ 1) ∧ k ∉ H ∧
      k ^ 2 ^ j = 1 := by
    have hfo : IsOfFinOrder x :=
      (isOfFinOrder_iff_pow_eq_one.2 (by
        obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1
          (isOfFinOrder_of_finite (⟨x, hx⟩ : stabilizer SO3 (γ 1)))
        exact ⟨n, hn, congrArg Subtype.val h⟩))
    obtain ⟨j, m, ⟨r, hr⟩, hjm⟩ := Nat.exists_eq_two_pow_mul_odd hfo.orderOf_pos.ne'
    have hxx : x * x ∈ H := by
      have := hidx x⁻¹ (inv_mem hx) x hx (fun h => hxH (inv_mem_iff.1 h)) hxH
      rwa [inv_inv] at this
    refine ⟨x ^ m, j, pow_mem hx m, fun h => hxH ?_, ?_⟩
    · have h2 : x = ((x * x) ^ r)⁻¹ * x ^ m := by
        rw [hr, ← sq, ← pow_mul, pow_succ, inv_mul_cancel_left]
      rw [h2]
      exact mul_mem (inv_mem (pow_mem hxx r)) h
    · rw [← pow_mul, mul_comm, ← hjm, pow_orderOf_eq_one]
  obtain ⟨g, hg⟩ := exists_conj_mem_axisRotations k
  -- the fixed set of `k` is the disjoint union of `A` and `B`
  set A : Set X := (fun u : SO3 => u • γ 1) ''
    {u | u⁻¹ * k * u ∈ (stabilizer SO3 (γ 1) : Set SO3) \ H} with hAdef
  set B₀ : Set X := (fun p : SO3 × I => p.1 • γ p.2) '' {p | p.1⁻¹ * k * p.1 ∈ H} with hB₀
  set B₁ : Set X := (fun u : SO3 => u • γ 0) '' {u | u⁻¹ * k * u ∈ axisRotations} with hB₁
  have hA : IsClosed A := (((toFinite (stabilizer SO3 (γ 1) : Set SO3)).sdiff.isClosed.preimage
    (by fun_prop : Continuous fun u : SO3 => u⁻¹ * k * u)).isCompact.image
      (by fun_prop : Continuous fun u : SO3 => u • γ 1)).isClosed
  have hB : IsClosed (B₀ ∪ B₁) := by
    refine IsClosed.union ?_ ?_
    · exact ((hH.isClosed.preimage
        (by fun_prop : Continuous fun p : SO3 × I => p.1⁻¹ * k * p.1)).isCompact.image
        (by fun_prop : Continuous fun p : SO3 × I => p.1 • γ p.2)).isClosed
    · exact ((isClosed_axisRotations.preimage
        (by fun_prop : Continuous fun u : SO3 => u⁻¹ * k * u)).isCompact.image
        (by fun_prop : Continuous fun u : SO3 => u • γ 0)).isClosed
  have hAB : Disjoint A (B₀ ∪ B₁) := by
    rw [disjoint_left]
    rintro _ ⟨u, ⟨huK, huH⟩, rfl⟩ (⟨⟨w, t⟩, hw, h⟩ | ⟨w, hw, h⟩)
    · have h2 : (u⁻¹ * w) • γ t = γ 1 := by
        rw [mul_smul, show w • γ t = u • γ 1 from h, inv_smul_smul]
      obtain rfl := hγ.eq_of_smul_eq _ _ _ h2
      have h3 := hnorm (u⁻¹ * w)⁻¹ (inv_mem h2) _ hw
      refine huH (show u⁻¹ * k * u ∈ H from ?_)
      convert h3 using 1
      group
    · refine zero_ne_one (hγ.eq_of_smul_eq (u⁻¹ * w) 0 1 ?_)
      rw [mul_smul, show w • γ 0 = u • γ 1 from h, inv_smul_smul]
  have hfix : ∀ y : X, k • y = y ↔ y ∈ A ∪ (B₀ ∪ B₁) := by
    intro y
    constructor
    · intro hy
      obtain ⟨u, s, rfl⟩ := hγ.exists_smul_eq y
      rw [smul_smul_eq_iff_conj_mem] at hy
      by_cases huH : u⁻¹ * k * u ∈ H
      · exact Or.inr (Or.inl ⟨(u, s), huH, rfl⟩)
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [hN] at hy
        exact Or.inr (Or.inr ⟨u, hy, rfl⟩)
      rcases eq_or_ne s 1 with rfl | hs1
      · exact Or.inl ⟨u, ⟨hy, huH⟩, rfl⟩
      · rw [hγ.stabilizer_eq s hs0 hs1] at hy
        exact absurd hy huH
    · rintro (⟨u, hu, rfl⟩ | ⟨⟨u, s⟩, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact (smul_smul_eq_iff_conj_mem _ _ _).2 hu.1
      · exact (smul_smul_eq_iff_conj_mem _ _ _).2 (hγ.le_stabilizer s hu)
      · exact (smul_smul_eq_iff_conj_mem _ _ _).2 (h0 hu)
  have hgB : g⁻¹ • γ 0 ∈ B₁ := ⟨g⁻¹, by simpa using hg, rfl⟩
  have hgB' : (g⁻¹ * RotationGroup.flip) • γ 0 ∈ B₁ :=
    ⟨g⁻¹ * RotationGroup.flip, by
      have := hflip _ hg
      simpa [mul_assoc] using this, rfl⟩
  have h1A : γ 1 ∈ A := ⟨1, by simpa using ⟨hk, hkH⟩, one_smul _ _⟩
  rcases eq_or_eq_or_eq_of_isClosed hG hX (hS.isModCohomologySphere 2) hkj hA hB hAB hfix ⟨_, h1A⟩
    ⟨_, Or.inr hgB⟩ ((hfix _).2 (Or.inl h1A)) ((hfix _).2 (Or.inr (Or.inr hgB)))
    ((hfix _).2 (Or.inr (Or.inr hgB'))) with h | h | h
  · exact zero_ne_one (hγ.eq_of_smul_eq _ _ _ h.symm)
  · exact zero_ne_one (hγ.eq_of_smul_eq _ _ _ h.symm)
  · rw [mul_smul, smul_left_cancel_iff] at h
    exact hne h.symm

omit hX hD hXn ho hS hH hd hγ in
/-- The rotation of order two about the axis. -/
theorem eq_rotation_pi {A : SO3} (hA : A ∈ axisRotations) (h2 : A * A = 1) (h1 : A ≠ 1) :
    A = rotation π := by
  obtain ⟨θ, rfl⟩ := mem_axisRotations_iff.1 hA
  rw [← rotation_add, ← rotation_zero, rotation_eq_iff] at h2
  obtain ⟨k, hk⟩ := h2
  have hθ : θ = k * π := by linarith
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · refine absurd ?_ h1
    rw [← rotation_zero, rotation_eq_iff]
    exact ⟨l, by rw [hθ]; push_cast; ring⟩
  · rw [rotation_eq_iff]
    exact ⟨l, by rw [hθ]; push_cast; ring⟩

omit hX hD hXn ho hS hH hd hγ in
/-- The half turn about the axis has square `1`. -/
theorem rotation_pi_mul_self : rotation π * rotation π = 1 := by
  rw [← rotation_add, ← rotation_zero, rotation_eq_iff]
  exact ⟨1, by push_cast; ring⟩

omit hX hD hXn ho hS hH hd hγ in
/-- The half turn about the axis is not the identity. -/
theorem rotation_pi_ne_one : rotation π ≠ 1 := by
  rw [← rotation_zero, Ne, rotation_eq_iff]
  rintro ⟨k, hk⟩
  have h1 : (1 : ℝ) = 2 * k := by
    have h2 : π * 1 = π * (2 * k) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero h2
  have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
  omega

omit hX hD hXn ho hS hH hd hγ in
/-- The elements of `O(2)` commute with the half turn about the axis. -/
theorem inv_mul_rotation_pi_mul {u : SO3} (hu : u ∈ axisSymmetries) :
    u⁻¹ * rotation π * u = rotation π := by
  have h := conj_rotation_of_mem_axisSymmetries (inv_mem hu) π
  rw [inv_inv] at h
  refine h.elim id fun h => h.trans ?_
  rw [rotation_eq_iff]
  exact ⟨-1, by push_cast; ring⟩

omit hX hD hXn ho hS hH hd hγ in
/-- The elements of `O(2)` outside `SO(2)` are conjugate by elements of `SO(2)`. -/
theorem exists_conj_eq_of_notMem {A B : SO3} (hA : A ∈ axisSymmetries) (hA' : A ∉ axisRotations)
    (hB : B ∈ axisSymmetries) (hB' : B ∉ axisRotations) :
    ∃ n ∈ axisRotations, n * A * n⁻¹ = B := by
  obtain ⟨θ, rfl | rfl⟩ := mem_axisSymmetries_iff.1 hA
  · exact absurd (rotation_mulVec_e₃ θ) hA'
  obtain ⟨η, rfl | rfl⟩ := mem_axisSymmetries_iff.1 hB
  · exact absurd (rotation_mulVec_e₃ η) hB'
  refine ⟨rotation ((η - θ) / 2), rotation_mulVec_e₃ _, ?_⟩
  rw [← rotation_neg, mul_assoc, mul_assoc, flip_mul_rotation, neg_neg, ← mul_assoc, ← mul_assoc,
    ← rotation_add, ← rotation_add]
  congr 2
  ring

omit hX hD hXn ho hS hH hd hγ in
/-- The elements of `O(2)` outside `SO(2)` are half turns. -/
theorem mul_self_eq_one_of_notMem {A : SO3} (hA : A ∈ axisSymmetries) (hA' : A ∉ axisRotations) :
    A * A = 1 := by
  by_contra h
  exact hA' (mem_axisRotations_of_sq_ne_one hA h)

omit hX hD hXn ho hS hH hd hγ in
/-- Every half turn is conjugate to the half turn about the last coordinate axis. -/
theorem exists_inv_mul_rotation_pi_mul_eq {A : SO3} (h2 : A * A = 1) (h1 : A ≠ 1) :
    ∃ u : SO3, u⁻¹ * rotation π * u = A := by
  obtain ⟨g, hg⟩ := exists_conj_mem_axisRotations A
  refine ⟨g, ?_⟩
  rw [← eq_rotation_pi hg ?_ fun h => h1 (conj_eq_one_iff.1 h)]
  · group
  · rw [show g * A * g⁻¹ * (g * A * g⁻¹) = g * (A * A) * g⁻¹ by group, h2, mul_one,
      mul_inv_cancel]

omit hX hD hXn ho hS hH hd hγ in
/-- If `u⁻¹ g u` is a rotation about the axis, `g` the half turn about it, then `u ∈ O(2)`. -/
theorem mem_axisSymmetries_of_inv_mul_rotation_pi_mul {u : SO3}
    (h : u⁻¹ * rotation π * u ∈ axisRotations) : u ∈ axisSymmetries := by
  have h1 := mem_axisSymmetries_of_conj (g := u⁻¹) (rotation_mulVec_e₃ π) rotation_pi_ne_one
    (by rwa [inv_inv])
  simpa using inv_mem h1

/-- The nonprincipal orbits have type `SO(3)/O(2)`, or finite isotropy groups. -/
theorem finite_or_exists_stabilizer_zero_eq : Finite (stabilizer SO3 (γ 0)) ∨
    ∃ g : SO3, stabilizer SO3 (g • γ 0) = axisSymmetries := by
  rcases finite_or_conj_of_isClosed (K := stabilizer SO3 (γ 0))
    (isClosed_stabilizer_of_continuousSMul _) with h | ⟨g, hg⟩ | ⟨g, hg⟩ | h
  · exact Or.inl h
  · rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
    exact absurd hg (stabilizer_zero_ne_axisRotations hX hD hXn ho hS (hH.map_conj g)
      (by rwa [coveringDim_quotient_map_conj]) (hγ.smul g))
  · exact Or.inr ⟨g, by rwa [stabilizer_smul_eq_stabilizer_map_conj]⟩
  · exact absurd h (stabilizer_zero_ne_top hX hD hH hd hγ)

/-- **Both nonprincipal orbits have type `SO(3)/O(2)`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise IV.8, p. 222). -/
theorem exists_stabilizer_eq_axisSymmetries :
    (∃ g : SO3, stabilizer SO3 (g • γ 0) = axisSymmetries) ∧
      ∃ g : SO3, stabilizer SO3 (g • γ 1) = axisSymmetries := by
  have hHfin : Finite H := finite_of_coveringDim_quotient_eq_three hH.isClosed hd
  obtain ⟨a, b, hab, hF⟩ := exists_two_fixedPoints hX hXn ho hS hHfin hγ
  have h0 := finite_or_exists_stabilizer_zero_eq hX hD hXn ho hS hH hd hγ
  have h1 := finite_or_exists_stabilizer_zero_eq hX hD hXn ho hS hH hd hγ.symm
  have hsymm0 : (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, X)) 0 = γ 1 :=
    congrArg γ unitInterval.symm_zero
  rw [hsymm0] at h1
  have ha := (hF a).2 (Or.inl rfl)
  have hb := (hF b).2 (Or.inr rfl)
  have ha' := mem_orbit_or_mem_orbit_of_axisRotations_le hHfin hγ ha
  have hb' := mem_orbit_or_mem_orbit_of_axisRotations_le hHfin hγ hb
  -- an orbit with finite isotropy groups has no fixed point of `SO(2)`, the others have one
  have hfin : ∀ x : X, Finite (stabilizer SO3 x) → ∀ y ∈ orbit SO3 x,
      ¬axisRotations ≤ stabilizer SO3 y := by
    rintro x h _ ⟨g, rfl⟩
    refine not_axisRotations_le_of_finite ?_
    change Finite (stabilizer SO3 (g • x))
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact Set.Finite.to_subtype (Set.Finite.image _ (toFinite (stabilizer SO3 x : Set SO3)))
  have hone : ∀ x : X, (∃ g : SO3, stabilizer SO3 (g • x) = axisSymmetries) → a ∈ orbit SO3 x →
      b ∈ orbit SO3 x → False := by
    rintro x ⟨g, hg⟩ hax hbx
    rw [← orbit_smul g] at hax hbx
    exact hab ((eq_of_stabilizer_eq_axisSymmetries hg hax ha).trans
      (eq_of_stabilizer_eq_axisSymmetries hg hbx hb).symm)
  constructor
  · refine h0.resolve_left fun h => ?_
    have ha1 := ha'.resolve_left fun h2 => hfin _ h _ h2 ha
    have hb1 := hb'.resolve_left fun h2 => hfin _ h _ h2 hb
    rcases h1 with h1 | h1
    · exact hfin _ h1 _ ha1 ha
    · exact hone _ h1 ha1 hb1
  · refine h1.resolve_left fun h => ?_
    have ha1 := ha'.resolve_right fun h2 => hfin _ h _ h2 ha
    have hb1 := hb'.resolve_right fun h2 => hfin _ h _ h2 hb
    rcases h0 with h0 | h0
    · exact hfin _ h0 _ ha1 ha
    · exact hone _ h0 ha1 hb1

omit [PreconnectedSpace (orbitRel.Quotient SO3 X)] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [ContinuousSMul SO3 X] hX hD hXn ho hS hH hd in
/-- The fixed points of the half turn `g` about the axis on an orbit `SO(3)(γ(s))` with
isotropy group `w⁻¹ O(2) w`: they are the point fixed by `SO(2)`, and points `u γ(s)` with
`u⁻¹ g u ∈ H`. -/
theorem le_stabilizer_or_exists_of_rotation_pi_smul_eq {s : I} {w : SO3}
    (hw : stabilizer SO3 (w • γ s) = axisSymmetries) (hf : ∃ h ∈ H, w * h * w⁻¹ ∉ axisRotations)
    {y : X} (hy : y ∈ orbit SO3 (γ s)) (hgy : rotation π • y = y) :
    axisRotations ≤ stabilizer SO3 y ∨ ∃ u : SO3, u • γ s = y ∧ u⁻¹ * rotation π * u ∈ H := by
  rw [← orbit_smul w] at hy
  obtain ⟨u, rfl⟩ := hy
  change rotation π • u • w • γ s = u • w • γ s at hgy
  change axisRotations ≤ stabilizer SO3 (u • w • γ s) ∨ _
  rw [smul_smul_eq_iff_conj_mem, hw] at hgy
  by_cases hN : u⁻¹ * rotation π * u ∈ axisRotations
  · left
    have h1 : u • w • γ s = w • γ s :=
      mem_stabilizer_iff.1 (hw ▸ mem_axisSymmetries_of_inv_mul_rotation_pi_mul hN)
    rw [h1, hw]
    exact axisRotations_le_axisSymmetries
  · right
    obtain ⟨h, hh, hhN⟩ := hf
    have hhO : w * h * w⁻¹ ∈ axisSymmetries := by
      rw [← hw, mem_stabilizer_iff, smul_smul, inv_mul_cancel_right, mul_smul,
        mem_stabilizer_iff.1 (hγ.le_stabilizer s hh)]
    obtain ⟨n, hn, hnh⟩ := exists_conj_eq_of_notMem hgy hN hhO hhN
    refine ⟨u * n⁻¹ * w, ?_, ?_⟩
    · have h1 : n⁻¹ • w • γ s = w • γ s :=
        mem_stabilizer_iff.1 (hw ▸ axisRotations_le_axisSymmetries (inv_mem hn))
      rw [mul_smul, mul_smul, h1]
    · have h2 : (u * n⁻¹ * w)⁻¹ * rotation π * (u * n⁻¹ * w) =
          w⁻¹ * (n * (u⁻¹ * rotation π * u) * n⁻¹) * w := by group
      rw [h2, hnh]
      convert hh using 1
      group

/-- **The half turn about the axis lies in `H`** (Bredon, *Introduction to Compact Transformation
Groups*, Exercise IV.8, p. 222). -/
theorem rotation_pi_mem (hO : stabilizer SO3 (γ 0) = axisSymmetries) : rotation π ∈ H := by
  by_contra hgH
  have hG := isFiniteDimRealLieGroup_SO3
  have hHfin : Finite H := finite_of_coveringDim_quotient_eq_three hH.isClosed hd
  obtain ⟨a, b, hab, hF⟩ := exists_two_fixedPoints hX hXn ho hS hHfin hγ
  obtain ⟨-, w, hw⟩ := exists_stabilizer_eq_axisSymmetries hX hD hXn ho hS hH hd hγ
  obtain ⟨f, hf, hfN⟩ := exists_mem_notMem_axisRotations hX hD hH hd hγ hO
  have hfO : f ∈ axisSymmetries := hO ▸ hγ.le_stabilizer 0 hf
  -- the corresponding element at the other end of the path
  have hf₁ : ∃ h ∈ H, w * h * w⁻¹ ∉ axisRotations := by
    have hsymm0 : ((⟨fun s => w • (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ :
        C(I, X)) s, by fun_prop⟩ : C(I, X)) 0) = w • γ 1 :=
      congrArg (fun s => w • γ s) unitInterval.symm_zero
    obtain ⟨_, ⟨h, hh, rfl⟩, hhN⟩ := exists_mem_notMem_axisRotations hX hD (hH.map_conj w)
      (by rwa [coveringDim_quotient_map_conj]) (hγ.symm.smul w) (hsymm0 ▸ hw)
    exact ⟨h, hh, hhN⟩
  set g := rotation π with hg
  set Z : Set X := (fun p : SO3 × I => p.1 • γ p.2) '' {p | p.1⁻¹ * g * p.1 ∈ H} with hZ
  have hZc : IsClosed Z := ((hH.isClosed.preimage
    (by fun_prop : Continuous fun p : SO3 × I => p.1⁻¹ * g * p.1)).isCompact.image
    (by fun_prop : Continuous fun p : SO3 × I => p.1 • γ p.2)).isClosed
  set F : Set X := {y | axisRotations ≤ stabilizer SO3 y} \ Z with hFdef
  have hFc : IsClosed F := by
    refine ((((finite_singleton b).insert a).subset fun y hy => ?_).sdiff).isClosed
    exact (hF y).1 hy
  have hgN : g ∈ axisRotations := rotation_mulVec_e₃ π
  have hfix : ∀ y : X, g • y = y ↔ y ∈ Z ∪ F := by
    intro y
    constructor
    · intro hy
      by_cases hyZ : y ∈ Z
      · exact Or.inl hyZ
      refine Or.inr ⟨?_, hyZ⟩
      obtain ⟨u, s, rfl⟩ := hγ.exists_smul_eq y
      rcases eq_or_ne s 0 with rfl | hs0
      · refine (le_stabilizer_or_exists_of_rotation_pi_smul_eq hγ (w := 1)
          (by rwa [one_smul]) ⟨f, hf, by simpa using hfN⟩ ⟨u, rfl⟩ hy).resolve_right ?_
        rintro ⟨u', h1, h2⟩
        exact hyZ ⟨(u', 0), h2, h1⟩
      rcases eq_or_ne s 1 with rfl | hs1
      · refine (le_stabilizer_or_exists_of_rotation_pi_smul_eq hγ hw hf₁ ⟨u, rfl⟩
          hy).resolve_right ?_
        rintro ⟨u', h1, h2⟩
        exact hyZ ⟨(u', 1), h2, h1⟩
      · rw [smul_smul_eq_iff_conj_mem, hγ.stabilizer_eq s hs0 hs1] at hy
        exact absurd ⟨(u, s), hy, rfl⟩ hyZ
    · rintro (⟨⟨u, s⟩, hu, rfl⟩ | ⟨hy, -⟩)
      · exact (smul_smul_eq_iff_conj_mem _ _ _).2 (hγ.le_stabilizer s hu)
      · exact hy hgN
  -- `γ(0)` lies in `F`
  have h0F : γ 0 ∈ F := by
    refine ⟨show axisRotations ≤ stabilizer SO3 (γ 0) from
      hO ▸ axisRotations_le_axisSymmetries, ?_⟩
    rintro ⟨⟨u, s⟩, hu, h⟩
    obtain rfl := hγ.eq_of_smul_eq u s 0 h
    have huO : u ∈ axisSymmetries := hO ▸ mem_stabilizer_iff.2 h
    have hu' : u⁻¹ * g * u ∈ H := hu
    rw [inv_mul_rotation_pi_mul huO] at hu'
    exact hgH hu'
  -- a point of `Z` which is not fixed by `SO(2)`
  obtain ⟨u, hu⟩ := exists_inv_mul_rotation_pi_mul_eq (mul_self_eq_one_of_notMem hfO hfN)
    (fun h => hfN (h ▸ one_mem _))
  have huZ : u • γ 0 ∈ Z := ⟨(u, 0), show u⁻¹ * g * u ∈ H from hu ▸ hf, rfl⟩
  have huF : ¬axisRotations ≤ stabilizer SO3 (u • γ 0) := fun h => by
    have huO := mem_axisSymmetries_of_le_stabilizer hO.le h
    rw [inv_mul_rotation_pi_mul huO] at hu
    exact hfN (hu ▸ hgN)
  have hga : ∀ y : X, axisRotations ≤ stabilizer SO3 y → g • y = y := fun y hy => hy hgN
  have ha := (hF a).2 (Or.inl rfl)
  have hb := (hF b).2 (Or.inr rfl)
  rcases eq_or_eq_or_eq_of_isClosed hG hX (hS.isModCohomologySphere 2) (j := 1)
    (by rw [pow_one, sq]; exact rotation_pi_mul_self) hZc hFc
    (disjoint_left.2 fun y hy hy' => hy'.2 hy) hfix ⟨_, huZ⟩ ⟨_, h0F⟩ (hga a ha) (hga b hb)
    ((hfix _).2 (Or.inl huZ)) with h | h | h
  · exact hab h
  · exact huF (h ▸ ha)
  · exact huF (h ▸ hb)

end TopComb
