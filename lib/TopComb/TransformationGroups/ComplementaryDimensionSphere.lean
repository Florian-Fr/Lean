module

public import TopComb.TransformationGroups.ComplementaryDimensionTorus
public import TopComb.TransformationGroups.ReflectionFixed
public import TopComb.TransformationGroups.LocallySmoothFixed

/-!
# The complementary dimension theorem, part (b)

Theorem V.2.1(b) of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 230. Let a compact Lie group `G` act locally smoothly on a compact `n`-manifold
`M` that is an integral Čech cohomology `n`-sphere, with principal isotropy group `H`,
`d = dim G/H`, and let some point of `M^G` have a neighbourhood in `M^G` homeomorphic to
`ℝⁿ⁻ᵈ⁻¹` with `n - d - 1 ≥ 1`. Then `M^G` is an integral Čech cohomology `(n - d - 1)`-sphere.

The proof follows the book (p. 231). Let `T` be a maximal torus of `G`.

* If no maximal torus of `G` lies in `H` (the case `rank H < rank G`), then `M^T = M^G`, since
  every orbit that is not fixed is principal by Theorem V.2.1(a), and `M^T` is a cohomology
  sphere by Theorem III.10.2.
* If `T ⊆ H`, then near a fixed point the action is `V^G × W` with `G/H` the unit sphere of `W`
  (Theorem V.2.1(a)), and Theorem IV.5.3 gives `dim W^T = 1`. So `M^T` is an `(n - d)`-manifold
  and a cohomology `(n - d)`-sphere, the normalizer `N(T)` acts on `M^T` through a group of
  order `2` (the sign of its action on `W^T`), with fixed set `M^G`, and Theorem IV.2.6 applies.

* `TopComb.isClopen_setOf_isLocallyEuclideanAt`: the points of local dimension `k` form an open
  and closed set when the local dimension is locally constant;
* `TopComb.normalizerSign`: the homomorphism `N(T) → ℤ₂` given by the action on `W^T`;
* `TopComb.complementaryDimension_sphere`: **Theorem V.2.1(b)**.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Module TauCeti.Lie TopologicalSpace Pointwise

universe u

namespace TopComb

/-! ### Local dimension -/

/-- **Points of a given local dimension.** If every point of `X` has an open neighbourhood whose
points are all locally Euclidean of one dimension, then the points locally Euclidean of dimension
`k` form an open and closed set. -/
theorem isClopen_setOf_isLocallyEuclideanAt {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ k, ∀ y ∈ V, IsLocallyEuclideanAt y k)
    (k : ℕ) : IsClopen {x : X | IsLocallyEuclideanAt x k} := by
  refine ⟨?_, isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨V, hV, hxV, k', hk'⟩ := h x
    refine ⟨V, fun y hy hyk => hx ?_, hV, hxV⟩
    obtain rfl := (hk' y hy).eq hyk
    exact hk' x hxV
  · obtain ⟨V, hV, hxV, k', hk'⟩ := h x
    obtain rfl := (hk' x hxV).eq hx
    exact ⟨V, hk', hV, hxV⟩

/-! ### Splitting off the fixed vectors for a subgroup -/

/-- In the splitting `ℝᵐ = W ⊥ (ℝᵐ)^ρ`, the fixed vectors of a subgroup `L` are
`W^L ⊕ (ℝᵐ)^ρ`. -/
theorem finrank_orthogonalFixed_comp {K L : Type*} [Group K] [Group L] {m : ℕ}
    (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (ι : L →* K) :
    finrank ℝ (orthogonalFixed (ρ.comp ι)) =
      finrank ℝ (orthogonalFixed ((orthogonalFixedComplRep ρ).comp ι)) +
        finrank ℝ (orthogonalFixed ρ) := by
  set s := orthogonalFixedSplit ρ
  have hmem : ∀ p, s p ∈ orthogonalFixed (ρ.comp ι) ↔
      p.1 ∈ orthogonalFixed ((orthogonalFixedComplRep ρ).comp ι) := fun p => by
    simp only [mem_orthogonalFixed]
    exact forall_congr' fun l => orthogonalOp_orthogonalFixedSplit_eq_iff ρ (ι l) p
  let E : orthogonalFixed (ρ.comp ι) ≃ₗ[ℝ]
      orthogonalFixed ((orthogonalFixedComplRep ρ).comp ι) ×
        EuclideanSpace ℝ (Fin (finrank ℝ (orthogonalFixed ρ))) :=
    { toFun := fun v => (⟨(s.symm v).1, (hmem _).1 (by rw [s.apply_symm_apply]; exact v.2)⟩,
        (s.symm v).2)
      invFun := fun p => ⟨s (p.1, p.2), (hmem _).2 p.1.2⟩
      map_add' := fun v w => by ext <;> simp
      map_smul' := fun c v => by ext <;> simp
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun p => by ext <;> simp }
  rw [E.finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin]

/-! ### The sign of the normalizer -/

section Sign

variable {G : Type*} [Group G] {c : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin c) ℝ)

variable {σ} {H T : Subgroup G} {w₀ : EuclideanSpace ℝ (Fin c)}

/-- A unit vector is not its own negative. -/
theorem ne_neg_of_norm_eq_one (hw₀ : ‖w₀‖ = 1) : w₀ ≠ -w₀ := fun h => by
  have h2 : (2 : ℝ) • w₀ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel w₀
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, norm_zero] at hw₀
  exact zero_ne_one hw₀

/-- **The normalizer acts on `W^T` by signs.** Let `w₀` be a unit vector with isotropy group `H`
for an orthogonal representation `σ`, let `T ⊆ H` and let the fixed vectors of `T` form a line.
Then every element of the normalizer `N(T)` carries `w₀` to `±w₀`. -/
theorem orthogonalOp_eq_or_eq_neg (hw₀ : ‖w₀‖ = 1)
    (hstab : ∀ g, orthogonalOp σ g w₀ = w₀ ↔ g ∈ H) (hTH : T ≤ H)
    (hT1 : finrank ℝ (orthogonalFixed (σ.comp T.subtype)) = 1) {n : G}
    (hn : n ∈ Subgroup.normalizer (T : Set G)) :
    orthogonalOp σ n w₀ = w₀ ∨ orthogonalOp σ n w₀ = -w₀ := by
  set P := orthogonalFixed (σ.comp T.subtype)
  have hw₀P : w₀ ∈ P := mem_orthogonalFixed.2 fun t => (hstab t).2 (hTH t.2)
  have hvP : orthogonalOp σ n w₀ ∈ P := mem_orthogonalFixed.2 fun t => by
    have ht : n⁻¹ * t * n⁻¹⁻¹ ∈ T := conj_mem_of_mem_normalizer T (inv_mem hn) t t.2
    rw [inv_inv] at ht
    have h := (hstab _).2 (hTH ht)
    rw [orthogonalOp_mul_apply, orthogonalOp_mul_apply] at h
    have h' := congrArg (orthogonalOp σ n) h
    rwa [orthogonalOp_apply_inv_apply] at h'
  have hne : (⟨w₀, hw₀P⟩ : P) ≠ 0 := fun h => by
    have h0 : w₀ = 0 := congrArg Subtype.val h
    rw [h0, norm_zero] at hw₀
    exact zero_ne_one hw₀
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hT1 ⟨_, hvP⟩
  have ha' : a • w₀ = orthogonalOp σ n w₀ := congrArg Subtype.val ha
  have hnorm : |a| = 1 := by
    have h := congrArg norm ha'
    rwa [norm_orthogonalOp_apply, norm_smul, hw₀, mul_one, Real.norm_eq_abs] at h
  rcases (abs_eq zero_le_one).1 hnorm with h | h
  · left
    rw [← ha', h, one_smul]
  · right
    rw [← ha', h, neg_one_smul]

/-- Under the hypotheses of `TopComb.orthogonalOp_eq_or_eq_neg`, `ab` fixes `w₀` iff `a` and `b`
both fix `w₀` or both reverse it. -/
theorem orthogonalOp_mul_eq_iff (hw₀ : ‖w₀‖ = 1)
    (hstab : ∀ g, orthogonalOp σ g w₀ = w₀ ↔ g ∈ H) (hTH : T ≤ H)
    (hT1 : finrank ℝ (orthogonalFixed (σ.comp T.subtype)) = 1) {a b : G}
    (ha : a ∈ Subgroup.normalizer (T : Set G)) (hb : b ∈ Subgroup.normalizer (T : Set G)) :
    orthogonalOp σ (a * b) w₀ = w₀ ↔ (orthogonalOp σ a w₀ = w₀ ↔ orthogonalOp σ b w₀ = w₀) := by
  have hne := ne_neg_of_norm_eq_one hw₀
  rw [orthogonalOp_mul_apply]
  rcases orthogonalOp_eq_or_eq_neg hw₀ hstab hTH hT1 ha with h1 | h1 <;>
    rcases orthogonalOp_eq_or_eq_neg hw₀ hstab hTH hT1 hb with h2 | h2 <;>
    simp [h1, h2, hne.symm]

/-- **The sign homomorphism `N(T) → ℤ₂`.** Under the hypotheses of
`TopComb.orthogonalOp_eq_or_eq_neg`, the sign of the action of `N(T)` on `w₀`. -/
def normalizerSign (hw₀ : ‖w₀‖ = 1) (hstab : ∀ g, orthogonalOp σ g w₀ = w₀ ↔ g ∈ H)
    (hTH : T ≤ H) (hT1 : finrank ℝ (orthogonalFixed (σ.comp T.subtype)) = 1) :
    Subgroup.normalizer (T : Set G) →* Multiplicative (ZMod 2) where
  toFun n := if orthogonalOp σ n w₀ = w₀ then 1 else Multiplicative.ofAdd 1
  map_one' := by simp [orthogonalOp_one]
  map_mul' a b := by
    have h := orthogonalOp_mul_eq_iff hw₀ hstab hTH hT1 a.2 b.2
    simp only [Subgroup.coe_mul]
    by_cases ha : orthogonalOp σ a w₀ = w₀ <;> by_cases hb : orthogonalOp σ b w₀ = w₀
    · simp [ha, hb, h]
    · simp [ha, hb, h]
    · simp [ha, hb, h]
    · simp only [ha, hb, h, iff_self, ↓reduceIte]
      rfl

/-- The sign of `n` is trivial iff `n` fixes `w₀`. -/
theorem normalizerSign_eq_one_iff (hw₀ : ‖w₀‖ = 1)
    (hstab : ∀ g, orthogonalOp σ g w₀ = w₀ ↔ g ∈ H) (hTH : T ≤ H)
    (hT1 : finrank ℝ (orthogonalFixed (σ.comp T.subtype)) = 1)
    (n : Subgroup.normalizer (T : Set G)) :
    normalizerSign hw₀ hstab hTH hT1 n = 1 ↔ orthogonalOp σ n w₀ = w₀ := by
  change (if orthogonalOp σ n w₀ = w₀ then 1 else Multiplicative.ofAdd 1) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

end Sign

/-! ### The action of the normalizer on the fixed set of the torus -/

section Normalizer

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {c : ℕ}
  {σ : G →* Matrix.orthogonalGroup (Fin c) ℝ} {H T : Subgroup G}
  {w₀ : EuclideanSpace ℝ (Fin c)}

/-- **An element of the normalizer reversing `w₀`.** If some `g` carries `w₀` to `-w₀`, then so
does some element of the normalizer `N(T)` of a maximal torus `T` of `H = G_{w₀}`. -/
theorem exists_normalizer_orthogonalOp_eq_neg (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hHc : IsClosed (H : Set G)) (hT : IsMaximalTorusOf H T)
    (hstab : ∀ g, orthogonalOp σ g w₀ = w₀ ↔ g ∈ H) {g : G}
    (hg : orthogonalOp σ g w₀ = -w₀) :
    ∃ ν ∈ Subgroup.normalizer (T : Set G), orthogonalOp σ ν w₀ = -w₀ := by
  obtain ⟨ν, hνN, hν⟩ := hT.exists_normalizer_smul hG hHc (g := g) fun t ht => by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← hstab, mul_inv_rev,
      orthogonalOp_mul_apply, orthogonalOp_mul_apply, hg, map_neg,
      (hstab _).2 (hT.le (inv_mem ht)), ← hg, orthogonalOp_inv_apply_apply]
  refine ⟨ν, hνN, ?_⟩
  have h := (hstab _).2 (QuotientGroup.eq.1 hν)
  rw [orthogonalOp_mul_apply, hg] at h
  have h' := congrArg (orthogonalOp σ ν) h
  rwa [orthogonalOp_apply_inv_apply, eq_comm] at h'

variable {M : Type*} [TopologicalSpace M] [MulAction G M]

omit [TopologicalSpace M] in
/-- **The normalizer on a principal `T`-fixed point.** In the setting of
`TopComb.orthogonalOp_eq_or_eq_neg`, with `T` a maximal torus of `H`, an element `n` of `G`
fixes a point `z` of `M^T` of type `G/H` iff `n` fixes `w₀`: the isotropy group of `z` is
`H`. -/
theorem smul_eq_iff_of_mem_pointsOfType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hHc : IsClosed (H : Set G)) (hT : IsMaximalTorusOf H T) (hw₀ : ‖w₀‖ = 1)
    (hstab : ∀ g, orthogonalOp σ g w₀ = w₀ ↔ g ∈ H)
    (hT1 : finrank ℝ (orthogonalFixed (σ.comp T.subtype)) = 1) {z : M}
    (hzT : ∀ t ∈ T, t • z = z) (hzH : z ∈ pointsOfType G H) (n : G) :
    n • z = z ↔ orthogonalOp σ n w₀ = w₀ := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
    (hzH : OrbitType.mk (stabilizer G z) = OrbitType.mk H)
  have hmemH : ∀ g, g ∈ H ↔ a⁻¹ * g * a ∈ stabilizer G z := fun g => by
    rw [← ha, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  obtain ⟨ν, hνN, hν⟩ := hT.exists_normalizer_smul hG hHc (g := a⁻¹) fun t ht => by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, hmemH]
    have : a⁻¹ * ((t * a⁻¹)⁻¹ * a⁻¹) * a = t⁻¹ := by group
    rw [this]
    exact inv_mem (hzT t ht)
  have hb : ν⁻¹ * a⁻¹ ∈ H := QuotientGroup.eq.1 hν
  have e1 : n • z = z ↔ a * n * a⁻¹ ∈ H := by
    rw [hmemH, ← mem_stabilizer_iff]
    constructor <;> intro h <;> simpa [mul_assoc] using h
  have e2 : a * n * a⁻¹ ∈ H ↔ ν⁻¹ * n * ν ∈ H := by
    have : ν⁻¹ * n * ν = (ν⁻¹ * a⁻¹) * (a * n * a⁻¹) * (ν⁻¹ * a⁻¹)⁻¹ := by group
    rw [this, H.mul_mem_cancel_right (inv_mem hb), H.mul_mem_cancel_left hb]
  rw [e1, e2, ← hstab, orthogonalOp_mul_apply, orthogonalOp_mul_apply]
  have hinj : ∀ X Y, orthogonalOp σ ν⁻¹ X = orthogonalOp σ ν⁻¹ Y ↔ X = Y := fun X Y =>
    ⟨fun h => by simpa [orthogonalOp_apply_inv_apply] using congrArg (orthogonalOp σ ν) h,
      fun h => h ▸ rfl⟩
  rcases orthogonalOp_eq_or_eq_neg hw₀ hstab hT.le hT1 hνN with h | h
  · have hw := orthogonalOp_inv_apply_apply σ ν w₀
    rw [h] at hw
    rw [h]
    calc orthogonalOp σ ν⁻¹ (orthogonalOp σ n w₀) = w₀ ↔
          orthogonalOp σ ν⁻¹ (orthogonalOp σ n w₀) = orthogonalOp σ ν⁻¹ w₀ := by rw [hw]
      _ ↔ _ := hinj _ _
  · have hw := orthogonalOp_inv_apply_apply σ ν w₀
    rw [h] at hw
    rw [h]
    calc orthogonalOp σ ν⁻¹ (orthogonalOp σ n (-w₀)) = w₀ ↔
          orthogonalOp σ ν⁻¹ (orthogonalOp σ n (-w₀)) = orthogonalOp σ ν⁻¹ (-w₀) := by rw [hw]
      _ ↔ orthogonalOp σ n (-w₀) = -w₀ := hinj _ _
      _ ↔ _ := by rw [map_neg, neg_inj]

end Normalizer


/-! ### Theorem V.2.1(b) -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M]

/-- **Theorem V.2.1(b) when `rank H < rank G`** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Theorem V.2.1(b), p. 231). Under the hypotheses of Theorem V.2.1, if no maximal
torus of `G` lies in `H`, then `M^G = M^T` for a maximal torus `T`, an integral Čech cohomology
`(n - d - 1)`-sphere. -/
theorem isIntCohomologySphere_fixedPoints_of_forall_not_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1) {x₀ : M}
    (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1))
    (hno : ∀ T : Subgroup G, IsMaximalTorus T → ¬T ≤ H) :
    Cech.IsIntCohomologySphere (fixedPoints G M) (n - d - 1) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨hprin, hlocF, -⟩ := complementaryDimension_principal hG hM hS hH hd hdn hx₀ hloc
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  obtain ⟨T, hTt, -, hTd⟩ := exists_isTorus_coveringDim_eq_lieRank hG (⊤ : Subgroup G)
  have hT : IsMaximalTorus T := isMaximalTorusOf_top_iff.1
    ((isMaximalTorusOf_iff_coveringDim_eq hG isClosed_univ).2 ⟨hTt, le_top, hTd⟩)
  have hTF : fixedPoints T M = fixedPoints G M := by
    ext y
    refine ⟨fun hy => ?_, fun hy t => hy t⟩
    by_contra hyF
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
      ((isPrincipalOrbit_iff_mem_pointsOfType hH).1 (hprin y hyF) :
        OrbitType.mk (stabilizer G y) = OrbitType.mk H)
    refine hno (T.map (MulAut.conj a).toMonoidHom) ?_ ?_
    · have h := (isMaximalTorusOf_top_iff.2 hT).map_conj a
      rw [Subgroup.map_top_of_surjective _ (MulAut.conj a).surjective] at h
      exact isMaximalTorusOf_top_iff.1 h
    · rw [← ha]
      exact Subgroup.map_mono fun t ht => hy ⟨t, ht⟩
  obtain ⟨r, hr⟩ := exists_isIntCohomologySphere_fixedPoints_torus hG hM hn hS hTt
    ⟨x₀, fun t => hx₀ t⟩
  have hrF := hr.of_homeomorph (Homeomorph.setCongr hTF)
  have hFc : IsClosed (fixedPoints G M) := by
    rw [← hTF]
    exact isClosed_fixedPoints_subgroup T
  have : CompactSpace (fixedPoints G M) := isCompact_iff_compactSpace.1 hFc.isCompact
  have hlocF' : ∀ x : fixedPoints G M, IsLocallyEuclideanAt x (n - d - 1) := fun x =>
    hlocF x.1 x.2
  have hrd := hrF.eq_of_isLocallyEuclideanAt (k := n - d - 1) (by omega) isOpen_univ
    isClosed_univ ⟨⟨x₀, hx₀⟩, trivial⟩ fun a _ => hlocF' a
  rwa [hrd] at hrF

/-- **Theorem V.2.1(b) when `T ⊆ H`** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Theorem V.2.1(b), p. 231). Under the hypotheses of Theorem V.2.1, let a maximal torus `T`
of `G` lie in `H`. Then `M^T` is an `(n - d)`-manifold and an integral Čech cohomology
`(n - d)`-sphere, on which `N(T)` acts through `ℤ₂` with fixed set `M^G`; by Theorem IV.2.6,
`M^G` is an integral Čech cohomology `(n - d - 1)`-sphere. -/
theorem isIntCohomologySphere_fixedPoints_of_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    {d : ℕ} (hd : coveringDim (G ⧸ H) = d) (hdn : 1 ≤ n - d - 1) {x₀ : M}
    (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1))
    {T : Subgroup G} (hT : IsMaximalTorus T) (hTH : T ≤ H) :
    Cech.IsIntCohomologySphere (fixedPoints G M) (n - d - 1) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨hprin, hlocF, -⟩ := complementaryDimension_principal hG hM hS hH hd hdn hx₀ hloc
  have hn : ∀ x : M, IsLocallyEuclideanAt x n := fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x
  have : PreconnectedSpace M := hS.preconnectedSpace (by omega)
  have : Nonempty M := ⟨x₀⟩
  have : ConnectedSpace M := { toNonempty := ⟨x₀⟩ }
  have : PreconnectedSpace (orbitRel.Quotient G M) :=
    inferInstanceAs (PreconnectedSpace (Quotient (orbitRel G M)))
  obtain ⟨-, hHd⟩ := hH.isOpen_dense_pointsOfType hG hM
  have hHc : IsClosed (H : Set G) := hH.isClosed
  have hTc : IsClosed (T : Set G) := hT.isTorus.isCompact.isClosed
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isTorus.isCompact
  have hTH' : IsMaximalTorusOf H T := (isMaximalTorusOf_of_isMaximalTorus hG hHc hT hTH).1
  have hP : ∀ y : M, y ∉ fixedPoints G M → y ∈ pointsOfType G H := fun y hy =>
    (isPrincipalOrbit_iff_mem_pointsOfType hH).1 (hprin y hy)
  -- the chart at `x₀`
  obtain ⟨U, ρ, f, hU, hρ, hf, hxU, -⟩ :=
    exists_fixedPoints_chart_of_chartedSpace (n := n) hM hx₀
  have hk : finrank ℝ (orthogonalFixed ρ) = n - d - 1 :=
    (isLocallyEuclideanAt_fixedPoints_of_chart hU hf ⟨x₀, hxU⟩ hx₀).eq (hlocF x₀ hx₀)
  obtain ⟨y₁, hy₁F⟩ := exists_notMem_fixedPoints_of_chart hf (by omega)
  obtain ⟨y, hyF, hyH⟩ := exists_stabilizer_eq_of_chart hf hy₁F (hP _ hy₁F)
  have hTk := finrank_orthogonalFixed_torus_of_chart hG hρ hU hf hHc hHd hd (by omega) hT hTH
    hyF hyH
  -- the line `W^T`
  set σ := orthogonalFixedComplRep ρ with hσ
  have hW1 : finrank ℝ (orthogonalFixed (σ.comp T.subtype)) = 1 := by
    have := finrank_orthogonalFixed_comp ρ T.subtype
    rw [← hσ] at this
    omega
  set u := ((orthogonalFixedSplit ρ).symm (f y)).1
  have hu := split_fst_ne_zero_of_chart hf hyF
  set w₀ := ‖u‖⁻¹ • u
  have hw₀ : ‖w₀‖ = 1 := norm_smul_inv_norm hu
  have hstab : ∀ g, orthogonalOp σ g w₀ = w₀ ↔ g ∈ H := fun g => by
    let _ := orthogonalMulAction σ
    rw [← hyH, stabilizer_eq_of_chart hf y, ← stabilizer_inv_norm_smul σ hu, mem_stabilizer_iff,
      orthogonalMulAction_smul]
  -- an element `ν` of `N(T)` with `ν w₀ = -w₀`
  have htr := forall_exists_orthogonalOp_eq_of_chart hG hρ hU hf hHd hd (by omega)
  obtain ⟨g, hg⟩ := htr w₀ (-w₀) hw₀ (by rw [norm_neg, hw₀])
  obtain ⟨ν, hνN, hν⟩ := exists_normalizer_orthogonalOp_eq_neg hG hHc hTH' hstab hg
  -- `N(T)` acting on `M^T`
  set N := Subgroup.normalizer (T : Set G)
  set Z := fixedSubMulAction T M
  have hZT : (Z : Set M) = fixedPoints T M := by
    ext z
    exact ⟨fun h t => h t t.2, fun h t ht => h ⟨t, ht⟩⟩
  have hzP : ∀ z : Z, (z : M) ∉ fixedPoints G M → ∀ m : G,
      m • (z : M) = z ↔ orthogonalOp σ m w₀ = w₀ := fun z hz m =>
    smul_eq_iff_of_mem_pointsOfType hG hHc hTH' hw₀ hstab hW1 (fun t ht => z.2 t ht) (hP _ hz) m
  have hZν : ∀ z : Z, (z : M) ∈ fixedPoints G M ↔ ν • (z : M) = z := fun z => by
    refine ⟨fun h => h ν, fun h => ?_⟩
    by_contra hz
    rw [hzP z hz, hν] at h
    exact ne_neg_of_norm_eq_one hw₀ h.symm
  -- the action of `ℤ₂`
  set χ := normalizerSign hw₀ hstab hTH hW1
  have hχ : Surjective χ := fun γ => by
    have hχν : χ ⟨ν, hνN⟩ ≠ 1 := fun h => by
      rw [normalizerSign_eq_one_iff] at h
      exact ne_neg_of_norm_eq_one hw₀ (hν.symm.trans h).symm
    rcases (show ∀ γ : Multiplicative (ZMod 2), γ = 1 ∨ γ = Multiplicative.ofAdd 1 by decide) γ
      with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · refine ⟨⟨ν, hνN⟩, ?_⟩
      revert hχν
      generalize χ ⟨ν, hνN⟩ = γ'
      revert γ'
      decide
  have hker : ∀ m : N, χ m = 1 → ∀ z : Z, m • z = z := fun m hm z => by
    rw [normalizerSign_eq_one_iff] at hm
    by_cases hz : (z : M) ∈ fixedPoints G M
    · exact Subtype.ext (hz m)
    · exact Subtype.ext ((hzP z hz m).2 hm)
  let _ := mulActionOfSurjective χ hχ hker
  have hχZ := mulActionOfSurjective_smul χ hχ hker
  have : ContinuousSMul (Multiplicative (ZMod 2)) Z :=
    ⟨continuous_prod_of_discrete_left.2 fun γ => by
      change Continuous fun z : Z => surjInv hχ γ • z
      exact continuous_const_smul _⟩
  have : CompactSpace N :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_normalizer hTc).isCompact
  have hZs : IsLocallySmooth (Multiplicative (ZMod 2)) Z :=
    (isLocallySmooth_fixedSubMulAction hG hM T hTc).of_surjective χ hχ hχZ
  have hfixΓ : ∀ z : Z, z ∈ fixedPoints (Multiplicative (ZMod 2)) Z ↔
      (z : M) ∈ fixedPoints G M := fun z => by
    constructor
    · intro h
      rw [hZν]
      exact congrArg Subtype.val ((hχZ ⟨ν, hνN⟩ z).symm.trans (h _))
    · intro h γ
      obtain ⟨m, rfl⟩ := hχ γ
      rw [hχZ]
      exact Subtype.ext (h m)
  let Φ : fixedPoints (Multiplicative (ZMod 2)) Z ≃ₜ fixedPoints G M :=
    { toFun := fun z => ⟨z.1.1, (hfixΓ z.1).1 z.2⟩
      invFun := fun x => ⟨⟨x.1, fun t _ => x.2 t⟩, (hfixΓ _).2 x.2⟩
      left_inv := fun z => rfl
      right_inv := fun x => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  -- `M^T` is an `(n - d)`-manifold and an `(n - d)`-sphere
  have hMT := hM.subgroup hG T hTc
  have hTloc : ∀ z : fixedPoints T M, ∃ V : Set (fixedPoints T M), IsOpen V ∧ z ∈ V ∧
      ∃ k, ∀ w ∈ V, IsLocallyEuclideanAt w k := fun z => by
    obtain ⟨U', ρ', f', hU', -, hf', hzU', -⟩ :=
      exists_fixedPoints_chart_of_chartedSpace (G := T) (n := n) hMT z.2
    exact ⟨Subtype.val ⁻¹' U', hU'.preimage continuous_subtype_val, hzU', _,
      fun w hw => isLocallyEuclideanAt_fixedPoints_of_chart hU' hf' ⟨w, hw⟩ w.2⟩
  have hA := isClopen_setOf_isLocallyEuclideanAt hTloc (n - d)
  have hx₀T : IsLocallyEuclideanAt (⟨x₀, fun t => hx₀ t⟩ : fixedPoints T M) (n - d) := by
    have h := isLocallyEuclideanAt_fixedPoints_of_chart (L := T) (ρ := ρ.comp T.subtype) hU
      (fun t v => hf t v) ⟨x₀, hxU⟩ (fun t => hx₀ t)
    rwa [hTk, hk, show n - d - 1 + 1 = n - d by omega] at h
  obtain ⟨r, hr⟩ := exists_isIntCohomologySphere_fixedPoints_torus hG hM hn hS hT.isTorus
    ⟨x₀, fun t => hx₀ t⟩
  have : CompactSpace (fixedPoints T M) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedPoints_subgroup T).isCompact
  have hrd : r = n - d := hr.eq_of_isLocallyEuclideanAt (by omega) hA.isOpen hA.isClosed
    ⟨_, hx₀T⟩ fun a ha => ha
  rw [hrd] at hr
  have : PreconnectedSpace (fixedPoints T M) := hr.preconnectedSpace (by omega)
  have hAu := hA.eq_univ ⟨_, hx₀T⟩
  have hZTloc : Cech.IsLocallyEuclidean (n - d) (fixedPoints T M) :=
    Cech.isLocallyEuclidean_iff.2 fun z => by
      have hz : z ∈ {x : fixedPoints T M | IsLocallyEuclideanAt x (n - d)} := hAu ▸ mem_univ z
      exact hz
  -- Theorem IV.2.6
  let eZ : fixedPoints T M ≃ₜ Z := Homeomorph.setCongr hZT.symm
  have : CompactSpace Z := eZ.compactSpace
  have h1 : n - d - 1 + 1 = n - d := by omega
  have hZloc : Cech.IsLocallyEuclidean (n - d - 1 + 1) Z := by
    rw [h1]
    exact hZTloc.homeomorph eZ
  have hZS : Cech.IsIntCohomologySphere Z (n - d - 1 + 1) := by
    rw [h1]
    exact hr.of_homeomorph eZ
  have : SecondCountableTopology Z := eZ.symm.isEmbedding.secondCountableTopology
  have hFZ : Cech.IsLocallyEuclidean (n - d - 1) (fixedPoints (Multiplicative (ZMod 2)) Z) :=
    (Cech.isLocallyEuclidean_iff.2 fun x => hlocF x.1 x.2).homeomorph Φ.symm
  have hFne : (fixedPoints (Multiplicative (ZMod 2)) Z).Nonempty :=
    ⟨⟨x₀, fun t _ => hx₀ t⟩, (hfixΓ _).2 hx₀⟩
  exact (isIntCohomologySphere_fixedPoints_of_card_eq_two (by simp) hZs hZloc hZS hFZ
    hFne).1.of_homeomorph Φ

/-- **Theorem V.2.1(b)** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.2.1,
p. 230). Let a compact Lie group `G` act locally smoothly on a compact `n`-manifold `M` that is an
integral Čech cohomology `n`-sphere, with principal isotropy group `H` and principal orbits of
dimension `d = dim G/H`. Let `n - d - 1 ≥ 1` and let some point of `M^G` have a neighbourhood in
`M^G` homeomorphic to `ℝⁿ⁻ᵈ⁻¹`. Then `M^G` is an integral Čech cohomology `(n - d - 1)`-sphere. -/
theorem complementaryDimension_sphere (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdn : 1 ≤ n - d - 1) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1)) :
    Cech.IsIntCohomologySphere (fixedPoints G M) (n - d - 1) := by
  by_cases h : ∃ T : Subgroup G, IsMaximalTorus T ∧ T ≤ H
  · obtain ⟨T, hT, hTH⟩ := h
    exact isIntCohomologySphere_fixedPoints_of_le hG hM hS hH hd hdn hx₀ hloc hT hTH
  · exact isIntCohomologySphere_fixedPoints_of_forall_not_le hG hM hS hH hd hdn hx₀ hloc
      fun T hT hTH => h ⟨T, hT, hTH⟩

end Main

/-! ### Theorem V.2.1(a) for each orbit -/

section Orbit

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type*}
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [T2Space M]

/-- **An orbit with isotropy group `H`.** If `G/H` is `G`-homeomorphic to the unit sphere of an
orthogonal representation `σ`, then so is the orbit of every point with isotropy group `H`. -/
theorem exists_homeomorph_orbit_of_stabilizer_eq {y : M} {H : Subgroup G}
    (hst : stabilizer G y = H) {c : ℕ} (σ : G →* Matrix.orthogonalGroup (Fin c) ℝ)
    (e : G ⧸ H ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1)
    (he : ∀ (g : G) (q : G ⧸ H), (e (g • q) : EuclideanSpace ℝ (Fin c)) = orthogonalOp σ g (e q)) :
    ∃ e' : orbit G y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1,
      ∀ (g : G) (z : orbit G y),
        (e' (g • z) : EuclideanSpace ℝ (Fin c)) = orthogonalOp σ g (e' z) := by
  subst hst
  set Φ := quotientStabilizerHomeomorphOrbit (G := G) y
  have hΦ : ∀ h : G, Φ.symm ⟨h • y, mem_orbit y h⟩ = (h : G ⧸ stabilizer G y) := fun h => by
    apply Φ.injective
    rw [Φ.apply_symm_apply]
    exact Subtype.ext (quotientStabilizerHomeomorphOrbit_mk y h).symm
  refine ⟨Φ.symm.trans e, fun g z => ?_⟩
  obtain ⟨h, hh⟩ := mem_orbit_iff.1 z.2
  have hz : z = ⟨h • y, mem_orbit y h⟩ := Subtype.ext hh.symm
  have hgz : g • z = ⟨(g * h) • y, mem_orbit y (g * h)⟩ := by
    rw [hz]
    exact Subtype.ext (mul_smul g h y).symm
  simp only [Homeomorph.trans_apply]
  rw [hgz, hz, hΦ, hΦ, ← he, MulAction.Quotient.smul_mk, smul_eq_mul]

end Orbit

section OrbitMain

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M]

/-- **Theorem V.2.1(a), orbit form** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.2.1, p. 230). Under the hypotheses of Theorem V.2.1, there is an orthogonal
representation `ρ` of `G` on `ℝᵈ⁺¹` such that every orbit that is not fixed is principal and
`G`-homeomorphic to the unit sphere `Sᵈ ⊆ ℝᵈ⁺¹`. -/
theorem complementaryDimension_orbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hS : Cech.IsIntCohomologySphere M n) {H : Subgroup G}
    (hH : IsPrincipalIsotropy G M H) {d : ℕ} (hd : coveringDim (G ⧸ H) = d)
    (hdn : 1 ≤ n - d - 1) {x₀ : M} (hx₀ : x₀ ∈ fixedPoints G M)
    (hloc : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : fixedPoints G M) (n - d - 1)) :
    ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      ∀ x : M, x ∉ fixedPoints G M → IsPrincipalOrbit G x ∧
        ∃ e : orbit G x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ∀ (g : G) (y : orbit G x),
            (e (g • y) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e y) := by
  have := hG.isTopologicalGroup
  obtain ⟨hprin, -, ρ, hρ, e, he⟩ :=
    complementaryDimension_principal hG hM hS hH hd hdn hx₀ hloc
  refine ⟨ρ, hρ, fun x hx => ⟨hprin x hx, ?_⟩⟩
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1
    ((isPrincipalOrbit_iff_mem_pointsOfType hH).1 (hprin x hx) :
      OrbitType.mk (stabilizer G x) = OrbitType.mk H)
  have hst : stabilizer G (a • x) = H := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, ha]
  obtain ⟨e', he'⟩ := exists_homeomorph_orbit_of_stabilizer_eq hst ρ e he
  refine ⟨(Homeomorph.setCongr (orbit_smul a x).symm).trans e', fun g y => ?_⟩
  exact he' g ⟨y, (orbit_smul a x).symm ▸ y.2⟩

end OrbitMain

end TopComb
