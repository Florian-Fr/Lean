module

public import TopComb.TransformationGroups.SpecialExceptionalTorsion
public import TopComb.TransformationGroups.SurfaceOrbitSpaceTorsor
public import TopComb.TransformationGroups.SubgroupSpaceLimits.IdentityComponents

@[expose] public section

/-!
# Homology classes of loops in exceptional orbits

Let `G` be a connected compact Lie group which acts locally smoothly on `M` with two-dimensional
orbit space, and let `x` be a point on an exceptional orbit with a rotation chart of order `k`. For
every `h ∈ G_x` and every path `g` from `1` to `h` in `G` the path `s ↦ g(s) x` is a loop.

* `TopComb.IsRotationChart.exists_loop_class`: if the loops in the principal orbits have the class
  zero in `H₁(M; ℤ)`, then the classes of these loops form a cyclic group of order `k`, and a
  homomorphism `H₁(M; ℤ) → ℤ/k` which vanishes on the loops in the other orbits detects it.
* `TopComb.IsRotationChart.relIndex_eq`: the number `k` is the index of every principal isotropy
  group `L ⊆ G_x` in `G_x`.
-/

noncomputable section

open Set Filter Topology MulAction Function
open scoped unitInterval

namespace TopComb

open Cech

section OrbitLoop

variable {G M : Type} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M]
  [ContinuousSMul G M]

/-- **The loop `s ↦ g(s) x`** for a path `g` in `G` from `1` to an element of `G_x`. -/
def orbitLoop {x : M} {h : G} (g : Path (1 : G) h) (hx : h • x = x) : Path x x where
  toFun s := g s • x
  source' := by simp
  target' := by simp [hx]

/-- The class of `s ↦ g(s) x` does not change along a path of fixed points of the end of `g`. -/
theorem loopHomology_orbitLoop_eq {h : G} (g : Path (1 : G) h) (τ : C(I, M))
    (hτ : ∀ r, h • τ r = τ r) {x y : M} (hx : τ 0 = x) (hy : τ 1 = y) :
    loopHomology (orbitLoop g (hx ▸ hτ 0)) = loopHomology (orbitLoop g (hy ▸ hτ 1)) := by
  subst hx hy
  exact loopHomology_eq_of_freeHomotopy ⟨fun p => g p.1 • τ p.2, by fun_prop⟩
    (fun r => by simp [hτ]) _ _ (fun _ => rfl) fun _ => rfl

/-- The classes of the loops `s ↦ g(s) x` form a group. -/
theorem exists_loopHomology_orbitLoop_add [ContinuousMul G] {x : M} {h h' : G} (g : Path (1 : G) h)
    (g' : Path (1 : G) h') (hx : h • x = x) (hx' : h' • x = x) : ∃ g'' : Path (1 : G) (h * h'),
      loopHomology (orbitLoop (x := x) g'' (by rw [mul_smul, hx', hx])) =
        loopHomology (orbitLoop g hx) + loopHomology (orbitLoop g' hx') := by
  refine ⟨g'.trans ((g.map (continuous_mul_const h')).cast (one_mul h').symm rfl), ?_⟩
  rw [add_comm, ← loopHomology_trans]
  refine congrArg _ (Path.ext (funext fun s => ?_))
  change (g'.trans _ s) • x = _
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · change (g _ * h') • x = g _ • x
    rw [mul_smul, hx']

/-- The loops `s ↦ g(s) y` in the orbit `P = G(y)` have the class zero if
`H₁(P; ℤ) → H₁(M; ℤ)` is trivial. -/
theorem loopHomology_orbitLoop_eq_zero {p y : M}
    (hP : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) = 0)
    (hy : y ∈ orbit G p) {h : G} (g : Path (1 : G) h) (hx : h • y = y) :
    loopHomology (orbitLoop g hx) = 0 := by
  let γ : Path (⟨y, hy⟩ : orbit G p) ⟨y, hy⟩ :=
    { toFun := fun s => ⟨g s • y, mem_orbit_of_mem_orbit _ hy⟩
      source' := by simp
      target' := by simp [hx] }
  refine (map_loopHomology ⟨((↑) : orbit G p → M), continuous_subtype_val⟩ γ).symm.trans ?_
  rw [hP]
  rfl

end OrbitLoop

section Chart

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] {x : M} {k : ℕ}
  {r : stabilizer G x →* Circle} {η : ℂ → M}

/-- **The classes of the loops in an exceptional orbit** `G(x)` with a rotation chart of order `k`,
if the loops in the principal orbits have the class zero: they are the multiples of the class `c` of
one of them, `k c = 0`, and there is a homomorphism `f : H₁(M; ℤ) → ℤ/k` with `f(c) = 1` which
vanishes on the loops in the other orbits. -/
theorem IsRotationChart.exists_loop_class [LocallyConnectedSpace M]
    [T2Space (orbitRel.Quotient G M)] (h : IsRotationChart G x k r η)
    {w : orbitRel.Quotient G M → Circle} (hw : Surface.IsWindingAt w (Quotient.mk _ x))
    (h0 : ∀ {a : G} (g : Path (1 : G) a) (ha : a • η 1 = η 1), loopHomology (orbitLoop g ha) = 0) :
    ∃ (c : HOneInt M) (f : HOneInt M →+ ZMod k), k • c = 0 ∧ f c = 1 ∧
      (∃ (a : G) (g : Path (1 : G) a) (ha : a • x = x), c = loopHomology (orbitLoop g ha)) ∧
      (∀ {a : G} (g : Path (1 : G) a) (ha : a • x = x),
        loopHomology (orbitLoop g ha) ∈ AddSubgroup.zmultiples c) ∧
      ∀ y : M, Quotient.mk (orbitRel G M) y ≠ Quotient.mk _ x → ∀ {a : G} (g : Path (1 : G) a)
        (ha : a • y = y), f (loopHomology (orbitLoop g ha)) = 0 := by
  have hk := h.ne_zero
  obtain ⟨h₀, hh₀⟩ := h.exists_eq
  have hη := h.continuous
  -- elements which act trivially on the slice
  have hker : ∀ (a : stabilizer G x) (g : Path (1 : G) a), r a = 1 →
      loopHomology (orbitLoop g a.2) = 0 := fun a g ha => by
    have hfix : ∀ v : ℂ, (a : G) • η v = η v := fun v => by rw [← h.smul, ha]; simp
    exact (loopHomology_orbitLoop_eq g ⟨fun s : I => η ((s : ℝ) : ℂ), by fun_prop⟩
      (fun s => hfix _) (by simp [h.apply_zero]) (y := η 1) (by simp)).trans (h0 g (hfix 1))
  let g₁ : Path (1 : G) ((h₀⁻¹ : stabilizer G x) : G) := PathConnectedSpace.somePath _ _
  set c := loopHomology (orbitLoop g₁ (h₀⁻¹).2) with hc
  have hmul : ∀ m : ℕ, ∃ (a : stabilizer G x) (g : Path (1 : G) a), r a = (r h₀⁻¹) ^ m ∧
      loopHomology (orbitLoop g a.2) = m • c := fun m => by
    induction m with
    | zero => exact ⟨1, Path.refl _, by simp, by rw [zero_smul]; exact hker 1 _ (map_one r)⟩
    | succ m ih =>
      obtain ⟨a, g, ha, hg⟩ := ih
      obtain ⟨g', hg'⟩ := exists_loopHomology_orbitLoop_add g g₁ a.2 (h₀⁻¹).2
      exact ⟨a * h₀⁻¹, g', by rw [map_mul, ha, pow_succ], by rw [succ_nsmul, ← hg]; exact hg'⟩
  have hpow : r h₀ ^ k = 1 := by
    refine Circle.ext ?_
    rw [Circle.coe_pow, hh₀, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk),
      Complex.exp_two_pi_mul_I, Circle.coe_one]
  have hkc : k • c = 0 := by
    obtain ⟨a, g, ha, hg⟩ := hmul k
    rw [← hg]
    exact hker a g (by rw [ha, map_inv, inv_pow, hpow, inv_one])
  obtain ⟨t, ht, ⟨δ, hδ, h1⟩, h2⟩ := h.exists_isTorsorData hw (a₀ := (1 : ZMod k)) (by simp)
  obtain ⟨f, hf⟩ := ht.exists_homology_addMonoidHom
  have hfc : f c = -δ := by
    let e : ℝ → ℂ := fun s => Complex.exp (s * (2 * Real.pi * Complex.I / k))
    have he : Continuous e := by fun_prop
    have he0 : e 0 = 1 := by simp [e]
    have he1 : ∀ v : ℂ, ((h₀⁻¹ : stabilizer G x) : G) • η (v * e 1) = η v := fun v => by
      rw [← h.smul, map_inv, Circle.coe_inv, hh₀]
      congr 1
      have : e 1 = Complex.exp (2 * Real.pi * Complex.I / k) := by simp [e]
      rw [this]
      field_simp [Complex.exp_ne_zero]
    let γ : Path (η 1) (η 1) :=
      { toFun := fun s => g₁ s • η (e s)
        continuous_toFun := by fun_prop
        source' := by simp [he0]
        target' := by simpa using he1 1 }
    have h3 : c = loopHomology γ := loopHomology_eq_of_freeHomotopy
      ⟨fun p => g₁ p.1 • η ((p.2 : ℝ) * e p.1), by fun_prop⟩
      (fun s => by simpa [he0] using (he1 _).symm) _ _
      (fun s => by simp [h.apply_zero, orbitLoop]) fun s => by simp [γ]
    obtain ⟨n, hn⟩ := ht.exists_isSectionAlong (f := fun s : ℝ => g₁.extend s • η (e s)) (by
      fun_prop)
    rw [h3, hf, monodromy_eq_real (fun s => by simp [γ]) hn, h1 _ (by fun_prop) n hn]
    simp
  refine ⟨c, (-δ) • f, hkc, ?_, ⟨_, g₁, (h₀⁻¹).2, hc⟩, fun {a} g ha => ?_, fun y hy {a} g ha => ?_⟩
  · have h3 : δ * δ = 1 := by
      rcases Int.natAbs_eq δ with h | h <;> rw [h, hδ] <;> rfl
    rw [AddMonoidHom.smul_apply, hfc, zsmul_eq_mul, Int.cast_neg, neg_mul_neg, ← Int.cast_mul, h3,
      Int.cast_one]
  · obtain ⟨j, hj⟩ := h.exists_zpow ⟨a, ha⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, r ⟨a, ha⟩ = r h₀ ^ m := by
      have h3 : r ⟨a, ha⟩ = r h₀ ^ j := Circle.ext <| by
        rw [hj, Circle.coe_zpow, hh₀, ← Complex.exp_int_mul]
      refine ⟨(j % k).toNat, ?_⟩
      rw [h3, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.2 hk)),
        ← zpow_eq_zpow_emod' _ hpow]
    obtain ⟨b, g', hb, hg'⟩ := hmul m
    obtain ⟨g'', hg''⟩ := exists_loopHomology_orbitLoop_add g g' ha b.2
    have h3 := hker (⟨a, ha⟩ * b) g'' (by rw [map_mul, hm, hb, map_inv, inv_pow, mul_inv_cancel])
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩
    rw [neg_zsmul, natCast_zsmul, ← hg', neg_eq_iff_add_eq_zero, add_comm, ← hg'']
    exact h3
  · obtain ⟨n, hn⟩ := ht.exists_isSectionAlong (f := fun s : ℝ => g.extend s • y) (by fun_prop)
    have h3 := h2 (fun s : ℝ => g.extend s • y) (by fun_prop) (fun s => ?_) (by simpa) n hn
    · rw [AddMonoidHom.smul_apply, hf, monodromy_eq_real (fun s => ?_) hn, h3, sub_self, smul_zero]
      simp [orbitLoop]
    · exact Quotient.sound ((orbitRel_apply).2 (by simp))

end Chart

section Index

/-- Conjugate closed subgroups of finite index in a closed subgroup `K` of a compact Lie group,
where the conjugation is by an element of the group, have the same index in `K`. -/
theorem relIndex_eq_of_map_conj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K L L' : Subgroup G}
    (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G)) (hLK : L ≤ K) (hLK' : L' ≤ K)
    (h : L.relIndex K ≠ 0) {a : G} (ha : L.map (MulAut.conj a).toMonoidHom = L') :
    L'.relIndex K = L.relIndex K := by
  set K₀ := identityComponentOf K
  have h1 : K₀ ≤ L := identityComponentOf_le_of_relIndex_ne_zero hL h
  have h2 : K₀.map (MulAut.conj a).toMonoidHom = K₀ := by
    refine map_conj_eq_of_mem_normalizer
      ((mem_normalizer_iff_forall_conj_mem (isClosed_identityComponentOf hK)).2 fun g hg => ?_)
    have h3 : K₀.map (MulAut.conj a).toMonoidHom ≤ K₀ := by
      refine le_identityComponentOf ?_ ((Subgroup.map_mono h1).trans (ha.trans_le hLK'))
      rw [Subgroup.coe_map]
      exact (isConnected_identityComponentOf K).image _ (by
        change ContinuousOn (fun g => a * g * a⁻¹) _; fun_prop)
    exact h3 ⟨g, hg, rfl⟩
  have h3 : K₀.relIndex L' = K₀.relIndex L := by
    rw [← ha]
    nth_rw 1 [← h2]
    exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj a).injective
  have h4 := Subgroup.relIndex_mul_relIndex K₀ L K h1 hLK
  have h5 := Subgroup.relIndex_mul_relIndex K₀ L' K (ha ▸ h2 ▸ Subgroup.map_mono h1) hLK'
  rw [h3, ← h4] at h5
  exact mul_left_cancel₀ (fun h0 => relIndex_identityComponentOf_ne_zero hG hK (by
    rw [← h4, h0, zero_mul])) h5

/-- **The order of a rotation chart** at a point `x` is the index in `G_x` of every principal
isotropy group `L ⊆ G_x`: it is the number of sheets of `G/L → G/G_x`. -/
theorem IsRotationChart.relIndex_eq {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M] {x : M} {k : ℕ}
    {r : stabilizer G x →* Circle} {η : ℂ → M} (h : IsRotationChart G x k r η)
    (hp : IsPrincipalOrbit G (η 1)) {L : Subgroup G} (hL : IsPrincipalIsotropy G M L)
    (hLx : L ≤ stabilizer G x) : L.relIndex (stabilizer G x) = k := by
  have hinj : Injective η := fun v v' hv => by
    obtain ⟨c, τ, -, hτ⟩ := h.exists_tube
    exact congrArg Prod.snd (hτ.injective (a₁ := (0, v)) (a₂ := (0, v')) (congrArg (τ 0 • ·) hv))
  have h1 : (stabilizer G (η 1)).subgroupOf (stabilizer G x) = r.ker := by
    ext a
    rw [Subgroup.mem_subgroupOf, mem_stabilizer_iff, ← h.smul, hinj.eq_iff, mul_one,
      MonoidHom.mem_ker, Circle.coe_eq_one]
  have h2 : (stabilizer G (η 1)).relIndex (stabilizer G x) = k := by
    obtain ⟨h₀, hh₀⟩ := h.exists_eq
    have h3 : r.range = Subgroup.zpowers (r h₀) := by
      refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨h₀, rfl⟩)
      rintro _ ⟨b, rfl⟩
      obtain ⟨j, hj⟩ := h.exists_zpow b
      exact ⟨j, Circle.ext (by
        rw [hj, Complex.exp_int_mul, ← hh₀]; exact Circle.coe_zpow _ _)⟩
    rw [Subgroup.relIndex, h1, Subgroup.index_ker, h3, Nat.card_zpowers,
      ← orderOf_injective Circle.coeHom Circle.coe_injective]
    exact (hh₀ ▸ Complex.isPrimitiveRoot_exp k h.ne_zero).eq_orderOf.symm
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hp.mk_eq hL)
  rw [relIndex_eq_of_map_conj hG (isClosed_stabilizer_of_continuousSMul x)
    (isClosed_stabilizer_of_continuousSMul (η 1)) (h.mem_stabilizer 1) hLx (h2.trans_ne h.ne_zero)
    ha, h2]

end Index

end TopComb
