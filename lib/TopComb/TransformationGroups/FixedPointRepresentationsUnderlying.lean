module

public import TopComb.TransformationGroups.FixedPointRepresentationsDivisibility
public import TopComb.KTheory.UnitaryHomotopyExtension
public import TopComb.KTheory.UnitaryHomotopySpheres
public import TopComb.KTheory.UnitaryHomotopyReal

@[expose] public section

/-!
# The bundle underlying a bundle over the suspension of the skeleton `E^{2n}`

Let `G` be cyclic of odd order and let `E^{2n}` be the skeleton of dimension `2n` of the sphere with
a free linear action of `G`. The real vector bundle underlying a real `G`-vector bundle over the
suspension `S E^{2n}` is stably trivial.

The space `S E^{2n}` is the union of the translates `g C` of the suspension `C` of a disk of
dimension `2n`, and two translates meet in the suspension `A` of the sphere `S^{2n-1}`. A
trivialization of the bundle over `C` and its translates differ over `A` by functions
`ρ_g : A → GL(V)`. The translations of `A` are homotopic to the identity, so that `ρ_{gk}` is
homotopic to `ρ_g ρ_k` and `ρ_g` is homotopic to a square, since the order of `G` is odd. Since `A`
is a sphere of dimension `2n`, squares of families are stably homotopic to constant families. This
gives extensions of the functions `ρ_g ⊕ 1` over the translates of `C`, and the corrected
trivializations over the translates fit together.

* `TopComb.isStablyTrivial_of_translates`: the argument for spaces which are the union of the
  translates of a subspace;
* `TopComb.isStablyTrivial_underlying_skeleton`: the statement for bundles;
* `TopComb.exists_forgetGroup_eq_zsmul_skeleton`: for all `x ∈ KO_G(S E^{2n})` the element of
  `KO(S E^{2n})` underlying `x` is a multiple of the class of the trivial line bundle;
* `TopComb.forgetGroup_eq_zero_skeleton`: the statement for the reduced groups.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.11.2 (p. 360).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction
open Algebra (GrothendieckAddGroup)
open scoped unitInterval

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### The rank -/

section Rank

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [TopologicalSpace X]

/-- The dimension of the fibre over the point `x₀`, as a homomorphism on the group `K(X)` of vector
bundles. -/
def TopVectorBundle.rankHom (x₀ : X) : TopVectorBundle.KGroup.{0, 0, 0} 𝕜 X →+ ℤ :=
  GrothendieckAddGroup.lift
    { toFun := Quotient.lift (fun D => (Module.finrank 𝕜 (D.Fiber x₀) : ℤ)) fun _ _ ⟨i⟩ =>
        congrArg Nat.cast (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
          (TopVectorBundle.Hom.app i.hom x₀) (TopVectorBundle.bijective_app_of_isIso i.hom x₀)))
      map_zero' := congrArg Nat.cast (Module.finrank_zero_of_subsingleton (R := 𝕜) (M := PUnit))
      map_add' := by
        rintro ⟨E⟩ ⟨F⟩
        exact (congrArg Nat.cast (Module.finrank_prod (R := 𝕜) (M := E.Fiber x₀)
          (M' := F.Fiber x₀))).trans (Nat.cast_add _ _) }

theorem TopVectorBundle.rankHom_of (x₀ : X) (D : TopVectorBundle.{0, 0, 0} 𝕜 X) :
    TopVectorBundle.rankHom x₀ (GrothendieckAddGroup.of D.cls) = Module.finrank 𝕜 (D.Fiber x₀) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply _) D.cls

theorem TopVectorBundle.rankHom_lineClass (x₀ : X) :
    TopVectorBundle.rankHom x₀ (GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 X)) = 1 :=
  (TopVectorBundle.rankHom_of x₀ _).trans (congrArg Nat.cast (Module.finrank_self 𝕜))

/-- The rank at a fixed point is the rank of the representation on the fibre. -/
theorem rankHom_forgetGroup {G : Type} [Group G] [TopologicalSpace G] [MulAction G X]
    [ContinuousSMul G X] {x₀ : X} (h₀ : ∀ g : G, g • x₀ = x₀) (a : KGroup.{0, 0, 0, 0} 𝕜 G X) :
    TopVectorBundle.rankHom x₀ (forgetGroup 𝕜 G X a) = TopVectorBundle.rankHom PUnit.unit
      (forgetGroup 𝕜 G PUnit (fixedPointPullback 𝕜 G x₀ h₀ a)) := by
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨E, rfl⟩ := EquivariantVectorBundle.cls_surjective b
  obtain ⟨F, rfl⟩ := EquivariantVectorBundle.cls_surjective c
  simp only [map_sub, forgetGroup_of, fixedPointPullback_of, TopVectorBundle.rankHom_of]
  rfl

end Rank

/-! ### Unions of translates -/

section Translates

variable {𝕜 : Type} [RCLike 𝕜] {G : Type} [Group G] [TopologicalSpace G]

/-- **Bundles over a union of translates.** Let the compact space `S` be the union of the translates
`g C` of a subspace `C` over which all vector bundles are trivial, for a finite group `G` of odd
order, and let two translates meet in the translates of an invariant subspace `A` of `C` whose
translations are homotopic to the identity. If `2 a` is a multiple of the class of the trivial line
bundle for all `a ∈ K(SA)`, then the vector bundle underlying a `G`-vector bundle over `S` is stably
trivial. -/
theorem isStablyTrivial_of_translates [Finite G] [DiscreteTopology G] (hG : Odd (Nat.card G))
    {S A C : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [MulAction G S]
    [ContinuousSMul G S] [TopologicalSpace A] [CompactSpace A] [T2Space A] [Nonempty A]
    [MulAction G A] [ContinuousSMul G A] [TopologicalSpace C] [CompactSpace C] [T2Space C]
    {ι : A → C} (hι : IsClosedEmbedding ι) (J : C(C, S))
    (hJ : ∀ (g : G) a, J (ι (g • a)) = g • J (ι a)) (hs : ∀ s, ∃ (g : G) (c : C), g • J c = s)
    (hr : ∀ (g k : G) c c', g • J c = k • J c' →
      (g = k ∧ c = c') ∨ ∃ a a', ι a = c ∧ ι a' = c' ∧ g • a = k • a')
    (hA : ∀ g : G, ∃ H : I × A → A, Continuous H ∧ (∀ a, H (0, a) = g • a) ∧ ∀ a, H (1, a) = a)
    (hC : ∀ D : TopVectorBundle.{0, 0, 0} 𝕜 C, ∃ n : ℕ,
      Nonempty (D ≅ TopVectorBundle.product 𝕜 C (Fin n → 𝕜)))
    (h2 : ∀ a : TopVectorBundle.KGroup.{0, 0, 0} 𝕜 (Suspension A), ∃ m : ℤ,
      2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass 𝕜 _))
    (ξ : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G S) :
    ξ.toTopVectorBundle.IsStablyTrivial := by
  have := Fintype.ofFinite G
  let D := ξ.toTopVectorBundle
  -- the trivialization over `C`
  obtain ⟨r, ⟨T⟩⟩ := hC (D.pullback J)
  let V := Fin r → 𝕜
  let h : ∀ c, V ≃ₗ[𝕜] D.Fiber (J c) := fun c => LinearEquiv.ofBijective
    (TopVectorBundle.Hom.app T.inv c) (TopVectorBundle.bijective_app_of_isIso T.inv c)
  have hh : Continuous fun q : C × V => (⟨J q.1, h q.1 q.2⟩ : D.Total) :=
    (D.continuous_pullbackMap J).comp (T.inv.continuous_total.comp
      (TopVectorBundle.productHomeomorph 𝕜 C V).symm.continuous)
  have hinj : ∀ c c' v v', c = c' → (⟨J c, h c v⟩ : D.Total) = ⟨J c', h c' v'⟩ → v = v' := by
    rintro c _ v v' rfl he
    exact (h c).injective (TotalSpace.mk_injective (F := Unit) _ he)
  -- the functions `ρ_g`
  choose M hM using fun (g : G) (a : A) => ξ.linearEquivAt_smul_of_eq (hJ g a).symm
  let ρ : G → A → V ≃ₗ[𝕜] V := fun g a => ((h (ι a)).trans (M g a)).trans (h (ι (g • a))).symm
  have hsm : ∀ g : G, Continuous fun a : A => g • a := fun g => continuous_const_smul g
  have hρc : ∀ g, IsContinuousFamily (ρ g) := fun g => by
    refine isContinuousFamily_transition D (J.continuous.comp (hι.continuous.comp (hsm g)))
      (fun a => (h (ι a)).trans (M g a)) (fun a => h (ι (g • a))) ?_ ?_
    · have h3 : Continuous fun q : A × V => g • (⟨J (ι q.1), h (ι q.1) q.2⟩ : ξ.Total) :=
        (hh.comp ((hι.continuous.comp continuous_fst).prodMk continuous_snd)).const_smul g
      exact h3.congr fun q => hM g q.1 _
    · exact hh.comp (((hι.continuous.comp (hsm g)).comp continuous_fst).prodMk continuous_snd)
  have hρ : ∀ g a v, g • (⟨J (ι a), h (ι a) v⟩ : ξ.Total) =
      (⟨J (ι (g • a)), h (ι (g • a)) (ρ g a v)⟩ : D.Total) := fun g a v =>
    (hM g a _).trans (congrArg (TotalSpace.mk _) ((h (ι (g • a))).apply_symm_apply _).symm)
  have hρmul : ∀ g k a, ρ (g * k) a = (ρ k a).trans (ρ g (k • a)) := fun g k a =>
    LinearEquiv.ext fun v => by
      refine hinj (ι ((g * k) • a)) (ι (g • k • a)) _ _ (congrArg ι (mul_smul g k a)) ?_
      refine (hρ (g * k) a v).symm.trans ((mul_smul g k _).trans ?_)
      exact (congrArg (fun e : ξ.Total => g • e) (hρ k a v)).trans (hρ g (k • a) _)
  -- stable homotopies to constant families
  have hst : ∀ g, ∃ (m : ℕ) (H : A × I → (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜))
      (L : (V × (Fin m → 𝕜)) ≃ₗ[𝕜] V × (Fin m → 𝕜)), IsContinuousFamily H ∧
        (∀ x, H (x, 0) = L) ∧ ∀ x, H (x, 1) = (ρ g x).prodCongr (.refl 𝕜 _) := fun g => by
    obtain ⟨k, rfl⟩ : ∃ k : G, k * k = g := by
      obtain ⟨j, hj⟩ := hG
      refine ⟨g ^ (j + 1), ?_⟩
      rw [← pow_add, show j + 1 + (j + 1) = Nat.card G + 1 by omega, pow_succ, pow_card_eq_one',
        one_mul]
    obtain ⟨H, hH, hH0, hH1⟩ := hA k
    obtain ⟨D₁, h₁⟩ := exists_isClutching (hρc (k * k))
    obtain ⟨D₂, h₂⟩ := exists_isClutching ((hρc k).trans (hρc k))
    obtain ⟨i⟩ := h₁.nonempty_iso_of_homotopy h₂ ((hρc k).trans (hρc k))
      (H := fun p => (ρ k p.1).trans (ρ k (H (p.2, p.1))))
      (((hρc k).comp continuous_fst).trans ((hρc k).comp (hH.comp continuous_swap)))
      (fun a => by rw [hρmul, hH0]) fun a => by rw [hH1]
    refine h₁.exists_homotopy_of_eq_zsmul ?_
    rw [TopVectorBundle.cls_eq_cls_iff.2 ⟨i⟩]
    exact h₂.exists_eq_zsmul_of_sq (hρc k) h2
  choose m' hm' using hst
  let m := Finset.univ.sup m'
  choose H L hH hH0 hH1 using fun g =>
    exists_homotopy_add (Finset.le_sup (f := m') (Finset.mem_univ g)) (hm' g)
  -- the extensions over `C`
  choose Θ hΘ hΘ1 using fun g => exists_family_extension hι (hH g) (hH0 g)
  replace hΘ1 : ∀ g a, Θ g (ι a) = (ρ g a).prodCongr (.refl 𝕜 _) := fun g a =>
    (hΘ1 g a).trans (hH1 g a)
  -- the trivialization
  choose N hN using fun (g : G) (s : S) => ξ.linearEquivAt_smul g s
  let D' := D.whitneySum (.product 𝕜 S (Fin m → 𝕜))
  let φ := TopVectorBundle.productHomeomorph 𝕜 S (Fin m → 𝕜)
  let P : ∀ q : G × C, (V × (Fin m → 𝕜)) ≃ₗ[𝕜] D'.Fiber (q.1 • J q.2) := fun q =>
    (Θ q.1 q.2).symm.trans (((h q.2).trans (N q.1 (J q.2))).prodCongr (.refl 𝕜 (Fin m → 𝕜)))
  have hP1 : ∀ q w, (⟨q.1 • J q.2, ((P q w : D.Fiber _ × (Fin m → 𝕜))).1⟩ : D.Total) =
      q.1 • (⟨J q.2, h q.2 ((Θ q.1 q.2).symm w).1⟩ : ξ.Total) := fun q w =>
    (hN q.1 (J q.2) _).symm
  have hJs : Continuous fun q : G × C => q.1 • J q.2 := by fun_prop
  have hPc : Continuous fun q : (G × C) × (V × (Fin m → 𝕜)) =>
      (⟨q.1.1 • J q.1.2, P q.1 q.2⟩ : D'.Total) := by
    have hΘc : Continuous fun q : (G × C) × (V × (Fin m → 𝕜)) => (Θ q.1.1 q.1.2).symm q.2 := by
      have h3 : Continuous fun q : G × C × (V × (Fin m → 𝕜)) => (Θ q.1 q.2.1).symm q.2.2 :=
        continuous_prod_of_discrete_left.2 fun g => (hΘ g).symm.continuous
      exact h3.comp (Homeomorph.prodAssoc _ _ _).continuous
    refine TopVectorBundle.continuous_whitneySum_iff.2 ⟨hJs.comp continuous_fst, ?_, ?_⟩
    · refine Continuous.congr ?_ fun q => (hP1 q.1 q.2).symm
      exact (continuous_fst.comp continuous_fst).smul (hh.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp hΘc)))
    · exact φ.symm.continuous.comp ((hJs.comp continuous_fst).prodMk (continuous_snd.comp hΘc))
  have hPq : ∀ q q' w, q.1 • J q.2 = q'.1 • J q'.2 →
      (⟨q.1 • J q.2, P q w⟩ : D'.Total) = ⟨q'.1 • J q'.2, P q' w⟩ := by
    rintro ⟨g, c⟩ ⟨k, c'⟩ w hgk
    have hext : ∀ e e' : D'.Total, D.whitneyFst _ e = D.whitneyFst _ e' →
        (φ (D.whitneySnd _ e)).2 = (φ (D.whitneySnd _ e')).2 → e = e' := by
      rintro ⟨s, x, u⟩ ⟨s', x', u'⟩ he hu
      obtain rfl : s = s' := congrArg TotalSpace.proj he
      exact congrArg (TotalSpace.mk s) (Prod.ext (TotalSpace.mk_injective (F := Unit) _ he) hu)
    obtain ⟨rfl, rfl⟩ | ⟨a, a', rfl, rfl, haa⟩ := hr g k c c' hgk
    · rfl
    have h3 : ∀ (g : G) a, (⟨g • J (ι a), ((P (g, ι a) w : D.Fiber _ × (Fin m → 𝕜))).1⟩ :
        D.Total) = ⟨J (ι (g • a)), h (ι (g • a)) w.1⟩ := fun g a => by
      refine (hP1 (g, ι a) w).trans ((hρ g a _).trans ?_)
      refine congrArg (fun v => (⟨J (ι (g • a)), h (ι (g • a)) v⟩ : D.Total)) ?_
      change ρ g a ((Θ g (ι a)).symm w).1 = w.1
      rw [hΘ1]
      exact (ρ g a).apply_symm_apply _
    have h4 : ∀ (g : G) a, ((P (g, ι a) w : D.Fiber _ × (Fin m → 𝕜))).2 = w.2 := fun g a => by
      change ((Θ g (ι a)).symm w).2 = w.2
      rw [hΘ1]
      rfl
    exact hext _ _ ((h3 g a).trans ((congrArg (fun b => (⟨J (ι b), h (ι b) w.1⟩ : D.Total))
      haa).trans (h3 k a').symm)) ((h4 g a).trans (h4 k a').symm)
  obtain ⟨i⟩ := nonempty_product_iso_of_quotient D' hJs (fun s => by
    obtain ⟨g, c, hgc⟩ := hs s
    exact ⟨(g, c), hgc⟩) P hPc hPq
  refine (TopVectorBundle.exists_of_eq_zsmul_iff D).1 ?_
  have h3 := congrArg (GrothendieckAddGroup.of (M := TopVectorBundle.IsoClasses.{0, 0, 0} 𝕜 _))
    (TopVectorBundle.cls_eq_cls_iff.2 ⟨i⟩)
  rw [TopVectorBundle.cls_whitneySum, map_add, TopVectorBundle.cls_product,
    TopVectorBundle.cls_product, map_nsmul, map_nsmul, ← natCast_zsmul, ← natCast_zsmul] at h3
  exact ⟨_, (eq_sub_iff_add_eq.2 h3.symm).trans (sub_smul _ _ _).symm⟩

end Translates

/-! ### The suspension of the skeleton -/

section Skeleton

variable {n : ℕ}

/-- **Vector bundles over the suspension of a disk are trivial.** -/
theorem nonempty_iso_product_suspension_cDisk {𝕜 : Type} [RCLike 𝕜]
    (D : TopVectorBundle.{0, 0, 0} 𝕜 (Suspension (CDisk n))) : ∃ r : ℕ,
      Nonempty (D ≅ TopVectorBundle.product 𝕜 (Suspension (CDisk n)) (Fin r → 𝕜)) := by
  have : Nonempty (CDisk n) := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨r, f, hf, h⟩ := exists_isClutching_of_bundle D
  let c : CDisk n × I → CDisk n := fun p =>
    ⟨((p.2 : ℝ) : ℂ) • (p.1 : EuclideanSpace ℂ (Fin n)), by
      rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg p.2.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.2.2.2).trans
        (mem_closedBall_zero_iff.1 p.1.2)⟩
  have hc : Continuous c := .subtype_mk (by fun_prop) _
  have h0 : ∀ d, c (d, 0) = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := fun d =>
    Subtype.ext (by
      change (((0 : ℝ)) : ℂ) • (d : EuclideanSpace ℂ (Fin n)) = 0
      rw [Complex.ofReal_zero, zero_smul])
  have h1 : ∀ d, c (d, 1) = d := fun d => Subtype.ext (by
    change (((1 : ℝ)) : ℂ) • (d : EuclideanSpace ℂ (Fin n)) = d
    rw [Complex.ofReal_one, one_smul])
  exact ⟨r, h.nonempty_iso_product (hf.comp hc) _ (fun d => congrArg f (h0 d))
    fun d => congrArg f (h1 d)⟩

variable {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- The inclusion `v ↦ (√(1 - |v|²), v)` of the disk `D(n)` in the skeleton. -/
def diskToSkeleton (v : CDisk n) : CyclicSkeleton χ n :=
  ⟨diskJoinMap n (v, unitCharacter χ 1), ⟨(v, 1), rfl⟩⟩

theorem continuous_diskToSkeleton : Continuous (diskToSkeleton (n := n) χ) :=
  .subtype_mk ((diskJoinMap n).continuous.comp (continuous_id.prodMk continuous_const)) _

theorem coe_smul_diskToSkeleton (g : G) (v : CDisk n) :
    (show CyclicSkeleton χ n from g • diskToSkeleton χ v).1 =
      diskJoinMap n (unitCharacter χ g • v, unitCharacter χ g) := by
  change unitCharacter χ g • diskJoinMap n (v, unitCharacter χ 1) = _
  rw [← diskJoinMap_smul, map_one, mul_one]

variable {χ}

theorem exists_smul_diskToSkeleton (x : CyclicSkeleton χ n) :
    ∃ (g : G) (v : CDisk n), g • diskToSkeleton χ v = x := by
  obtain ⟨_, ⟨v, g⟩, rfl⟩ := x
  refine ⟨g, (unitCharacter χ g)⁻¹ • v, Subtype.ext ?_⟩
  rw [coe_smul_diskToSkeleton, smul_inv_smul]

theorem smul_diskToSkeleton_eq (hχ : Injective χ) {g k : G} {v w : CDisk n}
    (h : g • diskToSkeleton χ v = k • diskToSkeleton χ w) : (g = k ∧ v = w) ∨
      ∃ v' w', sphereToDisk n v' = v ∧ sphereToDisk n w' = w ∧
        unitCharacter χ g • v' = unitCharacter χ k • w' := by
  have h1 := congrArg (Subtype.val (p := (· ∈ range _))) h
  rw [coe_smul_diskToSkeleton, coe_smul_diskToSkeleton, diskJoinMap_eq_iff, norm_smul_disk] at h1
  obtain ⟨h2, h3 | h3⟩ := h1
  · have h4 := congrArg (fun d : CDisk n => ‖(d : EuclideanSpace ℂ (Fin n))‖) h2
    simp only [norm_smul_disk, h3] at h4
    obtain ⟨v', rfl⟩ := exists_sphereToDisk h3
    obtain ⟨w', rfl⟩ := exists_sphereToDisk h4.symm
    refine Or.inr ⟨v', w', rfl, rfl, Subtype.ext ?_⟩
    exact congrArg (fun d : CDisk n => (d : EuclideanSpace ℂ (Fin n))) h2
  · obtain rfl := injective_unitCharacter hχ h3
    exact Or.inl ⟨rfl, smul_disk_injective _ h2⟩

variable [Finite G] [CompactSpace G]

/-- **The vector bundle underlying a `G`-vector bundle over `S E^{2n}` is stably trivial**, for a
cyclic group `G` of odd order and the skeleton `E^{2n}` of the sphere with a free linear action of
`G` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.11.2 (p. 360)). -/
theorem isStablyTrivial_underlying_skeleton (hG : Odd (Nat.card G)) (hχ : Injective χ)
    (ξ : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G (Suspension (CyclicSkeleton χ n))) :
    ξ.toTopVectorBundle.IsStablyTrivial := by
  have : T2Space G := .of_injective_continuous hχ χ.continuous
  have : DiscreteTopology G := inferInstance
  let _ : MulAction G (CSphere n) := .compHom _ (unitCharacter χ)
  have hact : ∀ (g : G) (z : CSphere n), g • z = unitCharacter χ g • z := fun _ _ => rfl
  have : ContinuousSMul G (CSphere n) :=
    ⟨((continuous_unitCharacter χ).comp continuous_fst).smul continuous_snd⟩
  have : Nonempty (CDisk n) := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have : Nonempty (Suspension (CSphere n)) := ⟨.bot⟩
  have hιc : Continuous (Suspension.mapFun (sphereToDisk n)) :=
    Suspension.continuous_mapFun (sphereToDisk n).continuous
  have hιi : Injective (Suspension.mapFun (sphereToDisk n)) := fun a a' h => by
    have hh : ∀ a : Suspension (CSphere n),
        Suspension.height (Suspension.mapFun (sphereToDisk n) a) =
          Suspension.height a := fun a => by
      induction a using Suspension.ind <;> rfl
    have hh' := (hh a).symm.trans ((congrArg Suspension.height h).trans (hh a'))
    induction a using Suspension.ind with
    | h0 => exact (Suspension.eq_bot_of_height hh'.symm).symm
    | h1 => exact (Suspension.eq_top_of_height hh'.symm).symm
    | h v t =>
      induction a' using Suspension.ind with
      | h0 => exact Suspension.eq_bot_of_height hh'
      | h1 => exact Suspension.eq_top_of_height hh'
      | h v' t' =>
        obtain ⟨h1, h2⟩ := Suspension.eq_of_mk_eq h
        obtain rfl : t = t' := h1
        obtain (h2 : t = 0) | (h2 : t = 1) | (h2 : sphereToDisk n v = sphereToDisk n v') := h2
        · rw [h2, Suspension.mk_zero, Suspension.mk_zero]
        · rw [h2, Suspension.mk_one, Suspension.mk_one]
        · rw [show v = v' from Subtype.ext (congrArg
            (fun d : CDisk n => (d : EuclideanSpace ℂ (Fin n))) h2)]
  refine isStablyTrivial_of_translates hG (hιc.isClosedEmbedding hιi)
    ⟨Suspension.mapFun (diskToSkeleton χ),
      Suspension.continuous_mapFun (continuous_diskToSkeleton χ)⟩
    (fun g a => ?_) (fun s => ?_) (fun g k c c' h => ?_) (fun g => ?_)
    nonempty_iso_product_suspension_cDisk (exists_two_nsmul_eq_suspension
      (isStablyTrivial_suspension_suspension_complexSphere n)) ξ
  · induction a using Suspension.ind with
    | h0 => rfl
    | h1 => rfl
    | h v t =>
      refine congrArg (Suspension.mk · t) (Subtype.ext ?_)
      refine Eq.trans ?_ (coe_smul_diskToSkeleton χ g (sphereToDisk n v)).symm
      refine diskJoinMap_eq_iff.2 ⟨rfl, Or.inl ?_⟩
      exact mem_sphere_zero_iff_norm.1 (unitCharacter χ g • v : CSphere n).2
  · induction s using Suspension.ind with
    | h0 => exact ⟨1, .bot, rfl⟩
    | h1 => exact ⟨1, .top, rfl⟩
    | h x t =>
      obtain ⟨g, v, rfl⟩ := exists_smul_diskToSkeleton x
      exact ⟨g, .mk v t, rfl⟩
  · obtain ⟨⟨v, t⟩, rfl⟩ := Suspension.surjective_mk c
    obtain ⟨⟨w, t'⟩, rfl⟩ := Suspension.surjective_mk c'
    obtain ⟨h1, h2⟩ := Suspension.eq_of_mk_eq (x := g • diskToSkeleton χ v)
      (x' := k • diskToSkeleton χ w) h
    obtain rfl : t = t' := h1
    obtain (h2 : t = 0) | (h2 : t = 1) |
      (h2 : g • diskToSkeleton χ v = k • diskToSkeleton χ w) := h2
    · refine Or.inr ⟨.bot, .bot, ?_, ?_, rfl⟩
      · exact (h2 ▸ (Suspension.mk_zero v).symm : _)
      · exact (h2 ▸ (Suspension.mk_zero w).symm : _)
    · refine Or.inr ⟨.top, .top, ?_, ?_, rfl⟩
      · exact (h2 ▸ (Suspension.mk_one v).symm : _)
      · exact (h2 ▸ (Suspension.mk_one w).symm : _)
    · obtain ⟨rfl, rfl⟩ | ⟨v', w', rfl, rfl, h3⟩ := smul_diskToSkeleton_eq hχ h2
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨.mk v' t, .mk w' t, rfl, rfl, congrArg (Suspension.mk · t) h3⟩
  · obtain ⟨H⟩ := homotopic_translation_suspension hact g
    exact ⟨H, H.continuous, H.apply_zero, H.apply_one⟩

/-- **The homomorphism `KO_G(S E^{2n}) → KO(S E^{2n})`**: let `G` be a cyclic group of odd order and
let `E^{2n}` be the skeleton of dimension `2n` of the sphere with a free linear action of `G`. For
all `x ∈ KO_G(S E^{2n})` the element of `KO(S E^{2n})` underlying `x` is a multiple of the class of
the trivial line bundle. -/
theorem exists_forgetGroup_eq_zsmul_skeleton (hG : Odd (Nat.card G)) (hχ : Injective χ)
    (x : KGroup.{0, 0, 0, 0} ℝ G (Suspension (CyclicSkeleton χ n))) :
    ∃ m : ℤ, forgetGroup ℝ G (Suspension (CyclicSkeleton χ n)) x =
      m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _) := by
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨E, rfl⟩ := EquivariantVectorBundle.cls_surjective b
  obtain ⟨F, rfl⟩ := EquivariantVectorBundle.cls_surjective c
  obtain ⟨m, hm⟩ := (TopVectorBundle.exists_of_eq_zsmul_iff _).2
    (isStablyTrivial_underlying_skeleton hG hχ E)
  obtain ⟨m', hm'⟩ := (TopVectorBundle.exists_of_eq_zsmul_iff _).2
    (isStablyTrivial_underlying_skeleton hG hχ F)
  exact ⟨m - m', by rw [map_sub, forgetGroup_of, forgetGroup_of, hm, hm', sub_smul]⟩

/-- **The homomorphism `ψ^{(2n)}` is trivial**: let `G` be a cyclic group of odd order. The
homomorphism of the reduced groups of `S E^{2n}`, the kernels of the restriction to the vertex
`w₀`, which assigns to a real `G`-vector bundle the underlying vector bundle, is zero (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Lemma VI.11.2 (p. 360)). -/
theorem forgetGroup_eq_zero_skeleton (hG : Odd (Nat.card G)) (hχ : Injective χ)
    (x : KGroup.{0, 0, 0, 0} ℝ G (Suspension (CyclicSkeleton χ n)))
    (hx : fixedPointPullback ℝ G .bot Suspension.smul_bot x = 0) :
    forgetGroup ℝ G (Suspension (CyclicSkeleton χ n)) x = 0 := by
  obtain ⟨m, hm⟩ := exists_forgetGroup_eq_zsmul_skeleton hG hχ x
  have h := rankHom_forgetGroup Suspension.smul_bot x
  rw [hx, map_zero, map_zero, hm, map_zsmul, TopVectorBundle.rankHom_lineClass, smul_eq_mul,
    mul_one] at h
  rw [hm, h, zero_smul]

end Skeleton

end TopComb
