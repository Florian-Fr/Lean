module

public import TopComb.BaseBordism.NullHomotopies
public import TopComb.FramedManifolds.TubeIndex

@[expose] public section

/-!
# Copies of a transverse map to a Thom space

Let `c : ℝᴸ → Th(P)` be a transverse map with the value `∞` outside the open cube, and let `g` be
a map that consists of finitely many disjoint copies of `c` along affine maps `T_j`. The map `g` is
transverse, its zero set is the disjoint union of the copies `T_j Y` of the zero set `Y` of `c`, and
its index is the number of the copies times the index of `Y`
(`TopComb.BaseBordism.cupIndex_copies`). So the index of `Y` is `0` if the class of `c` in the
homotopy group `π_L(Th(P))` has finite order (`TopComb.BaseBordism.cupIndex_eq_zero_of_pow_eq_one`).
-/

noncomputable section

open Set Function Topology TauCeti Module Filter
open TopComb.FramedManifolds
open scoped ContDiff unitInterval

namespace TopComb.BaseBordism

section Naturality

variable {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : C(K, E →L[ℝ] E)} {r p q n : ℕ}

theorem mapsTo_zeroSet_comp {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (c : C(X, ThomSpace P)) (f : C(X', X)) : MapsTo f (zeroSet (c.comp f))ᶜ (zeroSet c)ᶜ :=
  fun _ h => h

/-- The class `c^*Θ` is natural. -/
theorem pairPull_thomPull {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (c : C(X, ThomSpace P)) (f : C(X', X)) (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) :
    pairPull f (mapsTo_zeroSet_comp c f) r (thomPull c Θ) = thomPull (c.comp f) Θ := by
  refine (bijective_res (k := ℝ) (isClosed_zeroSet (c.comp f)) (isOpen_finiteSet (c.comp f))
    (zeroSet_subset (c.comp f)) r).1 ?_
  let j : C(finiteSet (c.comp f), finiteSet c) := ⟨fun x => ⟨f x, x.2⟩, by fun_prop⟩
  have hj : MapsTo j {x : finiteSet (c.comp f) | x.1 ∉ zeroSet (c.comp f)}
      {x : finiteSet c | x.1 ∉ zeroSet c} := fun x hx => hx
  have h₂ : res (finiteSet (c.comp f)) r (pairPull f (mapsTo_zeroSet_comp c f) r (thomPull c Θ)) =
      pairPull j hj r (res (finiteSet c) r (thomPull c Θ)) :=
    (pairPull_pairPull (inclMap _) (mapsTo_res _ _) f _ r _).trans
      (pairPull_pairPull j hj (inclMap _) (mapsTo_res _ _) r _).symm
  rw [h₂, res_thomPull, res_thomPull, pairPull_pairPull]
  exact DFunLike.congr_fun (pairPull_congr (ContinuousMap.ext fun x => ThomSpace.coe_injective
    ((coe_finiteMap c (j x)).trans (coe_finiteMap (c.comp f) x).symm)) _ _ r) Θ

theorem pairPull_thomPull_of_eq {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {c : C(X, ThomSpace P)} {f : C(X', X)} {c' : C(X', ThomSpace P)} (hc' : c.comp f = c')
    (hf : MapsTo f (zeroSet c')ᶜ (zeroSet c)ᶜ) (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) :
    pairPull f hf r (thomPull c Θ) = thomPull c' Θ := by
  subst hc'
  exact pairPull_thomPull c f Θ

/-- The Gysin homomorphism is natural for maps `f` with `f⁻¹(A) = A'`. -/
theorem pairPull_gysin {W W' : Type} [TopologicalSpace W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {A E : Set W} {A' E' : Set W'} (hA : IsClosed A)
    (hE : IsOpen E) (hAE : A ⊆ E) (r : C(E, A)) (hr : ∀ z, r (inclusionMap hAE z) = z)
    (hA' : IsClosed A') (hE' : IsOpen E') (hAE' : A' ⊆ E') (r' : C(E', A'))
    (hr' : ∀ z, r' (inclusionMap hAE' z) = z) (h : p + q = n) (f : C(W', W))
    (hf : MapsTo f A'ᶜ Aᶜ) (f₀ : C(A', A)) (hf₀ : ∀ z, (f₀ z : W) = f z) (U : PairH ℝ W Aᶜ q)
    (x : AbsH ℝ A p) : pairPull f hf n (gysin hA hE hAE r h U x) =
      gysin hA' hE' hAE' r' h (pairPull f hf q U) (absPull f₀ p x) :=
  ((isGysin_gysin hA hE hAE r hr h U x).comp f hf f₀ hf₀).eq_gysin hA' hE' hAE' r' hr'

/-- A map to a Thom space is transverse if it is near each point the composition of a transverse map
and a submersion. -/
theorem isTransverse_of_local {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] {c : C(X', ThomSpace P)}
    (h : ∀ x ∈ finiteSet c, ∃ (c₀ : C(X, ThomSpace P)) (f : X' → X), IsTransverse c₀ ∧
      ContDiffAt ℝ ∞ f x ∧ Surjective (fderiv ℝ f x) ∧ c =ᶠ[𝓝 x] c₀ ∘ f) : IsTransverse c := by
  have key (x) (hx : x ∈ finiteSet c) : ContDiffAt ℝ ∞ (fun x => (c x).proj) x ∧
      ContDiffAt ℝ ∞ (fun x => (c x).vec) x ∧ ((c x).vec = 0 → ∀ z, ∃ ξ,
        (c x).proj (fderiv ℝ (fun x => (c x).vec) x ξ) = (c x).proj z) := by
    obtain ⟨c₀, f, hc₀, hf, hf', hcf⟩ := h x hx
    have h₀ : c x = c₀ (f x) := hcf.self_of_nhds
    have hx₀ : f x ∈ finiteSet c₀ := fun h₁ => hx (h₀.trans h₁)
    have hv : (fun x => (c x).vec) =ᶠ[𝓝 x] (fun x => (c₀ x).vec) ∘ f := hcf.fun_comp ThomSpace.vec
    refine ⟨((hc₀.contDiffAt_proj _ hx₀).comp x hf).congr_of_eventuallyEq
      (hcf.fun_comp ThomSpace.proj),
      ((hc₀.contDiffAt_vec _ hx₀).comp x hf).congr_of_eventuallyEq hv, fun h₁ z => ?_⟩
    rw [h₀] at h₁ ⊢
    obtain ⟨ξ, hξ⟩ := hc₀.transverse _ ⟨hx₀, h₁⟩ z
    obtain ⟨η, rfl⟩ := hf' ξ
    refine ⟨η, ?_⟩
    rw [hv.fderiv_eq, fderiv_comp _ ((hc₀.contDiffAt_vec _ hx₀).differentiableAt (by simp))
      (hf.differentiableAt (by simp))]
    exact hξ
  exact ⟨fun x hx => (key x hx).1, fun x hx => (key x hx).2.1, fun x hx => (key x hx.1).2.2 hx.2⟩

end Naturality

section Cube

variable {L : ℕ}

/-- An open embedding of `ℝᴸ` with the image `(0, 1)ᴸ`. -/
theorem exists_openEmbedding_cube (L : ℕ) :
    ∃ ψ : C(Fin L → ℝ, Fin L → ℝ), IsOpenEmbedding ψ ∧ range ψ = openCube L := by
  let a : (Fin L → ℝ) ≃ₜ (Fin L → ℝ) := (Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)).trans
    (Homeomorph.addRight fun _ => 2⁻¹)
  have ha (x j) : a x j = 2⁻¹ * x j + 2⁻¹ := rfl
  let ψ : C(Fin L → ℝ, Fin L → ℝ) :=
    ⟨fun x => a (Homeomorph.unitBall x : Fin L → ℝ), by fun_prop⟩
  refine ⟨ψ, a.isOpenEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding), ?_⟩
  have h (y : Fin L → ℝ) : y ∈ Metric.ball (0 : Fin L → ℝ) 1 ↔ a y ∈ openCube L := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    refine forall_congr' fun j => ?_
    rw [Real.norm_eq_abs, abs_lt, ha]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    exact (h _).1 (Homeomorph.unitBall x).2
  · intro hx
    obtain ⟨y, rfl⟩ := a.surjective x
    obtain ⟨z, hz⟩ := Homeomorph.unitBall.surjective ⟨y, (h y).2 hx⟩
    exact ⟨z, congrArg (fun y : Metric.ball (0 : Fin L → ℝ) 1 => a y) hz⟩

variable {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : C(K, E →L[ℝ] E)} {ι : Type}

/-- **Disjoint copies**: the map `g` on `ℝᴸ` consists of the copies of `c` along the affine maps
`T_j : x ↦ (…, α_j x_i + β_j, …)` of the open cube, with disjoint images, and has the value `∞`
outside the copies. -/
structure IsCopyMap (i : Fin L) (c g : C(Fin L → ℝ, ThomSpace P)) (α β : ι → ℝ) : Prop where
  eq_infty : ∀ x ∉ openCube L, c x = ThomSpace.infty
  pos : ∀ j, 0 < α j
  le_one : ∀ j, α j ≤ 1
  apply_eq : ∀ j, ∀ x ∈ openCube L, g (coordMap i (α j) (β j) x) = c x
  exists_eq : ∀ x, g x ≠ ThomSpace.infty → ∃ j, ∃ x' ∈ openCube L, coordMap i (α j) (β j) x' = x
  disjoint : ∀ j k, ∀ x ∈ openCube L, ∀ x' ∈ openCube L,
    coordMap i (α j) (β j) x = coordMap i (α k) (β k) x' → j = k

namespace IsCopyMap

variable {i : Fin L} {c g : C(Fin L → ℝ, ThomSpace P)} {α β : ι → ℝ} (H : IsCopyMap i c g α β)
include H

theorem mem_openCube {x : Fin L → ℝ} (hx : c x ≠ ThomSpace.infty) : x ∈ openCube L := by
  by_contra h
  exact hx (H.eq_infty x h)

/-- The affine maps of the copies. -/
def homeo (j : ι) : (Fin L → ℝ) ≃ₜ (Fin L → ℝ) := coordHomeo i (H.pos j).ne' (β j)

theorem apply_homeo (j : ι) {x : Fin L → ℝ} (hx : x ∈ openCube L) : g (H.homeo j x) = c x :=
  H.apply_eq j x hx

theorem mem_zeroSet (j : ι) {y : Fin L → ℝ} (hy : y ∈ zeroSet c) : H.homeo j y ∈ zeroSet g := by
  have h := H.apply_homeo j (H.mem_openCube hy.1)
  exact ⟨fun h₁ => hy.1 (h.symm.trans h₁), (congrArg ThomSpace.vec h).trans hy.2⟩

/-- The inclusion of a copy of the zero set. -/
def copyMap (j : ι) : C(zeroSet c, zeroSet g) :=
  ⟨fun y => ⟨H.homeo j y, H.mem_zeroSet j y.2⟩, by fun_prop⟩

theorem isOpenEmbedding_copyMap (j : ι) : IsOpenEmbedding (H.copyMap j) := by
  refine ⟨.of_comp (H.copyMap j).continuous continuous_subtype_val
    ((H.homeo j).isEmbedding.comp .subtypeVal), ?_⟩
  have h : range (H.copyMap j) = Subtype.val ⁻¹' (H.homeo j '' openCube L) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, H.mem_openCube y.2.1, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have h₁ : g x = c y := (congrArg g hyx.symm).trans (H.apply_homeo j hy)
      exact ⟨⟨y, fun h₂ => x.2.1 (h₁.trans h₂), (congrArg ThomSpace.vec h₁).symm.trans x.2.2⟩,
        Subtype.ext hyx⟩
  rw [h]
  exact ((H.homeo j).isOpenMap _ (isOpen_openCube L)).preimage continuous_subtype_val

theorem bijective_copyMap : Bijective fun z : Σ _ : ι, zeroSet c => H.copyMap z.1 z.2 := by
  constructor
  · rintro ⟨j, y⟩ ⟨k, y'⟩ h
    have h₁ : H.homeo j y = H.homeo k y' := congrArg Subtype.val h
    obtain rfl := H.disjoint j k y (H.mem_openCube y.2.1) y' (H.mem_openCube y'.2.1) h₁
    exact congrArg _ (Subtype.ext ((H.homeo j).injective h₁))
  · intro x
    obtain ⟨j, y, hy, hyx⟩ := H.exists_eq x x.2.1
    have h₁ : g x = c y := (congrArg g hyx.symm).trans (H.apply_homeo j hy)
    exact ⟨⟨j, ⟨y, fun h₂ => x.2.1 (h₁.trans h₂),
      (congrArg ThomSpace.vec h₁).symm.trans x.2.2⟩⟩, Subtype.ext hyx⟩

/-- A map that consists of copies of a transverse map is transverse. -/
theorem isTransverse (hc : IsTransverse c) : IsTransverse g := by
  refine isTransverse_of_local (X := Fin L → ℝ) fun x hx => ?_
  obtain ⟨j, x', hx', rfl⟩ := H.exists_eq x hx
  let T' := coordMap i (α j)⁻¹ (-((α j)⁻¹ * β j))
  have hT' (x) : T' (coordMap i (α j) (β j) x) = x := (H.homeo j).symm_apply_apply x
  have hT'd : ContDiff ℝ ∞ T' := contDiff_coordMap _ _ _
  have hTd : ContDiff ℝ ∞ (coordMap i (α j) (β j)) := contDiff_coordMap _ _ _
  have hs : Surjective (fderiv ℝ T' (coordMap i (α j) (β j) x')) :=
    surjective_fderiv_of_rightInverse (hT'd.differentiable (by simp) _)
      (hTd.differentiable (by simp) _) (.of_forall hT')
  refine ⟨c, T', hc, hT'd.contDiffAt, hs, ?_⟩
  filter_upwards [((H.homeo j).isOpenMap _ (isOpen_openCube L)).mem_nhds ⟨x', hx', rfl⟩]
  rintro _ ⟨y, hy, rfl⟩
  exact (H.apply_homeo j hy).trans (congrArg c (hT' y).symm)

section Gysin

variable {r d n : ℕ} {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r} {N N' : Set (Fin L → ℝ)}
  (hN : IsOpen N) (hYN : zeroSet c ⊆ N) (ρ : C(N, zeroSet c))
  (hρ : ∀ z, ρ (inclusionMap hYN z) = z) (hN' : IsOpen N') (hYN' : zeroSet g ⊆ N')
  (ρ' : C(N', zeroSet g)) (hρ' : ∀ z, ρ' (inclusionMap hYN' z) = z) (hn : d + r = n)

theorem mapsTo_homeo_symm (j : ι) :
    MapsTo ((H.homeo j).symm : C(Fin L → ℝ, Fin L → ℝ)) (zeroSet g)ᶜ (zeroSet c)ᶜ :=
  fun x hx h => hx (by
    have := H.mem_zeroSet j h
    rwa [show H.homeo j (((H.homeo j).symm : C(Fin L → ℝ, Fin L → ℝ)) x) = x from
      (H.homeo j).apply_symm_apply x] at this)

include hρ hρ' in
/-- **The Gysin homomorphism of the copies**: it is the sum of the translates of the Gysin
homomorphism of `c`. -/
theorem gysin_eq_sum [Fintype ι] (a : AbsH ℝ (zeroSet g) d) :
    gysin (isClosed_zeroSet g) hN' hYN' ρ' hn (thomPull g Θ) a =
      ∑ j, pairPull ((H.homeo j).symm : C(Fin L → ℝ, Fin L → ℝ)) (H.mapsTo_homeo_symm j) n
        (gysin (isClosed_zeroSet c) hN hYN ρ hn (thomPull c Θ) (absPull (H.copyMap j) d a)) := by
  classical
  obtain ⟨ψ, hψ, hψL⟩ := exists_openEmbedding_cube L
  have hψ' (x) : ψ x ∈ openCube L := hψL ▸ mem_range_self x
  let f (k : ι) : C(Fin L → ℝ, Fin L → ℝ) := (H.homeo k : C(Fin L → ℝ, Fin L → ℝ)).comp ψ
  have hgf (k) : g.comp (f k) = c.comp ψ := ContinuousMap.ext fun x => H.apply_homeo k (hψ' x)
  have hf (k) : MapsTo (f k) (zeroSet (c.comp ψ))ᶜ (zeroSet g)ᶜ := by
    rw [← hgf k]
    exact mapsTo_zeroSet_comp g (f k)
  -- the zero set in the coordinates of the cube
  let eY : C(zeroSet (c.comp ψ), zeroSet c) := ⟨fun x => ⟨ψ x, x.2⟩, by fun_prop⟩
  have heY : IsEmbedding eY := .of_comp eY.continuous continuous_subtype_val
    (hψ.isEmbedding.comp .subtypeVal)
  have heY' : Surjective eY := fun y => by
    obtain ⟨x, hx⟩ : (y : Fin L → ℝ) ∈ range ψ := hψL ▸ H.mem_openCube y.2.1
    have hx' : x ∈ zeroSet (c.comp ψ) := by
      change ψ x ∈ zeroSet c
      rw [hx]
      exact y.2
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  let e := heY.toHomeomorphOfSurjective heY'
  let N₀ : Set (Fin L → ℝ) := ψ ⁻¹' N
  have hN₀ : IsOpen N₀ := hN.preimage ψ.continuous
  have hYN₀ : zeroSet (c.comp ψ) ⊆ N₀ := fun x hx => hYN hx
  let ρ₀ : C(N₀, zeroSet (c.comp ψ)) := ⟨fun x => e.symm (ρ ⟨ψ x, x.2⟩), by fun_prop⟩
  have hρ₀ (z) : ρ₀ (inclusionMap hYN₀ z) = z :=
    e.symm_apply_eq.2 (hρ ⟨ψ z, z.2⟩)
  refine pairPull_family_ext (e := f) (fun k => (H.homeo k).isOpenEmbedding.comp hψ) ?_
    (isClosed_zeroSet g) ?_ hf ?_ n fun k => ?_
  · intro j k x y hxy
    exact H.disjoint j k _ (hψ' x) _ (hψ' y) hxy
  · intro x hx
    obtain ⟨j, y, hy, hyx⟩ := H.exists_eq x hx.1
    obtain ⟨z, rfl⟩ : y ∈ range ψ := hψL ▸ hy
    exact ⟨j, z, hyx⟩
  · intro k x hx hx'
    exact hx (H.mem_zeroSet k hx')
  · have h₁ : pairPull (f k) (hf k) n
        (gysin (isClosed_zeroSet g) hN' hYN' ρ' hn (thomPull g Θ) a) =
          gysin (isClosed_zeroSet (c.comp ψ)) hN₀ hYN₀ ρ₀ hn (thomPull (c.comp ψ) Θ)
            (absPull ((H.copyMap k).comp eY) d a) := by
      rw [pairPull_gysin (isClosed_zeroSet g) hN' hYN' ρ' hρ' (isClosed_zeroSet _) hN₀ hYN₀ ρ₀ hρ₀
        hn (f k) (hf k) ((H.copyMap k).comp eY) (fun _ => rfl), pairPull_thomPull_of_eq (hgf k)]
    have h₂ : pairPull ψ (mapsTo_zeroSet_comp c ψ) n (gysin (isClosed_zeroSet c) hN hYN ρ hn
        (thomPull c Θ) (absPull (H.copyMap k) d a)) =
          gysin (isClosed_zeroSet (c.comp ψ)) hN₀ hYN₀ ρ₀ hn (thomPull (c.comp ψ) Θ)
            (absPull ((H.copyMap k).comp eY) d a) := by
      rw [pairPull_gysin (isClosed_zeroSet c) hN hYN ρ hρ (isClosed_zeroSet _) hN₀ hYN₀ ρ₀ hρ₀
        hn ψ _ eY (fun _ => rfl), pairPull_thomPull_of_eq rfl, absPull_absPull]
    rw [h₁, ← h₂, map_sum, Finset.sum_eq_single k]
    · rw [pairPull_pairPull]
      exact DFunLike.congr_fun (pairPull_congr (ContinuousMap.ext fun x =>
        ((H.homeo k).symm_apply_apply (ψ x)).symm) _ _ n) _
    · intro j _ hj
      have h₃ (x) : (H.homeo j).symm (f k x) ∉ zeroSet c := fun hx => hj
        (H.disjoint j k _ (H.mem_openCube hx.1) _ (hψ' x)
          ((H.homeo j).apply_symm_apply (f k x)))
      rw [pairPull_pairPull, pairPull_eq_zero _ h₃, LinearMap.zero_apply]
    · exact fun h => absurd (Finset.mem_univ k) h

end Gysin

section Index

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m d n : ℕ}
  {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} {N N' : Set (Fin L → ℝ)}
  (hN : IsOpen N) (hYN : zeroSet c ⊆ N) (ρ : C(N, zeroSet c))
  (hρ : ∀ z, ρ (inclusionMap hYN z) = z) (hN' : IsOpen N') (hYN' : zeroSet g ⊆ N')
  (ρ' : C(N', zeroSet g)) (hρ' : ∀ z, ρ' (inclusionMap hYN' z) = z)
  (hn : d + finrank ℝ F = n)

theorem zeroSet_subset_openCube : zeroSet c ⊆ openCube L := fun _ hx => H.mem_openCube hx.1

/-- Translates of a class along the maps of the copies are equal over the complement of a large
ball. -/
theorem pairPull_homeo_symm (j : ι) {R : ℝ} (hR : 1 + (α j)⁻¹ * |β j| ≤ R)
    (hQ : zeroSet g ⊆ Metric.closedBall 0 R) (hQ' : zeroSet c ⊆ Metric.closedBall 0 R)
    (z : PairH ℝ (Fin L → ℝ) (zeroSet c)ᶜ n) :
    pairPull (ContinuousMap.id (Fin L → ℝ)) (mapsTo_id_compl hQ) n
        (pairPull ((H.homeo j).symm : C(Fin L → ℝ, Fin L → ℝ)) (H.mapsTo_homeo_symm j) n z) =
      pairPull (ContinuousMap.id (Fin L → ℝ)) (mapsTo_id_compl hQ') n z := by
  rw [pairPull_pairPull]
  refine (DFunLike.congr_fun (pairPull_eq_of_homotopy (mapsTo_id_compl hQ')
    ((H.mapsTo_homeo_symm j).comp (mapsTo_id_compl hQ))
    (coordHomotopy i (α j)⁻¹ (-((α j)⁻¹ * β j))) (fun t x hx hx' => hx ?_) n) z).symm
  have hα := H.pos j
  have hα₁ : 1 ≤ (α j)⁻¹ := (one_le_inv₀ hα).2 (H.le_one j)
  have hb : 0 ≤ (α j)⁻¹ * |β j| := mul_nonneg (by linarith) (abs_nonneg _)
  have h₁ : coordMap i ((1 - (t : ℝ)) + t * (α j)⁻¹) (t * -((α j)⁻¹ * β j)) x ∈ openCube L :=
    H.zeroSet_subset_openCube hx'
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => ?_)
  have h₂ := h₁ k
  rw [Real.norm_eq_abs]
  rcases eq_or_ne k i with rfl | hk
  · rw [coordMap_same] at h₂
    have ht₀ := t.2.1
    have ht₁ := t.2.2
    have h₃ : 1 ≤ (1 - (t : ℝ)) + t * (α j)⁻¹ := by nlinarith
    have h₄ : |(t : ℝ) * -((α j)⁻¹ * β j)| ≤ (α j)⁻¹ * |β j| := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg ht₀, abs_of_pos (inv_pos.2 hα)]
      exact mul_le_of_le_one_left hb ht₁
    have h₅ : |((1 - (t : ℝ)) + t * (α j)⁻¹) * x k| ≤ 1 + (α j)⁻¹ * |β j| := by
      have := abs_le.1 h₄
      exact abs_le.2 ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (1 - (t : ℝ)) + t * (α j)⁻¹)] at h₅
    nlinarith [abs_nonneg (x k)]
  · rw [coordMap_of_ne hk] at h₂
    rw [abs_of_pos h₂.1]
    linarith [h₂.2]

include hρ hρ' in
/-- **The index of the copies** is the sum of the indices of the copies. -/
theorem cupIndex_copies [Fintype ι] [FiniteDimensional ℝ (AbsH ℝ (zeroSet c) m)] (hmd : m + m = d)
    {R : ℝ} (hR : ∀ j, 1 + (α j)⁻¹ * |β j| ≤ R) (hQ : zeroSet g ⊆ Metric.closedBall 0 R)
    (hQ' : zeroSet c ⊆ Metric.closedBall 0 R)
    (ξ : PairH ℝ (Fin L → ℝ) (Metric.closedBall 0 R)ᶜ n →ₗ[ℝ] ℝ) :
    cupIndex hmd (gysinEval Θ g hN' hYN' ρ' hQ hn ξ) =
      Fintype.card ι * cupIndex hmd (gysinEval Θ c hN hYN ρ hQ' hn ξ) := by
  classical
  have h₁ (a : AbsH ℝ (zeroSet g) d) : gysinEval Θ g hN' hYN' ρ' hQ hn ξ a =
      ∑ j, gysinEval Θ c hN hYN ρ hQ' hn ξ (absPull (H.copyMap j) d a) := by
    change ξ (pairPull _ _ n (gysin _ hN' hYN' ρ' hn (thomPull g Θ) a)) = _
    rw [H.gysin_eq_sum hN hYN ρ hρ hN' hYN' ρ' hρ' hn a, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg ξ (H.pairPull_homeo_symm j (hR j) hQ hQ' _)
  have hb := H.bijective_copyMap
  obtain ⟨ν, hν, hν'⟩ := cupIndex_eq_sum H.copyMap H.isOpenEmbedding_copyMap hb hmd
    (gysinEval Θ g hN' hYN' ρ' hQ hn ξ)
  have h₂ (j) : ν j = gysinEval Θ c hN hYN ρ hQ' hn ξ := LinearMap.ext fun b => by
    obtain ⟨a, ha⟩ := (bijective_familyPull (k := ℝ) H.copyMap H.isOpenEmbedding_copyMap hb d).2
      (Pi.single j b)
    have ha' (k) : absPull (H.copyMap k) d a = (Pi.single j b : ι → AbsH ℝ (zeroSet c) d) k :=
      congrFun ha k
    have h₃ := (hν a).symm.trans (h₁ a)
    simp only [ha'] at h₃
    rwa [Finset.sum_eq_single j, Finset.sum_eq_single j, Pi.single_eq_same] at h₃
    all_goals first
      | exact fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]
      | exact fun h => absurd (Finset.mem_univ j) h
  rw [hν']
  simp only [h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Index

end IsCopyMap

/-- A map on `ℝᴸ` with the value `∞` outside the open cube, as a map of the cube that is constant
on the boundary. -/
def cubeLoop (c : C(Fin L → ℝ, ThomSpace P)) (hc : ∀ x ∉ openCube L, c x = ThomSpace.infty) :
    GenLoop (Fin L) (ThomSpace P) ThomSpace.infty :=
  ⟨c.comp ⟨fun t j => (t j : ℝ), by fun_prop⟩, by
    rintro t ⟨j, hj⟩
    refine hc _ fun h => ?_
    rcases hj with hj | hj
    · exact (h j).1.ne' (congrArg Subtype.val hj)
    · exact (h j).2.ne (congrArg Subtype.val hj)⟩

theorem cubeLoop_clamp (c : C(Fin L → ℝ, ThomSpace P))
    (hc : ∀ x ∉ openCube L, c x = ThomSpace.infty) (x : Fin L → ℝ) :
    cubeLoop c hc (clamp L x) = c x := by
  by_cases hx : x ∈ openCube L
  · exact congrArg c (funext fun j => coe_clamp hx j)
  · rw [hc x hx]
    exact GenLoop.boundary _ _ (clamp_mem_boundary hx)

/-- Copies of a loop give copies of the map. -/
theorem isCopyMap_of_isCopies {i : Fin L} {c : C(Fin L → ℝ, ThomSpace P)}
    {hc : ∀ x ∉ openCube L, c x = ThomSpace.infty}
    {g : GenLoop (Fin L) (ThomSpace P) ThomSpace.infty} {α β : ι → ℝ}
    (H : IsCopies i (cubeLoop c hc) g α β) :
    IsCopyMap i c ((g : C(Fin L → I, ThomSpace P)).comp (clamp L)) α β where
  eq_infty := hc
  pos := H.pos
  le_one j := by linarith [H.nonneg j, H.add_le j]
  apply_eq j x hx := (H.apply_eq j x hx).trans (cubeLoop_clamp c hc x)
  exists_eq x hx := H.exists_eq x hx
  disjoint := H.disjoint

/-- Functionals on `Hⁿ(X, X ∖ Q)` extend to `Hⁿ(X, X ∖ Q')`, for bounded convex sets `Q ⊆ Q'`. -/
theorem exists_eq_comp_pairPull {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q Q' : Set X} {a : X} (ha : a ∈ Q) (hQQ' : Q ⊆ Q') (hQ : Convex ℝ Q) (hQ' : Convex ℝ Q')
    (hQb : Bornology.IsBounded Q') (ξ : PairH ℝ X Qᶜ n →ₗ[ℝ] ℝ) :
    ∃ ξ' : PairH ℝ X Q'ᶜ n →ₗ[ℝ] ℝ,
      ξ = ξ' ∘ₗ pairPull (ContinuousMap.id X) (mapsTo_id_compl hQQ') n := by
  have h₁ : ({a} : Set X) ⊆ Q := singleton_subset_iff.2 ha
  have hb := bijective_pairPull_starConvex (k := ℝ) (hQ.starConvex ha) ha
    (hQb.subset hQQ') (mapsTo_id_compl h₁) n
  have hb' := bijective_pairPull_starConvex (k := ℝ) (hQ'.starConvex (hQQ' ha))
    (hQQ' ha) hQb (mapsTo_id_compl (h₁.trans hQQ')) n
  have h₂ : ⇑(pairPull (k := ℝ) (ContinuousMap.id X) (mapsTo_id_compl hQQ') n) ∘
      ⇑(pairPull (k := ℝ) (ContinuousMap.id X) (mapsTo_id_compl h₁) n) =
        ⇑(pairPull (k := ℝ) (ContinuousMap.id X) (mapsTo_id_compl (h₁.trans hQQ')) n) :=
    funext fun z => pairPull_pairPull (ContinuousMap.id X) (mapsTo_id_compl hQQ')
      (ContinuousMap.id X) (mapsTo_id_compl h₁) n z
  have h₃ : Bijective (pairPull (k := ℝ) (ContinuousMap.id X) (mapsTo_id_compl hQQ') n) :=
    (Bijective.of_comp_iff _ hb).1 (h₂ ▸ hb')
  refine ⟨ξ ∘ₗ (LinearEquiv.ofBijective _ h₃).symm.toLinearMap, LinearMap.ext fun x => ?_⟩
  exact congrArg ξ ((LinearEquiv.ofBijective _ h₃).symm_apply_apply x).symm

/-- Functionals over a convex set come from functionals over a larger convex set. -/
theorem exists_gysinEval_eq {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {d n : ℕ}
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (c : C(X, ThomSpace P))
    {N : Set X} (hN : IsOpen N) (hYN : zeroSet c ⊆ N) (ρ : C(N, zeroSet c)) {Q Q' : Set X}
    (hYQ : zeroSet c ⊆ Q) (hQQ' : Q ⊆ Q') (hQ : Convex ℝ Q) (hQ' : Convex ℝ Q')
    (hQb : Bornology.IsBounded Q') (hn : d + finrank ℝ F = n) (ξ : PairH ℝ X Qᶜ n →ₗ[ℝ] ℝ) :
    ∃ ξ' : PairH ℝ X Q'ᶜ n →ₗ[ℝ] ℝ, gysinEval Θ c hN hYN ρ hYQ hn ξ =
      gysinEval Θ c hN hYN ρ (hYQ.trans hQQ') hn ξ' := by
  rcases (zeroSet c).eq_empty_or_nonempty with hY | ⟨a, ha⟩
  · have : IsEmpty (zeroSet c) := isEmpty_coe_sort.2 hY
    have : Subsingleton (AbsH ℝ (zeroSet c) d) :=
      ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ _)
    exact ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  obtain ⟨ξ', rfl⟩ := exists_eq_comp_pairPull (hYQ ha) hQQ' hQ hQ' hQb ξ
  refine ⟨ξ', LinearMap.ext fun x => congrArg ξ' ?_⟩
  exact pairPull_pairPull (ContinuousMap.id X) (mapsTo_id_compl hQQ') (ContinuousMap.id X)
    (mapsTo_id_compl hYQ) n (gysin (isClosed_zeroSet c) hN hYN ρ hn (thomPull c Θ) x)

/-- **Transverse maps with a class of finite order have zero sets of index `0`.** Let
`c : ℝᴸ → Th(P)` be a map that is transverse to the zero section, with the value `∞` outside the
open cube, `L = d + r`, `d = 2m`, `m > 0` even, `r ≥ 2` the rank of `P`. If the class of `c` in
`π_L(Th(P))` has finite order, the form `x ↦ ξ((x ⌣ x)_!)` on `Hᵐ(Y; ℝ)`, `Y` the zero set of `c`,
has index `0`. -/
theorem cupIndex_eq_zero_of_pow_eq_one [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ}
    (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    {c : C(Fin L → ℝ, ThomSpace P)} (hc : IsTransverse c)
    (hcL : ∀ x ∉ openCube L, c x = ThomSpace.infty) [Nonempty (Fin L)] {k : ℕ}
    (hk : loopClass (cubeLoop c hcL) ^ (k + 1) = 1) {m d : ℕ} (hm : Even m) (hm₀ : 0 < m)
    (hmd : m + m = d) (hn : d + finrank ℝ F = L) {N : Set (Fin L → ℝ)} (hN : IsOpen N)
    (hYN : zeroSet c ⊆ N) (ρ : C(N, zeroSet c)) (hρ : ∀ z, ρ (inclusionMap hYN z) = z)
    {Q : Set (Fin L → ℝ)} (hYQ : zeroSet c ⊆ Q) (hQ : Convex ℝ Q) (hQb : Bornology.IsBounded Q)
    (ξ : PairH ℝ (Fin L → ℝ) Qᶜ L →ₗ[ℝ] ℝ) :
    cupIndex hmd (gysinEval Θ c hN hYN ρ hYQ hn ξ) = 0 := by
  let i : Fin L := Classical.arbitrary _
  obtain ⟨ι, _, _, α, β, g, hg, hC'⟩ := exists_copies i (cubeLoop c hcL) k
  rw [hk, HomotopyGroup.one_def] at hg
  obtain ⟨Hg⟩ : GenLoop.Homotopic g GenLoop.const := Quotient.exact hg
  have H := isCopyMap_of_isCopies hC'
  let g' : C(Fin L → ℝ, ThomSpace P) := (g : C(Fin L → I, ThomSpace P)).comp (clamp L)
  have hg' : IsTransverse g' := H.isTransverse hc
  -- a large ball
  obtain ⟨R₀, hR₀⟩ := hQb.subset_closedBall 0
  obtain ⟨R, hR₁, hR₂, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ R₀ ≤ R ∧ ∀ j, 1 + (α j)⁻¹ * |β j| ≤ R := by
    have h₀ (j) : 0 ≤ (α j)⁻¹ * |β j| := mul_nonneg (inv_pos.2 (H.pos j)).le (abs_nonneg _)
    have h₁ := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h₀ j
    refine ⟨1 + |R₀| + ∑ j, (α j)⁻¹ * |β j|, by linarith [abs_nonneg R₀],
      by linarith [le_abs_self R₀], fun j => ?_⟩
    have := Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ j)
    linarith [abs_nonneg R₀]
  have hQ₁ : Q ⊆ Metric.closedBall 0 R := hR₀.trans (Metric.closedBall_subset_closedBall hR₂)
  have hcube : openCube L ⊆ Metric.closedBall 0 R := fun x hx => mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => by
      rw [Real.norm_eq_abs, abs_of_pos (hx j).1]
      linarith [(hx j).2])
  have hg'Q : ∀ x ∉ openCube L, g' x = ThomSpace.infty := fun x hx =>
    GenLoop.boundary g _ (clamp_mem_boundary hx)
  have hYg : zeroSet g' ⊆ Metric.closedBall 0 R := fun x hx => hcube (by
    by_contra h
    exact hx.1 (hg'Q x h))
  obtain ⟨ξ', hξ'⟩ := exists_gysinEval_eq Θ c hN hYN ρ hYQ hQ₁ hQ (convex_closedBall 0 R)
    Metric.isBounded_closedBall hn ξ
  rw [hξ']
  -- the zero sets are manifolds
  have hdim : d + finrank ℝ F = finrank ℝ (Fin L → ℝ) := by rw [hn, finrank_fin_fun]
  obtain ⟨_, -⟩ := hc.exists_orientation hP hr hΘ (by omega) hdim
  obtain ⟨_, -⟩ := hg'.exists_orientation hP hr hΘ (by omega) hdim
  have : CompactSpace (zeroSet c) := isCompact_iff_compactSpace.1
    (Metric.isCompact_of_isClosed_isBounded (isClosed_zeroSet c) (hQb.subset hYQ))
  have := finiteDimensional_absH ℝ (zeroSet c) (EuclideanSpace ℝ (Fin d)) m
  obtain ⟨N', hN', hYN', ρ', -, hρ'⟩ := exists_retraction (G := EuclideanSpace ℝ (Fin d))
    (isClosed_zeroSet g') isOpen_univ (subset_univ _)
  have h₁ := H.cupIndex_copies hN hYN ρ hρ hN' hYN' ρ' hρ' hn (Θ := Θ) hmd hR hYg
    (hYQ.trans hQ₁) ξ'
  -- the null-homotopy
  let K' : C(I × (Fin L → ℝ), ThomSpace P) := ⟨fun p => Hg (p.1, clamp L p.2), by fun_prop⟩
  have h₂ := cupIndex_eq_zero_of_homotopy hP hC hr hF hΘ hg' K' (fun x => Hg.map_zero_left _)
    (fun x => Hg.map_one_left _) (convex_closedBall 0 R) Metric.isBounded_closedBall
    (fun t x hx => (Hg.eq_fst t (clamp_mem_boundary fun h => hx (hcube h))).trans
      (hg'Q x fun h => hx (hcube h))) hm hm₀ hmd hn (finrank_fin_fun ℝ) hN' hYN' ρ' hρ' hYg ξ'
  have h₃ : (Fintype.card ι : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_eq_zero.1 (h₁.symm.trans h₂)).resolve_left h₃

end Cube

end TopComb.BaseBordism
