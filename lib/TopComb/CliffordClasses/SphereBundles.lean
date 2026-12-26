module

public import TopComb.StiefelWhitney.FamilyLocal
public import TopComb.RelativeLerayHirsch.LocalProduct
public import TopComb.ChernClasses.LerayHirschRing
public import TopComb.ChernClasses.EvenCohomology
public import TopComb.FramedManifolds.SphereLoops

/-!
# Sphere bundles with a section

Let `ν` be a real vector bundle over `B`, given as a family of projections, and `W = S(ν ⊕ ℝ)` the
sphere bundle of its sum with a trivial line, with points `(b, v, s)`.

* `ProjectionBundle.Cap`: the space `W`, with `Cap.toBase : W → B` and the section
  `Cap.south : b ↦ (b, 0, -1)`;
* `Cap.lift`: the map `X → W` given by a map `g : X → B`, a section `v` of `g^*ν` and a function `p`
  with no common zeros, `x ↦ (g x, v x, p x) / |(v x, p x)|`;
* `HasRank.pairChart`: local triviality of sphere bundles, as a product chart;
* `HasRank.connectedSpace_cap`: `W` is connected if `B` is connected and `ν` has positive rank.
-/

@[expose] public section

noncomputable section

open Topology Module CategoryTheory
open scoped RealInnerProductSpace

namespace TopComb

namespace ProjectionBundle

/-! ### Local triviality -/

section Chart

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {d : ℕ}

theorem inv_norm_smul_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ}
    (hc : 0 < c) {v : W} (hv : ‖v‖ = 1) : ‖c • v‖⁻¹ • c • v = v := by
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hc.le, smul_smul, inv_mul_cancel₀ hc.ne',
    one_smul]

variable (E) in
/-- The projection of the sphere bundle. -/
def sphBase : C(E.Sph, X) := ⟨Sph.pt, Sph.continuous_pt⟩

/-- **Local triviality of the sphere bundle** of a bundle of rank `d + 1`: every point of the base
has a neighbourhood `U` such that the sphere bundle is a product with `S^d` over all subsets of
`U`. -/
theorem HasRank.exists_pairChart (hr : E.HasRank (d + 1)) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ T ⊆ U, Nonempty (PairChart
      (F := TopCat.of (FramedManifolds.Sph d)) ∅
      (E := TopCat.of E.Sph) (Y := TopCat.of X) (TopCat.ofHom E.sphBase) ∅ T) := by
  obtain ⟨U, hU, hx, A, B, hA, hBA, hAB⟩ := hr.exists_frame x₀
  refine ⟨U, hU, hx, fun T hT ↦ ⟨?_⟩⟩
  have hA0 : ∀ (x : U) (v : FramedManifolds.Sph d), A x v ≠ 0 := fun x v h ↦ by
    have h1 := hBA x v
    rw [h, map_zero] at h1
    have h2 := mem_sphere_zero_iff_norm.1 v.2
    rw [← h1, norm_zero] at h2
    exact zero_ne_one h2
  let P : Type := ↥((TopCat.ofHom E.sphBase : TopCat.of E.Sph ⟶ TopCat.of X) ⁻¹' T)
  have hU' : ∀ z : P, z.val.pt ∈ U := fun z ↦ hT z.2
  have hB0 : ∀ z : P, B ⟨z.val.pt, hU' z⟩ z.val.vec ≠ 0 := fun z h ↦ by
    have h1 := hAB ⟨z.val.pt, hU' z⟩ _ z.val.vec_mem
    rw [h, map_zero] at h1
    exact z.val.vec_ne_zero h1.symm
  let j : T → U := fun x ↦ ⟨x, hT x.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hcA : Continuous fun z : ↥T × FramedManifolds.Sph d ↦ A (j z.1) z.2.val :=
    (A.continuous.comp (hj.comp continuous_fst)).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  have hcpt : Continuous fun z : P ↦ (⟨z.val.pt, hU' z⟩ : U) :=
    (Sph.continuous_pt.comp continuous_subtype_val).subtype_mk _
  have hcB : Continuous fun z : P ↦ B ⟨z.val.pt, hU' z⟩ z.val.vec :=
    (B.continuous.comp hcpt).clm_apply (Sph.continuous_vec.comp continuous_subtype_val)
  let f : ↥T × FramedManifolds.Sph d → E.Sph := fun z ↦
    .of z.1 (‖A (j z.1) z.2.val‖⁻¹ • A (j z.1) z.2.val) ((E.fiber _).smul_mem _ (hA (j z.1) _))
      (norm_smul_inv_norm (hA0 _ _))
  exact {
    base := TopCat.of T
    total :=
      { toFun := fun z ↦ (⟨f z, z.1.2⟩ : P)
        invFun := fun z ↦ (⟨z.val.pt, z.2⟩,
          ⟨‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ • B ⟨z.val.pt, hU' z⟩ z.val.vec,
            mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hB0 z))⟩)
        left_inv := fun z ↦ by
          refine Prod.ext rfl (Subtype.ext ?_)
          change ‖B (j z.1) (‖A (j z.1) z.2.val‖⁻¹ • A (j z.1) z.2.val)‖⁻¹ •
            B (j z.1) (‖A (j z.1) z.2.val‖⁻¹ • A (j z.1) z.2.val) = z.2.val
          rw [map_smul, hBA]
          exact inv_norm_smul_smul (inv_pos.2 (norm_pos_iff.2 (hA0 _ _)))
            (mem_sphere_zero_iff_norm.1 z.2.2)
        right_inv := fun z ↦ by
          refine Subtype.ext (Sph.ext rfl ?_)
          change ‖A ⟨z.val.pt, hU' z⟩ (‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ •
              B ⟨z.val.pt, hU' z⟩ z.val.vec)‖⁻¹ • A ⟨z.val.pt, hU' z⟩
            (‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ • B ⟨z.val.pt, hU' z⟩ z.val.vec) = z.val.vec
          rw [map_smul, hAB _ _ z.val.vec_mem]
          exact inv_norm_smul_smul (inv_pos.2 (norm_pos_iff.2 (hB0 z))) z.val.norm_vec
        continuous_toFun := (Sph.continuous_iff.2 ⟨continuous_subtype_val.comp continuous_fst,
          (hcA.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (hA0 _ _)).smul hcA⟩).subtype_mk _
        continuous_invFun :=
          ((Sph.continuous_pt.comp continuous_subtype_val).subtype_mk _).prodMk
            (((hcB.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (hB0 z)).smul hcB).subtype_mk _) }
    baseHomeo := Homeomorph.refl _
    mem_iff := fun z ↦ Iff.rfl
    proj := fun z ↦ rfl }

end Chart

/-! ### The sphere bundle of `ν ⊕ ℝ` -/

section Cap

variable {B B' V : Type} [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (ν : ProjectionBundle B V)

/-- The sphere bundle `S(ν ⊕ ℝ)`. -/
abbrev Cap : Type := (ν.sum (trivial B ℝ)).Sph

namespace Cap

variable {ν}

/-- The component in `ν` of a point of `S(ν ⊕ ℝ)`. -/
def fst (z : ν.Cap) : V := z.vec.fst

/-- The height of a point of `S(ν ⊕ ℝ)`. -/
def ht (z : ν.Cap) : ℝ := z.vec.snd

@[fun_prop] theorem continuous_fst : Continuous (fst : ν.Cap → V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).continuous.fst.comp Sph.continuous_vec

@[fun_prop] theorem continuous_ht : Continuous (ht : ν.Cap → ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).continuous.snd.comp Sph.continuous_vec

theorem pr_fst (z : ν.Cap) : ν.pr z.pt z.fst = z.fst :=
  ν.mem_fiber.1 (ν.mem_fiber_sum.1 z.vec_mem).1

theorem norm_sq (z : ν.Cap) : ‖z.fst‖ ^ 2 + z.ht ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z.vec
  rw [z.norm_vec, Real.norm_eq_abs, sq_abs, one_pow] at h
  exact h.symm

theorem ext {z z' : ν.Cap} (h : z.pt = z'.pt) (h₁ : z.fst = z'.fst) (h₂ : z.ht = z'.ht) :
    z = z' :=
  Sph.ext h ((WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).injective (Prod.ext h₁ h₂))

variable (ν) in
/-- The projection `S(ν ⊕ ℝ) → B`. -/
def toBase : C(ν.Cap, B) := sphBase _

@[simp] theorem toBase_apply (z : ν.Cap) : toBase ν z = z.pt := rfl

section Lift

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The length of the vector `(v, s)`. -/
def len (v : V) (s : ℝ) : ℝ := √(‖v‖ ^ 2 + s ^ 2)

/-- **The map into the sphere bundle** given by a section `v` of `g^*ν` and a function `p` without
common zeros: `x ↦ (v x, p x) / |(v x, p x)|`. -/
def lift (g : C(X, B)) (v : C(X, V)) (p : C(X, ℝ)) (hv : ∀ x, ν.pr (g x) (v x) = v x)
    (hp : ∀ x, 0 < p x ^ 2 + ‖v x‖ ^ 2) : C(X, ν.Cap) where
  toFun x := .of (g x) (WithLp.toLp 2 ((len (v x) (p x))⁻¹ • v x, (len (v x) (p x))⁻¹ * p x))
    (ν.mem_fiber_sum.2 ⟨ν.mem_fiber.2 (by
      change ν.pr (g x) ((len (v x) (p x))⁻¹ • v x) = (len (v x) (p x))⁻¹ • v x
      rw [map_smul, hv]), by simp⟩) (by
      have h : 0 < ‖v x‖ ^ 2 + p x ^ 2 := by rw [add_comm]; exact hp x
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(len (v x) (p x))⁻¹ • v x‖ ^ 2 + ‖(len (v x) (p x))⁻¹ * p x‖ ^ 2 = 1 ^ 2
      rw [norm_smul, norm_mul, mul_pow, mul_pow, Real.norm_eq_abs (p x), sq_abs, ← mul_add,
        Real.norm_eq_abs, sq_abs, inv_pow, len, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne', one_pow])
  continuous_toFun := by
    have h' : Continuous fun x ↦ √(‖v x‖ ^ 2 + p x ^ 2) := by fun_prop
    have h : Continuous fun x ↦ (len (v x) (p x))⁻¹ :=
      h'.inv₀ fun x ↦ (Real.sqrt_pos.2 (by rw [add_comm]; exact hp x)).ne'
    have h₂ : Continuous fun x ↦ (WithLp.toLp 2 ((len (v x) (p x))⁻¹ • v x,
        (len (v x) (p x))⁻¹ * p x) : WithLp 2 (V × ℝ)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.continuous.comp
        ((h.smul v.continuous).prodMk (h.mul p.continuous))
    exact Continuous.subtype_mk (g.continuous.prodMk h₂) _

variable (g : C(X, B)) (v : C(X, V)) (p : C(X, ℝ)) (hv : ∀ x, ν.pr (g x) (v x) = v x)
  (hp : ∀ x, 0 < p x ^ 2 + ‖v x‖ ^ 2)

@[simp] theorem pt_lift (x : X) : (lift g v p hv hp x).pt = g x := rfl

@[simp] theorem fst_lift (x : X) : (lift g v p hv hp x).fst = (len (v x) (p x))⁻¹ • v x := rfl

@[simp] theorem ht_lift (x : X) : (lift g v p hv hp x).ht = (len (v x) (p x))⁻¹ * p x := rfl

omit [InnerProductSpace ℝ V] in
theorem len_eq_one {v : V} {s : ℝ} (h : ‖v‖ ^ 2 + s ^ 2 = 1) : len v s = 1 := by
  rw [len, h, Real.sqrt_one]

/-- A lift of unit vectors is not changed by the normalization. -/
theorem lift_eq (f : C(X, ν.Cap)) (hg : ∀ x, g x = (f x).pt) (h₁ : ∀ x, v x = (f x).fst)
    (h₂ : ∀ x, p x = (f x).ht) : lift g v p hv hp = f := ContinuousMap.ext fun x ↦ by
  have h : len (v x) (p x) = 1 := len_eq_one (by rw [h₁, h₂, (f x).norm_sq])
  exact ext (hg x) (by rw [fst_lift, h, inv_one, one_smul, h₁])
    (by rw [ht_lift, h, inv_one, one_mul, h₂])

end Lift

variable (ν) in
/-- The section `s = -1` of the sphere bundle. -/
def south : C(B, ν.Cap) := lift (.id B) (.const B 0) (.const B (-1)) (fun x ↦ map_zero _)
  fun x ↦ by simp

@[simp] theorem pt_south (b : B) : (south ν b).pt = b := rfl

@[simp] theorem fst_south (b : B) : (south ν b).fst = 0 := smul_zero _

@[simp] theorem ht_south (b : B) : (south ν b).ht = -1 := by
  have h : len (0 : V) (-1) = 1 := len_eq_one (by simp)
  change (len (0 : V) (-1))⁻¹ * -1 = -1
  rw [h, inv_one, one_mul]

theorem toBase_comp_south : (toBase ν).comp (south ν) = .id B := rfl

/-- The map `S(g^*ν ⊕ ℝ) → S(ν ⊕ ℝ)`. -/
def pullMap (g : C(B', B)) : C((ν.pullback g).Cap, ν.Cap) where
  toFun z := .of (g z.pt) z.vec z.vec_mem z.norm_vec
  continuous_toFun := Sph.continuous_iff.2
    ⟨g.continuous.comp Sph.continuous_pt, Sph.continuous_vec⟩

@[simp] theorem pt_pullMap (g : C(B', B)) (z : (ν.pullback g).Cap) :
    (pullMap g z).pt = g z.pt := rfl

@[simp] theorem fst_pullMap (g : C(B', B)) (z : (ν.pullback g).Cap) :
    (pullMap g z).fst = z.fst := rfl

@[simp] theorem ht_pullMap (g : C(B', B)) (z : (ν.pullback g).Cap) :
    (pullMap g z).ht = z.ht := rfl

theorem toBase_comp_pullMap (g : C(B', B)) :
    (toBase ν).comp (pullMap g) = g.comp (toBase (ν.pullback g)) := rfl

theorem pullMap_comp_south (g : C(B', B)) :
    (pullMap g).comp (south (ν.pullback g)) = (south ν).comp g :=
  ContinuousMap.ext fun _ ↦ rfl

instance [T2Space B] : T2Space ν.Cap :=
  inferInstanceAs (T2Space {_z : B × WithLp 2 (V × ℝ) // _})

end Cap

variable {ν}

/-- The rank of `ν ⊕ ℝ`. -/
theorem HasRank.sum_line [FiniteDimensional ℝ V] {r : ℕ} (hr : ν.HasRank r) :
    (ν.sum (trivial B ℝ)).HasRank (r + 1) := by
  have h := hr.sum (hasRank_trivial (X := B) (V := ℝ))
  rwa [finrank_self] at h

/-- Every point of `S(ν ⊕ ℝ)` that is not the point `s = 1` of its fibre is joined to the section
`s = -1`. -/
theorem Cap.joined_south {z : ν.Cap} (hz : z.fst ≠ 0) : Joined (south ν z.pt) z := by
  let v : C(ℝ, V) := ⟨fun t ↦ t • z.fst, by fun_prop⟩
  let p : C(ℝ, ℝ) := ⟨fun t ↦ t * z.ht - (1 - t), by fun_prop⟩
  have hv (t : ℝ) : v t = t • z.fst := rfl
  have hp (t : ℝ) : p t = t * z.ht - (1 - t) := rfl
  have h₁ (t : ℝ) : ν.pr (ContinuousMap.const ℝ z.pt t) (v t) = v t := by
    rw [hv, map_smul, ContinuousMap.const_apply, z.pr_fst]
  have h₂ (t : ℝ) : 0 < p t ^ 2 + ‖v t‖ ^ 2 := by
    rw [hv, hp]
    rcases eq_or_ne t 0 with h | h
    · rw [h]; simp
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (pow_pos (norm_pos_iff.2 (smul_ne_zero h hz)) 2)
  let f : C(ℝ, ν.Cap) := lift (.const ℝ z.pt) v p h₁ h₂
  have hf₀ : f 0 = south ν z.pt := by
    have h : len (v 0) (p 0) = 1 := len_eq_one (by rw [hv, hp]; simp)
    refine Cap.ext (by rw [pt_lift, pt_south, ContinuousMap.const_apply]) ?_ ?_
    · rw [fst_lift, hv, zero_smul, smul_zero, fst_south]
    · rw [ht_lift, h, hp, ht_south]
      ring
  have hf₁ : f 1 = z := by
    have h : len (v 1) (p 1) = 1 := len_eq_one (by
      rw [hv, hp, one_smul, one_mul, sub_self, sub_zero, z.norm_sq])
    refine Cap.ext (by rw [pt_lift, ContinuousMap.const_apply]) ?_ ?_
    · rw [fst_lift, h, hv, inv_one, one_smul, one_smul]
    · rw [ht_lift, h, hp]
      ring
  have h₃ : Joined (f 0) (f 1) := ((JoinedIn.ofLine (f := id) continuous_id.continuousOn rfl rfl
    (Set.subset_univ _)).joined).map f.continuous
  rwa [hf₀, hf₁] at h₃

/-- **The sphere bundle is connected** if the base is connected and the rank of `ν` is positive. -/
theorem HasRank.connectedSpace_cap [ConnectedSpace B] {r : ℕ} (hr : ν.HasRank (r + 1)) :
    ConnectedSpace ν.Cap := by
  have hs : IsConnected (Set.range (Cap.south ν)) :=
    isConnected_range (Cap.south ν).continuous
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  have hC : ∀ z : ν.Cap, z ∈ connectedComponent (Cap.south ν b₀) := by
    have h₀ : ∀ b, connectedComponent (Cap.south ν b) = connectedComponent (Cap.south ν b₀) :=
      fun b ↦ (connectedComponent_eq
        (hs.isPreconnected.subset_connectedComponent ⟨b₀, rfl⟩ ⟨b, rfl⟩)).symm
    have h₁ : ∀ z : ν.Cap, z.fst ≠ 0 → z ∈ connectedComponent (Cap.south ν b₀) := fun z hz ↦ by
      rw [← h₀ z.pt]
      exact pathComponent_subset_component _ (Cap.joined_south hz)
    intro z
    by_cases hz : z.fst = 0
    · have hne : ν.fiber z.pt ≠ ⊥ := fun h ↦ by
        have := hr z.pt
        rw [h, finrank_bot] at this
        omega
      obtain ⟨w, hw, hw0⟩ := (ν.fiber z.pt).ne_bot_iff.1 hne
      have hz1 : z.ht ^ 2 = 1 := by
        have := z.norm_sq
        rwa [hz, norm_zero, zero_pow two_ne_zero, zero_add] at this
      let f : C(ℝ, ν.Cap) := Cap.lift (.const _ z.pt) ⟨fun t ↦ t • w, by fun_prop⟩
        (.const _ z.ht) (fun t ↦ by
          change ν.pr z.pt (t • w) = _; rw [map_smul, ν.mem_fiber.1 hw]; rfl) fun t ↦ by
          change 0 < z.ht ^ 2 + _
          rw [hz1]
          positivity
      have hf : f 0 = z := by
        have h : Cap.len ((0 : ℝ) • w) z.ht = 1 := Cap.len_eq_one (by simp [hz1])
        refine Cap.ext rfl ?_ ?_
        · change _ • ((0 : ℝ) • w) = _
          rw [zero_smul, smul_zero, hz]
        · change (Cap.len ((0 : ℝ) • w) z.ht)⁻¹ * z.ht = _
          rw [h, inv_one, one_mul]
      have h1 : (f 1).fst ≠ 0 := by
        change (Cap.len ((1 : ℝ) • w) z.ht)⁻¹ • ((1 : ℝ) • w) ≠ 0
        refine smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 ?_).ne') (smul_ne_zero one_ne_zero hw0)
        rw [hz1]
        positivity
      rw [← hf, connectedComponent_eq (h₁ _ h1)]
      exact (isPreconnected_range f.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨0, rfl⟩
    · exact h₁ z hz
  exact connectedSpace_iff_connectedComponent.2 ⟨Cap.south ν b₀, Set.eq_univ_of_forall hC⟩

end Cap

end ProjectionBundle

end TopComb
