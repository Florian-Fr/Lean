module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CellExtension
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CircleMaps
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.GMapExtension
public import TopComb.GCW.FreeExtension
public import TopComb.GCW.Whitehead

/-!
# Finite groups acting on homotopy circles

Let a finite group `W` act on a homotopy circle `V`. There is a homotopy equivalence `θ : V → S¹`
which is equivariant for a linear action of `W` on `S¹`: a map `λ : V → S¹` of degree one satisfies
`λ(wv) = λ(v)^{±1} exp(r_w(v))`, and the correction by the mean value of the `± r_w` makes the last
factor constant. Together with the lifting property of homotopy equivalences this replaces, for
`n(H) = 1`, the obstruction theory in the proof of T. tom Dieck, *Transformation Groups*,
II(4.11)(ii).

* `TopComb.CircleMaps.exists_equivariant_log`: the map `θ`;
* `TopComb.CircleMaps.exists_equivariant_lift`: equivariant lifts through `θ`;
* `TopComb.CircleMaps.exists_equivariant_degree`: the change of degrees by multiples of `|W|`.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti
open ContinuousMap (HomotopyEquiv)
open scoped unitInterval

namespace TopComb.CircleMaps

open HomotopySphere ConeCohomology

/-- The exponential of a sum is the product of the exponentials. -/
theorem circle_exp_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    Circle.exp (∑ i ∈ s, r i) = ∏ i ∈ s, Circle.exp (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ih]

variable {W : Type} [Group W] {V : Type} [TopologicalSpace V] [MulAction W V]
  [ContinuousConstSMul W V]

omit [Group W] [MulAction W V] [ContinuousConstSMul W V] in
/-- Homotopy circles are path connected. -/
theorem pathConnectedSpace (h : HasIndex V 2) : PathConnectedSpace V := by
  have h0 : Nonempty V := ⟨h.some.invFun (hasIndex_circle.some.toFun 1)⟩
  obtain ⟨v⟩ := id h0
  have := HasIndex.subsingleton_homotopyGroup (n := 1) h Nat.zero_lt_one v
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨h0.map .mk, (HomotopyGroup.pi0EquivZerothHomotopy (x := v)).symm.injective.subsingleton⟩

/-- A map of degree zero of the form `exp ∘ φ`. -/
theorem coneDegree_exp (b : ConeOrientation V 2) (a : ConeOrientation Circle 2) (φ : C(V, ℝ)) :
    coneDegree b a ⟨fun v => Circle.exp (φ v), by fun_prop⟩ = 0 := by
  rw [← coneDegree_const b a 1]
  refine coneDegree_homotopic _ _ ⟨?_⟩
  exact
    { toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * φ p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun v => by simp
      map_one_left := fun v => by simp }

omit [Group W] [MulAction W V] [ContinuousConstSMul W V] in
/-- Maps of degree one from a homotopy circle to the circle are homotopy equivalences. -/
theorem exists_homotopyEquiv_of_coneDegree_eq_one (hV : HasIndex V 2) (b : ConeOrientation V 2)
    (a : ConeOrientation Circle 2) (θ : C(V, Circle)) (h : coneDegree b a θ = 1) :
    ∃ e : HomotopyEquiv V Circle, e.toFun = θ := by
  let e₀ : HomotopyEquiv V Circle := hV.some.trans hasIndex_circle.some.symm
  obtain ⟨e, he⟩ : ∃ e : HomotopyEquiv V Circle, coneDegree b a e.toFun = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_coneDegree b a e₀) with h | h
    · exact ⟨_, h⟩
    · refine ⟨e₀.trans (Homeomorph.inv Circle).toHomotopyEquiv, ?_⟩
      have h1 : (e₀.trans (Homeomorph.inv Circle).toHomotopyEquiv).toFun = e₀.toFun ^ (-1 : ℤ) :=
        ContinuousMap.ext fun v => (zpow_neg_one (e₀.toFun v)).symm
      rw [h1, coneDegree_zpow b a hV, h]
      rfl
  obtain ⟨r, hr⟩ := exists_exp_eq b a hV (θ * e.toFun ^ (-1 : ℤ)) (by
    rw [coneDegree_mul b a hV, coneDegree_zpow b a hV, h, he]
    rfl)
  have hθ : e.toFun.Homotopic θ := ⟨
    { toFun := fun p => Circle.exp ((p.1 : ℝ) * r p.2) * e.toFun p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun v => by simp
      map_one_left := fun v => by
        rw [Set.Icc.coe_one, one_mul, hr]
        change θ v * (e.toFun v) ^ (-1 : ℤ) * e.toFun v = θ v
        rw [zpow_neg_one, inv_mul_cancel_right] }⟩
  exact ⟨⟨θ, e.invFun, ((ContinuousMap.Homotopic.refl e.invFun).comp hθ.symm).trans e.left_inv,
    (hθ.symm.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv⟩, rfl⟩

/-- **Actions on homotopy circles are linear up to homotopy.** If a finite group `W` acts on a
homotopy circle `V` with orientation behaviour `s`, there is a map `θ : V → S¹` of degree one with
`θ(wv) = α(w) θ(v)^{s(w)}` for constants `α(w)`. -/
theorem exists_equivariant_log [Finite W] (hV : HasIndex V 2) (b : ConeOrientation V 2)
    (a : ConeOrientation Circle 2) (s : W →* ℤˣ)
    (hs : ∀ w, coneDegree b b ⟨(w • ·), continuous_const_smul w⟩ = s w) :
    ∃ (θ : C(V, Circle)) (α : W → Circle), coneDegree b a θ = 1 ∧
      ∀ w v, θ (w • v) = α w * θ v ^ (s w : ℤ) := by
  classical
  let := Fintype.ofFinite W
  let e : HomotopyEquiv V Circle := hV.some.trans hasIndex_circle.some.symm
  have : PreconnectedSpace V := by
    have := pathConnectedSpace hV
    infer_instance
  obtain ⟨v₀⟩ : Nonempty V := ⟨e.invFun 1⟩
  -- a map of degree one
  obtain ⟨l, hl⟩ : ∃ l : C(V, Circle), coneDegree b a l = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_coneDegree b a e) with h | h
    · exact ⟨_, h⟩
    · exact ⟨e.toFun ^ (-1 : ℤ), by rw [coneDegree_zpow b a hV, h]; rfl⟩
  -- the logarithms of the deviation from equivariance
  have hr (w : W) : ∃ r : C(V, ℝ), ∀ v, l (w • v) = l v ^ (s w : ℤ) * Circle.exp (r v) := by
    let u : C(V, Circle) := l.comp ⟨(w • ·), continuous_const_smul w⟩ * l ^ (-(s w : ℤ))
    obtain ⟨r, hr⟩ := exists_exp_eq b a hV u (by
      rw [coneDegree_mul b a hV, coneDegree_zpow b a hV, coneDegree_comp b b a, hs, hl]
      ring)
    refine ⟨r, fun v => ?_⟩
    rw [hr]
    change _ = _ * (l (w • v) * l v ^ (-(s w : ℤ)))
    rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  choose r hr using hr
  have hsq (w : W) : ((s w : ℤ) : ℝ) * ((s w : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (s w) with h | h <;> simp [h]
  -- the cocycle relation, up to constants
  have hc (u w : W) (v : V) : r (u * w) v - ((s u : ℤ) : ℝ) * r w v - r u (w • v) =
      r (u * w) v₀ - ((s u : ℤ) : ℝ) * r w v₀ - r u (w • v₀) := by
    refine eq_of_exp_eq_one (r := fun v => r (u * w) v - ((s u : ℤ) : ℝ) * r w v - r u (w • v))
      (by fun_prop) (fun v => ?_) v v₀
    have h1 := hr (u * w) v
    rw [mul_smul, hr u, hr w, mul_zpow, ← zpow_mul, mul_assoc, map_mul, Units.val_mul,
      mul_comm (s u : ℤ)] at h1
    have h2 := mul_left_cancel h1
    rw [Circle.exp_sub, Circle.exp_sub, ← h2, ← Circle.exp_zsmul, zsmul_eq_mul]
    simp
  let n : ℝ := Fintype.card W
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let φ : C(V, ℝ) := ⟨fun v => n⁻¹ * ∑ u, ((s u : ℤ) : ℝ) * r u v, by fun_prop⟩
  have hφ (w : W) (v : V) : φ (w • v) + r w v - ((s w : ℤ) : ℝ) * φ v =
      φ (w • v₀) + r w v₀ - ((s w : ℤ) : ℝ) * φ v₀ := by
    have key (v : V) : n * (φ (w • v) + r w v - ((s w : ℤ) : ℝ) * φ v) =
        - ∑ u, ((s u : ℤ) : ℝ) * (r (u * w) v - ((s u : ℤ) : ℝ) * r w v - r u (w • v)) := by
      have h1 : ∑ u, ((s (u * w) : ℤ) : ℝ) * r (u * w) v = ∑ u, ((s u : ℤ) : ℝ) * r u v :=
        Fintype.sum_equiv (Equiv.mulRight w) _ _ fun _ => rfl
      have h2 (u : W) : ((s u : ℤ) : ℝ) * (r (u * w) v - ((s u : ℤ) : ℝ) * r w v - r u (w • v)) =
          ((s w : ℤ) : ℝ) * (((s (u * w) : ℤ) : ℝ) * r (u * w) v) - r w v -
            ((s u : ℤ) : ℝ) * r u (w • v) := by
        rw [map_mul, Units.val_mul, Int.cast_mul]
        linear_combination ((s u : ℤ) : ℝ) * r (u * w) v * (-(hsq w)) - r w v * hsq u
      rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (n⁻¹ * _ + _ - _ * (n⁻¹ * _)) = _
      change _ = -(_ - n * _ - _)
      field_simp
      ring
    refine mul_left_cancel₀ hn ?_
    rw [key, key, Finset.sum_congr rfl fun u _ => by rw [hc u w v]]
  let E : C(V, Circle) := ⟨fun v => Circle.exp (φ v), by fun_prop⟩
  refine ⟨l * E, fun w => Circle.exp (φ (w • v₀) + r w v₀ - ((s w : ℤ) : ℝ) * φ v₀), ?_, ?_⟩
  · rw [coneDegree_mul b a hV, hl, coneDegree_exp, add_zero]
  · intro w v
    change _ = Circle.exp (φ (w • v₀) + r w v₀ - ((s w : ℤ) : ℝ) * φ v₀) * _
    rw [← hφ w v]
    change l (w • v) * Circle.exp (φ (w • v)) = _ * (l v * Circle.exp (φ v)) ^ (s w : ℤ)
    rw [hr, mul_zpow, Circle.exp_sub, Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul]
    rw [mul_comm (l v ^ (s w : ℤ)) (Circle.exp (φ v) ^ (s w : ℤ)), ← mul_assoc, div_mul_cancel]
    rw [mul_assoc, mul_comm, mul_comm (Circle.exp (r w v))]

omit [ContinuousConstSMul W V] in
/-- **Equivariant lifts.** Let `(U, B)` be a relative `W`-complex with free cells and `θ : V → S¹`
a homotopy equivalence with `θ(wv) = α(w) θ(v)^{s(w)}`. A map `g : U → S¹` with the same property
and an equivariant map `f : B → V` with `θ f = g` on `B` have an equivariant extension
`L : U → V` of `f` with `θ L ≃ g`. -/
theorem exists_equivariant_lift [TopologicalSpace W] [DiscreteTopology W]
    [ContinuousSMul W V] {U : Type} [TopologicalSpace U] [MulAction W U] [ContinuousSMul W U]
    {B : Set U} (Q : RelGCWComplex.{0, 0} W (univ : Set U) B)
    (hfree : ∀ x ∉ B, MulAction.stabilizer W x = ⊥) [hV : Nonempty V] (s : W →* ℤˣ)
    (α : W → Circle) (θ : C(V, Circle)) (e : HomotopyEquiv V Circle) (he : e.toFun = θ)
    (hθ : ∀ w v, θ (w • v) = α w * θ v ^ (s w : ℤ)) (g : C(U, Circle))
    (hg : ∀ w u, g (w • u) = α w * g u ^ (s w : ℤ)) (f : C(U, V))
    (hf : ∀ (w : W), ∀ u ∈ B, f (w • u) = w • f u) (hfg : ∀ u ∈ B, θ (f u) = g u) :
    ∃ L : C(U, V), (∀ (w : W) u, L (w • u) = w • L u) ∧ (∀ u ∈ B, L u = f u) ∧
      g.Homotopic (θ.comp L) := by
  obtain ⟨v₀⟩ := hV
  -- the linear action on the circle
  have h1 : α 1 = 1 := by
    have h := hθ 1 v₀
    rw [one_smul, map_one, Units.val_one, zpow_one] at h
    exact mul_eq_right.mp h.symm
  have h2 (u w : W) : α (u * w) = α u * α w ^ (s u : ℤ) := by
    have h := hθ (u * w) v₀
    rw [mul_smul, hθ, hθ, map_mul, Units.val_mul, mul_zpow, ← zpow_mul, ← mul_assoc,
      mul_comm (s u : ℤ)] at h
    exact (mul_right_cancel h).symm
  let act : MulAction W Circle :=
    { smul := fun w z => α w * z ^ (s w : ℤ)
      one_smul := fun z => by
        change α 1 * z ^ ((s 1 : ℤˣ) : ℤ) = z
        rw [h1, map_one, Units.val_one, zpow_one, one_mul]
      mul_smul := fun u w z => by
        change α (u * w) * z ^ (s (u * w) : ℤ) = α u * (α w * z ^ (s w : ℤ)) ^ (s u : ℤ)
        rw [h2, map_mul, Units.val_mul, mul_zpow, ← zpow_mul, mul_assoc, mul_comm (s u : ℤ)] }
  have hcont : ContinuousSMul W Circle := by
    refine ⟨continuous_prod_of_discrete_left.mpr fun w => ?_⟩
    change Continuous fun z : Circle => α w * z ^ (s w : ℤ)
    fun_prop
  have hdl (K : Subgroup W) (hK : K = ⊥) (n : ℕ) :
      HasDiskLifting (fixedRestrict θ hθ univ K) n := by
    subst hK
    have h3 : (univ ∩ MulAction.fixedPoints (⊥ : Subgroup W) V) = univ :=
      eq_univ_of_forall fun v => ⟨mem_univ _, fun w => by rw [Subsingleton.elim w 1, one_smul]⟩
    have h4 : MulAction.fixedPoints (⊥ : Subgroup W) Circle = univ :=
      eq_univ_of_forall fun v w => by rw [Subsingleton.elim w 1, one_smul]
    let e₁ : ↥(univ ∩ MulAction.fixedPoints (⊥ : Subgroup W) V) ≃ₜ V :=
      (Homeomorph.setCongr h3).trans (Homeomorph.Set.univ V)
    let e₂ : Circle ≃ₜ ↥(MulAction.fixedPoints (⊥ : Subgroup W) Circle) :=
      (Homeomorph.Set.univ Circle).symm.trans (Homeomorph.setCongr h4.symm)
    have h5 : HasDiskLifting θ n :=
      he ▸ (e.isWeakHomotopyEquivalence.isNConnected n).hasDiskLifting le_rfl
    exact h5.homeomorph_comp e₁ e₂
  obtain ⟨H, L, hH, -, hHg, hL, hLW, hLf, -, hLH⟩ := Q.exists_extend_lift θ hθ
    (S := fun _ => univ) (fun _ _ _ => le_rfl) (fun _ _ _ _ => mem_univ _)
    (fun n j => hdl _ (by
      rw [← Q.stabilizer_charMap_center]
      exact hfree _ fun h => (Q.charMap_center_mem n j).2 (Q.base_subset_skeletonLT _ h)) n)
    (fun p => g p.2) (by fun_prop) (fun w t x _ => hg w x) f f.continuous.continuousOn hf
    (fun _ _ => mem_univ _) hfg
  refine ⟨⟨L, continuousOn_univ.mp hL⟩, fun w u => hLW w u (mem_univ _), hLf, ⟨?_⟩⟩
  exact
    { toFun := H
      continuous_toFun := continuousOn_univ.mp (univ_prod_univ ▸ hH)
      map_zero_left := fun u => hHg _ (.inl ⟨rfl, mem_univ _⟩)
      map_one_left := fun u => (hLH u (mem_univ _)).symm }

/-- **Change of degrees.** Let `W` act on homotopy circles `U` and `V` with the same orientation
behaviour, and let `(U, B)` be a relative `W`-complex with free cells. If there is a map
`l : U → S¹` of degree one with `l = 1` on `B`, then for every equivariant map `f : U → V` and
every integer `k` there is an equivariant map `L` with `d(L) = d(f) + k |W|` and `L = f` on `B`. -/
theorem exists_equivariant_degree [Finite W] [TopologicalSpace W] [DiscreteTopology W]
    [ContinuousSMul W V] {U : Type} [TopologicalSpace U] [MulAction W U] [ContinuousSMul W U]
    {B : Set U} (Q : RelGCWComplex.{0, 0} W (univ : Set U) B)
    (hfree : ∀ x ∉ B, MulAction.stabilizer W x = ⊥) (hB : ∀ (w : W), ∀ x ∈ B, w • x ∈ B)
    (hU : HasIndex U 2) (hV : HasIndex V 2) (c : ConeOrientation U 2) (b : ConeOrientation V 2)
    (a : ConeOrientation Circle 2) (s : W →* ℤˣ)
    (hsU : ∀ w, coneDegree c c ⟨(w • ·), continuous_const_smul w⟩ = s w)
    (hsV : ∀ w, coneDegree b b ⟨(w • ·), continuous_const_smul w⟩ = s w)
    (l : C(U, Circle)) (hl : coneDegree c a l = 1) (hlB : ∀ x ∈ B, l x = 1)
    (f : C(U, V)) (hf : ∀ (w : W) u, f (w • u) = w • f u) (k : ℤ) :
    ∃ L : C(U, V), (∀ (w : W) u, L (w • u) = w • L u) ∧ (∀ u ∈ B, L u = f u) ∧
      coneDegree c b L = coneDegree c b f + k * Nat.card W := by
  classical
  let := Fintype.ofFinite W
  have : Nonempty V := ⟨hV.some.invFun (hasIndex_circle.some.toFun 1)⟩
  obtain ⟨θ, α, hθ1, hθ⟩ := exists_equivariant_log hV b a s hsV
  obtain ⟨e, he⟩ : ∃ e : HomotopyEquiv V Circle, e.toFun = θ :=
    exists_homotopyEquiv_of_coneDegree_eq_one hV b a θ hθ1
  let p (w : W) : C(U, Circle) :=
    (l.comp ⟨(w⁻¹ • ·), continuous_const_smul w⁻¹⟩) ^ ((s w : ℤ) * k)
  let g : C(U, Circle) := θ.comp f * ∏ w, p w
  have hgdef (u : U) : g u = θ (f u) * ∏ w, l (w⁻¹ • u) ^ ((s w : ℤ) * k) := by
    change θ (f u) * (∏ w, p w) u = _
    rw [ContinuousMap.prod_apply]
    rfl
  have hg (w : W) (u : U) : g (w • u) = α w * g u ^ (s w : ℤ) := by
    rw [hgdef, hgdef, hf, hθ, mul_zpow, mul_assoc, ← Finset.prod_zpow]
    congr 2
    refine (Fintype.prod_equiv (Equiv.mulLeft w) _ _ fun x => ?_).symm
    change _ = l ((w * x)⁻¹ • w • u) ^ ((s (w * x) : ℤ) * k)
    rw [mul_inv_rev, mul_smul, inv_smul_smul, ← zpow_mul, map_mul, Units.val_mul]
    congr 1
    ring
  have hgB (u : U) (hu : u ∈ B) : θ (f u) = g u := by
    rw [hgdef, Finset.prod_eq_one fun w _ => by rw [hlB _ (hB _ _ hu), one_zpow], mul_one]
  obtain ⟨L, h1, h2, h3⟩ := exists_equivariant_lift Q hfree s α θ e he hθ g hg f
    (fun w u _ => hf w u) hgB
  refine ⟨L, h1, h2, ?_⟩
  have h4 := coneDegree_homotopic c a h3
  rw [coneDegree_comp c b a, hθ1, one_mul, coneDegree_mul c a hU, coneDegree_comp c b a, hθ1,
    one_mul, coneDegree_prod c a hU] at h4
  rw [← h4, Finset.sum_congr rfl fun w _ => show coneDegree c a (p w) = k by
    rw [coneDegree_zpow c a hU, coneDegree_comp c c a, hsU, hl, one_mul, map_inv,
      Int.units_inv_eq_self, mul_right_comm]
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

end TopComb.CircleMaps
