module

public import TopComb.TransformationGroups.EquivariantJoinMapsGluing
public import TopComb.TransformationGroups.EquivariantJoinMapsNorm

@[expose] public section

/-!
# Joining two fixed points of an action of a finite cyclic group

Let the finite group `G` of order `p` act freely on the spheres `S(n)` through an injective
homomorphism `u : G → S¹`, let `u(g₀) = e^{2πi/p}`, and let `x` and `y` be fixed points of an action
of `G` on `M`.

* `TopComb.JoinedOverDisk.joinedOverSphere_of_coboundary`: if `x` and `y` are joined over `D(n)`,
  and each `o ∈ π_{2n+1}(M, x)` with `(g₀^{p-1} o) ⋯ (g₀ o) o = 1` has the form `(g₀ b) b⁻¹`, then
  `x` and `y` are joined over the sphere `S(n + 1)`. The condition is
  `H^{2n+1}(G; π_{2n+1}(M)) = 0`.
* `TopComb.joinedOverDisk_of_cohomology`, `TopComb.joinedOverSphere_of_cohomology`: the inductive
  construction of equivariant maps. This is the topological part of G. E. Bredon, *Introduction to
  Compact Transformation Groups*, Theorem VI.10.2 (p. 355), for `G = ℤ_p`.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace TopComb

variable {G M : Type} [Group G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
  {x y : M} {n : ℕ}

theorem norm_coe_smul (c : UnitC) (v : EuclideanSpace ℂ (Fin n)) : ‖(c : ℂ) • v‖ = ‖v‖ := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 c.2, one_mul]

/-- The class `(g₀ b) b⁻¹` is represented by a map `h` which is obtained from a representative `β`
of `b` by folding; the folding gives a homotopy `T` from the constant map to `h` whose slices
satisfy the compatibility conditions of an equivariant map. -/
theorem exists_fold (u : G →* UnitC) (hx : ∀ g : G, g • x = x) (g₀ : G)
    (b : HomotopyGroup (Fin (2 * n + 1)) M x) :
    ∃ (l : C(EuclideanSpace ℂ (Fin n) × ℝ, M)) (hl : NullOutside x l)
      (T : C(DiskCylinder n × I, M)),
      (complexRealCoord n).cls l hl = smulHom _ hx g₀ b * b⁻¹ ∧
      (∀ t, SliceCondition u g₀ fun z => T (z, t)) ∧ (∀ z, T (z, 0) = x) ∧
      ∀ z : DiskCylinder n, T (z, 1) = l z := by
  set κ := complexRealCoord n
  obtain ⟨β, hβ, rfl⟩ := κ.exists_cls_eq b
  let ρ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun v => ((u g₀⁻¹ : UnitC) : ℂ) • v
  have hρc : Continuous ρ := by fun_prop
  have hρ : ∀ v, ‖ρ v‖ = ‖v‖ := norm_coe_smul _
  have hβ1 : ∀ v r, 1 ≤ ‖v‖ → β (v, r) = x := fun v r h => hβ _ (le_max_iff.2 (.inl h))
  have hβ2 : ∀ v r, r ≤ -1 → β (v, r) = x := fun v r h =>
    hβ _ (le_max_iff.2 (.inr (le_abs.2 (.inr (by linarith)))))
  have hβ3 : ∀ v r, 1 ≤ r → β (v, r) = x := fun v r h =>
    hβ _ (le_max_iff.2 (.inr (le_abs.2 (.inl h))))
  -- the homotopy, defined for all values of the coordinates
  let k : (EuclideanSpace ℂ (Fin n) × ℝ) × I → M := fun p => if p.1.2 ≤ 0 then
    β (p.1.1, 2 * (p.2 : ℝ) - 1 - 3 * (p.1.2 + 1)) else
    g₀ • β (ρ p.1.1, 2 * (p.2 : ℝ) - 1 - 3 * (1 - p.1.2))
  have hk : Continuous k := by
    refine Continuous.if_le (by fun_prop) ((β.continuous.comp (by fun_prop)).const_smul g₀)
      (by fun_prop) continuous_const fun p hp => ?_
    have := p.2.2.2
    rw [hβ2 _ _ (by rw [hp]; linarith), hβ2 _ _ (by rw [hp]; linarith), hx]
  have hk1 : ∀ v r (t : I), r ≤ 0 → k ((v, r), t) = β (v, 2 * (t : ℝ) - 1 - 3 * (r + 1)) :=
    fun v r t hr => ite_eq_left hr
  have hk2 : ∀ v r (t : I), 0 ≤ r →
      k ((v, r), t) = g₀ • β (ρ v, 2 * (t : ℝ) - 1 - 3 * (1 - r)) := fun v r t hr => by
    rcases hr.eq_or_lt with h0 | h0
    · have := t.2.2
      rw [hk1 v r t h0.ge, hβ2 _ _ (by rw [← h0]; linarith), hβ2 _ _ (by rw [← h0]; linarith), hx]
    · exact ite_eq_right (not_le.2 h0)
  have hkv : ∀ v r t, 1 ≤ ‖v‖ → k ((v, r), t) = x := fun v r t hv => by
    rcases le_total r 0 with hr | hr
    · rw [hk1 v r t hr, hβ1 _ _ hv]
    · rw [hk2 v r t hr, hβ1 _ _ (hv.trans_eq (hρ v).symm), hx]
  let l : C(EuclideanSpace ℂ (Fin n) × ℝ, M) := ⟨fun z => k (z, 1), by fun_prop⟩
  have hl' : ∀ z, l z = k (z, 1) := fun _ => rfl
  have hl : NullOutside x l := fun z hz => by
    rcases le_max_iff.1 hz with h | h
    · exact hkv _ _ _ h
    · rcases le_abs.1 h with h | h
      · refine (hk2 z.1 z.2 1 (by linarith)).trans ?_
        rw [hβ3 _ _ (by rw [Icc.coe_one]; linarith), hx]
      · refine (hk1 z.1 z.2 1 (by linarith)).trans ?_
        rw [hβ3 _ _ (by rw [Icc.coe_one]; linarith)]
  let T : C(DiskCylinder n × I, M) := ⟨fun p => k (p.1.1, p.2), by fun_prop⟩
  have hT : ∀ z t, T (z, t) = k ((z.1.1, z.1.2), t) := fun _ _ => rfl
  refine ⟨l, hl, T, ?_, fun t => ⟨fun g z z' hz hz' => ?_, fun z z' hz hz' h => ?_⟩, fun z => ?_,
    fun z => rfl⟩
  · -- the class
    let l₁ : C(EuclideanSpace ℂ (Fin n) × ℝ, M) := ⟨fun z => β (z.1, -2 - 3 * z.2), by fun_prop⟩
    let l₂ : C(EuclideanSpace ℂ (Fin n) × ℝ, M) :=
      ⟨fun z => g₀ • β (ρ z.1, 3 * z.2 - 2), (β.continuous.comp (by fun_prop)).const_smul g₀⟩
    let βr : C(EuclideanSpace ℂ (Fin n) × ℝ, M) := β.comp ⟨fun z => (z.1, -z.2), by fun_prop⟩
    let gβ : C(EuclideanSpace ℂ (Fin n) × ℝ, M) :=
      ⟨fun z => g₀ • β z, β.continuous.const_smul g₀⟩
    have hβr : NullOutside x βr := fun z hz =>
      hβ _ (hz.trans_eq (congrArg (max ‖z.1‖) (abs_neg z.2).symm))
    have hgβ : NullOutside x gβ := fun z hz => (congrArg (g₀ • ·) (hβ z hz)).trans (hx g₀)
    have key : ∀ (z : EuclideanSpace ℂ (Fin n) × ℝ) (w : EuclideanSpace ℂ (Fin n)) (r : ℝ),
        1 ≤ ‖z‖ → ‖w‖ = ‖z.1‖ → (1 ≤ z.2 → r ≤ -1) → (z.2 ≤ -1 → 1 ≤ r) → β (w, r) = x :=
      fun z w r hz hw h1 h2 => by
        rcases le_max_iff.1 hz with h | h
        · exact hβ1 _ _ (h.trans_eq hw.symm)
        · rcases le_abs.1 h with h | h
          · exact hβ2 _ _ (h1 h)
          · exact hβ3 _ _ (h2 (by linarith))
    have key' : ∀ (z : EuclideanSpace ℂ (Fin n) × ℝ) (w : EuclideanSpace ℂ (Fin n)) (r : ℝ),
        1 ≤ ‖z‖ → ‖w‖ = ‖z.1‖ → (1 ≤ z.2 → 1 ≤ r) → (z.2 ≤ -1 → r ≤ -1) → β (w, r) = x :=
      fun z w r hz hw h1 h2 => by
        rcases le_max_iff.1 hz with h | h
        · exact hβ1 _ _ (h.trans_eq hw.symm)
        · rcases le_abs.1 h with h | h
          · exact hβ3 _ _ (h1 h)
          · exact hβ2 _ _ (h2 (by linarith))
    have h₁ : NullOutside x l₁ := fun z hz =>
      key z z.1 _ hz rfl (fun h => by linarith) fun h => by linarith
    have h₂ : NullOutside x l₂ := fun z hz =>
      (congrArg (g₀ • ·) (key' z (ρ z.1) _ hz (hρ _) (fun h => by linarith)
        fun h => by linarith)).trans (hx g₀)
    have e1 : κ.cls l₁ h₁ = (κ.cls β hβ)⁻¹ := by
      have h3 : NullHomotopic x βr l₁ := by
        refine nullHomotopic_comp β
          ⟨fun p => (p.2.1, -p.2.2 - (p.1 : ℝ) * (2 + 2 * p.2.2)), by fun_prop⟩
          (fun t z hz => key z z.1 _ hz rfl (fun h => ?_) fun h => ?_) (fun z => ?_) fun z => ?_
        · nlinarith [t.2.1]
        · nlinarith [t.2.1]
        · change β (z.1, -z.2) = β (z.1, -z.2 - ((0 : I) : ℝ) * (2 + 2 * z.2))
          rw [Icc.coe_zero, zero_mul, sub_zero]
        · change β (z.1, -2 - 3 * z.2) = β (z.1, -z.2 - ((1 : I) : ℝ) * (2 + 2 * z.2))
          rw [Icc.coe_one]
          congr 2
          ring
      rw [← κ.cls_eq_of_nullHomotopic hβr h₁ h3]
      refine κ.cls_reflect hβ hβr 0 fun w => ?_
      rw [complexRealCoord_symm_update]
      rfl
    have e2 : κ.cls l₂ h₂ = smulHom _ hx g₀ (κ.cls β hβ) := by
      have h3 : NullHomotopic x gβ l₂ := by
        let gβρ : C(EuclideanSpace ℂ (Fin n) × ℝ, M) := gβ.comp ⟨fun z => (ρ z.1, z.2), by fun_prop⟩
        refine (hgβ.nullHomotopic_rotate_fst (l' := gβρ) (u g₀⁻¹) fun _ _ => rfl).trans ?_
        refine nullHomotopic_comp gβ
          ⟨fun p => (ρ p.2.1, p.2.2 + (p.1 : ℝ) * (2 * p.2.2 - 2)), by fun_prop⟩
          (fun t z hz => (congrArg (g₀ • ·) (key' z (ρ z.1) _ hz (hρ _) (fun h => ?_)
            fun h => ?_)).trans (hx g₀)) (fun z => ?_) fun z => ?_
        · nlinarith [t.2.1]
        · nlinarith [t.2.1]
        · change gβ (ρ z.1, z.2) = gβ (ρ z.1, z.2 + ((0 : I) : ℝ) * (2 * z.2 - 2))
          rw [Icc.coe_zero, zero_mul, add_zero]
        · change gβ (ρ z.1, 3 * z.2 - 2) = gβ (ρ z.1, z.2 + ((1 : I) : ℝ) * (2 * z.2 - 2))
          rw [Icc.coe_one]
          congr 2
          ring
      rw [← κ.cls_eq_of_nullHomotopic hgβ h₂ h3]
      exact κ.mapHom_cls ⟨fun z => g₀ • z, continuous_const_smul g₀⟩ (hx g₀) hβ hgβ fun _ => rfl
    rw [← e1, ← e2]
    refine κ.cls_union hl h₁ h₂ 0 (c := 0) (by norm_num) (by norm_num) (fun z hz => ?_)
      (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
    · refine (hk1 z.1 z.2 1 hz).trans ?_
      change _ = β (z.1, -2 - 3 * z.2)
      rw [Icc.coe_one]
      congr 2
      ring
    · refine (hk2 z.1 z.2 1 hz).trans ?_
      change _ = g₀ • β (ρ z.1, 3 * z.2 - 2)
      rw [Icc.coe_one]
      congr 3
      ring
    · replace hz : 0 ≤ z.2 := hz
      exact hβ2 _ _ (by linarith)
    · replace hz : z.2 ≤ 0 := hz
      exact (congrArg (g₀ • ·) (hβ2 _ _ (by linarith))).trans (hx g₀)
  · rw [hT, hT, hkv _ _ _ hz.ge, hkv _ _ _ ?_, hx]
    rw [hz', norm_coe_smul]
    exact hz.ge
  · rw [hT, hT, hk2 _ _ _ (by rw [hz]; norm_num), hk1 _ _ _ (by rw [hz']; norm_num), h, hz, hz']
    refine congrArg (fun r => g₀ • β (ρ z.1.1, r)) ?_
    ring
  · rw [hT]
    rcases le_total z.1.2 0 with h | h
    · rw [hk1 _ _ _ h, hβ2]
      rw [Icc.coe_zero]
      linarith [(abs_le.1 (abs_cylinderSnd_le z)).1]
    · rw [hk2 _ _ _ h, hβ2, hx]
      rw [Icc.coe_zero]
      linarith [(abs_le.1 (abs_cylinderSnd_le z)).2]

omit [TopologicalSpace M] [ContinuousConstSMul G M] in
/-- The compatibility conditions hold for a map which is constant on the boundary. -/
theorem sliceCondition_of_null {u : G →* UnitC} (hx : ∀ g : G, g • x = x) (g₀ : G)
    (q : DiskCylinder n → M) (hq : ∀ z : DiskCylinder n, 1 ≤ ‖z.1.1‖ ∨ 1 ≤ |z.1.2| → q z = x) :
    SliceCondition u g₀ q := by
  refine ⟨fun g z z' hz hz' => ?_, fun z z' hz hz' _ => ?_⟩
  · rw [hq z (.inl hz.ge), hq z' (.inl ?_), hx]
    rw [hz', norm_coe_smul]
    exact hz.ge
  · rw [hq z (.inr ?_), hq z' (.inr ?_), hx]
    · rw [hz']; norm_num
    · rw [hz]; norm_num

/-- The compatibility conditions hold for a map which connects a map, equivariant on the sides, and
its transform by `g₀`. -/
theorem Connects.sliceCondition {u : G →* UnitC} {g₀ : G} {Φ : C(CDisk n × I, M)}
    {H : C(DiskCylinder n × I, M)} (hH : Connects y (gTwist u 1 Φ) (gTwist u g₀ Φ) H)
    (hΦ : ∀ (g : G) (v : CDisk n) t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 →
      Φ (u g • v, t) = g • Φ (v, t)) (s : I) : SliceCondition u g₀ fun z => H (z, s) := by
  refine ⟨fun g z z' hz hz' => ?_, fun z z' hz hz' h2 => ?_⟩
  · have hz2 : ‖z'.1.1‖ = 1 := by rw [hz', norm_coe_smul, hz]
    have h3 : cylinderFst n z' = u g • cylinderFst n z := Subtype.ext hz'
    change H (z', s) = g • H (z, s)
    rw [hH.side z' s hz2, hH.side z s hz, gTwist_one, h3]
    exact hΦ g (cylinderFst n z) s hz
  · have h3 : cylinderFst n z' = u g₀⁻¹ • cylinderFst n z := Subtype.ext h2
    change H (z, s) = g₀ • H (z', s)
    rw [hH.right z s hz, hH.left z' s hz', gTwist_one, gTwist_apply, h3]

/-- **Extension over a free orbit of odd dimensional cells** (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.10.2 (p. 355), one step of the proof for `G = ℤ_p`). -/
theorem JoinedOverDisk.joinedOverSphere_of_coboundary [Finite G] {u : G →* UnitC}
    (hu : Function.Injective u) {g₀ : G} (hg₀ : u g₀ = arcPoint (Nat.card G) 1)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
    (h : JoinedOverDisk u (fun g z => g • z) n x y)
    (hM : ∀ o : HomotopyGroup (Fin (2 * n + 1)) M x,
      cyclicProd (smulMonoidHom _ hx g₀) o (Nat.card G) = 1 → ∃ b, o = smulHom _ hx g₀ b * b⁻¹) :
    JoinedOverSphere u (fun g z => g • z) (n + 1) x y := by
  obtain ⟨Φ, hΦ', h0, h1⟩ := h
  have hΦ : ∀ (g : G) (v : CDisk n) t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 →
      Φ (u g • v, t) = g • Φ (v, t) := fun g v t hv => by
    obtain ⟨w, rfl⟩ := exists_sphereToDisk hv
    exact hΦ' g w t
  have hS := sameSides_gTwist hx hy h0 h1 hΦ
  obtain ⟨H, hH⟩ := exists_connects (hS 1 g₀)
  set κ := complexRealCoord n
  -- the difference class is a cocycle
  have ho : cyclicProd (smulMonoidHom _ hx g₀) (κ.cls _ (hH.nullOutside (hS 1 g₀)))
      (Nat.card G) = 1 := by
    obtain ⟨H', hH'⟩ := exists_connects (hS 1 1)
    have h2 : ∀ (g : G) (_ : g = 1) (hH' : Connects y (gTwist u 1 Φ) (gTwist u g Φ) H'),
        κ.cls _ (hH'.nullOutside (hS 1 g)) = 1 := by
      rintro g rfl hH'
      exact mul_eq_left.1 (hH'.cls_mul hH' hH' (hS _ _) (hS _ _) (hS _ _)).symm
    have h3 : Connects y (gTwist u 1 Φ) (gTwist u (g₀ ^ Nat.card G) Φ) H' := by
      rwa [pow_card_eq_one']
    rw [← hH.cls_eq_cyclicProd hx hy h0 h1 hΦ g₀ (Nat.card G) H' h3]
    exact h2 _ pow_card_eq_one' h3
  obtain ⟨b, hb⟩ := hM _ ho
  obtain ⟨l, hl, T, hlb, hT, hT0, hT1⟩ := exists_fold (n := n) u hx g₀ b
  obtain ⟨K, hK0, hK1, hK⟩ := (κ.cls_eq_iff hl (hH.nullOutside (hS 1 g₀))).1 (hlb.trans hb.symm)
  let K' : C(DiskCylinder n × I, M) := K.comp ⟨fun p => (p.2, p.1.1), by fun_prop⟩
  have hK' : ∀ z t, K' (z, t) = K (t, z.1) := fun _ _ => rfl
  obtain ⟨Θ, hΘ0, hΘ1, hΘ⟩ := exists_concat_slices K' H fun z => by rw [hK', hK1, bottomMap_coe]
  obtain ⟨Ψ, hΨ0, hΨ1, hΨ⟩ := exists_concat_slices T Θ fun z => by rw [hΘ0, hK', hK0, hT1]
  refine joinedOverSphere_of_sliceCondition hu hg₀ hx hy Ψ (fun t => ?_)
    (fun z => (hΨ0 z).trans (hT0 z)) fun z => (hΨ1 z).trans ((hΘ1 z).trans (hH.one z))
  obtain ⟨s, h2 | h2⟩ := hΨ t
  · simp only [h2]
    exact hT s
  · simp only [h2]
    obtain ⟨r, h3 | h3⟩ := hΘ s
    · simp only [h3]
      exact sliceCondition_of_null hx g₀ (fun z => K' (z, r)) fun z hz => hK r _ (le_max_iff.2 hz)
    · simp only [h3]
      exact hH.sliceCondition hΦ r

end TopComb
