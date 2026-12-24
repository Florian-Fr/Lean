module

public import TopComb.GCW.HopfTheorem.Classification
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Degrees on conjugate fixed point sets

Let `f : X → Y` be a `G`-map. Translation by `g` is a homeomorphism `X^H ≅ X^{gHg⁻¹}`, and likewise
for `Y`, compatible with `f^H` and `f^{gHg⁻¹}`. So the generators of `Hⁿ(X^H; ℤ)` and
`Hⁿ(Y^H; ℤ)` can be transported to the conjugate groups, and the degrees `d(f^K)` then depend only
on the conjugacy class of `K` (T. tom Dieck, *Transformation Groups*, p. 126).

* `TopComb.conjHomeomorph`: the homeomorphism `X^H ≅ X^{gHg⁻¹}`.
* `TopComb.mapDegree_congr`: transport of orientations does not change degrees.
* `TopComb.conj_mem_hopfSupport`: `φ(G, X, Y)` is closed under conjugation, if `n(K)` depends only
  on the conjugacy class.
* `TopComb.HopfOrientation.exists_invariant`: orientations such that `d(f^K) = d(f^L)` for all
  conjugate groups `K` and `L` and all `G`-maps `f`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

section Transport

variable {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U']
  [TopologicalSpace V'] {n : ℕ}

/-- Transporting the orientations along homeomorphisms does not change the degree. -/
theorem mapDegree_congr (oU : CohomologyOrientation U n) (oV : CohomologyOrientation V n)
    (hU : U ≃ₜ U') (hV : V ≃ₜ V') (f : C(U, V)) (f' : C(U', V'))
    (h : ∀ u, f' (hU u) = hV (f u)) :
    mapDegree (oU.congr hU) (oV.congr hV) f' = mapDegree oU oV f := by
  have h1 : integralPullback (hV : C(V, V')) n (oV.congr hV).generator = oV.generator :=
    oV.injective (((oV.congr hV).apply_symm_apply 1).trans (oV.apply_symm_apply 1).symm)
  have h2 : f'.comp (hU : C(U, U')) = (hV : C(V, V')).comp f := ContinuousMap.ext h
  change oU (integralPullback (hU : C(U, U')) n (integralPullback f' n _)) = _
  rw [← integralPullback_comp, h2, integralPullback_comp, h1]
  rfl

end Transport

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]

theorem smul_mem_fixedPoints_conj (g : G) {H : Subgroup G} {x : X}
    (hx : x ∈ MulAction.fixedPoints H X) :
    g • x ∈ MulAction.fixedPoints (mapConjSubgroup g H) X := by
  rintro ⟨_, h, hh, rfl⟩
  change (g * h * g⁻¹) • g • x = g • x
  rw [mul_smul, mul_smul, inv_smul_smul]
  exact congrArg _ (hx ⟨h, hh⟩)

theorem inv_smul_mem_fixedPoints (g : G) {H : Subgroup G} {x : X}
    (hx : x ∈ MulAction.fixedPoints (mapConjSubgroup g H) X) :
    g⁻¹ • x ∈ MulAction.fixedPoints H X := by
  have h := smul_mem_fixedPoints_conj g⁻¹ hx
  rwa [mapConjSubgroup_inv_mapConjSubgroup] at h

variable [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul G X]
  [ContinuousConstSMul G Y]

variable (X) in
/-- Translation by `g` as a homeomorphism `X^H ≅ X^{gHg⁻¹}`. -/
def conjHomeomorph (g : G) (H : Subgroup G) :
    MulAction.fixedPoints H X ≃ₜ MulAction.fixedPoints (mapConjSubgroup g H) X where
  toFun x := ⟨g • (x : X), smul_mem_fixedPoints_conj g x.2⟩
  invFun x := ⟨g⁻¹ • (x : X), inv_smul_mem_fixedPoints g x.2⟩
  left_inv x := Subtype.ext (inv_smul_smul g (x : X))
  right_inv x := Subtype.ext (smul_inv_smul g (x : X))
  continuous_toFun := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- If `n(K)` depends only on the conjugacy class of `K`, the set `φ(G, X, Y)` is closed under
conjugation. -/
theorem conj_mem_hopfSupport {n : Subgroup G → ℕ} (hn : ∀ g H, n (mapConjSubgroup g H) = n H)
    (g : G) {H : Subgroup G} (hH : H ∈ hopfSupport X Y n) :
    mapConjSubgroup g H ∈ hopfSupport X Y n := by
  obtain ⟨⟨x, rfl⟩, y, hy⟩ := hH
  refine ⟨⟨g • x, MulAction.stabilizer_smul_eq_stabilizer_map_conj g x⟩,
    conjHomeomorph Y g _ y, ?_⟩
  rw [hn]
  exact (HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin (n (MulAction.stabilizer G x)))
    (conjHomeomorph Y g (MulAction.stabilizer G x)).toHomotopyEquiv y).injective.nontrivial

namespace HopfOrientation

variable {n : Subgroup G → ℕ}

/-- Orientations of the fixed point sets of `L`, transported to `H = gLg⁻¹`. -/
theorem exists_transport {L H : Subgroup G} (g : G) (h : mapConjSubgroup g L = H) {p q : ℕ}
    (hpq : p = q) (oX : CohomologyOrientation (MulAction.fixedPoints L X) p)
    (oY : CohomologyOrientation (MulAction.fixedPoints L Y) p) :
    ∃ (oX' : CohomologyOrientation (MulAction.fixedPoints H X) q)
      (oY' : CohomologyOrientation (MulAction.fixedPoints H Y) q),
      ∀ f : GMap G X Y, mapDegree oX' oY' (fixedPointsMap f.1 f.2 H) =
        mapDegree oX oY (fixedPointsMap f.1 f.2 L) := by
  subst h hpq
  exact ⟨oX.congr (conjHomeomorph X g L), oY.congr (conjHomeomorph Y g L), fun f ↦
    mapDegree_congr _ _ _ _ _ _ fun x ↦ Subtype.ext (f.2 g x)⟩

/-- **Orientations which are constant on conjugacy classes** (tom Dieck, p. 126). If `X` and `Y`
can be oriented and `n(K)` depends only on the conjugacy class of `K`, there are orientations such
that `d(f^K) = d(f^L)` for all `G`-maps `f` and all conjugate `K` and `L` in `φ(G, X, Y)`. -/
theorem exists_invariant (O : HopfOrientation G X Y n)
    (hn : ∀ g H, n (mapConjSubgroup g H) = n H) :
    ∃ O' : HopfOrientation G X Y n, ∀ (g : G) (H : Subgroup G) (hH : H ∈ hopfSupport X Y n)
      (hH' : mapConjSubgroup g H ∈ hopfSupport X Y n) (h0 : 0 < n H)
      (h0' : 0 < n (mapConjSubgroup g H)) (f : GMap G X Y),
      O'.degree hH' h0' f = O'.degree hH h0 f := by
  let S : Setoid (Subgroup G) :=
    { r := fun H L ↦ ∃ g, mapConjSubgroup g H = L
      iseqv :=
        { refl := fun H ↦ ⟨1, mapConjSubgroup_one H⟩
          symm := by
            rintro H _ ⟨g, rfl⟩
            exact ⟨g⁻¹, mapConjSubgroup_inv_mapConjSubgroup g H⟩
          trans := by
            rintro H _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
            exact ⟨g' * g, mapConjSubgroup_mul g' g H⟩ } }
  let r : Subgroup G → Subgroup G := fun H ↦ (Quotient.mk S H).out
  have hr (H : Subgroup G) : ∃ g, mapConjSubgroup g (r H) = H := Quotient.mk_out (s := S) H
  have hr' (g : G) (H : Subgroup G) : r (mapConjSubgroup g H) = r H :=
    congrArg Quotient.out (Quotient.sound (s := S) ⟨g⁻¹, mapConjSubgroup_inv_mapConjSubgroup g H⟩)
  have hnr (H : Subgroup G) : n (r H) = n H := by
    obtain ⟨g, hg⟩ := hr H
    exact (hn g (r H)).symm.trans (congrArg n hg)
  have hφ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) : r H ∈ hopfSupport X Y n := by
    obtain ⟨g, hg⟩ := hr H
    rw [show r H = mapConjSubgroup g⁻¹ H by
      conv_rhs => rw [← hg]
      exact (mapConjSubgroup_inv_mapConjSubgroup g _).symm]
    exact conj_mem_hopfSupport hn _ hH
  have ht (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H) :=
    exists_transport (X := X) (Y := Y) (hr H).choose (hr H).choose_spec (hnr H)
      (O.source (r H) (hφ H hH) ((hnr H).symm ▸ h0)) (O.target (r H) (hφ H hH) ((hnr H).symm ▸ h0))
  let O' : HopfOrientation G X Y n :=
    { source := fun H hH h0 ↦ (ht H hH h0).choose
      target := fun H hH h0 ↦ (ht H hH h0).choose_spec.choose }
  have hO (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H) (f : GMap G X Y) :
      O'.degree hH h0 f = O.degree (hφ H hH) ((hnr H).symm ▸ h0) f :=
    (ht H hH h0).choose_spec.choose_spec f
  have he {L L' : Subgroup G} (h : L = L') (hL : L ∈ hopfSupport X Y n)
      (hL' : L' ∈ hopfSupport X Y n) (h0 : 0 < n L) (h0' : 0 < n L') (f : GMap G X Y) :
      O.degree hL h0 f = O.degree hL' h0' f := by
    subst h
    rfl
  refine ⟨O', fun g H hH hH' h0 h0' f ↦ ?_⟩
  rw [hO, hO]
  exact he (hr' g H) _ _ _ _ f

end HopfOrientation

end TopComb
