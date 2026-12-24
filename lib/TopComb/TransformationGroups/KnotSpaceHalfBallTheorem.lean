module

public import TopComb.TransformationGroups.KnotSpaceHalfBallInvariant

/-!
# Orthogonal group spaces over the half ball

Let `D³₊ = {(x, z) | |x|² + z² ≤ 1, z ≥ 0}`, let `B = D³₊ ∩ S²`, let `D² = {z = 0}`, and let `A` be
a set of `k` points of `B` with `z > 0`. Consider the `O(n)`-spaces over `D³₊`, `n ≥ 2`, with orbit
types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` on `D³₊ - B`, which are
locally smooth manifolds with boundary the part over `D²`. This is Theorem V.10.4 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 286:

* `TopComb.HalfBall.exists_locallySmooth`: if `k ≥ δ` and `k - δ` is even, there is such a space
  with boundary equivalent to `Σ_δ^{2n-1}`;
* `TopComb.HalfBall.exists_equivariantHomeomorph`: two such spaces with boundary `Σ_δ^{2n-1}` are
  equivalent as `O(n)`-spaces, by an equivalence over a homeomorphism of `D³₊`;
* `TopComb.HalfBall.le_and_even_of_locallySmooth`: if the boundary is equivalent to `Σ_δ^{2n-1}`,
  then `k ≥ δ` and `k - δ` is even.

The space is `W(S)`, and its invariants are `±1` on `A` and `±δ` at the south pole of `S²`. The sum
of all of them, with fixed signs `ε`, is zero.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Metric TauCeti Module

namespace TopComb

open AlexanderDuality BoundaryCollar

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Sums of signs -/

section Signs

variable {A : Type*} [Fintype A]

/-- A sum of `k` signs has absolute value at most `k`, and of the parity of `k`. -/
theorem natAbs_sum_units (v : A → ℤˣ) : (∑ a, (v a : ℤ)).natAbs ≤ Fintype.card A ∧
    Even (Fintype.card A - (∑ a, (v a : ℤ)).natAbs) := by
  classical
  have h := sum_units_eq v
  have h₁ := Finset.card_filter_le (Finset.univ : Finset A) fun a => v a = -1
  rw [Finset.card_univ] at h₁
  rw [h, Nat.even_iff]
  omega

/-- Every `d ≤ k` of the parity of `k` is a sum of `k` signs. -/
theorem exists_units_sum_eq {d : ℕ} (hd : d ≤ Fintype.card A) (he : Even (Fintype.card A - d)) :
    ∃ v : A → ℤˣ, ∑ a, (v a : ℤ) = d := by
  classical
  obtain ⟨m, hm⟩ := he
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A)) (n := m)
    (by rw [Finset.card_univ]; omega)
  refine ⟨fun a => if a ∈ s then -1 else 1, ?_⟩
  have h : (Finset.univ.filter fun a => (if a ∈ s then -1 else 1 : ℤˣ) = -1) = s := by
    ext a
    by_cases ha : a ∈ s <;> simp [ha]
  rw [sum_units_eq, h, hs]
  omega

end Signs

namespace HalfBall

variable {A : Set HalfBall}

/-- The charts and the orientations of `S²` and `A₊`. -/
theorem exists_orientations (hfin : A.Finite) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus A),
      Nonempty (HomologicalOrientation S2 (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2)) ∧
      Nonempty (HomologicalOrientation (plus A) (EuclideanSpace ℝ (Fin 0)) 0) := by
  have := (finite_plus hfin).to_subtype
  have : DiscreteTopology (plus A) := inferInstance
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus A) := ChartedSpace.ofDiscreteTopology
  exact ⟨inferInstance, HomologicalOrientation.nonempty_of_simplyConnectedSpace
    finrank_euclideanSpace_fin, nonempty_orientation_points _⟩

section Sum

variable (hz : ∀ a ∈ A, 0 < (a : HalfBall).1.2)

/-- The point `s` of `A₊`. -/
def southPt : plus A := ⟨south, .inl rfl⟩

/-- The points of `A` in `A₊`. -/
def liftPt (a : lift A) : plus A := ⟨a, .inr a.2⟩

include hz in
theorem south_notMem_lift : south ∉ lift A := fun h => by
  have := snd_pos_of_mem_lift hz h
  rw [pr_south] at this
  norm_num at this

include hz in
theorem sum_plus [Fintype (plus A)] [Fintype (lift A)] (f : plus A → ℤ) :
    ∑ a, f a = f southPt + ∑ a : lift A, f (liftPt a) := by
  classical
  let e : plus A ≃ lift A ⊕ PUnit := Equiv.Set.insert (south_notMem_lift hz)
  refine (e.symm.sum_comp f).symm.trans ((Fintype.sum_sum_type _).trans ((add_comm _ _).trans ?_))
  rw [Fintype.sum_unique]
  rfl

theorem card_lift [Fintype (lift A)] (hAc : A ⊆ cap) : Fintype.card (lift A) = A.ncard := by
  have h : lift A = pr ⁻¹' (Subtype.val '' A) := by
    ext q
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h,
    ncard_preimage_of_injective_subset_range pr_injective, ncard_image_of_injective _
      Subtype.val_injective]
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨ofCoord a.1 (hAc ha), pr_ofCoord _ _⟩

end Sum

/-! ### The part over the disk `D²` -/

/-- The inclusion `D² → D³₊`, `y ↦ (y, 0)`. -/
def flatIncl : C(closedBall (0 : ℂ) 1, HalfBall) :=
  ⟨fun y => ⟨(y, 0), by simpa [sqNorm] using norm_sq_le y, le_rfl⟩, by fun_prop⟩

variable {n : ℕ} (hn : 2 ≤ n) {S : C(HalfBall, gramCone)}
  {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]

/-- The part over `D²` of a space equivalent to `W(S)` is the space of the restriction of `S`. -/
theorem nonempty_part_equiv (h : IsGramFamily cap A S) (s : SpaceOver (knotStructure n cap A) W)
    (e : s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n)))) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
      (GramSpace hn (S.comp flatIncl))) := by
  obtain ⟨θ, hθ⟩ := e
  let y (w : s.part flat) : closedBall (0 : ℂ) 1 :=
    ⟨(s.proj w).1.1, mem_closedBall_zero_iff.2 (norm_le_of_mem_flat w.2)⟩
  have hproj (w : s.part flat) : flatIncl (y w) = s.proj w :=
    Subtype.ext (Prod.ext rfl (show s.proj w ∈ flat from w.2).symm)
  have hθ' (w) : Pullback.fst _ (θ w) = s.proj w := hθ w
  let u := GramSpace.baseMap hn S flatIncl
  have hu : Continuous u := GramSpace.continuous_mk (by fun_prop) (by fun_prop) _
  have hus (q) : s.proj (θ.symm (u q)) = flatIncl (Pullback.fst _ q) := by
    rw [← hθ', θ.apply_symm_apply]
    rfl
  have hF (w : s.part flat) : pairGram (Pullback.snd _ (θ w)) = (S.comp flatIncl) (y w) := by
    rw [GramSpace.pairGram_snd, hθ', ← hproj w]
    rfl
  have hG (q) : θ.symm (u q) ∈ s.part flat := by
    change s.proj _ ∈ flat
    rw [hus]
    rfl
  let F : s.part flat → GramSpace hn (S.comp flatIncl) := fun w => GramSpace.mk (y w) _ (hF w)
  let G : GramSpace hn (S.comp flatIncl) → s.part flat := fun q => ⟨_, hG q⟩
  have hy (w w') (h : s.proj (w : s.part flat) = (s.proj (w' : s.part flat))) : y w = y w' :=
    Subtype.ext (congrArg (fun x : HalfBall => x.1.1) h)
  have hFc : Continuous F := GramSpace.continuous_mk
    ((continuous_fst.comp (continuous_subtype_val.comp
      (s.continuous_proj.comp continuous_subtype_val))).subtype_mk _)
    ((Pullback.snd _).continuous.comp (θ.continuous.comp continuous_subtype_val)) hF
  exact ⟨{
    toFun := F
    invFun := G
    left_inv := fun w => Subtype.ext (θ.symm_apply_eq.2
      (Pullback.ext ((hproj w).trans (hθ' w).symm) rfl))
    right_inv := fun q => Pullback.ext
      (Subtype.ext (congrArg (fun x : HalfBall => x.1.1) (hus q)))
      (congrArg (Pullback.snd (gramOrbitMap hn S)) (θ.apply_symm_apply (u q)))
    continuous_toFun := hFc
    continuous_invFun := (θ.symm.continuous.comp hu).subtype_mk hG
    map_smul' := fun g w => Pullback.ext (hy _ _ (s.proj_smul g w))
      (congrArg (Pullback.snd (gramOrbitMap hn S)) (θ.map_smul g w)) }⟩

/-! ### The conditions in terms of the invariants -/

variable (hA : IsClosed (plus A)) (hz : ∀ a ∈ A, 0 < (a : HalfBall).1.2)
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus A)]
  (oS : HomologicalOrientation S2 (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2))
  (oA : HomologicalOrientation (plus A) (EuclideanSpace ℝ (Fin 0)) 0)

/-- **Local smoothness and the boundary in terms of the invariants**: a space equivalent to `W(S)`
is a locally smooth manifold with boundary its part over `D²`, equivalent to `Σ_δ^{2n-1}`, exactly
when the invariants are `±1` on `A` and `±δ` at the south pole. -/
theorem locallySmooth_iff [T2Space W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (hfin : A.Finite) (hAc : A ⊆ cap) (h : IsGramFamily cap A S)
    (s : SpaceOver (knotStructure n cap A) W)
    (e : s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n)))) (δ : ℕ) :
    IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) W (s.proj ⁻¹' flat) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n δ)) ↔
    (∀ a : lift A, IsUnit (inv hA hz oS oA (gramAngle h) (liftPt a))) ∧
      (inv hA hz oS oA (gramAngle h) southPt).natAbs = δ := by
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  refine and_congr ?_ ?_
  · refine Iff.trans ?_ ((exists_slices_iff hA hz oS oA hn h hAc hfin.isClosed).trans
      ⟨fun hu a => hu _ a.2, fun hu a ha => hu ⟨a, ha⟩⟩)
    have hpos (x : HalfBall) : x ∉ flat ↔ 0 < x.1.2 :=
      ⟨fun hx => lt_of_le_of_ne x.2.2 (Ne.symm hx), fun hx => hx.ne'⟩
    constructor
    · intro hs p hp
      exact e.symm.exists_isLinearSlice (fun w hw => hs.1 w fun hw' => (hpos _).2 hp (by
        rwa [mem_preimage, hw] at hw'))
        (w := p) rfl
    · intro hs
      refine ⟨fun w hw => e.exists_isLinearSlice (fun p hp => hs p ?_) rfl, fun w hw => ?_⟩
      · refine (hpos _).1 fun hp' => hw ?_
        rw [mem_preimage, ← hp]
        exact hp'
      · obtain ⟨ε, hε, hε₁, hεA⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a ∈ A, ε ≤ (a : HalfBall).1.2 := by
          rcases A.eq_empty_or_nonempty with rfl | hne
          · exact ⟨1, one_pos, le_rfl, fun _ h => h.elim⟩
          · obtain ⟨a, ha, hmin⟩ := exists_min_image A (fun a => a.1.2) hfin hne
            exact ⟨min a.1.2 1, lt_min (hz a ha) one_pos, min_le_right _ _,
              fun b hb => (min_le_left _ _).trans (hmin b hb)⟩
        obtain ⟨θ, hθ⟩ := e
        have hθ' (p) : s.proj (θ.symm p) = Pullback.fst _ p := by
          rw [← hθ, θ.apply_symm_apply]
          rfl
        have h₁ := exists_isLinearBoundarySlice hε hε₁ hn hεA h θ.symm (P := s.proj ⁻¹' flat)
          (fun p => by rw [mem_preimage, hθ']) (θ w) (by
            rw [← hθ', θ.symm_apply_apply]
            exact hw)
        rwa [θ.symm_apply_apply] at h₁
  · have h₁ : IsGramFamily diskCircle ∅ (S.comp flatIncl) := h.comap flatIncl
      (fun y => ⟨fun h => h.elim, fun h => (hz _ h).false⟩) fun y => by
        change ‖(y : ℂ)‖ = 1 ↔ ‖(y : ℂ)‖ ^ 2 + (0 : ℝ) ^ 2 = 1
        rw [zero_pow two_ne_zero, add_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    obtain ⟨u, hu⟩ := exists_inv_south hA hz oS oA
    obtain ⟨η⟩ := nonempty_part_equiv hn h s e
    have h₂ : inv hA hz oS oA (gramAngle h) southPt = u * diskDegree h₁ := hu _
    rw [h₂, Int.natAbs_mul, Int.units_natAbs, one_mul,
      ← sigmaSpace_equivalent_gramSpace_iff hn h₁ δ]
    exact ⟨Nonempty.map fun ξ => η.symm.trans ξ, Nonempty.map fun ξ => η.trans ξ⟩

include hn hA hz oS oA in
/-- **Every space over `D³₊` with these orbit types is `W(S)`** for a family `S`. -/
theorem exists_family [T2Space W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (hAc : A ⊆ cap) (hAcl : IsClosed A) (s : SpaceOver (knotStructure n cap A) W) :
    ∃ (S : C(HalfBall, gramCone)) (h : IsGramFamily cap A S),
      s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n))) := by
  have := ball.pathConnectedSpace_compl hA oS oA
  let A' : Set cap := Subtype.val ⁻¹' A
  have : ConnectedSpace ↥(cap \ A) := by
    have hf : Surjective (capMap hA hz) := fun b =>
      ⟨capIncl hA b, DFunLike.congr_fun (capMap_capIncl hA hz) b⟩
    exact hf.connectedSpace (capMap hA hz).continuous
  have : ConnectedSpace ↥A'ᶜ := by
    let f : ↥(cap \ A) → ↥A'ᶜ := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
    have hf : Surjective f := fun b => ⟨⟨b.1.1, b.1.2, b.2⟩, rfl⟩
    exact hf.connectedSpace ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  have key {P Q : Set HalfBall} (hP : range collar.bottom = P) (hQ : collar.bottom '' A' = Q)
      (s : SpaceOver (knotStructure n P Q) W) : ∃ (S : C(HalfBall, gramCone))
      (h : IsGramFamily P Q S),
        s.Equivalent (gramSpaceOver hn S (h.knotStructure_eq (n := n))) := by
    subst hP hQ
    exact exists_gramSpaceOver_equivalent hn collar (hAcl.preimage continuous_subtype_val) s
  have hb (b : cap) : collar.bottom b = (b : HalfBall) := DFunLike.congr_fun collar_bottom b
  exact key (by rw [funext hb]; exact Subtype.range_val)
    (by rw [funext hb]; exact (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hAc)) s

/-- The signs of a locally smooth space: `ε_a inv_a = v_a = ±1` on `A`, with the sum
`-ε_s inv_s`. -/
theorem exists_signs_sum [Fintype (plus A)] [Fintype (lift A)] {ε : plus A → ℤˣ}
    (hε : ∀ w : plus A → ℤ, (∃ γ : C(complOpens hA, Circle),
      ∀ a, circlePairing γ (knotMeridian oS hA oA a) = w a) ↔ ∑ a, ε a * w a = 0)
    {γ : C(↥(cap \ A), Circle)} (hu : ∀ a : lift A, IsUnit (inv hA hz oS oA γ (liftPt a))) :
    ∃ v : lift A → ℤˣ, (∀ a, ε (liftPt a) * inv hA hz oS oA γ (liftPt a) = v a) ∧
      ∑ a, (v a : ℤ) = -(ε southPt * inv hA hz oS oA γ southPt) := by
  choose u hu using hu
  have h := (hε _).1 ⟨γ.comp (capMap hA hz), fun a => rfl⟩
  rw [sum_plus hz] at h
  refine ⟨fun a => ε (liftPt a) * u a, fun a => by rw [Units.val_mul, hu], ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (eq_neg_of_add_eq_zero_right h)
  rw [Units.val_mul, hu]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus A)] in
include hn hz in
/-- **Theorem V.10.4, nonexistence** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.10.4 (p. 286)): let an `O(n)`-space over `D³₊`, with the orbit types given by the set
`A` of `k` points, be a locally smooth manifold with boundary its part over `D²`. If the boundary is
equivalent to `Σ_δ^{2n-1}`, `δ ≥ 0`, then `k ≥ δ` and `k - δ` is even. -/
theorem le_and_even_of_locallySmooth [T2Space W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (hfin : A.Finite) (hAc : A ⊆ cap) (s : SpaceOver (knotStructure n cap A) W) {δ : ℕ}
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) W (s.proj ⁻¹' flat))
    (hδ : Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
      (SigmaSpace n δ))) : δ ≤ A.ncard ∧ Even (A.ncard - δ) := by
  obtain ⟨_, ⟨oS⟩, ⟨oA⟩⟩ := exists_orientations hfin
  have hA := (finite_plus hfin).isClosed
  have := (finite_plus hfin).fintype
  have := (finite_lift hfin).fintype
  obtain ⟨S, h, e⟩ := exists_family hn hA hz oS oA hAc hfin.isClosed s
  obtain ⟨hu, hd⟩ := (locallySmooth_iff hn hA hz oS oA hfin hAc h s e δ).1 ⟨hs, hδ⟩
  obtain ⟨ε, hε⟩ := ball.exists_meridian_values_points oS hA oA
  obtain ⟨v, -, hv⟩ := exists_signs_sum hA hz oS oA hε hu
  have h₁ := natAbs_sum_units v
  rwa [hv, Int.natAbs_neg, Int.natAbs_mul, Int.units_natAbs, one_mul, hd, card_lift hAc] at h₁

omit [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus A)] in
include hn hz in
/-- **Theorem V.10.4, existence** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.10.4 (p. 286)): let `A` be a set of `k` points, `k ≥ δ ≥ 0`, `k - δ` even. There is
an `O(n)`-space over `D³₊` with the orbit types given by `A` which is a locally smooth manifold with
boundary its part over `D²`, and the boundary is equivalent to `Σ_δ^{2n-1}`. -/
theorem exists_locallySmooth (hfin : A.Finite) (hAc : A ⊆ cap) {δ : ℕ} (hδ : δ ≤ A.ncard)
    (he : Even (A.ncard - δ)) : ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : MulAction (orthogonalGroup (Fin n) ℝ) W)
      (_ : ContinuousSMul (orthogonalGroup (Fin n) ℝ) W)
      (s : SpaceOver (knotStructure n cap A) W),
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) W (s.proj ⁻¹' flat) ∧
        Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
          (SigmaSpace n δ)) := by
  classical
  obtain ⟨_, ⟨oS⟩, ⟨oA⟩⟩ := exists_orientations hfin
  have hA := (finite_plus hfin).isClosed
  have := (finite_plus hfin).fintype
  have := (finite_lift hfin).fintype
  rw [← card_lift hAc] at hδ he
  obtain ⟨v, hv⟩ := exists_units_sum_eq hδ he
  obtain ⟨ε, hε⟩ := ball.exists_meridian_values_points oS hA oA
  have hε' (a) (m : ℤ) : (ε a : ℤ) * (ε a * m) = m := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  let w : plus A → ℤ := fun a =>
    if h : (a : S2) ∈ lift A then ε a * v ⟨a, h⟩ else ε a * -(δ : ℤ)
  have hw (a : lift A) : w (liftPt a) = ε (liftPt a) * v a := dite_eq_left a.2
  have hw' : w southPt = ε southPt * -(δ : ℤ) := dite_eq_right (south_notMem_lift hz)
  obtain ⟨γ, hγ⟩ := (hε w).2 (by
    rw [sum_plus hz, hw', hε', Finset.sum_congr rfl fun a _ => by rw [hw, hε'], hv,
      neg_add_cancel])
  obtain ⟨S, h, hSγ⟩ := exists_isGramFamily isClosed_cap hfin.isClosed hAc (γ.comp (capIncl hA))
  have hi (a) : inv hA hz oS oA (gramAngle h) a = w a := by rw [hSγ, inv_capIncl, hγ]
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  refine ⟨GramSpace hn S, inferInstance, this, inferInstance, inferInstance,
    gramSpaceOver hn S (h.knotStructure_eq (n := n)), (locallySmooth_iff hn hA hz oS oA hfin hAc h _
      ⟨.refl _ _, fun _ => rfl⟩ δ).2 ⟨fun a => ?_, ?_⟩⟩
  · rw [hi, hw]
    exact (ε _ * v a).isUnit
  · rw [hi, hw', Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_neg, Int.natAbs_natCast]

/-! ### Uniqueness -/

/-- The closed lower hemisphere of `S²`. -/
def lower : Set S2 := {q | (pr q).2 ≤ 0}

theorem isClosed_lower : IsClosed lower := isClosed_le (by fun_prop) continuous_const

/-- The open upper hemisphere minus a finite set is connected. -/
theorem isConnected_compl_lower {F : Set S2} (hF : F.Finite) : IsConnected (lower ∪ F)ᶜ := by
  have h₁ : (lower ∪ F)ᶜ = lowerᶜ \ F := by rw [compl_union, sdiff_eq]
  have h₂ : range (pole one_ne_zero) ⊆ lowerᶜ := by
    rintro _ ⟨p, rfl⟩ (h : (pr _).2 ≤ 0)
    rw [pr_pole] at h
    exact absurd h (not_le.2 (mul_pos (inv_pos.2 (Real.sqrt_pos.2
      (sqNorm_pole_pos one_ne_zero p.2))) one_pos))
  have h₃ : lowerᶜ ⊆ range (pole one_ne_zero) := fun q (hq : ¬ (pr q).2 ≤ 0) => by
    rw [not_le] at hq
    refine ⟨(0, ((pr q).2⁻¹ : ℝ) • (pr q).1), pr_injective ?_⟩
    have h₄ : (((pr q).2⁻¹ : ℝ) • (pr q).1, (1 : ℝ)) = (pr q).2⁻¹ • pr q :=
      Prod.ext rfl (inv_mul_cancel₀ hq.ne').symm
    rw [pr_pole, h₄, unit_smul (inv_pos.2 hq), unit_of_sqNorm_eq_one (sqNorm_pr q)]
  have h₄ := h₂.antisymm h₃
  have hinf : (range (pole one_ne_zero)).Infinite :=
    infinite_range_of_injective (isOpenEmbedding_pole one_ne_zero).injective
  rw [h₁, ← h₄]
  exact ⟨(hinf.sdiff hF).nonempty, isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (E := EuclideanSpace ℝ (Fin (0 + 2)))
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
    (isOpenEmbedding_pole one_ne_zero).isOpen_range (isPreconnected_range (pole _).continuous)
    hF.isClosed hF.isDiscrete⟩

theorem sqNorm_coe_cap (b : cap) : sqNorm b.1.1 = 1 := b.2

/-- **Extension over the half ball**: a homeomorphism `φ` of `S²`, isotopic to the identity relative
to the lower hemisphere, restricts to `B`, and the restriction extends to `D³₊`. -/
theorem exists_extend_halfBall {φ : S2 ≃ₜ S2} (hφ : φ ∈ isotopicToId lower) :
    ∃ (Φ : HalfBall ≃ₜ HalfBall) (ψ : cap ≃ₜ cap), (∀ b : cap, Φ b = ψ b) ∧
      ∀ b : cap, (ψ b).1.1 = pr (φ (ofCoord b.1.1 (sqNorm_coe_cap b))) := by
  let D : Set S2 := {q | 0 ≤ (pr q).2}
  have hb (b : cap) : ofCoord b.1.1 (sqNorm_coe_cap b) ∈ D := by
    change 0 ≤ (pr _).2
    rw [pr_ofCoord]
    exact b.1.2.2
  let g : D ≃ₜ cap :=
    { toFun := fun q => ⟨⟨pr q, (sqNorm_pr _).le, q.2⟩, sqNorm_pr _⟩
      invFun := fun b => ⟨_, hb b⟩
      left_inv := fun q => Subtype.ext (pr_injective (pr_ofCoord _ (sqNorm_pr _)))
      right_inv := fun b => Subtype.ext (Subtype.ext (pr_ofCoord _ (sqNorm_coe_cap b)))
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_ofCoord
        (continuous_subtype_val.comp continuous_subtype_val) sqNorm_coe_cap).subtype_mk hb }
  have hD : lowerᶜ ⊆ D := fun q (hq : ¬ (pr q).2 ≤ 0) => (not_le.1 hq).le
  obtain ⟨ψ, hψ, h⟩ := exists_isotopicToId_restrict hD hφ
  obtain ⟨Φ, hΦ⟩ := collar.exists_extend (conj_mem_isotopicToId g hψ)
  refine ⟨Φ, (g.symm.trans ψ).trans g, fun b => ?_, fun b => congrArg pr (h (g.symm b))⟩
  have := hΦ b
  rwa [collar_bottom] at this

omit [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus A)] in
include hn hz in
/-- **Theorem V.10.4, uniqueness** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.10.4 (p. 286)): two `O(n)`-spaces over `D³₊` with the orbit types given by `A`, which
are locally smooth manifolds with boundary their parts over `D²`, and with boundaries equivalent to
`Σ_δ^{2n-1}`, are equivalent as `O(n)`-spaces, by an equivalence over a homeomorphism of `D³₊`. -/
theorem exists_equivariantHomeomorph [T2Space W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (hfin : A.Finite) (hAc : A ⊆ cap) (s : SpaceOver (knotStructure n cap A) W) {δ : ℕ}
    (hs : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) W (s.proj ⁻¹' flat))
    (hδ : Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
      (SigmaSpace n δ)))
    {W' : Type} [TopologicalSpace W'] [T2Space W'] [MulAction (orthogonalGroup (Fin n) ℝ) W']
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W'] (s' : SpaceOver (knotStructure n cap A) W')
    (hs' : IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) W' (s'.proj ⁻¹' flat))
    (hδ' : Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s'.part flat)
      (SigmaSpace n δ))) :
    ∃ (Φ : HalfBall ≃ₜ HalfBall) (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) W W'),
      ∀ w, s'.proj (θ w) = Φ (s.proj w) := by
  classical
  obtain ⟨_, ⟨oS⟩, ⟨oA⟩⟩ := exists_orientations hfin
  have hA := (finite_plus hfin).isClosed
  have := (finite_plus hfin).fintype
  have := (finite_lift hfin).fintype
  obtain ⟨S, h, e⟩ := exists_family hn hA hz oS oA hAc hfin.isClosed s
  obtain ⟨S', h', e'⟩ := exists_family hn hA hz oS oA hAc hfin.isClosed s'
  obtain ⟨hu, hd⟩ := (locallySmooth_iff hn hA hz oS oA hfin hAc h s e δ).1 ⟨hs, hδ⟩
  obtain ⟨hu', hd'⟩ := (locallySmooth_iff hn hA hz oS oA hfin hAc h' s' e' δ).1 ⟨hs', hδ'⟩
  obtain ⟨ε, hε⟩ := ball.exists_meridian_values_points oS hA oA
  obtain ⟨v, hv, hvs⟩ := exists_signs_sum hA hz oS oA hε hu
  obtain ⟨v', hv', hvs'⟩ := exists_signs_sum hA hz oS oA hε hu'
  -- a common sign `c` such that the invariants at the south pole agree
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ, inv hA hz oS oA (gramAngle h') southPt =
      c * inv hA hz oS oA (gramAngle h) southPt := by
    rcases Int.natAbs_eq_natAbs_iff.1 (hd'.trans hd.symm) with h₁ | h₁
    · exact ⟨1, by rw [h₁, Units.val_one, one_mul]⟩
    · exact ⟨-1, by rw [h₁]; simp⟩
  obtain ⟨τ, hτ⟩ := exists_perm_signs (v := fun a => c * v a) (v' := v') (by
    simp only [Units.val_mul]
    rw [← Finset.mul_sum, hvs, hvs', hc]
    ring)
  -- the permutation is induced by a homeomorphism of `S²`
  have hlow (a) (ha : a ∈ lift A) : a ∉ lower := not_le.2 (snd_pos_of_mem_lift hz ha)
  obtain ⟨φ, hφ, hφτ⟩ := exists_isotopicToId_perm_rel (EuclideanSpace ℝ (Fin (0 + 2)))
    isClosed_lower (fun F hF => isConnected_compl_lower hF) hlow τ
  have hφl {q : S2} (hq : q ∈ lower) : φ q = q := apply_eq_of_mem_isotopicToId hφ hq
  have hφlow (q : S2) : φ q ∈ lower ↔ q ∈ lower :=
    ⟨fun hq => by rwa [← φ.injective (hφl hq)], fun hq => by rwa [hφl hq]⟩
  have hφL (q : S2) : φ q ∈ lift A ↔ q ∈ lift A := by
    refine ⟨fun hq => ?_, fun hq => by rw [hφτ ⟨q, hq⟩]; exact (τ ⟨q, hq⟩).2⟩
    have := hφτ (τ.symm ⟨φ q, hq⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [← φ.injective this]
    exact (τ.symm ⟨φ q, hq⟩).2
  have hφs : φ south = south := hφl (by
    change (pr south).2 ≤ 0
    rw [pr_south]
    norm_num)
  have hφA (q : S2) : φ q ∈ plus A ↔ q ∈ plus A :=
    or_congr ⟨fun hq => φ.injective (hq.trans hφs.symm), fun hq => by rw [hq, hφs]⟩ (hφL q)
  let τ' : Equiv.Perm (plus A) := φ.toEquiv.subtypeEquiv fun q => (hφA q).symm
  obtain ⟨t, ht⟩ := exists_unit_values_comp hA oS oA hε φ hφA τ' fun a => rfl
  -- the extension over the half ball
  obtain ⟨Φ, ψ, hΦ, hψ⟩ := exists_extend_halfBall hφ
  have hψA (b : cap) : (ψ b : HalfBall) ∈ A ↔ (b : HalfBall) ∈ A := by
    have key (b : cap) : ofCoord b.1.1 (sqNorm_coe_cap b) ∈ lift A ↔ (b : HalfBall) ∈ A :=
      ⟨fun ⟨a, ha, h⟩ => (Subtype.ext (h.symm.trans (pr_ofCoord _ (sqNorm_coe_cap b))) :
        a = b.1) ▸ ha,
        fun hb => ⟨b, hb, pr_ofCoord _ (sqNorm_coe_cap b)⟩⟩
    have : ofCoord (ψ b).1.1 (sqNorm_coe_cap _) = φ (ofCoord b.1.1 (sqNorm_coe_cap b)) :=
      pr_injective ((pr_ofCoord _ (sqNorm_coe_cap _)).trans (hψ b))
    rw [← key, ← key, this]
    exact hφL _
  have hΦB (x : HalfBall) : Φ x ∈ cap ↔ x ∈ cap := by
    refine ⟨fun hx => ?_, fun hx => hΦ ⟨x, hx⟩ ▸ (ψ ⟨x, hx⟩).2⟩
    have h₁ : Φ (ψ.symm ⟨Φ x, hx⟩ : cap) = Φ x := by rw [hΦ, ψ.apply_symm_apply]
    exact Φ.injective h₁ ▸ (ψ.symm ⟨Φ x, hx⟩).2
  have hΦA (x : HalfBall) : Φ x ∈ A ↔ x ∈ A := by
    have key (hx : x ∈ cap) : Φ x ∈ A ↔ x ∈ A := hΦ ⟨x, hx⟩ ▸ hψA ⟨x, hx⟩
    exact ⟨fun hx => (key ((hΦB x).1 (hAc hx))).1 hx, fun hx => (key (hAc hx)).2 hx⟩
  have hS := h'.comap (Φ : C(HalfBall, HalfBall)) (fun x => (hΦA x).symm) fun x => (hΦB x).symm
  have hang : (gramAngle hS).comp (capMap hA hz) =
      ((gramAngle h').comp (capMap hA hz)).comp (complMap hA φ hφA) := by
    refine ContinuousMap.ext fun q => ?_
    let b : cap := ⟨(capMap hA hz q).1, (capMap hA hz q).2.1⟩
    have h₁ : (Φ b).1 = pr (capHom hA hz (1, complMap hA φ hφA q)) := by
      have h₂ : ofCoord b.1.1 (sqNorm_coe_cap b) = capHom hA hz (1, q) :=
        pr_injective (pr_ofCoord _ (sqNorm_coe_cap b))
      rw [hΦ, hψ, h₂]
      have h₃ (q : complOpens hA) (hq : (q : S2) ∉ lower) : (capHom hA hz (1, q) : S2) = q := by
        refine pr_injective ?_
        rw [pr_capHom, raise_of_nonneg _ (not_le.1 hq).le, unit_of_sqNorm_eq_one (sqNorm_pr _)]
      by_cases hq : (q : S2) ∈ lower
      · have h₄ : complMap hA φ hφA q = q := Subtype.ext (hφl hq)
        rw [h₄]
        refine congrArg pr (hφl ?_)
        change (pr (capHom hA hz (1, q))).2 ≤ 0
        have h₅ : (pr (q : S2)).2 ≤ 0 := hq
        rw [pr_capHom]
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        change (pr (q : S2)).2 + ((1 : unitInterval) : ℝ) * max 0 (-(pr (q : S2)).2) ≤ 0
        rw [Set.Icc.coe_one, max_eq_right (by linarith)]
        linarith
      · rw [h₃ q hq, h₃ (complMap hA φ hφA q) fun h => hq ((hφlow _).1 h)]
        rfl
    have h₆ : Φ b = (capMap hA hz (complMap hA φ hφA q)).1 := Subtype.ext h₁
    refine Subtype.ext ?_
    change (S' (Φ b)).1.2 / ((S' (Φ b)).1.1 : ℂ) = _
    rw [h₆]
    rfl
  -- the invariants of the space pulled back by `Φ` agree with those of `S`, up to a sign
  have hval (a) : ε (τ' a) * inv hA hz oS oA (gramAngle h') (τ' a) =
      c * (ε a * inv hA hz oS oA (gramAngle h) a) := by
    obtain ⟨a, rfl | ha⟩ := a
    · have : τ' ⟨south, .inl rfl⟩ = southPt := Subtype.ext hφs
      rw [this, hc]
      change _ = (c : ℤ) * (ε southPt * inv hA hz oS oA (gramAngle h) southPt)
      ring
    · have : τ' ⟨a, .inr ha⟩ = liftPt (τ ⟨a, ha⟩) := Subtype.ext (hφτ ⟨a, ha⟩)
      rw [this, hv', hτ, Units.val_mul, ← hv]
      rfl
  have hinv (a) : inv hA hz oS oA (gramAngle hS) a =
      (t * c : ℤˣ) * inv hA hz oS oA (gramAngle h) a := by
    have h₁ : ε a * inv hA hz oS oA (gramAngle hS) a =
        t * (ε (τ' a) * inv hA hz oS oA (gramAngle h') (τ' a)) := by
      rw [inv, hang]
      exact ht _ a
    rw [hval] at h₁
    refine mul_left_cancel₀ (ε a).ne_zero (h₁.trans ?_)
    rw [Units.val_mul]
    ring
  have : MetrizableSpace HalfBall := inferInstance
  have hE : (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
      (gramSpaceOver hn _ (hS.knotStructure_eq (n := n))) := by
    refine gramSpaceOver_equivalent_of_homotopic hn isClosed_cap hfin.isClosed hAc h hS ?_
    rcases Int.units_eq_one_or (t * c) with h₁ | h₁
    · refine .inl ((inv_eq_iff_homotopic hA hz oS oA).1 (funext fun a => ?_))
      rw [hinv, h₁, Units.val_one, one_mul]
    · refine .inr ((inv_eq_iff_homotopic hA hz oS oA).1 (funext fun a => ?_))
      rw [hinv, h₁, inv_inv]
      simp
  obtain ⟨θ₁, hθ₁⟩ := e.trans hE
  obtain ⟨θ₂, hθ₂⟩ := GramSpace.exists_equivariantHomeomorph_comp hn S' Φ
  obtain ⟨θ₃, hθ₃⟩ := e'.symm
  exact ⟨Φ, (θ₁.trans θ₂).trans θ₃, fun w => (hθ₃ _).trans ((hθ₂ _).trans (congrArg Φ (hθ₁ w)))⟩

end HalfBall

end TopComb
