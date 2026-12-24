module

public import TopComb.KTheory.EquivariantPairs.CyclicElements

/-!
# Equivariant K-theory after inversion of the group order

Let `G` be a finite group of order `m`, and let `X` be a compact Hausdorff `G`-space. For a cyclic
subgroup `C` let `E_C ⊂ R(C)` be the set of the Euler classes of the representations without trivial
direct summand. The restrictions to the fixed point sets give an isomorphism

`K_G(X)[1/m] ≅ (∏ (E_C⁻¹R(C) ⊗ K(X^C))^{WC})[1/m]`,

where `C` runs through the conjugacy classes of cyclic subgroups of `G`.

* `TopComb.BurnsideRing.toEulerFixed_pushK`: the value of a transferred element at `X^C`.
* `TopComb.BurnsideRing.exists_pow_smul_eq_zero`: the kernel of the comparison homomorphism consists
  of elements which are annihilated by a power of `m`.
* `TopComb.BurnsideRing.exists_eulerRestriction_eq`: each element of the target has a multiple by a
  power of `m` in the image.
* `TopComb.BurnsideRing.eulerSplitting`: the isomorphism.

T. tom Dieck, *Transformation Groups* (1987), IV (10.22), Exercise 10, p. 293.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology MulAction TopComb.ExteriorCharacters
open scoped Pointwise Classical MonoidalCategory TensorProduct

namespace TopComb.BurnsideRing

universe u v

variable {G : Type u} [Group G] [Finite G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-! ### Restriction to the fixed point set for a subgroup -/

section Composition

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {H : Type*} [Group H] {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction H Y]

theorem resK_pullContinuousK [MulAction G Z] {φ : H →* G} (f : Y →ₑ[φ] X) (hf : Continuous f)
    (g : X →[G] Z) (hg : Continuous g) (k : Y →ₑ[φ] Z) (hk : Continuous k)
    (h : ∀ y, k y = g (f y)) (x : ContinuousK G Z) :
    resK f hf (pullContinuousK g hg x) = resK k hk x := by
  let g' : X →ₑ[MonoidHom.id G] Z := ⟨g, g.map_smul'⟩
  refine (congrArg (resK f hf) (resK_id g hg g' hg (fun _ ↦ rfl) x)).symm.trans ?_
  exact resK_resK g' hg f hf k hk (fun _ ↦ rfl) h x

theorem pullContinuousK_resK [MulAction H Z] {φ : H →* G} (f : Y →ₑ[φ] X) (hf : Continuous f)
    (g : Z →[H] Y) (hg : Continuous g) (k : Z →ₑ[φ] X) (hk : Continuous k)
    (h : ∀ z, k z = f (g z)) (x : ContinuousK G X) :
    pullContinuousK g hg (resK f hf x) = resK k hk x := by
  let g' : Z →ₑ[MonoidHom.id H] Y := ⟨g, g.map_smul'⟩
  refine (resK_id g hg g' hg (fun _ ↦ rfl) _).symm.trans ?_
  exact resK_resK f hf g' hg k hk (fun _ ↦ rfl) h x

end Composition

section Subgroup

variable (C : Subgroup G)

variable (X) in
/-- The inclusion of `X^C` as a `C`-map. -/
def fixedInclC : TrivialGSpace C (fixedPointsSet C X) →[C] X :=
  ⟨fixedIncl C X, (fixedIncl C X).map_smul'⟩

omit [Finite G] [TopologicalSpace X] [ContinuousConstSMul G X] in
theorem range_fixedInclC : Set.range (fixedInclC X C) = fixedPoints C X := by
  refine Set.ext fun x ↦ ⟨?_, fun h ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  · rintro ⟨y, rfl⟩ c
    exact ((fixedInclC X C).map_smul c y).symm
  · exact BurnsideOver.mem_fixedPointsSet_iff'.2 fun g hg ↦ h ⟨g, hg⟩

omit [Finite G] [ContinuousConstSMul G X] in
theorem isClosedEmbedding_fixedInclC [T2Space X] [ContinuousConstSMul G X] :
    IsClosedEmbedding (fixedInclC X C) := by
  refine ⟨IsEmbedding.subtypeVal, ?_⟩
  rw [range_fixedInclC]
  have h : fixedPoints C X = ⋂ c : C, {x | (c : G) • x = x} := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun c ↦ isClosed_eq (continuous_const_smul (c : G)) continuous_id

variable (X) in
/-- The restriction `K_G(X) → K_C(X)`. -/
def resSubgroupK : ContinuousK G X →+* ContinuousK C X :=
  resK (⟨id, fun _ _ ↦ rfl⟩ : X →ₑ[C.subtype] X) continuous_id

variable (X) in
/-- The restriction `K_C(X) → K_C(X^C)`. -/
def fixedKC : ContinuousK C X →+* ContinuousK C (TrivialGSpace C (fixedPointsSet C X)) :=
  pullContinuousK (fixedInclC X C) (continuous_fixedIncl C X)

omit [Finite G] [ContinuousConstSMul G X] in
theorem fixedKC_resSubgroupK (x : ContinuousK G X) :
    fixedKC X C (resSubgroupK X C x) = fixedK C X x :=
  pullContinuousK_resK _ _ (fixedInclC X C) _ (fixedIncl C X) _ (fun _ ↦ rfl) x

omit [Finite G] [ContinuousConstSMul G X] in
theorem fixedKC_smul (r : repRing ℂ C) (x : ContinuousK C X) :
    fixedKC X C (r • x) = r • fixedKC X C x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (pullContinuousK_productBundleK _ _ r)

theorem coe_toEulerFixed_smul (r : repRing ℂ G) (x : ContinuousK G X) :
    (toEulerFixed C X (r • x) : EulerK C (fixedPointsSet C X)) =
      (algebraMap _ _ (repRingRes ℂ C.subtype r) ⊗ₜ 1) *
        (toEulerFixed C X x : EulerK C (fixedPointsSet C X)) := by
  rw [coe_toEulerFixed, coe_toEulerFixed, ← eulerK_smul]
  exact congrArg _ (resK_smul _ _ r x)

end Subgroup

/-! ### Transferred elements -/

section Transfer

variable {S : Type} [MulAction G S] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [IsPretransitive G S] {s₀ : S} {C : Subgroup G} (hC : ∀ g : G, g • s₀ = s₀ ↔ g ∈ C)

omit [Finite G] [ContinuousConstSMul G X] [Finite S] [DiscreteTopology S]
  [IsPretransitive G S] in
theorem sliceK_sndK (x : ContinuousK G X) :
    sliceK X hC (sndK S x) = resSubgroupK X C x :=
  resK_pullContinuousK (sliceMap X hC) (continuous_sliceMap hC) (sndMap S X) continuous_snd _
    continuous_id (fun _ ↦ rfl) x

omit [Finite G] [ContinuousConstSMul G X] [DiscreteTopology S] [IsPretransitive G S] in
theorem pushK_sndK (x : ContinuousK G X) : pushK X S (sndK S x) = permClass G S • x := by
  have h := pushK_mul S x (1 : ContinuousK G (S × X))
  rw [mul_one, pushK_one, mul_comm] at h
  exact h.trans (Algebra.smul_def _ _).symm

/-- **The value of a transferred element** at the fixed point set of `C`: if the restriction `y` of
the slice of `w` to `X^C` is invariant under the normalizer of `C`, then the value of the transfer
of `w` is the multiple of `y` by the number of the fixed points of `C` on `S`. -/
theorem toEulerFixed_pushK [IsCyclic C] [CompactSpace X] [T2Space X] (w : ContinuousK G (S × X))
    (h : eulerK C _ (fixedKC X C (sliceK X hC w)) ∈ eulerInvariants C X) :
    (toEulerFixed C X (pushK X S w) : EulerK C (fixedPointsSet C X)) =
      Nat.card (fixedPoints C S) • eulerK C _ (fixedKC X C (sliceK X hC w)) := by
  have := Fintype.ofFinite (fixedPoints C S)
  have : ContinuousConstSMul G S := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have : CompactSpace (fixedPointsSet C X) :=
    (isClosedEmbedding_fixedInclC (X := X) C).compactSpace
  let T := TrivialGSpace C (fixedPointsSet C X)
  let k : S × T →ₑ[C.subtype] S × X := ⟨fun z ↦ (z.1, z.2.1), fun c z ↦
    Prod.ext rfl ((fixedIncl C X).map_smul' c z.2)⟩
  have hk : Continuous k := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let z := resK k hk w
  have h1 : fixedK C X (pushK X S w) = pushK T S z :=
    resK_pushK S (fixedIncl C X) (continuous_fixedIncl C X) k hk (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) w
  obtain ⟨e, he, h2⟩ := exists_euler_smul_pushK_eq (G := C) z
  have h3 : eulerK C _ (pushK T S z) = eulerK C _ (∑ s : fixedPoints C S,
      atPoint (X := T) (s : S) s.2 z) := by
    rw [← sub_eq_zero, ← map_sub]
    refine eulerK_eq_zero_of_smul he ?_
    rw [smul_sub, h2, sub_self]
  -- the restrictions at the fixed points are translates of the restriction at `s₀`
  let a := fixedKC X C (sliceK X hC w)
  have h4 (s : fixedPoints C S) : eulerK C _ (atPoint (X := T) (s : S) s.2 z) = eulerK C _ a := by
    obtain ⟨n, hn⟩ := exists_normalizer_smul_eq hC s
    have hn' : (n : G)⁻¹ • (s : S) = s₀ := inv_smul_eq_iff.2 hn.symm
    let ν := (Subgroup.normalizerMonoidHom C n⁻¹).toMonoidHom
    let c : G →* G := (MulAut.conj (n : G)⁻¹).toMonoidHom
    let f : S × X →ₑ[c] S × X := ⟨fun x ↦ (n : G)⁻¹ • x, fun g x ↦ by
      change (n : G)⁻¹ • g • x = ((n : G)⁻¹ * g * (n : G)⁻¹⁻¹) • (n : G)⁻¹ • x
      rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]⟩
    have hf : Continuous f := continuous_const_smul (n : G)⁻¹
    let j : T →ₑ[C.subtype] S × X := (sliceMap X hC).comp (fixedInclC X C)
    have hj : Continuous j := (continuous_sliceMap hC).comp (continuous_fixedIncl C X)
    let k₂ : T →ₑ[C.subtype.comp ν] S × X := ⟨fun x ↦ (s₀, (n : G)⁻¹ • (x.1 : X)), fun b x ↦
      j.map_smul' (ν b) (normalizerTranslation n x)⟩
    have hk₂ : Continuous k₂ := continuous_const.prodMk
      ((continuous_const_smul (n : G)⁻¹).comp continuous_subtype_val)
    let k₃ : T →ₑ[C.subtype] S × X := k.comp (pointIncl T (s : S) s.2)
    have hk₃ : Continuous k₃ := hk.comp (continuous_pointIncl _ _)
    have h5 : a = resK j hj w := pullContinuousK_resK _ _ _ _ j hj (fun _ ↦ rfl) w
    have h6 : normalizerK n a = resK k₂ hk₂ w := by
      rw [h5]
      exact resK_resK j hj _ _ k₂ hk₂ (fun _ ↦ rfl) (fun _ ↦ rfl) w
    have h7 : atPoint (X := T) (s : S) s.2 z = resK k₃ hk₃ w :=
      pullContinuousK_resK k hk _ _ k₃ hk₃ (fun _ ↦ rfl) w
    have h8 : resK k₃ hk₃ w = resK k₂ hk₂ w := by
      conv_lhs => rw [← resK_conj (n : G)⁻¹ (fun _ ↦ rfl) f hf (fun _ ↦ rfl) w]
      exact resK_resK f hf k₃ hk₃ k₂ hk₂ (fun _ ↦ rfl) (fun x ↦ Prod.ext hn'.symm rfl) w
    rw [h7, h8, ← h6, eulerK_normalizerK]
    exact h n
  rw [coe_toEulerFixed, h1, h3, map_sum, Finset.sum_congr rfl fun s _ ↦ h4 s, Finset.sum_const,
    Finset.card_univ, Nat.card_eq_fintype_card]

end Transfer

/-! ### Kernel and image -/

section Main

variable [CompactSpace X] [T2Space X]

/-- An element of the kernel of the homomorphism to `(E_C⁻¹R(C) ⊗ K(X^C))^{WC}` is annihilated by
a multiple of the element of `R(G)` which belongs to `C`. -/
theorem exists_smul_cyclicElement_eq_zero (C : Subgroup G) [IsCyclic C] {x : ContinuousK G X}
    (hx : toEulerFixed C X x = 0) :
    ∃ N : ℕ, Nat.card G ^ N • cyclicElement C • x = 0 := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨S, _, _, _, _, _, s₀, hC⟩ := exists_transitive_set C
  have h1 : eulerK C _ (fixedKC X C (resSubgroupK X C x)) = 0 := by
    rw [fixedKC_resSubgroupK, ← coe_toEulerFixed, hx]
    rfl
  obtain ⟨e₁, he₁, h2⟩ := exists_smul_eq_zero_of_eulerK h1
  rw [← fixedKC_smul] at h2
  obtain ⟨e₂, he₂, h3⟩ := exists_euler_smul_eq_zero (isClosedEmbedding_fixedInclC (X := X) C)
    (range_fixedInclC C) h2
  obtain ⟨r, k, -, h4⟩ := exists_mul_euler_eq hc (mul_mem he₂ he₁)
  have h5 : sliceK X hC (sndK S (Nat.card C ^ k • cyclicElement C • x)) = 0 := by
    rw [sliceK_sndK, map_nsmul]
    have h6 : resSubgroupK X C (cyclicElement C • x) =
        repRingRes ℂ C.subtype (cyclicElement C) • resSubgroupK X C x := resK_smul _ _ _ _
    rw [h6, ← Nat.cast_smul_eq_nsmul (repRing ℂ C), smul_smul, Nat.cast_pow, ← h4, mul_comm,
      mul_comm r, ← mul_assoc, mul_comm, mul_smul, mul_smul (repRingRes ℂ C.subtype _), mul_smul,
      h3, smul_zero, smul_zero]
  have h6 := (sliceK_bijective (X := X) hC).1 (h5.trans (map_zero _).symm)
  have h7 : Nat.card C ^ k • Nat.card (fixedPoints C S) • cyclicElement C • x = 0 := by
    have h8 := congrArg (pushK X S) h6
    rw [map_zero, pushK_sndK, smul_comm, smul_smul, permClass_mul_cyclicElement, smul_assoc] at h8
    exact h8
  obtain ⟨d, hd⟩ : Nat.card C ^ k * Nat.card (fixedPoints C S) ∣ Nat.card G ^ (k + 1) := by
    rw [pow_succ]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (Subgroup.card_subgroup_dvd_card C) k)
      (card_fixedPoints_dvd hC)
  refine ⟨k + 1, ?_⟩
  rw [hd, mul_comm, mul_smul, mul_smul, h7, smul_zero]

theorem exists_toEulerFixed_eq (C : Subgroup G) [IsCyclic C] (y : eulerInvariants C X) :
    ∃ (N : ℕ) (x : ContinuousK G X), toEulerFixed C X x = Nat.card G ^ N • y ∧
      ∀ D : Subgroup G, IsCyclic D → OrbitType.mk D ≠ OrbitType.mk C → toEulerFixed D X x = 0 := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨S, _, _, _, _, _, s₀, hC⟩ := exists_transitive_set C
  obtain ⟨e₁, he₁, z, h1⟩ := exists_eulerK_eq (C := C) y.1
  obtain ⟨e₂, he₂, x₂, h2⟩ := exists_euler_smul_eq_pull
    (isClosedEmbedding_fixedInclC (X := X) C) (range_fixedInclC C) z
  obtain ⟨r, k, h3, -⟩ := exists_mul_euler_eq hc (mul_mem he₂ he₁)
  obtain ⟨w, hw⟩ := (sliceK_bijective (X := X) hC).2 (r • x₂)
  have h4 : eulerK C _ (fixedKC X C (sliceK X hC w)) = Nat.card C ^ k • (y : EulerK C _) := by
    have h5 : fixedKC X C x₂ = e₂ • z := h2
    rw [hw, fixedKC_smul, eulerK_smul, h5, eulerK_smul, h1, ← mul_assoc, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
      ← map_mul, ← map_mul, mul_assoc, h3, ← Nat.cast_pow, nsmul_eq_mul]
    congr 1
  have h5 := toEulerFixed_pushK hC w (by rw [h4]; exact nsmul_mem y.2 _)
  rw [h4, smul_smul] at h5
  obtain ⟨d, hd⟩ : Nat.card (fixedPoints C S) * Nat.card C ^ k ∣ Nat.card G ^ (k + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (Subgroup.card_subgroup_dvd_card C) k)
      (card_fixedPoints_dvd hC)
  refine ⟨k + 1 + 1, d • cyclicElement C • pushK X S w, Subtype.ext ?_, fun D hD h ↦ ?_⟩
  · rw [map_nsmul]
    change d • (toEulerFixed C X (cyclicElement C • pushK X S w) : EulerK C _) =
      Nat.card G ^ (k + 1 + 1) • (y : EulerK C (fixedPointsSet C X))
    rw [coe_toEulerFixed_smul, h5, algebraMap_res_cyclicElement hc, pow_succ, hd]
    have h6 : ((Nat.card G : EulerRing C) ⊗ₜ[ℤ] (1 : ComplexK (fixedPointsSet C X))) =
        ((Nat.card G : ℕ) : EulerK C (fixedPointsSet C X)) :=
      map_natCast (Algebra.TensorProduct.includeLeftRingHom (R := ℤ)
        (A := EulerRing C) (B := ComplexK (fixedPointsSet C X))) _
    rw [h6, ← nsmul_eq_mul, smul_smul, smul_smul]
    congr 1
    ring
  · obtain ⟨c', hc'⟩ := IsCyclic.exists_generator (α := D)
    rw [map_nsmul]
    have h6 : toEulerFixed D X (cyclicElement C • pushK X S w) = 0 := Subtype.ext (by
      rw [coe_toEulerFixed_smul, algebraMap_res_cyclicElement_of_ne hc' h, TensorProduct.zero_tmul,
        zero_mul]
      rfl)
    rw [h6]
    exact nsmul_zero d

variable (G X) in
/-- **The comparison homomorphism** from `K_G(X)` to the product of the rings
`(E_C⁻¹R(C) ⊗ K(X^C))^{WC}` over the conjugacy classes of cyclic subgroups `C`. -/
def eulerRestriction : ContinuousK G X →+* ∀ o : CyclicClass G, eulerInvariants o.1.out X :=
  RingHom.pi fun o ↦ toEulerFixed o.1.out X

/-- The kernel of the comparison homomorphism is annihilated by powers of the group order. -/
theorem exists_pow_smul_eq_zero {x : ContinuousK G X} (hx : eulerRestriction G X x = 0) :
    ∃ N : ℕ, Nat.card G ^ N • x = 0 := by
  have := Fintype.ofFinite (CyclicClass G)
  have h (o : CyclicClass G) : ∃ N : ℕ, Nat.card G ^ N • cyclicElement o.1.out • x = 0 :=
    have := o.2
    exists_smul_cyclicElement_eq_zero o.1.out (congrFun hx o)
  choose N hN using h
  have h1 (o : CyclicClass G) : Nat.card G ^ (∑ o, N o) • cyclicElement o.1.out • x = 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o), pow_add, mul_smul, hN, smul_zero]
  refine ⟨∑ o, N o + 1, ?_⟩
  rw [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul (repRing ℂ G) (Nat.card G), ← sum_cyclicElement,
    Finset.sum_smul, Finset.smul_sum]
  exact Finset.sum_eq_zero fun o _ ↦ h1 o

/-- Each element of the product has a multiple by a power of the group order in the image. -/
theorem exists_eulerRestriction_eq (y : ∀ o : CyclicClass G, eulerInvariants o.1.out X) :
    ∃ (N : ℕ) (x : ContinuousK G X), eulerRestriction G X x = Nat.card G ^ N • y := by
  have := Fintype.ofFinite (CyclicClass G)
  have h (o : CyclicClass G) := have := o.2; exists_toEulerFixed_eq o.1.out (y o)
  choose N x hN h0 using h
  refine ⟨∑ o, N o, ∑ o, Nat.card G ^ (∑ i ∈ Finset.univ.erase o, N i) • x o, funext fun o ↦ ?_⟩
  change toEulerFixed o.1.out X _ = _
  rw [map_sum, Finset.sum_eq_single o]
  · rw [map_nsmul, hN, smul_smul, ← pow_add, Finset.sum_erase_add _ _ (Finset.mem_univ o)]
    rfl
  · intro o' _ ho
    have h1 : OrbitType.mk o.1.out ≠ OrbitType.mk o'.1.out := by
      rw [OrbitType.mk_out, OrbitType.mk_out]
      exact fun h ↦ ho (Subtype.ext h.symm)
    rw [map_nsmul]
    exact (congrArg _ (h0 o' o.1.out o.2 h1)).trans (nsmul_zero _)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

variable (G X) in
/-- The comparison homomorphism after inversion of the group order. -/
def localizedEulerRestriction : LocalizedModule (cardPowers G) (ContinuousK G X) →ₗ[
    Localization (cardPowers G)] LocalizedModule (cardPowers G)
      (∀ o : CyclicClass G, eulerInvariants o.1.out X) :=
  LocalizedModule.map (cardPowers G) (eulerRestriction G X).toAddMonoidHom.toIntLinearMap

omit [CompactSpace X] [T2Space X] in
theorem localizedEulerRestriction_mk (x : ContinuousK G X) (s : cardPowers G) :
    localizedEulerRestriction G X (LocalizedModule.mk x s) =
      LocalizedModule.mk (eulerRestriction G X x) s :=
  LocalizedModule.map_mk _ _ _ _

theorem bijective_localizedEulerRestriction :
    Function.Bijective (localizedEulerRestriction G X) := by
  constructor
  · intro z w
    induction z, w using LocalizedModule.induction_on₂ with
    | h x y s t =>
      intro h
      rw [localizedEulerRestriction_mk, localizedEulerRestriction_mk] at h
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 h
      have h1 : eulerRestriction G X (u • t • x - u • s • y) = 0 := by
        rw [map_sub, sub_eq_zero]
        refine Eq.trans ?_ (hu.trans ?_)
        · exact (map_zsmul _ (u : ℤ) _).trans (congrArg _ (map_zsmul _ (t : ℤ) _))
        · exact ((map_zsmul _ (u : ℤ) _).trans (congrArg _ (map_zsmul _ (s : ℤ) _))).symm
      obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero h1
      refine LocalizedModule.mk_eq.2 ⟨⟨_, N, rfl⟩ * u, ?_⟩
      rw [mul_smul, mul_smul, ← sub_eq_zero, ← smul_sub]
      rw [← natCast_zsmul, Nat.cast_pow] at hN
      exact hN
  · intro z
    induction z using LocalizedModule.induction_on with
    | h f s =>
      obtain ⟨N, x, hx⟩ := exists_eulerRestriction_eq f
      refine ⟨LocalizedModule.mk x (⟨_, N, rfl⟩ * s), ?_⟩
      have hx' : eulerRestriction G X x = ((Nat.card G : ℤ) ^ N) • f := by
        rw [hx, ← natCast_zsmul, Nat.cast_pow]
      rw [localizedEulerRestriction_mk, hx']
      refine LocalizedModule.mk_eq.mpr ⟨1, congrArg _ ?_⟩
      exact (smul_smul (s : ℤ) ((Nat.card G : ℤ) ^ N) f).trans
        (congrArg (· • f) (mul_comm (s : ℤ) _))

variable (G X) in
/-- **IV(10.22), Exercise 10**, for a compact Hausdorff `G`-space `X`. Let `m` be the order of `G`.
The restrictions to the fixed point sets of the cyclic subgroups induce an isomorphism
`K_G(X)[1/m] ≅ (∏ (E_C⁻¹R(C) ⊗ K(X^C))^{WC})[1/m]`, where `C` runs through the conjugacy classes of
cyclic subgroups of `G`. -/
def eulerSplitting : LocalizedModule (cardPowers G) (ContinuousK G X) ≃ₗ[
    Localization (cardPowers G)] LocalizedModule (cardPowers G)
      (∀ o : CyclicClass G, eulerInvariants o.1.out X) :=
  LinearEquiv.ofBijective (localizedEulerRestriction G X) bijective_localizedEulerRestriction

end Main

end TopComb.BurnsideRing
