module

public import TopComb.CechBorel.Gysin
public import TopComb.CechBorel.SquaresPowers

@[expose] public section

/-!
# Classes that restrict nontrivially to the fixed set of an involution

Let `G = {1, T}` have order two and act on a finitistic paracompact Hausdorff space `X` with fixed
set `F`, and let `A ⊆ X` be closed and invariant. The class `Q(a)` of `a ∈ Ȟⁿ(X, A; ℤ₂)` gives
conditions for `a|F ≠ 0`.

* `CechBorel.toCech_transfer_two`: the transfer followed by the restriction to the fibre is
  `1 + T^*`.
* `CechBorel.restrict_ne_zero_of_totallyNonhomologous`: if `(X, A)` is totally nonhomologous to
  zero and `a² ≠ 0`, then `a|F ≠ 0` (Bredon, *Introduction to Compact Transformation Groups*,
  Corollary VII.7.3, p. 407).
* `CechBorel.restrict_ne_zero_of_cup_smul_ne_zero`: if `Ȟⁱ(X, A; ℤ₂) = 0` for `i > 2n`, `T^*` is the
  identity on `Ȟ²ⁿ(X, A; ℤ₂)` and `a ∪ T^*a ≠ 0`, then `a|F ≠ 0` (Bredon, Theorem VII.7.4, p. 407).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Additive

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G₁ X] [MulAction G₂ Y] {α : G₁ →* G₂} {f : X → Y}
  {R : Type v} [CommRing R] {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁}
  {ρ₂ : Representation R G₂ M₂} {A B : Set X} {A' B' : Set Y}

/-- **The induced maps are additive in the map of coefficients.** -/
theorem cohomologyInMap_add_coeff (hf : Continuous f) (hfe : ∀ g x, f (g • x) = α g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (φ ψ χ : CoeffHom α ρ₂ ρ₁)
    (h : ∀ m, χ.toLinearMap m = φ.toLinearMap m + ψ.toLinearMap m) (n : ℕ)
    (x : cohomologyIn A' B' ρ₂ n) :
    (cohomologyInMap α hf hfe hA hB χ n).hom x =
      (cohomologyInMap α hf hfe hA hB φ n).hom x + (cohomologyInMap α hf hfe hA hB ψ n).hom x := by
  obtain ⟨𝒰, x, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong hf hfe 𝒰
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  have e : ∀ ω : CoeffHom α ρ₂ ρ₁, (cohomologyInMap α hf hfe hA hB ω n).hom
      ((toCohomologyIn A' B' ρ₂ n 𝒰).hom (cocycleClass _ _ ρ₂ n c)) =
        (toCohomologyIn A B ρ₁ n (comapAlong α hf hfe 𝒰)).hom (cocycleClass _ _ ρ₁ n
          (cocyclesMap α (Prod.map p α) hp.map_borelVertex_smul (hp.carries hA) (hp.carries hB)
            ω.toLinearMap ω.map_smul' n c)) := fun ω =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (toCohomologyIn_cohomologyInMap hf hfe hp hA hB ω n)) _).trans
        (congrArg _ (tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ n c))
  rw [e, e, e, ← map_add, ← map_add]
  exact congrArg _ (congrArg _ (Subtype.ext (Subtype.ext (funext fun w => h _))))

end Additive

section Transfer

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
  (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)

include hT in
/-- **The transfer and the restriction to the fibre**: `i^*(τ(b)) = b + T^*b`, for the transfer
`τ : Ȟⁿ(X, A; ℤ₂) → Ȟⁿ_G(X, A; ℤ₂)`. -/
theorem toCech_transfer_two (n : ℕ) (b : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n) :
    (toCech (G := G) A (Fp.{u} 2) n).hom ((transfer 2 A hA hG n).hom b) =
      b + (smulCohomologyMap (Fp.{u} 2) n hA T).hom b := by
  classical
  have := finite_of_card hG
  let _ := Fintype.ofFinite G
  obtain ⟨x, rfl⟩ := exists_shapiroIso_eq (G := G) hA b
  have h₁ : (transfer 2 A hA hG n).hom ((shapiroIso (G := G) A hA (Fp.{u} 2) n).hom.hom x) =
      (coeffCohomologyMap Set.univ A (sumCoeff.{u} 2 G) n).hom x :=
    congrArg (coeffCohomologyMap Set.univ A (sumCoeff.{u} 2 G) n).hom
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (shapiroIso (G := G) A hA (Fp.{u} 2) n).hom_inv_id) x)
  have hsum : ∀ φ : G → Fp.{u} 2, (sumCoeff.{u} 2 G).toLinearMap φ = φ 1 + φ T := fun φ => by
    refine (sumCoeff_apply 2 G φ).trans ?_
    rw [← Finset.sum_pair (Ne.symm hT)]
    refine Finset.sum_congr (Finset.eq_univ_of_card _ ?_).symm fun _ _ => rfl
    rw [Finset.card_pair (Ne.symm hT), ← Nat.card_eq_fintype_card, hG]
  rw [h₁, ← cohomologyInMap_eq_coeffCohomologyMap, ← trivialGroupIso_evalAt hA T]
  have h₂ := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G)
    (f := (id : X → X)) (f' := (id : X → X)) (A := Set.univ) (A' := Set.univ) (A'' := Set.univ)
    (B := A) (B' := A) (B'' := A) continuous_id (fun _ x => (one_smul G x).symm) continuous_id
    (fun _ _ => rfl) continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
    subset_rfl subset_rfl subset_rfl subset_rfl (sumCoeff.{u} 2 G)
    (CoeffHom.ofTrivial (M₂ := Fp.{u} 2) (1 : PUnit.{1} →* G) LinearMap.id) n
  have h₃ := cohomologyInMap_add_coeff (α := (1 : PUnit.{1} →* G)) (f := (id : X → X))
    (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) continuous_id
    (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl (evalAt.{u} PUnit.{1} 1)
    (evalAt.{u} PUnit.{1} T) (CoeffHom.comp (CoeffHom.ofTrivial (M₂ := Fp.{u} 2)
      (1 : PUnit.{1} →* G) LinearMap.id) (sumCoeff.{u} 2 G)) hsum n x
  have h₄ := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₂) x).symm.trans h₃
  exact (congrArg (trivialGroupIso A (Fp.{u} 2) n).hom.hom h₄).trans (map_add _ _ _)

end Transfer

section Restriction

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {A : Set X} (hA' : ∀ g : G, g • A ⊆ A)
  (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)

theorem zmod_two_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- There is a nonzero class in `H¹(BG; ℤ₂)`. -/
theorem exists_generator_two (hG : Nat.card G = 2) :
    ∃ (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g), sOne.{u} 2 hG g hg ≠ 0 := by
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact ⟨g, hg, sOne_ne_zero 2 hG g hg⟩

/-- **If `j^*Q(a) ≠ 0`, then `a|F ≠ 0`.** -/
theorem restrict_ne_zero_of_fixedRestriction_ne_zero {n N : ℕ} (hN : n + n = N)
    {a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n}
    (h : (fixedRestriction (G := G) A (Fp.{u} 2) N).hom (steenrodClass A hA' hG hT n N a) ≠ 0) :
    (cechFixedRestriction G A n).hom a ≠ 0 := fun h0 => h <| by
  obtain ⟨g, hg, ht⟩ := exists_generator_two.{u} hG
  rw [fixedRestriction_steenrodClass hA' hG hT ht hN, h0]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zero, map_zero, map_zero]

variable [ParacompactSpace X] (hA : IsClosed A) (hX : Finitistic X)

include hG hA' hA hX

/-- **Squares in the totally nonhomologous case** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary VII.7.3, p. 407, for pairs): if `(X, A)` is totally nonhomologous to zero, every
`a ∈ Ȟⁿ(X, A; ℤ₂)` with `a² ≠ 0` restricts nontrivially to the fixed set. -/
theorem restrict_ne_zero_of_totallyNonhomologous (hTn : TotallyNonhomologous (G := G) 2 A)
    {n N : ℕ} (hN : n + n = N) {a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n}
    (ha : Cech.cup (smulPairing (ZMod 2) (Fp.{u} 2))
      (Set.subset_union_left (s := A) (t := A)) hN a a ≠ 0) :
    (cechFixedRestriction G A n).hom a ≠ 0 := by
  have : Finite G := finite_of_card hG
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨T, hT⟩ := exists_ne (1 : G)
  refine restrict_ne_zero_of_fixedRestriction_ne_zero hA' hG hT hN fun h => ha ?_
  have h₀ : steenrodClass A hA' hG hT n N a = 0 :=
    (fixedRestriction_localization 2 hG A hA hA' hX).2 hTn N (h.trans (map_zero _).symm)
  have h₁ := toCech_steenrodClass hA' hG hT hN a
  rw [h₀, map_zero, smulCohomologyMap_eq_id 2 hA' hTn] at h₁
  exact h₁.symm

include hT in
/-- **A condition for fixed points** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VII.7.4, p. 407, for pairs): suppose that `Ȟⁱ(X, A; ℤ₂) = 0` for `i > 2n` and that `T^*` is
the identity on `Ȟ²ⁿ(X, A; ℤ₂)`. If `a ∈ Ȟⁿ(X, A; ℤ₂)` satisfies `a ∪ T^*a ≠ 0`, then `a|F ≠ 0`. -/
theorem restrict_ne_zero_of_cup_smul_ne_zero {n N : ℕ} (hN : n + n = N)
    (hm : ∀ i > N, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} 2) i))
    (hTN : ∀ x, (smulCohomologyMap (Fp.{u} 2) N hA' T).hom x = x)
    {a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n}
    (ha : Cech.cup (smulPairing (ZMod 2) (Fp.{u} 2)) (Set.subset_union_left (s := A) (t := A)) hN a
      ((smulCohomologyMap (Fp.{u} 2) n hA' T).hom a) ≠ 0) :
    (cechFixedRestriction G A n).hom a ≠ 0 := by
  obtain ⟨g, hg, -⟩ := exists_generator_two.{u} hG
  have h₁ : act Set.univ A (trivialCoeff G (Fp.{u} 2)) (Nat.add_comm 1 N) (sOne 2 hG g hg)
      (steenrodClass A hA' hG hT n N a) ≠ 0 := fun h => ha <| by
    obtain ⟨b, hb⟩ := ((exact_gysin_two_transfer 2 hG g hg A rfl N hA').2 _).1 h
    rw [← toCech_steenrodClass hA' hG hT hN a, ← hb, toCech_transfer_two hA' hG hT, hTN,
      zmod_two_add_self]
  refine restrict_ne_zero_of_fixedRestriction_ne_zero hA' hG hT hN fun h => h₁ ?_
  refine ((fixedRestriction_localization 2 hG A hA hA' hX).1 N hm (N + 1) (Nat.lt_succ_self N)).1 ?_
  rw [map_zero]
  exact (toFixedSpace_act _ _ _ _ (Nat.add_comm 1 N) _ _).trans ((congrArg _ h).trans (map_zero _))

end Restriction

/-- A nonzero class of the fixed set gives a fixed point. -/
theorem nonempty_fixedPoints_of_ne_zero {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
    [MulAction G X] {A : Set X} {n : ℕ} {a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n}
    (h : (cechFixedRestriction G A n).hom a ≠ 0) : (MulAction.fixedPoints G X).Nonempty := by
  by_contra h'
  have : IsEmpty (fixedSub G X) := ⟨fun x => h' ⟨x.1, x.2⟩⟩
  have h₁ := rankENat_cohomology_of_isEmpty 2 (X := fixedSub G X) (Subtype.val ⁻¹' A) n
  have := rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 h₁)
  exact h (Subsingleton.elim _ _)

end TopComb.CechBorel
