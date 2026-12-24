module

public import TopComb.CechBorel.DualityFixed
public import TopComb.CechBorel.DualityComponents

/-!
# Fixed point sets of actions on Poincaré duality pairs

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.6.1 (p. 401), for the group
`ℤ_p`: if `(X, A)` is a finitistic Poincaré duality pair over `ℤ_p` of formal dimension `n` with an
action of `ℤ_p` such that `X` is totally nonhomologous to zero in the Borel construction, then for
every component `F₀` of the fixed point set `F` the pair `(F₀, F₀ ∩ A)` is a Poincaré duality pair
over `ℤ_p` of a formal dimension `r ≤ n`, with `n − r` even for `p ≠ 2`, and if `r = n`, then `F` is
connected and the restrictions `Ȟ^*(X) → Ȟ^*(F)` and `Ȟ^*(X, A) → Ȟ^*(F, F ∩ A)` are isomorphisms
(`CechBorel.isPoincareDualityPair_fixedPoints`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb

universe u

/-- **Injectivity from the top degree**: a map `f : (Y, B) → (X, A)` to a Poincaré duality pair that
is injective on `Ȟⁿ(X, A; k)`, for the formal dimension `n`, is injective on `Ȟ^*(X; k)` and on
`Ȟ^*(X, A; k)`. -/
theorem Cech.IsPoincareDualityPair.injective_relMap {k : Type} [Field k] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} {n : ℕ}
    (hP : IsPoincareDualityPair k X A n) {f : Y → X} (hf : Continuous f) (hAB : B ⊆ f ⁻¹' A)
    (h : Function.Injective (relMap (k := k) hf hAB n)) (i : ℕ) :
    Function.Injective (groupMap (R := k) hf i) ∧
      Function.Injective (relMap (k := k) hf hAB i) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_,
    (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
  · by_contra hne
    obtain ⟨j, hj, x, hx⟩ := hP.exists_pairCup_ne_zero' hne
    refine hx (h (Eq.trans ?_ (map_zero _).symm))
    rw [relMap_cup, ha, map_zero, LinearMap.zero_apply]
  · by_contra hne
    obtain ⟨j, hj, a, ha⟩ := hP.exists_pairCup_ne_zero hne
    refine ha (h (Eq.trans ?_ (map_zero _).symm))
    rw [relMap_cup, hx, map_zero]

/-- Injective linear maps `Vᵢ → Wᵢ` with `∑_{i ≤ n} dim Wᵢ = ∑_{i ≤ n} dim Vᵢ` are bijective, if
the spaces are zero for `i > n`. -/
theorem bijective_of_sum_finrank_eq {k : Type*} [Field k] {V W : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] {f : ∀ i, V i →ₗ[k] W i} (hf : ∀ i, Function.Injective (f i)) {n : ℕ}
    (h : ∑ i ∈ Finset.range (n + 1), finrank k (W i) =
      ∑ i ∈ Finset.range (n + 1), finrank k (V i))
    (hW : ∀ i > n, Subsingleton (W i)) (hfin : ∀ i, FiniteDimensional k (W i)) (i : ℕ) :
    Function.Bijective (f i) := by
  by_cases hi : i ≤ n
  · have : FiniteDimensional k (V i) := Module.Finite.of_injective _ (hf i)
    have e := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      LinearMap.finrank_le_finrank_of_injective (hf i)).1 h.symm i
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact ⟨hf i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).1 (hf i)⟩
  · have := hW i (not_le.1 hi)
    exact ⟨hf i, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

namespace CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X]

/-- **The action on the fixed point set**, which is trivial. -/
@[implicit_reducible]
def fixedAction (G : Type) [Group G] (X : Type u) [MulAction G X] :
    MulAction G (MulAction.fixedPoints G X) :=
  inferInstanceAs (MulAction G (fixedSub G X))

attribute [local instance] fixedAction

omit [TopologicalSpace X] [ContinuousConstSMul G X] [T2Space X] in
theorem fixedAction_smul (g : G) (x : MulAction.fixedPoints G X) : g • x = x :=
  fixedSub_smul g x

omit [TopologicalSpace X] [ContinuousConstSMul G X] [T2Space X] in
theorem val_smul_fixed (g : G) (x : MulAction.fixedPoints G X) :
    ((g • x : MulAction.fixedPoints G X) : X) = g • (x : X) :=
  rfl

variable [ParacompactSpace X] (hX : Finitistic X) {n : ℕ}

include hG hX in
/-- **Theorem VII.1.5 for the inclusion of the fixed point set** (Bredon, *Introduction to Compact
Transformation Groups*, p. 374). -/
theorem bijective_pairPull_fixed {A : Set X} (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hn : ∀ i > n, Subsingleton (PairGroup (ZMod p) X A i)) (m : ℕ) (hm : m > n) :
    Function.Bijective (pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X)
      continuous_subtype_val val_smul_fixed (subset_refl (Subtype.val ⁻¹' A)) m) := by
  have := finite_of_card hG
  have key : ∀ (B : Set (MulAction.fixedPoints G X)) (hB : B ⊆ Subtype.val ⁻¹' A),
      B = Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X) → Function.Bijective
        (pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X)
          continuous_subtype_val val_smul_fixed hB m) := by
    rintro _ hB rfl
    have h := (fixedIso (G := G) p A m).toLinearEquiv.bijective.comp
      (bijective_toFixed p hG A hA hA' n hn hX m hm)
    refine (congrArg Function.Bijective (funext fun z => ?_)).mp h
    have e := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
      (f := (Subtype.val : fixedSub G X → X)) (f' := (id : X → X)) (A := Set.univ)
      (A' := MulAction.fixedPoints G X) (A'' := Set.univ)
      (B := Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X))
      (B' := A ∩ MulAction.fixedPoints G X) (B'' := A) continuous_subtype_val (fun _ _ => rfl)
      continuous_id (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) (fun a _ => a.2)
      subset_rfl (Set.subset_univ _) Set.inter_subset_left (Set.subset_univ _) hB
      (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.id _) m
    rw [cohomologyInMap_eq_restrict] at e
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) z).symm
  exact key _ _ (Set.ext fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩)

variable {A : Set X} (hP : IsPoincareDualityPair (ZMod p) X A n) (hA : ∀ g : G, g • A ⊆ A)
  (hT : TotallyNonhomologous (G := G) p (∅ : Set X))

/-- The fixed point set is paracompact. -/
instance paracompactSpace_fixedPoints : ParacompactSpace (MulAction.fixedPoints G X) :=
  TauCeti.isClosed_fixedPoints_of_continuousConstSMul.isClosedEmbedding_subtypeVal.paracompactSpace

include hG hX hP hA hT in
/-- **Theorem VII.6.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 401), for the
group `ℤ_p`. Let `X` be a finitistic paracompact Hausdorff space with an action of a group `G` of
prime order `p` and let `A` be an invariant subset such that `(X, A)` is a Poincaré duality pair
over `ℤ_p` of formal dimension `n`. Assume that `X` is totally nonhomologous to zero in the Borel
construction. Let `F₀` be the component of a point `x` of the fixed point set `F`. Then `F₀` is open
in `F` and `(F₀, F₀ ∩ A)` is a Poincaré duality pair over `ℤ_p` of a formal dimension `r ≤ n`. If
`p ≠ 2`, then `n − r` is even. If `r = n`, then `F` is connected and the restrictions
`Ȟⁱ(X; ℤ_p) → Ȟⁱ(F; ℤ_p)` and `Ȟⁱ(X, A; ℤ_p) → Ȟⁱ(F, F ∩ A; ℤ_p)` are isomorphisms. -/
theorem isPoincareDualityPair_fixedPoints (x : MulAction.fixedPoints G X) :
    IsClopen (connectedComponent x) ∧ ∃ r ≤ n,
      IsPoincareDualityPair (ZMod p) (connectedComponent x)
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) r ∧ (p ≠ 2 → Even (n - r)) ∧
      (r = n → ConnectedSpace (MulAction.fixedPoints G X) ∧ ∀ i,
        Function.Bijective (relMap (k := ZMod p) (X := MulAction.fixedPoints G X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' (∅ : Set X))) i) ∧
        Function.Bijective (relMap (k := ZMod p) (X := MulAction.fixedPoints G X)
          continuous_subtype_val (subset_refl (Subtype.val ⁻¹' A)) i)) := by
  have hY := fixedAction_smul (G := G) (X := X)
  have hJ := bijective_pairPull_fixed hG hX hP.isClosed hA hP.subsingleton
  have hJ' := bijective_pairPull_fixed hG hX isClosed_empty (smul_empty_subset (G := G))
    hP.subsingleton_absolute
  have hB : IsClosed (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) :=
    hP.isClosed.preimage continuous_subtype_val
  have hfin := finiteDimensional_of_bijective_pull hY hG continuous_subtype_val val_smul_fixed hP
    hJ'
  have hC : IsClopen (connectedComponent x) :=
    isClopen_connectedComponent_of_finite (k := ZMod p) x
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hV := subsingleton_fixed_of_large p hG A hP.isClosed hA hX n hP.subsingleton
  have hfinr := finiteDimensional_relative_of_bijective_pull hY hG continuous_subtype_val
    val_smul_fixed (subset_refl _) hP hA hJ
  have hs := fun i => surjective_groupMap_of_isClopen (R := ZMod p) hC ⟨x, mem_connectedComponent⟩ i
  obtain ⟨r, hrn, hr, o, ho, ho0⟩ := exists_isPoincareDualityPair_of_socle (k := ZMod p)
    (Y := connectedComponent x) (B := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) (n := n)
    (hB.preimage continuous_subtype_val) (fun i => Module.Finite.of_surjective _ (hs i))
    (fun i hi => by
      have := hV i hi
      exact (injective_extendZero (k := ZMod p) hB hC i).subsingleton)
    (fun {q r} hq hr hqr {b o} hb ho ho0 => socle_eq_zero_of_ne hY hG continuous_subtype_val
      val_smul_fixed (subset_refl _) hP hA hT hJ hB hC hq hr hqr hb ho ho0)
    (fun {r} hr {b o} hb ho ho0 => socle_eq_smul hY hG continuous_subtype_val val_smul_fixed
      (subset_refl _) hP hA hT hJ hB hC hr hb ho ho0)
    (fun hu => exists_product_ne_zero hY hG continuous_subtype_val val_smul_fixed (subset_refl _)
      hP hA hT hJ hJ' hB hC hu)
  refine ⟨hC, r, hrn, hr, fun hp => even_sub_of_socle hY hG continuous_subtype_val val_smul_fixed
    (subset_refl _) hP hA hT hJ hB hC hp hrn ho ho0, ?_⟩
  rintro rfl
  -- the restriction to `F₀` is injective
  have hcont : Continuous fun y : connectedComponent x => (y.1.1 : X) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hsurj : Function.Surjective (relMap (k := ZMod p) (Y := X) (B := A)
      (A := Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) hcont (subset_refl _) r) := fun v => by
    obtain ⟨a, ha⟩ := surjective_relMap_top hY hG continuous_subtype_val val_smul_fixed
      (subset_refl _) hP hA hT hJ (extendZero hB hC r v)
    refine ⟨a, (relMap_comp continuous_subtype_val continuous_subtype_val hcont (subset_refl _)
      (subset_refl _) (subset_refl _) a).trans ?_⟩
    rw [ha]
    exact restrict_extendZero hB hC v
  have := hP.finite_top
  have := hr.finite_top
  have hinj := hP.injective_relMap hcont (subset_refl _)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hP.finrank_top.trans hr.finrank_top.symm)).2 hsurj)
  have hinj₁ : ∀ i, Function.Injective (relMap (k := ZMod p) (X := MulAction.fixedPoints G X)
      continuous_subtype_val (subset_refl (Subtype.val ⁻¹' (∅ : Set X))) i) := fun i a b h =>
    (hinj i).1 ((relMap_comp continuous_subtype_val continuous_subtype_val hcont
      (subset_refl _) (subset_refl _) (subset_refl _) a).trans ((congrArg _ h).trans
        (relMap_comp continuous_subtype_val continuous_subtype_val hcont
          (subset_refl _) (subset_refl _) (subset_refl _) b).symm))
  have hinj₂ : ∀ i, Function.Injective (relMap (k := ZMod p) (X := MulAction.fixedPoints G X)
      continuous_subtype_val (subset_refl (Subtype.val ⁻¹' A)) i) := fun i a b h =>
    (hinj i).2 ((relMap_comp continuous_subtype_val continuous_subtype_val hcont
      (subset_refl _) (subset_refl _) (subset_refl _) a).trans ((congrArg _ h).trans
        (relMap_comp continuous_subtype_val continuous_subtype_val hcont
          (subset_refl _) (subset_refl _) (subset_refl _) b).symm))
  have hT' := totallyNonhomologous_pair hG hP hA hT
  have hfr := hP.finite_relative
  have hfa := hP.finite
  -- the sums of the ranks agree
  have hr₁ := bijective_of_sum_finrank_eq hinj₁
    ((sum_finrank_fixed_eq_iff p hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX r
      hP.subsingleton_absolute).2 hT) (subsingleton_fixed_of_large p hG ∅
        isClosed_empty (smul_empty_subset (G := G)) hX r hP.subsingleton_absolute) hfin
  have hr₂ := bijective_of_sum_finrank_eq hinj₂
    ((sum_finrank_fixed_eq_iff p hG A hP.isClosed hA hX r hP.subsingleton).2 hT')
    hV hfinr
  refine ⟨?_, fun i => ⟨hr₁ i, hr₂ i⟩⟩
  -- the complement of `F₀` is empty
  have hF := hfin 0
  have hfC : ∀ i, FiniteDimensional (ZMod p) (PairGroup (ZMod p) (connectedComponent x) ∅ i) :=
    hr.finite
  have hle : finrank (ZMod p) (PairGroup (ZMod p) X ∅ 0) ≤
      finrank (ZMod p) (PairGroup (ZMod p) (connectedComponent x) ∅ 0) :=
    LinearMap.finrank_le_finrank_of_injective (hinj 0).1
  have heq : finrank (ZMod p) (PairGroup (ZMod p) X ∅ 0) =
      finrank (ZMod p) (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ 0) :=
    (LinearEquiv.ofBijective _ (hr₁ 0)).finrank_eq
  let e := clopenEquiv (k := ZMod p) isClosed_empty hC 0
  have h₁ : FiniteDimensional (ZMod p) (PairGroup (ZMod p) (connectedComponent x)
      (Subtype.val ⁻¹' ∅) 0) := hfC 0
  have h₂ : FiniteDimensional (ZMod p) (PairGroup (ZMod p) ↥(connectedComponent x)ᶜ
      (Subtype.val ⁻¹' ∅) 0) := Module.Finite.of_surjective
        (LinearMap.snd _ _ _ ∘ₗ e.toLinearMap) (Prod.snd_surjective.comp e.surjective)
  have h₃ := e.finrank_eq
  rw [finrank_prod] at h₃
  have h₄ : finrank (ZMod p) (PairGroup (ZMod p) ↥(connectedComponent x)ᶜ (Subtype.val ⁻¹' ∅) 0) =
      0 := by
    have : finrank (ZMod p) (PairGroup (ZMod p) (connectedComponent x) (Subtype.val ⁻¹' ∅) 0) =
      finrank (ZMod p) (PairGroup (ZMod p) (connectedComponent x) ∅ 0) := rfl
    omega
  have h₅ := finrank_zero_iff.1 h₄
  have h₆ : connectedComponent x = Set.univ := by
    by_contra hne
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
    have : Nonempty ↥(connectedComponent x)ᶜ := ⟨⟨y, hy⟩⟩
    exact one_ne_zero_of_nonempty (k := ZMod p) (Y := ↥(connectedComponent x)ᶜ)
      (@Subsingleton.elim _ h₅ _ _)
  exact connectedSpace_iff_univ.2 (h₆ ▸ isConnected_connectedComponent)

end CechBorel

end TopComb
