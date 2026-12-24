module

public import TopComb.AdditiveInvariant.PointedClasses.ConeComplex
public import TopComb.AdditiveInvariant.PointedClasses.ConeInvariance
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointHomology
public import TopComb.EquivariantHomotopy.FamilyHomology.Halo
public import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated homology of mapping cones

Let `h` be an equivariant homology theory for pairs of `G`-spaces.

* `GHomologyTheory.bijective_map_of_isQuotientMap`: excision for a relative homeomorphism: if
  `A ⊆ X` is a closed `G`-cofibration and `Y` is obtained from `B` by attaching `X` along a map
  `A → B`, then `h(X, A) ≅ h(Y, B)`.
* `GHomologyTheory.IsFinitelyGenerated`: the groups `h_q(X, A)` are finitely generated for all `q`;
  if this holds for two of the three pairs `A`, `X` and `(X, A)`, then also for the third.
* `GHomologyTheory.isFinitelyGenerated_cone`: if the groups of `X`, `Y` and of the point are
  finitely generated, so are those of the mapping cone of a pointed `G`-map `f : X → Y`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval Function

namespace TopComb

universe u v

namespace GHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G] (h : GHomologyTheory.{v} G)

/-! ### Excision for relative homeomorphisms -/

section Excision

variable {P Q : GTopPair G} (φ : P ⟶ Q)

/-- Excision for a map of pairs with compatible halo retractions which is a closed embedding on the
set `{u ≥ 1/4}` with image `{u' ≥ 1/4}`. -/
theorem bijective_map_of_halo (u : C(P.carrier, ℝ)) (R : C(I × P.carrier, P.carrier))
    (u' : C(Q.carrier, ℝ)) (R' : C(I × Q.carrier, Q.carrier))
    (hu : ∀ (g : G) x, u (g • x) = u x) (hu0 : ∀ x ∈ P.sub, u x = 0)
    (hRG : ∀ t (g : G) x, R (t, g • x) = g • R (t, x)) (hR0 : ∀ x, R (0, x) = x)
    (hRA : ∀ t, ∀ x ∈ P.sub, R (t, x) ∈ P.sub) (hR1 : ∀ x, u x < 1 → R (1, x) ∈ P.sub)
    (hu' : ∀ (g : G) x, u' (g • x) = u' x) (hu0' : ∀ x ∈ Q.sub, u' x = 0)
    (hRG' : ∀ t (g : G) x, R' (t, g • x) = g • R' (t, x)) (hR0' : ∀ x, R' (0, x) = x)
    (hRA' : ∀ t, ∀ x ∈ Q.sub, R' (t, x) ∈ Q.sub) (hR1' : ∀ x, u' x < 1 → R' (1, x) ∈ Q.sub)
    (huu : ∀ x, u' (φ.toMap x) = u x) (hRR : ∀ t x, R' (t, φ.toMap x) = φ.toMap (R (t, x)))
    (hemb : IsClosedEmbedding fun x : {x | 1 / 4 ≤ u x} ↦ φ.toMap x.1)
    (hsurj : ∀ y, 1 / 4 ≤ u' y → ∃ x, φ.toMap x = y) (q : ℤ) : Bijective (h.map q φ) := by
  let O : SubMulAction G P.carrier := haloSub u hu
  let O' : SubMulAction G Q.carrier := haloSub u' hu'
  let S : SubMulAction G P.carrier := ⟨{x | 1 / 4 ≤ u x}, fun g x hx ↦ by
    change _ ≤ u (g • x)
    rwa [hu]⟩
  let S' : SubMulAction G Q.carrier := ⟨{x | 1 / 4 ≤ u' x}, fun g x hx ↦ by
    change _ ≤ u' (g • x)
    rwa [hu']⟩
  have hPO : P.sub ≤ O := fun x hx ↦ by
    change u x < 1
    rw [hu0 x hx]
    exact one_pos
  have hQO : Q.sub ≤ O' := fun x hx ↦ by
    change u' x < 1
    rw [hu0' x hx]
    exact one_pos
  let r : EquivariantMap G P.carrier P.carrier := ⟨⟨fun x ↦ R (1, x), by fun_prop⟩, hRG 1⟩
  let r' : EquivariantMap G Q.carrier Q.carrier := ⟨⟨fun x ↦ R' (1, x), by fun_prop⟩, hRG' 1⟩
  -- excision of the sets `{u < 1/4}`
  have hexc : ∀ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
      (w : C(Z, ℝ)) (T O : SubMulAction G Z), (∀ x, x ∈ T ↔ 1 / 4 ≤ w x) →
      (∀ x, x ∈ O ↔ w x < 1) → Bijective (h.map q (GTopPair.withinToPair T O)) := by
    intro Z _ _ _ w T O hT hO
    refine h.excision q ⟨Z, O⟩ T ?_
    have hOo : IsOpen (O : Set Z) := by
      have : (O : Set Z) = {x | w x < 1} := Set.ext hO
      rw [this]
      exact isOpen_lt w.continuous continuous_const
    rw [hOo.interior_eq]
    refine (closure_minimal (t := {x | w x ≤ 1 / 4}) (fun x hx ↦ ?_)
      (isClosed_le w.continuous continuous_const)).trans fun x hx ↦ (hO x).2 ?_
    · exact (not_le.1 fun hx' ↦ hx ((hT x).2 hx')).le
    · have hx : w x ≤ 1 / 4 := hx
      linarith
  have hSS : ∀ x ∈ S, φ.toMap x ∈ S' := fun x hx ↦ by
    change _ ≤ u' _
    rw [huu]
    exact hx
  have hOO : ∀ x ∈ O, φ.toMap x ∈ O' := fun x hx ↦ by
    change u' _ < _
    rw [huu]
    exact hx
  -- the inverse of `S → S'`
  have hbij : Bijective fun x : S ↦ (⟨φ.toMap x, hSS x x.2⟩ : S') := by
    refine ⟨fun x x' hx ↦ hemb.injective (congrArg Subtype.val hx), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj y y.2
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change _ ≤ u x
    rw [← huu, hx]
    exact y.2
  let e : S ≃ₜ S' := (Equiv.ofBijective _ hbij).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.1 hemb.isInducing)
  have heφ : ∀ x : S, (e x : Q.carrier) = φ.toMap x := fun _ ↦ rfl
  let f₀ : GTopPair.within S O ⟶ GTopPair.within S' O' :=
    GTopPair.withinMap φ.toMap hSS fun x _ hx ↦ hOO x hx
  have hf₀ : Bijective (h.map q f₀) := by
    refine h.bijective_map_of_inverse q f₀ ⟨⟨⟨fun y ↦ e.symm y, e.symm.continuous⟩, fun g y ↦ ?_⟩,
      fun y hy ↦ ?_⟩ (fun x ↦ e.symm_apply_apply x) fun y ↦ e.apply_symm_apply y
    · refine e.injective (Subtype.ext ?_)
      change (e (e.symm (g • y)) : Q.carrier) = φ.toMap (g • (e.symm y : S).1)
      rw [e.apply_symm_apply, φ.toMap.map_smul, ← heφ, e.apply_symm_apply]
      rfl
    · change u (e.symm y).1 < 1
      rw [← huu, ← heφ, e.apply_symm_apply]
      exact hy
  let ψ : (⟨P.carrier, O⟩ : GTopPair G) ⟶ ⟨Q.carrier, O'⟩ := ⟨φ.toMap, hOO⟩
  have hψ : Bijective (h.map q ψ) := by
    have h1 := hexc u S O (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl
    have h2 := (hexc u' S' O' (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl).comp hf₀
    have h3 : h.map q (GTopPair.withinToPair S' O') ∘ h.map q f₀ =
        h.map q ψ ∘ h.map q (GTopPair.withinToPair S O) := by
      funext z
      rw [comp_apply, comp_apply, map_map, map_map]
      rfl
    rw [h3] at h2
    exact (Bijective.of_comp_iff _ h1).1 h2
  refine bijective_of_retract
    (i := h.map q (GTopPair.changeSub hPO))
    (r := h.map q (⟨r, hR1⟩ : (⟨P.carrier, O⟩ : GTopPair G) ⟶ P))
    (j := h.map q (GTopPair.changeSub hQO))
    (s := h.map q (⟨r', hR1'⟩ : (⟨Q.carrier, O'⟩ : GTopPair G) ⟶ Q)) ?_ ?_ ?_ ?_ hψ
  · exact h.map_map_of_gHomotopic q (GTopPair.GHomotopic.symm
      ⟨R, hR0, fun _ ↦ rfl, hRG, hRA⟩)
  · exact h.map_map_of_gHomotopic q (GTopPair.GHomotopic.symm
      ⟨R', hR0', fun _ ↦ rfl, hRG', hRA'⟩)
  · intro a
    rw [map_map, map_map]
    rfl
  · intro a
    rw [map_map, map_map]
    refine congrArg (fun k : (⟨P.carrier, O⟩ : GTopPair G) ⟶ Q ↦ h.map q k a)
      (GTopPair.hom_ext fun x ↦ ?_)
    exact (hRR 1 x).symm

/-- **Excision for relative homeomorphisms.** Let `(X, A)` be a pair such that `A ⊆ X` is a
`G`-cofibration, and let `φ : (X, A) → (Y, B)` be a map of pairs which is injective outside `A`,
maps `X ∖ A` to `Y ∖ B`, and for which `X + B → Y` is a quotient map. Then
`h_q(X, A) ≅ h_q(Y, B)`. -/
theorem bijective_map_of_isQuotientMap (hA : IsGCofibration G (P.sub : Set P.carrier))
    (hq : IsQuotientMap (Sum.elim φ.toMap (Subtype.val : Q.sub → Q.carrier)))
    (hsub : ∀ x, φ.toMap x ∈ Q.sub → x ∈ P.sub)
    (hinj : ∀ x x', x ∉ P.sub → φ.toMap x = φ.toMap x' → x = x') (q : ℤ) :
    Bijective (h.map q φ) := by
  classical
  obtain ⟨u, R, hu, hu_nn, hu0, hRG, hR0, hRA, hR1⟩ := hA.exists_strong_halo
  have hex : ∀ y, y ∉ Q.sub → ∃ x, φ.toMap x = y := fun y hy ↦ by
    obtain ⟨x | y', h'⟩ := hq.surjective y
    · exact ⟨x, h'⟩
    · exact absurd (h' ▸ y'.2) hy
  -- the function and the homotopy on `Y`
  let u' : Q.carrier → ℝ := fun y ↦ if hy : y ∈ Q.sub then 0 else u (hex y hy).choose
  let R' : I × Q.carrier → Q.carrier := fun p ↦
    if hy : p.2 ∈ Q.sub then p.2 else φ.toMap (R (p.1, (hex p.2 hy).choose))
  have hpre : ∀ x (hx : φ.toMap x ∉ Q.sub), (hex _ hx).choose = x := fun x hx ↦
    (hinj x _ (fun h ↦ hx (φ.mapsTo x h)) (hex _ hx).choose_spec.symm).symm
  have huφ : ∀ x, u' (φ.toMap x) = u x := fun x ↦ by
    by_cases hx : φ.toMap x ∈ Q.sub
    · exact (dite_eq_left hx).trans (hu0 x (hsub x hx)).symm
    · exact (dite_eq_right hx).trans (congrArg u (hpre x hx))
  have huB : ∀ y ∈ Q.sub, u' y = 0 := fun y hy ↦ dite_eq_left hy
  have hRφ : ∀ t x, R' (t, φ.toMap x) = φ.toMap (R (t, x)) := fun t x ↦ by
    by_cases hx : φ.toMap x ∈ Q.sub
    · exact (dite_eq_left hx).trans (congrArg φ.toMap (hRA t x (hsub x hx)).symm)
    · exact (dite_eq_right hx).trans (congrArg (fun z ↦ φ.toMap (R (t, z))) (hpre x hx))
  have hRB : ∀ t, ∀ y ∈ Q.sub, R' (t, y) = y := fun t y hy ↦ dite_eq_left hy
  have huc : Continuous u' := hq.continuous_iff.2 (continuous_sum_dom.2
    ⟨u.continuous.congr fun x ↦ (huφ x).symm, continuous_const.congr fun y ↦ (huB y y.2).symm⟩)
  have hRc : Continuous R' := by
    refine hq.continuous_lift_prod_right (continuous_prod_sum_iff.2 ⟨?_, ?_⟩)
    · exact (φ.toMap.continuous.comp R.continuous).congr fun p ↦ (hRφ p.1 p.2).symm
    · exact (continuous_subtype_val.comp continuous_snd).congr fun p ↦ (hRB p.1 _ p.2.2).symm
  have hcases : ∀ {p : Q.carrier → Prop}, (∀ x, p (φ.toMap x)) → (∀ y ∈ Q.sub, p y) → ∀ y, p y := by
    intro p h₁ h₂ y
    obtain ⟨x | y', rfl⟩ := hq.surjective y
    exacts [h₁ x, h₂ _ y'.2]
  have hSA : ∀ x, 1 / 4 ≤ u x → x ∉ P.sub := fun x hx hA ↦ by
    rw [hu0 x hA] at hx
    norm_num at hx
  refine h.bijective_map_of_halo φ u R ⟨u', huc⟩ ⟨R', hRc⟩ hu hu0 hRG hR0
    (fun t x hx ↦ by rwa [hRA t x hx]) hR1 (fun g ↦ hcases (fun x ↦ ?_) fun y hy ↦ ?_) huB
    (fun t g ↦ hcases (fun x ↦ ?_) fun y hy ↦ ?_) (hcases (fun x ↦ ?_) fun y hy ↦ hRB 0 y hy)
    (fun t y hy ↦ ?_) (hcases (fun x hx ↦ ?_) fun y hy _ ↦ ?_) huφ hRφ ?_
    (hcases (fun x _ ↦ ⟨x, rfl⟩) fun y hy hy' ↦ ?_) q
  · change u' (g • φ.toMap x) = u' (φ.toMap x)
    rw [← φ.toMap.map_smul, huφ, huφ, hu]
  · exact (huB _ (Q.sub.smul_mem g hy)).trans (huB y hy).symm
  · change R' (t, g • φ.toMap x) = g • R' (t, φ.toMap x)
    rw [← φ.toMap.map_smul, hRφ, hRφ, hRG, φ.toMap.map_smul]
  · exact (hRB t _ (Q.sub.smul_mem g hy)).trans (congrArg (g • ·) (hRB t y hy).symm)
  · exact (hRφ 0 x).trans (congrArg φ.toMap (hR0 x))
  · exact (congrArg (· ∈ Q.sub) (hRB t y hy)).mpr hy
  · have hx : u' (φ.toMap x) < 1 := hx
    rw [huφ] at hx
    exact (congrArg (· ∈ Q.sub) (hRφ 1 x)).mpr (φ.mapsTo _ (hR1 x hx))
  · exact (congrArg (· ∈ Q.sub) (hRB 1 y hy)).mpr hy
  · refine .of_continuous_injective_isClosedMap
      (φ.toMap.continuous.comp continuous_subtype_val)
      (fun x x' hx ↦ Subtype.ext (hinj x x' (hSA x x.2) hx)) fun C hC ↦ ?_
    have hC' : IsClosed (Subtype.val '' C) :=
      (isClosed_le continuous_const u.continuous).isClosedMap_subtype_val _ hC
    refine hq.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
    · convert hC' using 1
      ext x
      constructor
      · rintro ⟨x', hx', he⟩
        exact ⟨x', hx', hinj _ _ (hSA _ x'.2) he⟩
      · rintro ⟨x', hx', rfl⟩
        exact ⟨x', hx', rfl⟩
    · convert isClosed_empty using 1
      refine eq_empty_of_forall_notMem fun y ↦ ?_
      rintro ⟨x', -, he⟩
      exact hSA _ x'.2 (hsub _ ((congrArg (· ∈ Q.sub) he).mpr y.2))
  · have hy' : 1 / 4 ≤ u' y := hy'
    rw [huB y hy] at hy'
    norm_num at hy'

end Excision

/-! ### Finitely generated homology groups -/

section FiniteType

variable (h : GHomologyTheory.{v} G)

/-- The groups `h_q(X, A)` are finitely generated for all `q`. -/
def IsFinitelyGenerated (P : GTopPair G) : Prop := ∀ q, Module.Finite ℤ ((h.h q).obj P)

theorem _root_.Module.Finite.of_exact_int {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (hfg : Exact f g) [Module.Finite ℤ A]
    [Module.Finite ℤ C] : Module.Finite ℤ B := by
  have : Module.Finite ℤ (B ⧸ LinearMap.ker g.toIntLinearMap) :=
    Module.Finite.equiv g.toIntLinearMap.quotKerEquivRange.symm
  have : Module.Finite ℤ (LinearMap.ker g.toIntLinearMap) := by
    have he : LinearMap.ker g.toIntLinearMap = LinearMap.range f.toIntLinearMap :=
      Submodule.ext fun x ↦ hfg x
    rw [he]
    infer_instance
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g.toIntLinearMap)

theorem _root_.Module.Finite.of_bijective_int {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Bijective f) [Module.Finite ℤ A] : Module.Finite ℤ B :=
  Module.Finite.of_surjective f.toIntLinearMap hf.2

variable {h} {P Q : GTopPair G}

theorem IsFinitelyGenerated.congr (φ : P ⟶ Q) (hφ : ∀ q, Bijective (h.map q φ)) :
    h.IsFinitelyGenerated P ↔ h.IsFinitelyGenerated Q := by
  refine ⟨fun hP q ↦ ?_, fun hQ q ↦ ?_⟩
  · have := hP q
    exact .of_bijective_int (hφ q)
  · have := hQ q
    exact .of_bijective_int (f := (AddEquiv.ofBijective _ (hφ q)).symm.toAddMonoidHom)
      (AddEquiv.ofBijective _ (hφ q)).symm.bijective

theorem IsFinitelyGenerated.space (hA : h.IsFinitelyGenerated (GTopPair.ofSpace P.sub))
    (hP : h.IsFinitelyGenerated P) : h.IsFinitelyGenerated (GTopPair.ofSpace P.carrier) :=
  fun q ↦ have := hA q; have := hP q; .of_exact_int (h.exact_map_map q P)

theorem IsFinitelyGenerated.pair (hA : h.IsFinitelyGenerated (GTopPair.ofSpace P.sub))
    (hX : h.IsFinitelyGenerated (GTopPair.ofSpace P.carrier)) : h.IsFinitelyGenerated P := by
  intro q
  obtain ⟨r, rfl⟩ : ∃ r, r + 1 = q := ⟨q - 1, by ring⟩
  have := hA r
  have := hX (r + 1)
  exact .of_exact_int (h.exact_map_d r P)

theorem IsFinitelyGenerated.sub (hX : h.IsFinitelyGenerated (GTopPair.ofSpace P.carrier))
    (hP : h.IsFinitelyGenerated P) : h.IsFinitelyGenerated (GTopPair.ofSpace P.sub) :=
  fun q ↦ have := hX q; have := hP (q + 1); .of_exact_int (h.exact_d_map q P)

/-- **Unions**: let `Z = A ∪ B` with closed `G`-subspaces `A` and `B` such that `A ∩ B ⊆ A` is a
`G`-cofibration. If the homology groups of `A`, `B` and `A ∩ B` are finitely generated, then so are
those of `Z`. -/
theorem isFinitelyGenerated_of_union {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] {A B : SubMulAction G Z} (hA : IsClosed (A : Set Z))
    (hB : IsClosed (B : Set Z)) (hAB : ∀ z, z ∈ A ∨ z ∈ B)
    (hcof : IsGCofibration G ((GTopPair.within A B).sub : Set A))
    (h₁ : h.IsFinitelyGenerated (GTopPair.ofSpace A))
    (h₂ : h.IsFinitelyGenerated (GTopPair.ofSpace B))
    (h₃ : h.IsFinitelyGenerated (GTopPair.ofSpace (GTopPair.within A B).sub)) :
    h.IsFinitelyGenerated (GTopPair.ofSpace Z) := by
  refine h₂.space (P := ⟨Z, B⟩) ((IsFinitelyGenerated.congr (GTopPair.withinToPair A B) fun q ↦
    h.bijective_map_of_isQuotientMap _ hcof ?_ (fun x hx ↦ hx) (fun x x' _ hx ↦ Subtype.ext hx)
      q).1 (h₃.pair h₁))
  have hc : IsClosedMap (Sum.elim (Subtype.val : A → Z) (Subtype.val : B → Z)) :=
    isClosedMap_sum.2 ⟨hA.isClosedMap_subtype_val, hB.isClosedMap_subtype_val⟩
  refine hc.isQuotientMap (continuous_subtype_val.sumElim continuous_subtype_val) fun z ↦ ?_
  rcases hAB z with hz | hz
  exacts [⟨.inl ⟨z, hz⟩, rfl⟩, ⟨.inr ⟨z, hz⟩, rfl⟩]

/-- The groups of the empty space are zero. -/
theorem isFinitelyGenerated_of_isEmpty (Z : Type u) [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] [IsEmpty Z] : h.IsFinitelyGenerated (GTopPair.ofSpace Z) := fun q ↦ by
  have := h.subsingleton_of_sub_eq_top (GTopPair.ofSpace Z) (fun x ↦ isEmptyElim x) q
  infer_instance

end FiniteType

/-! ### Mapping cones -/

section Cones

open PointedGSpace

variable (h : GHomologyTheory.{v} G) {X Y : PointedGSpace.{u} G} [ContinuousSMul G X]
  [ContinuousSMul G Y]

/-- The pointed `G`-space `X` has finitely generated groups `h_q(X)`. -/
def IsFinitelyGeneratedOn (X : PointedGSpace.{u} G) [ContinuousSMul G X] : Prop :=
  h.IsFinitelyGenerated (GTopPair.ofSpace X)

variable {h}

theorem IsFinitelyGeneratedOn.congr (e : HomotopyEquivalent X Y) (hX : h.IsFinitelyGeneratedOn X) :
    h.IsFinitelyGeneratedOn Y := by
  obtain ⟨f, g, ⟨K, -⟩, ⟨L, -⟩⟩ := e
  exact (IsFinitelyGenerated.congr (GTopPair.ofMap (PointedGSpace.map f).1) fun q ↦
    h.bijective_map_of_gHomotopic q _ (GTopPair.ofMap (PointedGSpace.map g).1)
      (.ofMap ⟨K⟩) (.ofMap ⟨L⟩)).1 hX

theorem _root_.TopComb.PointedGSpace.continuousSMul_cone [LocallyCompactSpace G] (f : X ⟶ Y) :
    ContinuousSMul G (cone f) :=
  have : ContinuousSMul G (ConeCylinder X) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  AdjunctionSpace.continuousSMul (ConeCylinder.isEquivariantGluing (PointedGSpace.map f) X.smul_pt)

omit [TopologicalSpace G] in
/-- The mapping cone of the identity is contractible. -/
theorem _root_.TopComb.PointedGSpace.homotopyEquivalent_cone_id (X : PointedGSpace.{u} G) :
    HomotopyEquivalent (point G) (cone (𝟙 X)) := by
  refine ⟨constHom _ _, constHom _ _, .of_eq (hom_ext_apply fun _ ↦ Subsingleton.elim (α := point G)
    _ _), ?_⟩
  refine (cone_homotopic_of (𝟙 X) (f₀ := 𝟙 _) (f₁ := constHom _ _)
    (fun s x t ↦ conePoint (𝟙 X) x (σ s * t)) (fun s x ↦ conePoint (𝟙 X) x (σ s)) ?_ ?_
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ conePoint_pt _ _) (fun s x ↦ ?_)
    (fun _ _ ↦ conePoint_pt _ _) (fun s x ↦ ?_) (fun x t ↦ ?_) (fun x t ↦ ?_) (fun x ↦ ?_)
    fun x ↦ ?_).symm
  · exact (continuous_conePoint (𝟙 X)).comp (continuous_snd.fst.prodMk
      ((continuous_symm.comp continuous_fst).mul continuous_snd.snd))
  · exact (continuous_conePoint (𝟙 X)).comp (continuous_snd.prodMk
      (continuous_symm.comp continuous_fst))
  · rw [mul_zero, conePoint_zero]
  · rw [mul_one]
    rfl
  · rw [symm_zero, one_mul]
    rfl
  · rw [symm_one, zero_mul, conePoint_zero]
    rfl
  · rw [symm_zero, conePoint_one]
    rfl
  · rw [symm_one, conePoint_zero]
    rfl

/-- `Y` as a `G`-subspace of the mapping cone of `f : X → Y`. -/
def coneBase (f : X ⟶ Y) : SubMulAction G (cone f) where
  carrier := range (PointedGSpace.map (coneIncl f)).1
  smul_mem' := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨g • y, (PointedGSpace.map (coneIncl f)).1.map_smul g y⟩

omit [ContinuousSMul G X] in
theorem _root_.TopComb.PointedGSpace.isClosed_pt_of_isGCofibration
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X))) :
    IsClosed ({X.pt} : Set X) := by
  have h1 := hcof.1.preimage (f := fun x : X ↦ ((x, ⟨1 / 2, by norm_num, by norm_num⟩) : X × I))
    (by fun_prop)
  convert h1 using 1
  ext x
  refine ⟨fun hx ↦ .inl hx, ?_⟩
  rintro (hx | hx | hx)
  · exact hx
  · have := congrArg Subtype.val hx
    norm_num at this
  · have := congrArg Subtype.val hx
    norm_num at this

/-- `Y` is homeomorphic to its image in the mapping cone. -/
def coneBaseHomeomorph (hpc : IsClosed ({X.pt} : Set X)) (f : X ⟶ Y) : Y ≃ₜ coneBase f :=
  (MappingCone.isClosedEmbedding_incl X.smul_pt (PointedGSpace.map f) hpc).isEmbedding.toHomeomorph

omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] in
theorem coneBaseHomeomorph_smul (hpc : IsClosed ({X.pt} : Set X)) (f : X ⟶ Y) (g : G) (y : Y) :
    coneBaseHomeomorph hpc f (g • y) = g • coneBaseHomeomorph hpc f y :=
  Subtype.ext ((PointedGSpace.map (coneIncl f)).1.map_smul g y)

omit [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] in
theorem coneBaseHomeomorph_symm_smul (hpc : IsClosed ({X.pt} : Set X)) (f : X ⟶ Y) (g : G)
    (z : coneBase f) :
    (coneBaseHomeomorph hpc f).symm (g • z) = g • (coneBaseHomeomorph hpc f).symm z := by
  rw [Homeomorph.symm_apply_eq, coneBaseHomeomorph_smul, Homeomorph.apply_symm_apply]

/-- The map of pairs `(C(1), X) → (C(f), Y)` for `f : X → Y`. -/
def conePairMap (f : X ⟶ Y) [ContinuousSMul G (cone (𝟙 X))] [ContinuousSMul G (cone f)] :
    (⟨cone (𝟙 X), coneBase (𝟙 X)⟩ : GTopPair G) ⟶ ⟨cone f, coneBase f⟩ :=
  ⟨(PointedGSpace.map (coneMap (𝟙 X) f (𝟙 X) f rfl)).1, by
    intro z hz
    obtain ⟨x, rfl⟩ : z ∈ range (PointedGSpace.map (coneIncl (𝟙 X))).1 := hz
    exact mem_range_self (f := (PointedGSpace.map (coneIncl f)).1) ((PointedGSpace.map f).1 x)⟩

omit [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- **The map of pairs `(C(1), X) → (C(f), Y)` induces isomorphisms** of homology groups. -/
theorem bijective_map_conePairMap (f : X ⟶ Y) [ContinuousSMul G (cone (𝟙 X))]
    [ContinuousSMul G (cone f)]
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X))) (q : ℤ) :
    Bijective (h.map q (conePairMap f)) := by
  have hpc := isClosed_pt_of_isGCofibration hcof
  refine h.bijective_map_of_isQuotientMap (conePairMap f) ?_ ?_ ?_ ?_ q
  · exact AdjunctionSpace.IsGCofibration.range_inr hcof
      (ConeCylinder.continuous_glue hpc (PointedGSpace.map (𝟙 X)))
      (ConeCylinder.isEquivariantGluing (PointedGSpace.map (𝟙 X)) X.smul_pt)
  · refine IsQuotientMap.of_comp (f := Sum.map (AdjunctionSpace.inl : ConeCylinder X → cone (𝟙 X))
      fun y : Y ↦ (⟨(PointedGSpace.map (coneIncl f)).1 y, y, rfl⟩ : coneBase f)) ?_ ?_ ?_
    · exact AdjunctionSpace.continuous_inl.sumMap
        ((PointedGSpace.map (coneIncl f)).1.continuous.subtype_mk _)
    · exact (conePairMap f).toMap.continuous.sumElim continuous_subtype_val
    · have h1 := AdjunctionSpace.isQuotientMap_mk (A := ConeCylinder.ends X.pt)
        (f := ConeCylinder.glue (PointedGSpace.map f))
      refine (congrArg (fun k : ConeCylinder X ⊕ Y → cone f ↦ IsQuotientMap k) ?_).mpr h1
      funext z
      rcases z with z | z <;> rfl
  · intro z hz
    rcases cone_cases z with ⟨y, rfl⟩ | ⟨x, t, hxt, rfl⟩
    · exact mem_range_self (f := (PointedGSpace.map (coneIncl (𝟙 X))).1) y
    · obtain ⟨y, hy⟩ : conePoint f x t ∈ range (PointedGSpace.map (coneIncl f)).1 := hz
      exact absurd hy.symm (conePoint_ne_coneIncl f hxt y)
  · intro z z' hz hzz
    rcases cone_cases z with ⟨y, rfl⟩ | ⟨x, t, hxt, rfl⟩
    · exact absurd (mem_range_self (f := (PointedGSpace.map (coneIncl (𝟙 X))).1) y) hz
    · rcases cone_cases z' with ⟨y', rfl⟩ | ⟨x', t', -, rfl⟩
      · exact absurd hzz (conePoint_ne_coneIncl f hxt ((PointedGSpace.map f).1 y'))
      · have hzz : conePoint f x t = conePoint f x' t' := hzz
        obtain ⟨rfl, rfl⟩ := conePoint_inj f hxt hzz
        rfl

variable [LocallyCompactSpace G]

/-- **The homology of a mapping cone.** Let `X × {0, 1} ∪ {*} × [0, 1]` be a `G`-cofibration in
`X × [0, 1]`, for instance for a pointed `G`-complex `X`. If the homology groups of the point, of
`X` and of `Y` are finitely generated, then so are those of the mapping cone of `f : X → Y`. -/
theorem isFinitelyGeneratedOn_cone (f : X ⟶ Y)
    (hcof : IsGCofibration G (ConeCylinder.ends X.pt : Set (ConeCylinder X)))
    [ContinuousSMul G (point.{u} G)] [ContinuousSMul G (cone f)]
    (hpt : h.IsFinitelyGeneratedOn (point G)) (hX : h.IsFinitelyGeneratedOn X)
    (hY : h.IsFinitelyGeneratedOn Y) : h.IsFinitelyGeneratedOn (cone f) := by
  have : ContinuousSMul G (cone (𝟙 X)) := continuousSMul_cone _
  have hpc := isClosed_pt_of_isGCofibration hcof
  have hbase : ∀ {Z : PointedGSpace.{u} G} [ContinuousSMul G Z] (k : X ⟶ Z)
      [ContinuousSMul G (cone k)], h.IsFinitelyGeneratedOn Z →
        h.IsFinitelyGenerated (GTopPair.ofSpace (coneBase k)) := by
    intro Z _ k _ hZ
    let e := coneBaseHomeomorph hpc k
    exact (IsFinitelyGenerated.congr
      (GTopPair.ofMap ⟨⟨e, e.continuous⟩, coneBaseHomeomorph_smul hpc k⟩) fun q ↦
        h.bijective_map_of_inverse q _
          (GTopPair.ofMap ⟨⟨e.symm, e.symm.continuous⟩, coneBaseHomeomorph_symm_smul hpc k⟩)
            (fun x ↦ e.symm_apply_apply x) fun x ↦ e.apply_symm_apply x).1 hZ
  exact (hbase f hY).space (P := ⟨cone f, coneBase f⟩)
    ((IsFinitelyGenerated.congr (conePairMap f) fun q ↦ bijective_map_conePairMap f hcof q).1
      ((hbase (𝟙 X) hX).pair (hpt.congr (homotopyEquivalent_cone_id X))))

end Cones

end GHomologyTheory

end TopComb
