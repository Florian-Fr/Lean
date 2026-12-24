module

public import TopComb.AdditiveInvariant.Over.OfCells
public import TopComb.AdditiveInvariant.Over.DoubleCylinder

/-!
# Additive invariants of finite `G`-complexes over a `G`-space

Let `G` be a compact group and `X` a `G`-space.

* `TopComb.FiniteAdditiveInvariantOver X M`: an additive invariant of finite `G`-complexes over `X`
  (T. tom Dieck, *Transformation Groups*, IV(1.19)): (i) `a[f₀] = a[f₁]` for a `G`-homotopy
  equivalence `σ` with `f₁ σ ≃_G f₀`; (ii) `a[f] + a[f₀] = a[f₁] + a[f₂]` for a pushout along a
  `G`-cofibration; (iii) `a[∅ → X] = 0`.
* `TopComb.GSpaceCat.isPushout_of_isClosedMap`, `GSpaceCat.isGCofibration_prod`: criteria for
  pushouts and `G`-cofibrations.
* `TopComb.FiniteGComplex.prodTrivial Z V`: the product `Z × V` with a finite complex `V` with
  trivial action.
* `TopComb.FiniteAdditiveInvariantOver.alongProd a f`: for `f : Z → X`, the additive invariant
  `V ↦ a[Z × V → Z → X]` of finite complexes.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric

namespace TopComb

universe u v

local notation "I" => unitInterval

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- An **additive invariant of finite `G`-complexes over `X`** with values in the abelian group `M`
(tom Dieck IV(1.19)). -/
structure FiniteAdditiveInvariantOver (X : GSpaceCat.{u} G) (M : Type v) [AddCommGroup M] where
  /-- The value on a finite `G`-complex over `X`. -/
  toFun : ∀ Z : FiniteGComplex G, (Z.space ⟶ X) → M
  /-- (i) Homotopy invariance. -/
  congr' : ∀ {Z₀ Z₁ : FiniteGComplex G} {f₀ : Z₀.space ⟶ X} {f₁ : Z₁.space ⟶ X}
    (σ : Z₀.space ⟶ Z₁.space), GSpaceCat.IsGHomotopyEquiv σ → GSpaceCat.GHomotopic (σ ≫ f₁) f₀ →
      toFun Z₀ f₀ = toFun Z₁ f₁
  /-- (ii) Additivity for pushouts along `G`-cofibrations. -/
  pushout' : ∀ {Z₀ Z₁ Z₂ Z : FiniteGComplex G} {k : Z₀.space ⟶ Z₁.space} {l : Z₀.space ⟶ Z₂.space}
    {j₁ : Z₁.space ⟶ Z.space} {j₂ : Z₂.space ⟶ Z.space}, GSpaceCat.IsGCofibration k →
      IsPushout k l j₁ j₂ → ∀ f : Z.space ⟶ X,
        toFun Z f + toFun Z₀ (k ≫ j₁ ≫ f) = toFun Z₁ (j₁ ≫ f) + toFun Z₂ (j₂ ≫ f)
  /-- (iii) The value on the empty space. -/
  empty' : ∀ (Z : FiniteGComplex G) (f : Z.space ⟶ X), IsEmpty Z.space → toFun Z f = 0

/-! ### Criteria for pushouts, cofibrations and equivalences -/

namespace GSpaceCat

variable {Z₀ Z₁ Z₂ P : GSpaceCat.{u} G}

/-- An equivariant homeomorphism is a `G`-homotopy equivalence. -/
theorem isGHomotopyEquiv_of_homeomorph (f : Z₁ ⟶ Z₂) (e : Z₁ ≃ₜ Z₂) (h : ∀ x, f.toFun x = e x) :
    IsGHomotopyEquiv f := by
  let k : Z₂ ⟶ Z₁ := ⟨⟨e.symm, e.symm.continuous⟩, fun g y ↦ by
    change e.symm (g • y) = g • e.symm y
    rw [Homeomorph.symm_apply_eq, ← h, f.map_smul, h, e.apply_symm_apply]⟩
  have h₁ : f ≫ k = 𝟙 _ := hom_ext_apply fun x ↦ by
    change e.symm (f.toFun x) = x
    rw [h, e.symm_apply_apply]
  have h₂ : k ≫ f = 𝟙 _ := hom_ext_apply fun x ↦ by
    change f.toFun (e.symm x) = x
    rw [h, e.apply_symm_apply]
  exact ⟨k, by rw [h₁]; exact gHomotopic_refl _, by rw [h₂]; exact gHomotopic_refl _⟩

/-- A commutative square of closed `G`-maps is a pushout if it is one on the level of sets. -/
theorem isPushout_of_isClosedMap {k : Z₀ ⟶ Z₁} {l : Z₀ ⟶ Z₂} {j₁ : Z₁ ⟶ P} {j₂ : Z₂ ⟶ P}
    (w : k ≫ j₁ = l ≫ j₂) (h₁ : IsClosedMap j₁.toFun) (h₂ : IsClosedMap j₂.toFun)
    (hsurj : ∀ p, (∃ x, j₁.toFun x = p) ∨ ∃ y, j₂.toFun y = p)
    (hinj₂ : Function.Injective j₂.toFun)
    (h₁₂ : ∀ x y, j₁.toFun x = j₂.toFun y → ∃ a, k.toFun a = x ∧ l.toFun a = y)
    (hinj₁ : ∀ x x', j₁.toFun x = j₁.toFun x' → x = x' ∨ ∃ a a', k.toFun a = x ∧ k.toFun a' = x') :
    IsPushout k l j₁ j₂ := by
  classical
  have hw : ∀ a, j₁.toFun (k.toFun a) = j₂.toFun (l.toFun a) := fun a ↦
    congrArg (fun f : Z₀ ⟶ P ↦ f.toFun a) w
  have key : ∀ (T : GSpaceCat.{u} G) (u : Z₁ ⟶ T) (v : Z₂ ⟶ T), k ≫ u = l ≫ v →
      ∃ d : P ⟶ T, j₁ ≫ d = u ∧ j₂ ≫ d = v := by
    intro T u v huv
    have huv' : ∀ a, u.toFun (k.toFun a) = v.toFun (l.toFun a) := fun a ↦
      congrArg (fun f : Z₀ ⟶ T ↦ f.toFun a) huv
    let F : P → T := fun p ↦ if h : ∃ x, j₁.toFun x = p then u.toFun h.choose
      else v.toFun ((hsurj p).resolve_left h).choose
    have hF₁ : ∀ x, F (j₁.toFun x) = u.toFun x := by
      intro x
      have h : ∃ x', j₁.toFun x' = j₁.toFun x := ⟨x, rfl⟩
      simp only [F, h, ↓reduceDIte]
      rcases hinj₁ _ _ h.choose_spec with h' | ⟨a, a', ha, ha'⟩
      · rw [h']
      · have h2 : l.toFun a = l.toFun a' := hinj₂ (by
          rw [← hw, ← hw, ha, ha']
          exact h.choose_spec)
        rw [← ha, ← ha', huv', huv', h2]
    have hF₂ : ∀ y, F (j₂.toFun y) = v.toFun y := by
      intro y
      by_cases h : ∃ x, j₁.toFun x = j₂.toFun y
      · obtain ⟨x, hx⟩ := h
        obtain ⟨a, rfl, rfl⟩ := h₁₂ x y hx
        rw [← hw, hF₁, huv']
      · simp only [F, h, ↓reduceDIte]
        exact congrArg v.toFun (hinj₂ ((hsurj _).resolve_left h).choose_spec)
    have hFc : Continuous F := by
      refine continuous_iff_isClosed.2 fun C hC ↦ ?_
      have h3 : F ⁻¹' C = j₁.toFun '' (u.toFun ⁻¹' C) ∪ j₂.toFun '' (v.toFun ⁻¹' C) := by
        ext p
        constructor
        · intro hp
          rcases hsurj p with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · exact .inl ⟨x, by rwa [mem_preimage, ← hF₁], rfl⟩
          · exact .inr ⟨y, by rwa [mem_preimage, ← hF₂], rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · rwa [mem_preimage, hF₁]
          · rwa [mem_preimage, hF₂]
      rw [h3]
      exact (h₁ _ (hC.preimage u.toFun.continuous)).union (h₂ _ (hC.preimage v.toFun.continuous))
    refine ⟨⟨⟨F, hFc⟩, fun g p ↦ ?_⟩, hom_ext_apply hF₁, hom_ext_apply hF₂⟩
    change F (g • p) = g • F p
    rcases hsurj p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← j₁.map_smul, hF₁, hF₁, u.map_smul]
    · rw [← j₂.map_smul, hF₂, hF₂, v.map_smul]
  refine ⟨⟨w⟩, ⟨Limits.PushoutCocone.IsColimit.mk w (fun s ↦ (key _ s.inl s.inr s.condition).choose)
    (fun s ↦ (key _ s.inl s.inr s.condition).choose_spec.1)
    (fun s ↦ (key _ s.inl s.inr s.condition).choose_spec.2) fun s m hm₁ hm₂ ↦ ?_⟩⟩
  obtain ⟨hd₁, hd₂⟩ := (key _ s.inl s.inr s.condition).choose_spec
  refine hom_ext_apply fun p ↦ ?_
  rcases hsurj p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact congrArg (fun f : Z₁ ⟶ s.pt ↦ f.toFun x) (hm₁.trans hd₁.symm)
  · exact congrArg (fun f : Z₂ ⟶ s.pt ↦ f.toFun y) (hm₂.trans hd₂.symm)

/-- **Products of cofibrations**: if a map `i : S → D` has the homotopy extension property, then
`Z × S → Z × D` is a `G`-cofibration for a locally compact `G`-space `Z`. -/
theorem isGCofibration_prod {Z E F : GSpaceCat.{u} G} [LocallyCompactSpace Z] {S D : Type*}
    [TopologicalSpace S] [TopologicalSpace D] {i : C(S, D)}
    (hi : ∀ (Y : Type u) [TopologicalSpace Y] (f : C(D, Y)) (h : C(I × S, Y)),
      (∀ a, h (0, a) = f (i a)) → ∃ H : C(I × D, Y), (∀ x, H (0, x) = f x) ∧
        ∀ t a, H (t, i a) = h (t, a))
    (s : E ≃ₜ Z × S) (hs : ∀ (g : G) z a, s.symm (g • z, a) = g • s.symm (z, a))
    (d : F ≃ₜ Z × D) (hd : ∀ (g : G) y, d (g • y) = (g • (d y).1, (d y).2))
    (k : E ⟶ F) (hk : ∀ y, d (k.toFun y) = ((s y).1, i (s y).2)) : IsGCofibration k := by
  intro T f h h0 hG
  have hd' : ∀ (g : G) z x, d.symm (g • z, x) = g • d.symm (z, x) := fun g z x ↦ by
    rw [Homeomorph.symm_apply_eq, hd, d.apply_symm_apply]
  let S' : Set C(Z, T) := {φ | ∀ (g : G) z, φ (g • z) = g • φ z}
  let f₁ : C(D, C(Z, T)) := ((f.toFun.comp ⟨d.symm, d.symm.continuous⟩).comp
    ContinuousMap.prodSwap).curry
  let h₁ : C(I × S, C(Z, T)) := (h.comp ⟨fun p : (I × S) × Z ↦ (p.1.1, s.symm (p.2, p.1.2)),
    by fun_prop⟩).curry
  obtain ⟨H, hH0, hH⟩ := hi S'
    ⟨fun x ↦ ⟨f₁ x, fun g z ↦ by
      change f.toFun (d.symm (g • z, x)) = g • f.toFun (d.symm (z, x))
      rw [hd', f.map_smul]⟩, f₁.continuous.subtype_mk _⟩
    ⟨fun p ↦ ⟨h₁ p, fun g z ↦ by
      change h (p.1, s.symm (g • z, p.2)) = g • h (p.1, s.symm (z, p.2))
      rw [hs, hG]⟩, h₁.continuous.subtype_mk _⟩ fun a ↦ Subtype.ext (ContinuousMap.ext fun z ↦ by
      change h (0, s.symm (z, a)) = f.toFun (d.symm (z, i a))
      rw [h0]
      refine congrArg _ (d.injective ?_)
      rw [hk, s.apply_symm_apply, d.apply_symm_apply])
  refine ⟨⟨fun p ↦ (H (p.1, (d p.2).2)).1 (d p.2).1, ?_⟩, fun y ↦ ?_, fun t g y ↦ ?_, fun t y ↦ ?_⟩
  · have h2 : Continuous fun p : I × F ↦ (H (p.1, (d p.2).2)).1 :=
      continuous_subtype_val.comp (by fun_prop)
    exact h2.eval (by fun_prop)
  · change (H (0, (d y).2)).1 (d y).1 = _
    rw [hH0]
    change f.toFun (d.symm ((d y).1, (d y).2)) = _
    rw [Prod.mk.eta, d.symm_apply_apply]
  · change (H (t, (d (g • y)).2)).1 (d (g • y)).1 = g • (H (t, (d y).2)).1 (d y).1
    rw [hd]
    exact (H (t, (d y).2)).2 g _
  · change (H (t, (d (k.toFun y)).2)).1 (d (k.toFun y)).1 = _
    rw [hk, hH]
    change h (t, s.symm ((s y).1, (s y).2)) = _
    rw [Prod.mk.eta, s.symm_apply_apply]

end GSpaceCat

/-! ### Products with a trivial action -/

namespace FiniteGComplex

/-- The space of a finite complex for a compact group is compact. -/
theorem compactSpace [ContinuousMul G] [CompactSpace G] (Z : FiniteGComplex G) :
    CompactSpace Z.space := by
  have := Z.finite
  have h : (univ : Set Z.space) = ⋃ p : Σ n, Z.complex.cell n,
      range fun q : G × CubeDisk p.1 ↦ q.1 • Z.complex.charMap p.1 p.2 q.2 := by
    refine (eq_univ_of_forall fun z ↦ ?_).symm
    obtain ⟨n, j, g, x, -, h⟩ := (Z.complex.mem_iff.1 (mem_univ z)).resolve_left id
    exact mem_iUnion.2 ⟨⟨n, j⟩, (g, x), h⟩
  exact ⟨h ▸ isCompact_iUnion fun p ↦ isCompact_range (by fun_prop)⟩

/-- The trace of a subcomplex on another subcomplex. -/
theorem isSubcomplex_preimage {Z : FiniteGComplex G} {A B : Set Z.space}
    (hA : Z.complex.IsSubcomplex A ∅) (hB : Z.complex.IsSubcomplex B ∅) :
    (sub hA).complex.IsSubcomplex (Subtype.val ⁻¹' B : Set A) ∅ := by
  refine .of_openCell (subset_univ _) (hB.isClosed.preimage continuous_subtype_val) (inter_empty _)
    (fun g x hx ↦ hB.smul_mem g x.1 hx) fun p ⟨x, hx, hxB⟩ ↦ ?_
  obtain ⟨e₁, he₁⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
    hA.toRelGCWComplex
  obtain ⟨e₂, he₂⟩ := hA.exists_cellsEquiv
  have h1 : Subtype.val '' p.openCell = (e₂ (e₁ p)).1.openCell :=
    ((he₁ p).2.2).trans (he₂ (e₁ p)).2.2
  have h2 : (e₂ (e₁ p)).1.openCell ⊆ B := hB.openCell_subset ⟨x.1, h1.subset ⟨x, hx, rfl⟩, hxB⟩
  exact fun y hy ↦ h2 (h1.subset ⟨y, hy, rfl⟩)

/-- The homotopy extension property of a subcomplex of a finite complex with trivial action. -/
theorem exists_extension_of_isSubcomplex {V : FiniteGComplex PUnit.{u + 1}} {A : Set V.space}
    (hA : V.complex.IsSubcomplex A ∅) (Y : Type u) [TopologicalSpace Y] (f : C(V.space, Y))
    (h : C(I × A, Y)) (h0 : ∀ a, h (0, a) = f a) : ∃ H : C(I × V.space, Y),
      (∀ x, H (0, x) = f x) ∧ ∀ t (a : A), H (t, a) = h (t, a) := by
  classical
  let act : MulAction PUnit.{u + 1} Y :=
    { smul := fun _ y ↦ y
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul PUnit.{u + 1} Y := ⟨continuous_snd⟩
  have hs : ∀ (g : PUnit.{u + 1}) (x : V.space), g • x = x := fun g x ↦ one_smul PUnit.{u + 1} x
  obtain ⟨-, -, hext⟩ := hA.rel.isGCofibration
  let φ : I × V.space → Y := fun p ↦ if hp : p.2 ∈ A then h (p.1, ⟨p.2, hp⟩) else f p.2
  have hφ : ∀ t x (hx : x ∈ A), φ (t, x) = h (t, ⟨x, hx⟩) := fun t x hx ↦ dite_eq_left hx
  obtain ⟨H, -, hH0, hH⟩ := hext Y f φ (fun g x ↦ congrArg f (hs g x)) (by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (univ ×ˢ A).domRestrict φ = h ∘ fun p : (univ ×ˢ A : Set (I × V.space)) ↦
          (p.1.1, ⟨p.1.2, p.2.2⟩) := funext fun p ↦ hφ _ _ p.2.2
      rw [this]
      exact h.continuous.comp (by fun_prop))
    (fun g t a _ ↦ congrArg (fun x ↦ φ (t, x)) (hs g a)) fun a ha ↦ (hφ 0 a ha).trans (h0 ⟨a, ha⟩)
  exact ⟨H, hH0, fun t a ↦ (hH t a a.2).trans (hφ t a a.2)⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The trivial homomorphism to the trivial group. -/
def toPUnit (G : Type u) [Group G] [TopologicalSpace G] : G →ₜ* PUnit.{u + 1} where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_const

/-- The product `Z × V` of a finite `G`-complex with a finite complex `V` with trivial action. -/
def prodTrivial (Z : FiniteGComplex G) (V : FiniteGComplex PUnit.{u + 1}) : FiniteGComplex G :=
  Z.prodAlong (π₁ := ContinuousMonoidHom.id G) (π₂ := toPUnit G) (fun p ↦ ⟨p.1, rfl⟩) V

/-- `Z × V` as a product of spaces. -/
def prodTrivialHomeomorph (Z : FiniteGComplex G) (V : FiniteGComplex PUnit.{u + 1}) :
    (Z.prodTrivial V).space ≃ₜ Z.space × V.space := .refl _

theorem prodTrivialHomeomorph_smul (Z : FiniteGComplex G) (V : FiniteGComplex PUnit.{u + 1})
    (g : G) (y : (Z.prodTrivial V).space) : Z.prodTrivialHomeomorph V (g • y) =
      (g • (Z.prodTrivialHomeomorph V y).1, (Z.prodTrivialHomeomorph V y).2) :=
  Prod.ext rfl (one_smul PUnit.{u + 1} (Z.prodTrivialHomeomorph V y).2)

theorem prodTrivialHomeomorph_symm_smul (Z : FiniteGComplex G) (V : FiniteGComplex PUnit.{u + 1})
    (g : G) (z : Z.space) (v : V.space) : (Z.prodTrivialHomeomorph V).symm (g • z, v) =
      g • (Z.prodTrivialHomeomorph V).symm (z, v) := by
  rw [Homeomorph.symm_apply_eq, prodTrivialHomeomorph_smul, Homeomorph.apply_symm_apply]

/-- The projection `Z × V → Z`. -/
def prodTrivialFst (Z : FiniteGComplex G) (V : FiniteGComplex PUnit.{u + 1}) :
    (Z.prodTrivial V).space ⟶ Z.space where
  toFun := ⟨fun y ↦ (Z.prodTrivialHomeomorph V y).1, by fun_prop⟩
  map_smul g y := by
    change (Z.prodTrivialHomeomorph V (g • y)).1 = _
    rw [prodTrivialHomeomorph_smul]
    rfl

/-- The map `Z × V → Z × W` defined by `V → W`. -/
def prodTrivialMap (Z : FiniteGComplex G) {V W : FiniteGComplex PUnit.{u + 1}} (σ : C(V.space,
    W.space)) : (Z.prodTrivial V).space ⟶ (Z.prodTrivial W).space where
  toFun := ⟨fun y ↦ (Z.prodTrivialHomeomorph W).symm
    ((Z.prodTrivialHomeomorph V y).1, σ (Z.prodTrivialHomeomorph V y).2), by fun_prop⟩
  map_smul g y := by
    change (Z.prodTrivialHomeomorph W).symm ((Z.prodTrivialHomeomorph V (g • y)).1,
      σ (Z.prodTrivialHomeomorph V (g • y)).2) = _
    rw [prodTrivialHomeomorph_smul, prodTrivialHomeomorph_symm_smul]
    rfl

theorem prodTrivialMap_fst (Z : FiniteGComplex G) {V W : FiniteGComplex PUnit.{u + 1}}
    (σ : C(V.space, W.space)) : Z.prodTrivialMap σ ≫ Z.prodTrivialFst W = Z.prodTrivialFst V :=
  GSpaceCat.hom_ext_apply fun _ ↦ rfl

end FiniteGComplex

namespace FiniteAdditiveInvariantOver

variable {X : GSpaceCat.{u} G} {M : Type v} [AddCommGroup M] (a : FiniteAdditiveInvariantOver X M)

instance : CoeFun (FiniteAdditiveInvariantOver X M)
    fun _ ↦ ∀ Z : FiniteGComplex G, (Z.space ⟶ X) → M := ⟨toFun⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- For `f : Z → X`, the additive invariant `V ↦ a[Z × V → Z → X]` of finite complexes `V`. -/
def alongProd {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    FiniteAdditiveInvariant PUnit.{u + 1} M where
  toFun V := a (Z.prodTrivial V) (Z.prodTrivialFst V ≫ f)
  congr' {V W} σ := by
    rintro ⟨τ, ⟨H, -⟩, ⟨K, -⟩⟩
    have key : ∀ {V W : FiniteGComplex PUnit.{u + 1}} (σ : V.space ⟶ W.space)
        (τ : W.space ⟶ V.space) (H : (σ ≫ τ).toFun.Homotopy (𝟙 V.space : V.space ⟶ _).toFun),
        GSpaceCat.GHomotopic (Z.prodTrivialMap σ.toFun ≫ Z.prodTrivialMap τ.toFun) (𝟙 _) := by
      intro V W σ τ H
      refine ⟨⟨⟨fun p ↦ (Z.prodTrivialHomeomorph V).symm ((Z.prodTrivialHomeomorph V p.2).1,
        H (p.1, (Z.prodTrivialHomeomorph V p.2).2)), by fun_prop⟩, fun y ↦ ?_, fun y ↦ ?_⟩,
        fun t g y ↦ ?_⟩
      · exact congrArg (fun v ↦ (Z.prodTrivialHomeomorph V).symm ((Z.prodTrivialHomeomorph V y).1,
          v)) (H.apply_zero _)
      · exact congrArg (fun v ↦ (Z.prodTrivialHomeomorph V).symm ((Z.prodTrivialHomeomorph V y).1,
          v)) (H.apply_one _)
      · change (Z.prodTrivialHomeomorph V).symm ((Z.prodTrivialHomeomorph V (g • y)).1,
          H (t, (Z.prodTrivialHomeomorph V (g • y)).2)) = _
        rw [FiniteGComplex.prodTrivialHomeomorph_smul,
          FiniteGComplex.prodTrivialHomeomorph_symm_smul]
        rfl
    refine a.congr' (Z.prodTrivialMap σ.toFun) ⟨Z.prodTrivialMap τ.toFun, key σ τ H, key τ σ K⟩ ?_
    rw [← Category.assoc, FiniteGComplex.prodTrivialMap_fst]
    exact GSpaceCat.gHomotopic_refl _
  union' {V A B} hA hB := by
    have := Z.compactSpace
    have := Z.t2Space
    have hAB := hA.inter hB
    let i₀ : ∀ {S T : Set V.space} (hS : V.complex.IsSubcomplex S ∅)
        (hT : V.complex.IsSubcomplex T ∅), S ⊆ T →
          C((FiniteGComplex.sub hS).space, (FiniteGComplex.sub hT).space) := fun _ _ h ↦
      ⟨Set.inclusion h, continuous_inclusion h⟩
    let k := Z.prodTrivialMap (i₀ hAB hA inter_subset_left)
    let l := Z.prodTrivialMap (i₀ hAB hB inter_subset_right)
    let j₁ := Z.prodTrivialMap (i₀ hA (hA.union hB) subset_union_left)
    let j₂ := Z.prodTrivialMap (i₀ hB (hA.union hB) subset_union_right)
    have hclosed : ∀ {V W : FiniteGComplex PUnit.{u + 1}} (σ : C(V.space, W.space)),
        IsClosedMap (Z.prodTrivialMap σ).toFun := fun {V W} σ ↦ by
      have := (Z.prodTrivial V).compactSpace
      have := (Z.prodTrivial W).t2Space
      exact (Z.prodTrivialMap σ).toFun.continuous.isClosedMap
    have hk : GSpaceCat.IsGCofibration k := by
      refine GSpaceCat.isGCofibration_prod (Z := Z.space) (i := i₀ hAB hA inter_subset_left)
        (fun Y _ f h h0 ↦ ?_) (Z.prodTrivialHomeomorph _) (Z.prodTrivialHomeomorph_symm_smul _)
        (Z.prodTrivialHomeomorph _) (Z.prodTrivialHomeomorph_smul _) _ fun y ↦ rfl
      obtain ⟨H, hH0, hH⟩ := FiniteGComplex.exists_extension_of_isSubcomplex
        (FiniteGComplex.isSubcomplex_preimage hA hB) Y f
        (h.comp ⟨fun p ↦ (p.1, ⟨p.2.1.1, p.2.1.2, p.2.2⟩), by fun_prop⟩) fun a ↦ h0 _
      exact ⟨H, hH0, fun t a ↦ hH t ⟨⟨a.1, a.2.1⟩, a.2.2⟩⟩
    have hP : IsPushout k l j₁ j₂ := by
      refine GSpaceCat.isPushout_of_isClosedMap rfl (hclosed _) (hclosed _) ?_ ?_ ?_ ?_
      · rintro ⟨z, ⟨v, hv | hv⟩⟩
        exacts [.inl ⟨(z, ⟨v, hv⟩), rfl⟩, .inr ⟨(z, ⟨v, hv⟩), rfl⟩]
      · rintro ⟨z, v⟩ ⟨z', v'⟩ h
        have h1 : z = z' := congrArg Prod.fst h
        have h2 : v.1 = v'.1 := congrArg (fun p : Z.space × (A ∪ B : Set V.space) ↦ p.2.1) h
        exact Prod.ext h1 (Subtype.ext h2)
      · rintro ⟨z, v⟩ ⟨z', v'⟩ h
        have h1 : z = z' := congrArg Prod.fst h
        have h2 : v.1 = v'.1 := congrArg (fun p : Z.space × (A ∪ B : Set V.space) ↦ p.2.1) h
        exact ⟨(z, ⟨v.1, v.2, h2 ▸ v'.2⟩), rfl, Prod.ext h1 (Subtype.ext h2)⟩
      · rintro ⟨z, v⟩ ⟨z', v'⟩ h
        have h1 : z = z' := congrArg Prod.fst h
        have h2 : v.1 = v'.1 := congrArg (fun p : Z.space × (A ∪ B : Set V.space) ↦ p.2.1) h
        exact .inl (Prod.ext h1 (Subtype.ext h2))
    have hf : ∀ {V W : FiniteGComplex PUnit.{u + 1}} (σ : C(V.space, W.space)),
        Z.prodTrivialMap σ ≫ Z.prodTrivialFst W ≫ f = Z.prodTrivialFst V ≫ f := fun σ ↦ rfl
    have h := a.pushout' (Z := Z.prodTrivial (.sub (hA.union hB))) hk hP (Z.prodTrivialFst _ ≫ f)
    simp only [j₁, j₂, k, hf] at h
    rw [← h, add_comm]
  empty' V hV := a.empty' _ _ ⟨fun y ↦ hV.false (Z.prodTrivialHomeomorph V y).2⟩

end FiniteAdditiveInvariantOver

end TopComb
