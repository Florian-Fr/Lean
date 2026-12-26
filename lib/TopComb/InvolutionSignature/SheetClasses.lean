module

public import TopComb.InvolutionSignature.EndLift
public import TopComb.InvolutionSignature.CutIndex
public import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Real classes of a double cover

Let `p : E → B` be a double cover with the free involution `τ`. The pull-back of real relative
classes along `p` is injective, and its image consists of the classes that are invariant under `τ`.
So there is the homomorphism `TopComb.InvolutionSignature.IsDoubleCover.descend` from the classes of
`E` to the classes of `B`, half of the transfer, with `p^* (descend b) = (b + τ^*b) / 2`.

The covers are described by their singular simplices
(`TopComb.InvolutionSignature.IsDoubleCover`): each simplex of `B` has a lift, and two lifts agree
up to `τ`.

For an involution `τ` of a real vector space and a bilinear form `β` that is invariant under `τ`,
the index of `(x, y) ↦ β(x, τ y)` is the difference of the indices of `β` on the invariant and on
the anti-invariant vectors (`TopComb.InvolutionSignature.quadIndex_involution`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Module
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

section Algebra

variable {V P M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  [AddCommGroup M] [Module ℝ M]

/-- **The index of the form `(x, y) ↦ β(x, τ y)`** of an involution `τ` that preserves `β` is the
index on the invariant vectors minus the index on the anti-invariant vectors. -/
theorem quadIndex_involution [FiniteDimensional ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (τ : V →ₗ[ℝ] V)
    (hτ : ∀ x, τ (τ x) = x) (hβ : ∀ x y, β (τ x) (τ y) = β x y) (f : P →ₗ[ℝ] V) (g : M →ₗ[ℝ] V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hf' : ∀ x, τ (f x) = f x)
    (hg' : ∀ x, τ (g x) = -g x) (hfs : ∀ x, τ x = x → ∃ y, f y = x)
    (hgs : ∀ x, τ x = -x → ∃ y, g y = x) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (β.compl₂ τ)) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap (β.compl₁₂ f f)) -
        quadIndex (LinearMap.BilinMap.toQuadraticMap (β.compl₁₂ g g)) := by
  have : FiniteDimensional ℝ P := .of_injective f hf
  have : FiniteDimensional ℝ M := .of_injective g hg
  have hinj : Function.Injective (f.coprod g) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ h ↦ ?_
    have h₁ : f a + g b = 0 := h
    have h₂ : f a - g b = 0 := by
      have := congrArg τ h₁
      rwa [map_add, hf', hg', map_zero, ← sub_eq_add_neg] at this
    have h₃ : (2 : ℝ) • f a = 0 := by
      rw [two_smul]
      calc f a + f a = (f a + g b) + (f a - g b) := by abel
        _ = 0 := by rw [h₁, h₂, add_zero]
    have h₄ : f a = 0 := (smul_eq_zero.1 h₃).resolve_left two_ne_zero
    have h₅ : g b = 0 := by rwa [h₄, zero_add] at h₁
    exact Prod.ext (hf (h₄.trans (map_zero f).symm)) (hg (h₅.trans (map_zero g).symm))
  have hsurj : Function.Surjective (f.coprod g) := fun x ↦ by
    obtain ⟨a, ha⟩ := hfs ((1 / 2 : ℝ) • (x + τ x)) (by rw [map_smul, map_add, hτ, add_comm])
    obtain ⟨b, hb⟩ := hgs ((1 / 2 : ℝ) • (x - τ x)) (by
      rw [map_smul, map_sub, hτ, ← smul_neg, neg_sub])
    refine ⟨(a, b), ?_⟩
    change f a + g b = x
    rw [ha, hb, ← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
    norm_num
  have h₀ (a : P) (b : M) : β (f a) (g b) = 0 := by
    have := hβ (f a) (g b)
    rw [hf', hg', map_neg] at this
    linarith
  have h₀' (a : P) (b : M) : β (g b) (f a) = 0 := by
    have := hβ (g b) (f a)
    rw [hf', hg', map_neg, LinearMap.neg_apply] at this
    linarith
  rw [sub_eq_add_neg, ← quadIndex_neg, ← quadIndex_prod]
  refine (quadIndex_eq_of_linearEquiv (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩) ?_).symm
  rintro ⟨a, b⟩
  change β (f a + g b) (τ (f a + g b)) = β (f a) (f a) + -β (g b) (g b)
  rw [map_add τ, hf', hg', map_add β, LinearMap.add_apply, map_add, map_add, map_neg, map_neg, h₀,
    h₀']
  ring

end Algebra

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {n : ℕ}

/-- **Double covers**, described by their singular simplices. -/
structure IsDoubleCover (p : C(E, B)) (τ : C(E, E)) : Prop where
  comp_eq : p.comp τ = p
  invol : ∀ x, τ (τ x) = x
  exists_lift : ∀ (n : ℕ) (σ : Sing (TopCat.of B) n), ∃ t : Sing (TopCat.of E) n,
    push (TopCat.ofHom p) t = σ
  eq_or_eq : ∀ (n : ℕ) (t t' : Sing (TopCat.of E) n),
    push (TopCat.ofHom p) t = push (TopCat.ofHom p) t' → t' = t ∨ t' = push (TopCat.ofHom τ) t

namespace IsDoubleCover

variable {p : C(E, B)} {τ : C(E, E)} (hp : IsDoubleCover p τ)

include hp

theorem apply_eq (x : E) : p (τ x) = p x := DFunLike.congr_fun hp.comp_eq x

theorem mapsTo (A : Set B) : MapsTo τ (p ⁻¹' A) (p ⁻¹' A) := fun x hx ↦ by
  rw [mem_preimage, hp.apply_eq]
  exact hx

theorem push_push (t : Sing (TopCat.of E) n) :
    push (TopCat.ofHom τ) (push (TopCat.ofHom τ) t) = t := by
  have h : τ.comp τ = ContinuousMap.id E := ContinuousMap.ext hp.invol
  change push (TopCat.ofHom (τ.comp τ)) t = t
  rw [h]
  rfl

theorem push_deck (t : Sing (TopCat.of E) n) :
    push (TopCat.ofHom p) (push (TopCat.ofHom τ) t) = push (TopCat.ofHom p) t :=
  congrArg (fun f ↦ push (TopCat.ofHom f) t) hp.comp_eq

/-- The sum of the values of a cochain on the two lifts of a simplex. -/
theorem exists_sum (ψ : Sing (TopCat.of E) n → ℝ) : ∃ φ : Sing (TopCat.of B) n → ℝ,
    ∀ t, φ (push (TopCat.ofHom p) t) = ψ t + ψ (push (TopCat.ofHom τ) t) := by
  choose s hs using hp.exists_lift n
  refine ⟨fun σ ↦ ψ (s σ) + ψ (push (TopCat.ofHom τ) (s σ)), fun t ↦ ?_⟩
  have h := hp.eq_or_eq n _ _ (hs (push (TopCat.ofHom p) t))
  change ψ (s _) + ψ (push _ (s _)) = _
  generalize s (push (TopCat.ofHom p) t) = u at h
  obtain rfl | rfl := h
  · rfl
  · rw [hp.push_push, add_comm]

theorem cochain_ext {φ φ' : Sing (TopCat.of B) n → ℝ}
    (h : ∀ t, φ (push (TopCat.ofHom p) t) = φ' (push (TopCat.ofHom p) t)) : φ = φ' :=
  funext fun σ ↦ by
    obtain ⟨t, rfl⟩ := hp.exists_lift n σ
    exact h t

theorem vanishesOn_iff_preimage (A : Set B) (φ : Sing (TopCat.of B) n → ℝ) :
    VanishesOn (X := TopCat.of B) A φ ↔ VanishesOn (X := TopCat.of E) (p ⁻¹' A)
      fun t ↦ φ (push (TopCat.ofHom p) t) := by
  rw [vanishesOn_iff, vanishesOn_iff]
  refine ⟨fun h t ht ↦ h _ ht, fun h σ hσ ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hp.exists_lift n σ
  exact h t hσ

/-- **The pull-back of real relative classes to a double cover is injective.** -/
theorem injective_pairPull (A : Set B) (n : ℕ) : Function.Injective
    (pairPull (k := ℝ) p (mapsTo_preimage' p A) (n + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := ℝ) (M := ModuleCat.of ℝ ℝ) (X := TopCat.of B) a
  obtain ⟨ψ, hψ, hψ'⟩ := (hφ.push (X := TopCat.of E) (TopCat.ofHom p)
    (mapsTo_preimage' p A)).eq_zero_iff.1 ha
  obtain ⟨χ, hχ⟩ := hp.exists_sum ψ
  have h₁ : VanishesOn (X := TopCat.of B) A χ := (hp.vanishesOn_iff_preimage A χ).2 <| by
    refine (vanishesOn_iff (A := p ⁻¹' A) _).2 fun t ht ↦ ?_
    have h₂ := (vanishesOn_iff (A := p ⁻¹' A) ψ).1 hψ
    have h₃ : ψ (push (TopCat.ofHom τ) t) = 0 := h₂ _ fun x ↦ hp.mapsTo A (ht x)
    rw [hχ, h₂ t ht, h₃, add_zero]
  have h₂ : coboundary χ = (2 : ℝ) • φ := hp.cochain_ext fun t ↦ by
    have h₃ : (fun t ↦ χ (push (TopCat.ofHom p) t)) =
      ψ + fun t ↦ ψ (push (TopCat.ofHom τ) t) := funext hχ
    refine (coboundary_push _ χ t).symm.trans ?_
    rw [h₃, coboundary_add]
    refine (congrArg (coboundary ψ t + ·) (coboundary_push _ ψ t)).trans ?_
    rw [hψ']
    change φ _ + φ (push _ (push _ t)) = 2 * φ _
    rw [hp.push_deck, two_mul]
  have h₃ := (hφ.smul 2).eq_zero_iff.2 ⟨χ, h₁, h₂⟩
  exact (smul_eq_zero.1 h₃).resolve_left two_ne_zero

theorem exists_descend (A : Set B) (b : PairH ℝ E (p ⁻¹' A) (n + 1)) :
    ∃ a : PairH ℝ B A (n + 1), pairPull p (mapsTo_preimage' p A) (n + 1) a =
      (1 / 2 : ℝ) • (b + pairPull τ (hp.mapsTo A) (n + 1) b) := by
  obtain ⟨ψ, hψ⟩ := exists_relRepresents (k := ℝ) (M := ModuleCat.of ℝ ℝ) (X := TopCat.of E) b
  obtain ⟨χ, hχ⟩ := hp.exists_sum ψ
  have h₀ := hψ.add (hψ.push (X := TopCat.of E) (TopCat.ofHom τ) (hp.mapsTo A))
  have h₁ : (fun t ↦ χ (push (TopCat.ofHom p) t)) =
      ψ + fun t ↦ ψ (push (TopCat.ofHom τ) t) := funext hχ
  rw [← h₁] at h₀
  have hc : IsCocycle χ := fun σ ↦ by
    obtain ⟨t, rfl⟩ := hp.exists_lift _ σ
    exact (coboundary_push _ χ t).symm.trans (h₀.isCocycle t)
  obtain ⟨a, ha⟩ := hc.exists_relRepresents (k := ℝ) (M := ModuleCat.of ℝ ℝ)
    ((hp.vanishesOn_iff_preimage A χ).2 h₀.vanishesOn)
  refine ⟨(1 / 2 : ℝ) • a, (map_smul _ _ _).trans (congrArg _ ?_)⟩
  exact relRepresents_unique (ha.push (X := TopCat.of E) (TopCat.ofHom p)
    (mapsTo_preimage' p A)) h₀

/-- **Half of the transfer**: the homomorphism from the relative classes of `E` to those of `B` with
`p^* (descend b) = (b + τ^*b) / 2`. -/
def descend (A : Set B) (n : ℕ) : PairH ℝ E (p ⁻¹' A) (n + 1) →ₗ[ℝ] PairH ℝ B A (n + 1) where
  toFun b := (hp.exists_descend A b).choose
  map_add' b b' := hp.injective_pairPull A n <| by
    refine (hp.exists_descend A _).choose_spec.trans (Eq.trans ?_ ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (hp.exists_descend A b).choose_spec
        (hp.exists_descend A b').choose_spec)).symm)
    rw [map_add, ← smul_add]
    exact congrArg _ (add_add_add_comm _ _ _ _)
  map_smul' c b := hp.injective_pairPull A n <| by
    refine (hp.exists_descend A _).choose_spec.trans (Eq.trans ?_ ((map_smul _ _ _).trans
      (congrArg (c • ·) (hp.exists_descend A b).choose_spec)).symm)
    rw [map_smul, ← smul_add]
    exact smul_comm _ _ _

theorem pairPull_descend (A : Set B) (b : PairH ℝ E (p ⁻¹' A) (n + 1)) :
    pairPull p (mapsTo_preimage' p A) (n + 1) (hp.descend A n b) =
      (1 / 2 : ℝ) • (b + pairPull τ (hp.mapsTo A) (n + 1) b) :=
  (hp.exists_descend A b).choose_spec

/-- The classes that come from `B` are invariant. -/
theorem pairPull_deck (A : Set B) (a : PairH ℝ B A n) :
    pairPull τ (hp.mapsTo A) n (pairPull p (mapsTo_preimage' p A) n a) =
      pairPull p (mapsTo_preimage' p A) n a :=
  (pairPull_pairPull _ _ _ _ n a).trans (LinearMap.congr_fun (pairPull_congr hp.comp_eq _ _ n) a)

theorem pairPull_deck_deck (A : Set B) (b : PairH ℝ E (p ⁻¹' A) n) :
    pairPull τ (hp.mapsTo A) n (pairPull τ (hp.mapsTo A) n b) = b :=
  (pairPull_pairPull _ _ _ _ n b).trans ((LinearMap.congr_fun (pairPull_congr
    (ContinuousMap.ext hp.invol : τ.comp τ = ContinuousMap.id E) _
      (mapsTo_id_of_subset subset_rfl) n) b).trans (pairPull_id _ n b))

theorem descend_pairPull (A : Set B) (a : PairH ℝ B A (n + 1)) :
    hp.descend A n (pairPull p (mapsTo_preimage' p A) (n + 1) a) = a :=
  hp.injective_pairPull A n <| by
    rw [hp.pairPull_descend, hp.pairPull_deck, ← two_smul ℝ, smul_smul]
    norm_num

/-- **The invariant classes are the classes that come from `B`.** -/
theorem pairPull_descend_of_invariant (A : Set B) {b : PairH ℝ E (p ⁻¹' A) (n + 1)}
    (hb : pairPull τ (hp.mapsTo A) (n + 1) b = b) :
    pairPull p (mapsTo_preimage' p A) (n + 1) (hp.descend A n b) = b := by
  rw [hp.pairPull_descend, hb, ← two_smul ℝ, smul_smul]
  norm_num

theorem descend_deck (A : Set B) (b : PairH ℝ E (p ⁻¹' A) (n + 1)) :
    hp.descend A n (pairPull τ (hp.mapsTo A) (n + 1) b) = hp.descend A n b :=
  hp.injective_pairPull A n <| by
    rw [hp.pairPull_descend, hp.pairPull_descend, hp.pairPull_deck_deck]
    exact congrArg _ (add_comm _ _)

end IsDoubleCover

/-- **Covering maps with two sheets**: a surjective covering map `p` whose fibres are the orbits of
an involution `τ`. The cover may be trivial over some or all components of the base. -/
theorem IsDoubleCover.of_isCoveringMap {p : C(E, B)} {τ : C(E, E)} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hτ : ∀ x, τ (τ x) = x) (hpτ : ∀ x, p (τ x) = p x)
    (hf : ∀ x y, p x = p y → y = x ∨ y = τ x) : IsDoubleCover p τ where
  comp_eq := ContinuousMap.ext hpτ
  invol := hτ
  exists_lift n σ := by
    obtain ⟨e, he⟩ := hs (simplexMap σ (Classical.arbitrary _))
    obtain ⟨g, ⟨-, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts (simplexMap σ) _ e he
    refine ⟨((TopCat.of E).toSSetObjEquiv _).symm g,
      ((TopCat.of B).toSSetObjEquiv _).injective (ContinuousMap.ext fun t ↦ ?_)⟩
    refine Eq.trans ?_ (congrFun hg t)
    have h : simplexMap (((TopCat.of E).toSSetObjEquiv _).symm g) = g :=
      ((TopCat.of E).toSSetObjEquiv (Opposite.op (SimplexCategory.mk n))).apply_symm_apply g
    exact congrArg (fun f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), E) ↦ p (f t)) h
  eq_or_eq n t t' h := by
    have h₁ (x) : p (simplexMap t x) = p (simplexMap t' x) :=
      DFunLike.congr_fun (congrArg simplexMap h) x
    let x₀ : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
    refine (hf _ _ (h₁ x₀)).imp (fun h₂ ↦ ?_) fun h₂ ↦ ?_
    · refine ((TopCat.of E).toSSetObjEquiv _).injective (DFunLike.coe_injective ?_)
      exact hp.eq_of_comp_eq (simplexMap t').continuous (simplexMap t).continuous
        (funext fun x ↦ (h₁ x).symm) x₀ h₂
    · refine ((TopCat.of E).toSSetObjEquiv _).injective (DFunLike.coe_injective ?_)
      exact hp.eq_of_comp_eq (simplexMap t').continuous (τ.comp (simplexMap t)).continuous
        (funext fun x ↦ ((hpτ _).trans (h₁ x)).symm) x₀ h₂

end TopComb.InvolutionSignature
