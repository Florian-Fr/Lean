module

public import TopComb.InvolutionSignature.PieceForm

@[expose] public section

/-!
# The form of a tube

Let `P` be a piece of an involution `T` on an oriented manifold `N`, and let `π : N → Y` be a map
with `π ∘ T = π`. Let `θ ∈ Hʳ(N, low; ℝ)`, `r` even, be a class such that `x ↦ π^*x ⌣ θ` is an
isomorphism of `Hᵖ(Y)` with `Hᵐ(N, low)`, `m = p + r`. Then the form of the piece is the form
`(x, x') ↦ λ(x ⌣ x')` on `Hᵖ(Y)`, where `λ(z) = ⟨π^*z ⌣ (θ ⌣ T^*θ), [N]⟩`
(`TopComb.InvolutionSignature.Piece.quadIndex_form_eq_base`).
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Topology TauCeti Module TopologicalSpace
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

section Products

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B : Set X} {n p q r s m : ℕ}

/-- The product with an absolute class on the left can be taken out of a relative product. -/
theorem unionCup_cupPull_left (hA : IsOpen A) (hB : IsOpen B) (hpq : p + q = m) (hmr : m + r = n)
    (hqr : q + r = s) (hps : p + s = n) (a : PairH k X A q) (b : PairH k X B r) (y : AbsH k X p) :
    unionCup hA hB hmr (cupPull A (ContinuousMap.id X) hpq a y) b =
      cupPull (A ∪ B) (ContinuousMap.id X) hps (unionCup hA hB hqr a b) y := by
  have h₀ : absPull (ContinuousMap.id X) p y = y := absPull_id p y
  have h₁ := TopPair.pullbackCup_apply (M := ModuleCat.of k k)
    (TopPair.ofSubset (X := TopCat.of X) A) (TopCat.ofHom (ContinuousMap.id X)) hpq a y
  have h₂ := TopPair.pullbackCup_apply (M := ModuleCat.of k k)
    (TopPair.ofSubset (X := TopCat.of X) (A ∪ B)) (TopCat.ofHom (ContinuousMap.id X)) hps
      (unionCup hA hB hqr a b) y
  have h₃ := singularCup_excisiveCup (X := TopCat.of X) k
    (u₁₂ := (λ_ (𝟙_ (ModuleCat.{0} k))).inv) (u := (λ_ (𝟙_ (ModuleCat.{0} k))).inv)
    (u₂₃ := (λ_ (𝟙_ (ModuleCat.{0} k))).inv) (u' := (λ_ (𝟙_ (ModuleCat.{0} k))).inv)
    (μ₁₂ := (ρ_ (𝟙_ (ModuleCat.{0} k))).hom) (μ := (ρ_ (𝟙_ (ModuleCat.{0} k))).hom)
    (μ₂₃ := (ρ_ (𝟙_ (ModuleCat.{0} k))).hom) (μ' := (ρ_ (𝟙_ (ModuleCat.{0} k))).hom)
    (by monoidal) (by monoidal) (isExcisiveFamily_union (k := k) hA hB)
    (isExcisiveFamily_union (k := k) hA hB) hpq hmr hqr hps y a b
  refine (congrArg (fun c ↦ unionCup hA hB hmr c b) (h₁.trans ?_)).trans
    (h₃.trans (Eq.trans ?_ h₂.symm))
  · exact congrArg (fun c ↦ (TopPair.ofSubset (X := TopCat.of X) A).singularCup k _ _ p q m hpq c a)
      h₀
  · exact congrArg (fun c ↦ (TopPair.ofSubset (X := TopCat.of X) (A ∪ B)).singularCup k _ _ p s n
      hps c (unionCup hA hB hqr a b)) h₀.symm

/-- The product with an absolute class on the right factor, for a first factor of even degree. -/
theorem unionCup_cupPull_right (hA : IsOpen A) (hB : IsOpen B) (hpq : p + q = m) (hmr : r + m = n)
    (hqr : r + q = s) (hps : p + s = n) (hr : Even r) (a : PairH k X A r) (b : PairH k X B q)
    (y : AbsH k X p) :
    unionCup hA hB hmr a (cupPull B (ContinuousMap.id X) hpq b y) =
      cupPull (A ∪ B) (ContinuousMap.id X) hps (unionCup hA hB hqr a b) y := by
  have hs (t : ℕ) : ((-1 : ℤ) ^ (t * r)) = 1 := (hr.mul_left t).neg_one_pow
  have h₁ := unionCup_comm hB hA ((add_comm m r).trans hmr) hmr
    (cupPull B (ContinuousMap.id X) hpq b y) a
  have h₂ := unionCup_comm hB hA ((add_comm q r).trans hqr) hqr b a
  have h₃ := unionCup_cupPull_left hB hA hpq ((add_comm m r).trans hmr) ((add_comm q r).trans hqr)
    hps b a y
  rw [hs, one_smul] at h₁ h₂
  rw [h₁, h₂, h₃]
  exact res_cupPull _ hps _ y

/-- The product of the restrictions to smaller subsets. -/
theorem unionCup_res {A₀ B₀ : Set X} (hA₀ : IsOpen A₀) (hB₀ : IsOpen B₀) (hA : IsOpen A)
    (hB : IsOpen B) (h : p + q = n) (h₁ : A₀ ⊆ A) (h₂ : B₀ ⊆ B) (a : PairH k X A p)
    (b : PairH k X B q) : unionCup hA₀ hB₀ h (res h₁ p a) (res h₂ q b) =
      res (union_subset_union h₁ h₂) n (unionCup hA hB h a b) :=
  (pairPull_unionCup hA₀ hB₀ hA hB h (ContinuousMap.id X) (mapsTo_id_of_subset h₁)
    (mapsTo_id_of_subset h₂) a b).symm

/-- The products with two classes of the base. -/
theorem cupPull_cupPull (π : C(X, Y)) {p' : ℕ} (hpq : p + q = m) (hps : p' + m = n)
    (h : p' + p = r) (h' : r + q = n) (a : PairH k X A q) (x : AbsH k Y p') (y : AbsH k Y p) :
    cupPull A π hps (cupPull A π hpq a y) x = cupPull A π h' a (cohomologyCup h x y) := by
  have h₁ := (TopPair.ofSubset (X := TopCat.of X) A).pullbackCup_pullbackCup (K := k)
    (M := ModuleCat.of k k) (Z := TopCat.of Y) (TopCat.ofHom π) h hpq hps h' a y x
  refine h₁.trans ?_
  rw [cohomologyCup, unitors_equal]
  rfl

/-- **The product of two classes that come from the base.** -/
theorem unionCup_cupPull_cupPull (hA : IsOpen A) (hB : IsOpen B) (π : C(X, Y)) (h : p + r = m)
    (hm : m + m = n) (h₂ : (p + p) + (r + r) = n) (hr : Even r) (a : PairH k X A r)
    (b : PairH k X B r) (x x' : AbsH k Y p) :
    unionCup hA hB hm (cupPull A π h a x) (cupPull B π h b x') =
      cupPull (A ∪ B) π h₂ (unionCup hA hB rfl a b) (cohomologyCup rfl x x') := by
  have e {Z : Set X} {j l : ℕ} (h : p + j = l) (c : PairH k X Z j) (x : AbsH k Y p) :
      cupPull Z π h c x = cupPull Z (ContinuousMap.id X) h c (absPull π p x) :=
    cupPull_comp (ContinuousMap.id X) π h c x
  rw [e h a, e h b, unionCup_cupPull_left hA hB h hm rfl (by omega : p + (r + m) = n),
    unionCup_cupPull_right hA hB h rfl rfl (by omega : p + (r + r) = r + m) hr, ← e, ← e]
  exact cupPull_cupPull π _ _ rfl h₂ _ x x'

end Products

namespace Piece

variable {k : Type} [CommRing k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [TopologicalSpace Y] {n m p r : ℕ} (o : HomologicalOrientation X E (n + 1))
  (hn : finrank ℝ E = n + 1) (P : Piece X) (π : C(X, Y))

/-- **The functional on the base**: `z ↦ ⟨π^*z ⌣ (θ ⌣ T^*θ), [X]⟩`. -/
def baseFunctional (θ : PairH k X P.low r) (h : (p + p) + (r + r) = n + 1) :
    AbsH k Y (p + p) →ₗ[k] k :=
  endFunctional o hn P.isCompact ∘ₗ cupPull (P.low ∪ P.up) π h
    (unionCup P.isOpen_low P.isOpen_up rfl θ (pairPull P.T P.mapsTo_up r θ))

/-- The form on the base of a functional `λ`: `(x, x') ↦ λ(x ⌣ x')`. -/
def baseForm (l : AbsH k Y (p + p) →ₗ[k] k) : AbsH k Y p →ₗ[k] AbsH k Y p →ₗ[k] k :=
  (cohomologyCup rfl).compr₂ l

theorem baseForm_apply (l : AbsH k Y (p + p) →ₗ[k] k) (x x' : AbsH k Y p) :
    baseForm l x x' = l (cohomologyCup rfl x x') := rfl

/-- **The form of a piece on the classes that come from the base.** -/
theorem form_cupPull (hπ : π.comp P.T = π) (θ : PairH k X P.low r) (h : p + r = m)
    (hm : m + m = n + 1) (h₂ : (p + p) + (r + r) = n + 1) (hr : Even r) (x x' : AbsH k Y p) :
    P.form o hn hm (cupPull P.low π h θ x) (cupPull P.low π h θ x') =
      baseForm (P.baseFunctional o hn π θ h₂) x x' := by
  have h₁ : pairPull P.T P.mapsTo_up m (cupPull P.low π h θ x') =
      cupPull P.up π h (pairPull P.T P.mapsTo_up r θ) x' := by
    rw [pairPull_cupPull, hπ]
  have h₃ := unionCup_cupPull_cupPull P.isOpen_low P.isOpen_up π h hm h₂ hr θ
    (pairPull P.T P.mapsTo_up r θ) x x'
  rw [form_apply, h₁, relCup_apply, res_self, h₃]
  rfl

/-- **The index of the form of a tube** is the index of the form `(x, x') ↦ λ(x ⌣ x')` of the
base. -/
theorem quadIndex_form_eq_base (hπ : π.comp P.T = π) (θ : PairH ℝ X P.low r) (h : p + r = m)
    (hm : m + m = n + 1) (h₂ : (p + p) + (r + r) = n + 1) (hr : Even r)
    (hθ : Function.Bijective (cupPull P.low π h θ)) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
        (baseForm (P.baseFunctional o hn π θ h₂))) :=
  (quadIndex_eq_of_linearEquiv (LinearEquiv.ofBijective _ hθ) fun x ↦
    P.form_cupPull o hn π hπ θ h hm h₂ hr x x).symm

end Piece

end TopComb.InvolutionSignature
