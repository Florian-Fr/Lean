module

public import TopComb.WreathSquareSpectral.BaseChange
public import TopComb.WreathSquareSpectral.TwistedPages

/-!
# Maps of associated bundles with the same fibre and the second page

Let `π : W → B` and `π' : W' → B'` be the bundles with fibre `F` associated with principal coverings
`p : E → B` and `p' : E' → B'`, and let `φ : E → E'`, `f : W → W'` and `β : B → B'` be maps with
`f [e, y] = [φ e, y]` and `π' f = β π`. They induce a morphism of the Serre spectral sequences
`E_r(W') → E_r(W)` (`TopComb.WreathSquareSpectral.bundleSequenceMap`).

* The classes of a cochain of `W'` for the charts are compatible with the morphism
  (`TopComb.WreathSquareSpectral.IsAssociatedBundle.valueClass_bundlePull`). On the columns `0` it
  corresponds to the inclusion of invariant classes of `F`; so it is injective there
  (`TopComb.WreathSquareSpectral.IsAssociatedBundle.injective_bundleSequenceMap_zero`). The groups
  of the two coverings may be different.
* For double covers and an equivariant map `φ` it maps `wⁿ u` to `wⁿ u`, for every invariant class
  `u` of `F` (`TopComb.WreathSquareSpectral.IsAssociatedBundle.bundleSequenceMap_powerClass`).
* Hence, if `Hⁱ(E; 𝔽₂) = 0` for `1 ≤ i ≤ n`, it is surjective on `E₂^{n,*}`, and if in addition
  `Hⁱ(E'; 𝔽₂) = 0` for `1 ≤ i ≤ n`, it is an isomorphism there; for the injectivity the vanishing of
  `Hⁱ(E; 𝔽₂)` for `1 ≤ i < n` is sufficient.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti Module Topology

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)
open Height (H Sing)

/-! ### The morphism of the spectral sequences -/

section Maps

variable {k : Type} [CommRing k] {B W B' W' : Type} [TopologicalSpace B] [TopologicalSpace W]
  [TopologicalSpace B'] [TopologicalSpace W'] {π : C(W, B)} {π' : C(W', B')}
  (f : C(W, W')) (β : C(B, B')) (hf : ∀ w, π' (f w) = β (π w))

open IsAssociatedBundle (singularProj)

theorem singularAbsoluteMap_right_app {n : ℕ} (σ : (singularAbsolute W).right _⦋n⦌) :
    (singularAbsoluteMap f).right.app _ σ = (TopCat.toSSet.map (TopCat.ofHom f)).app _ σ :=
  singularSimplex.injective (ContinuousMap.ext fun _ ↦ absoluteMap_fst_apply _ _)

include hf in
theorem singularAbsoluteMap_comp_proj : (singularAbsoluteMap f).right ≫ singularProj π' =
    singularProj π ≫ TopCat.toSSet.map (TopCat.ofHom β) := by
  ext n σ
  obtain ⟨n⟩ := n
  refine (congrArg ((singularProj π').app _) (singularAbsoluteMap_right_app f σ)).trans ?_
  exact singularSimplex.injective (ContinuousMap.ext fun _ ↦ hf _)

variable (k) in
/-- **The morphism of the Serre spectral sequences** `E_r(W') → E_r(W)` of a map `f : W → W'` over a
map `β : B → B'` of the bases. -/
def bundleSequenceMap :
    (serreTower k π').spectralSequence ⟶ (serreTower k π).spectralSequence :=
  baseChangeMap k (singularAbsoluteMap f) (TopCat.toSSet.map (TopCat.ofHom β))
    (singularAbsoluteMap_comp_proj f β hf)

/-- The composition of a cochain of the filtration with `f`. -/
abbrev bundlePull (r p n : ℕ) :
    filteredCochains k (singularProj π') r p n →ₗ[k] filteredCochains k (singularProj π) r p n :=
  baseChangePull (singularAbsoluteMap f) (TopCat.toSSet.map (TopCat.ofHom β))
    (singularAbsoluteMap_comp_proj f β hf) r p n

variable (k) in
/-- The homomorphism `E₂^{n,s}(W') → E₂^{n,s}(W)`. -/
abbrev secondPageMap (n s : ℕ) :
    ((serreTower k π').spectralSequence.page 2).X ((n : ℤ), (s : ℤ)) ⟶
      ((serreTower k π).spectralSequence.page 2).X ((n : ℤ), (s : ℤ)) :=
  ((bundleSequenceMap k f β hf).hom 2 one_le_two).f ((n : ℤ), (s : ℤ))

theorem secondPageMap_filteredPageClass {n s m : ℕ} (hn : n + s = m)
    (x : filteredCochains k (singularProj π') 2 n m) :
    secondPageMap k f β hf n s (filteredPageClass k (singularProj π') 2 one_le_two n s m hn x) =
      filteredPageClass k (singularProj π) 2 one_le_two n s m hn (bundlePull f β hf 2 n m x) :=
  baseChangeMap_filteredPageClass _ _ _ 2 one_le_two n s m hn x

end Maps

namespace IsAssociatedBundle

/-! ### The classes for the charts -/

section Charts

variable {k : Type} [CommRing k] {Γ Γ' E B W E' B' W' F : Type} [Group Γ] [Group Γ']
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace W] [TopologicalSpace E']
  [TopologicalSpace B'] [TopologicalSpace W'] [TopologicalSpace F] [MulAction Γ E] [MulAction Γ F]
  [MulAction Γ' E'] {_ : MulAction Γ' F}
  {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle Γ p q π)
  {p' : C(E', B')} {q' : C(E' × F, W')} {π' : C(W', B')} (h' : IsAssociatedBundle Γ' p' q' π')
  (φ : C(E, E')) (f : C(W, W')) (β : C(B, B')) (hf : ∀ w, π' (f w) = β (π w))
  (hφ : ∀ e y, f (q (e, y)) = q' (φ e, y))

include hφ in
/-- **The classes for the charts are compatible with maps of bundles.** -/
theorem valueClass_bundlePull {n s m : ℕ} (hn : n + s = m)
    (e : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) (x : filteredCochains k (singularProj π') 1 n m) :
    (h.chart e).valueClass hn (bundlePull f β hf 1 n m x) =
      (h'.chart ((TopCat.toSSet.map (TopCat.ofHom φ)).app _ e)).valueClass hn x := by
  rw [SimplexChart.valueClass_apply, SimplexChart.valueClass_apply]
  refine congrArg _ (Subtype.ext ?_)
  refine congrArg (shuffleValue n s m hn) (funext fun z ↦ congrArg x.1 ?_)
  refine (singularAbsoluteMap_right_app f _).trans ?_
  exact singularSimplex.injective (ContinuousMap.ext fun t ↦ hφ _ _)

include h h' hφ in
/-- **The column `0`**: the homomorphism `E₂^{0,s}(W') → E₂^{0,s}(W)` is injective. -/
theorem injective_bundleSequenceMap_zero [ContinuousConstSMul Γ F] [ContinuousConstSMul Γ' F]
    [PathConnectedSpace E] [PathConnectedSpace E'] (s : ℕ) :
    Function.Injective (secondPageMap k f β hf 0 s) := by
  let e₀ : (TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌ :=
    pointSimplex E (Classical.choice PathConnectedSpace.nonempty)
  obtain ⟨ε, hε⟩ := (h.chartSystem k).exists_columnZeroEquiv e₀ s
  obtain ⟨ε', hε'⟩ := (h'.chartSystem k).exists_columnZeroEquiv
    ((TopCat.toSSet.map (TopCat.ofHom φ)).app _ e₀) s
  have key (u) : (ε (secondPageMap k f β hf 0 s u) :
      (relCochains k (singularAbsolute F)).homology s) = ε' u := by
    obtain ⟨x, rfl⟩ := surjective_filteredPageClass k (singularProj π') 2 one_le_two 0 s s
      (zero_add s) u
    refine (congrArg (fun z ↦ (ε z).1) (secondPageMap_filteredPageClass f β hf _ x)).trans ?_
    refine (hε _).trans (Eq.trans ?_ (hε' x).symm)
    exact h.valueClass_bundlePull h' φ f β hf hφ (zero_add s) e₀ (toOne one_le_two x)
  exact fun u v huv ↦ ε'.injective (Subtype.ext
    ((key u).symm.trans ((congrArg (fun z ↦ (ε z).1) huv).trans (key v))))

end Charts

end IsAssociatedBundle

/-! ### Labels -/

section Labels

local notation "𝔽" => ZMod 2

variable {K L : SSet.{0}} (I : LabelledInvolution K) (J : LabelledInvolution L) (g : K ⟶ L)
  (hg : I.map ≫ g = g ≫ J.map) {M : Type} [AddCommGroup M] [Module 𝔽 M] {t : M →ₗ[𝔽] M}

/-- The involution of `K` with the labels of the images under an equivariant map `K → L`. -/
def pullLabels : LabelledInvolution K where
  map := I.map
  map_map := I.map_map
  label v := J.label (g.app _ v)
  label_map v := (congrArg J.label
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) v)).trans (J.label_map _)

theorem powerSmul_comp (n : ℕ) (u : M) :
    powerSmul J n u ∘ g.app (op ⦋n⦌) = powerSmul (pullLabels I J g hg) n u := by
  induction n with
  | zero => rw [powerSmul_zero, powerSmul_zero]; rfl
  | succ n ih =>
    rw [powerSmul_succ, powerSmul_succ, ← ih]
    refine funext fun σ ↦ ?_
    change J.step (g.app _ σ) • powerSmul J n u (L.δ 0 (g.app _ σ)) =
      (pullLabels I J g hg).step σ • powerSmul J n u (g.app _ (K.δ 0 σ))
    rw [LabelledInvolution.step_app (pullLabels I J g hg) J g fun _ ↦ rfl, Steenrod.δ_app]

include hg in
theorem IsEquivariantCobd.comp {n : ℕ} {c : L _⦋n⦌ → M} (hc : IsEquivariantCobd J t c) :
    IsEquivariantCobd I t (c ∘ g.app (op ⦋n⦌)) := by
  cases n with
  | zero => rw [show c = 0 from hc]; exact rfl
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := hc
    refine ⟨w ∘ g.app _, funext fun σ ↦ ?_, valueCobd_comp_map g w⟩
    refine Eq.trans ?_ (congrFun hw (g.app _ σ))
    exact congrArg (fun σ ↦ t (w σ))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋n⦌)) σ)

include hg in
/-- **The class of the cocycle `fⁿ · u` is natural**: it does not depend on the labels. -/
theorem isEquivariantCobd_powerSmul_comp (n : ℕ) {u : M} (hu : t u = u) :
    IsEquivariantCobd I t (powerSmul J n u ∘ g.app (op ⦋n⦌) + powerSmul I n u) := by
  rw [powerSmul_comp I J g hg]
  let I' := pullLabels I J g hg
  induction n with
  | zero => rw [powerSmul_zero, powerSmul_zero, cochain_add_self]; exact rfl
  | succ n ih =>
    have h₁ : powerSmul I' (n + 1) u + powerSmul I (n + 1) u =
        valueCobd K M n (labelMul I' n (powerSmul I' n u) + labelMul I n (powerSmul I' n u)) +
          stepMul I n (powerSmul I' n u + powerSmul I n u) := by
      rw [map_add, valueCobd_labelMul, valueCobd_labelMul, valueCobd_powerSmul, map_zero, map_zero,
        add_zero, add_zero, powerSmul_succ, powerSmul_succ, map_add, add_add_add_comm,
        add_assoc, ← add_assoc (stepMul I n _) (stepMul I n _), cochain_add_self, zero_add]
    rw [h₁]
    refine IsEquivariantCobd.add ⟨_, ?_, rfl⟩ ih.stepMul
    have h₂ : twist I t n (powerSmul I' n u) = powerSmul I' n u :=
      (twist_powerSmul (I := I') n u).trans (congrArg _ hu)
    have h₃ : twist I t n (labelMul I' n (powerSmul I' n u)) =
        labelMul I' n (powerSmul I' n u) + powerSmul I' n u :=
      (twist_labelMul I' (powerSmul I' n u)).trans (by rw [show twist I' t n _ = _ from h₂])
    rw [map_add, h₃, twist_labelMul, h₂, add_add_add_comm, cochain_add_self, add_zero]

end Labels

/-! ### Double covers -/

namespace IsAssociatedBundle

local notation "𝔽" => ZMod 2

variable {E B W E' B' W' F : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace W]
  [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace W'] [TopologicalSpace F]
  [MulAction ℤˣ E] [MulAction ℤˣ E'] [MulAction ℤˣ F]
  {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle ℤˣ p q π)
  {p' : C(E', B')} {q' : C(E' × F, W')} {π' : C(W', B')} (h' : IsAssociatedBundle ℤˣ p' q' π')
  (φ : C(E, E')) (hφ' : ∀ e, φ ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • φ e)
  (f : C(W, W')) (β : C(B, B')) (hf : ∀ w, π' (f w) = β (π w))
  (hφ : ∀ e y, f (q (e, y)) = q' (φ e, y))

include hφ' in
theorem sheetInvolution_comp : h.sheetInvolution.map ≫ TopCat.toSSet.map (TopCat.ofHom φ) =
    TopCat.toSSet.map (TopCat.ofHom φ) ≫ h'.sheetInvolution.map := by
  ext n σ
  obtain ⟨n⟩ := n
  exact singularSimplex.injective (ContinuousMap.ext fun _ ↦ hφ' _)

variable [ContinuousConstSMul ℤˣ F] [PathConnectedSpace E] [PathConnectedSpace E']

include hφ hφ' in
/-- **The morphism of the spectral sequences maps `wⁿ u` to `wⁿ u`**, for every invariant class `u`
of the fibre. -/
theorem bundleSequenceMap_powerClass (n s : ℕ) (u : fixedPart (fibreInvolution F s)) :
    secondPageMap 𝔽 f β hf n s (h'.powerClass n s u) = h.powerClass n s u := by
  obtain ⟨x, hx⟩ := surjective_filteredPageClass 𝔽 (singularProj π') 2 one_le_two n s _ rfl
    (h'.powerClass n s u)
  have h₁ : h'.equivariantClass s n ⟨_, h'.chartValues_mem rfl x⟩ =
      h'.equivariantClass s n (h'.powerCocycle n s u) := by
    rw [← h'.pageEquiv_filteredPageClass rfl x, hx]
    exact LinearEquiv.apply_symm_apply _ _
  have h₂ : IsEquivariantCobd h'.sheetInvolution (fibreInvolution F s)
      (h'.chartValues rfl (toOne one_le_two x) + powerSmul h'.sheetInvolution n u.1) := by
    refine (h'.equivariantClass_eq_zero_iff (⟨_, h'.chartValues_mem rfl x⟩ +
      h'.powerCocycle n s u)).1 ?_
    rw [map_add, h₁]
    exact add_self_eq_zero' _
  have hg := h.sheetInvolution_comp h' φ hφ'
  have h₃ := (h₂.comp h.sheetInvolution _ _ hg).add
    (isEquivariantCobd_powerSmul_comp h.sheetInvolution _ _ hg n (mem_fixedPart.1 u.2))
  refine (congrArg _ hx.symm).trans ((secondPageMap_filteredPageClass f β hf rfl x).trans ?_)
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  rw [h.pageEquiv_filteredPageClass]
  refine eq_of_add_eq_zero' ((map_add (h.equivariantClass s n) _ _).symm.trans ?_)
  refine (h.equivariantClass_eq_zero_iff _).2 (cast (congrArg _ ?_) h₃)
  refine funext fun e ↦ ?_
  have h₄ : h.chartValues rfl (toOne one_le_two (bundlePull f β hf 2 n (n + s) x)) e =
      h'.chartValues rfl (toOne one_le_two x)
        ((TopCat.toSSet.map (TopCat.ofHom φ)).app _ e) :=
    congrArg (absoluteEquiv 𝔽 F s)
      (h.valueClass_bundlePull h' φ f β hf hφ rfl e (toOne one_le_two x))
  change _ + powerSmul h'.sheetInvolution n u.1 _ + (powerSmul h'.sheetInvolution n u.1 _ +
    powerSmul h.sheetInvolution n u.1 e) = h.chartValues rfl
      (toOne one_le_two (bundlePull f β hf 2 n (n + s) x)) e + powerSmul h.sheetInvolution n u.1 e
  rw [h₄, add_assoc, ← add_assoc (powerSmul h'.sheetInvolution n u.1 _), add_self_eq_zero',
    zero_add]

include h h' hφ hφ' in
/-- **Surjectivity**: if `Hⁱ(E; 𝔽₂) = 0` for `1 ≤ i ≤ n`, the homomorphism
`E₂^{n,s}(W') → E₂^{n,s}(W)` is surjective. -/
theorem surjective_secondPageMap {n : ℕ} (hE : ∀ i < n, Subsingleton (H E (i + 1))) (s : ℕ) :
    Function.Surjective (secondPageMap 𝔽 f β hf n s) := fun v ↦ by
  obtain ⟨u, rfl⟩ := h.surjective_powerClass hE v
  exact ⟨_, h.bundleSequenceMap_powerClass h' φ hφ' f β hf hφ n s u⟩

include h h' hφ hφ' in
/-- **Injectivity**: if `Hⁱ(E'; 𝔽₂) = 0` for `1 ≤ i ≤ n` and `Hⁱ(E; 𝔽₂) = 0` for `1 ≤ i < n`, the
homomorphism `E₂^{n,s}(W') → E₂^{n,s}(W)` is injective. -/
theorem injective_secondPageMap {n : ℕ} (hE' : ∀ i < n, Subsingleton (H E' (i + 1)))
    (hE : ∀ i, i + 1 < n → Subsingleton (H E (i + 1))) (s : ℕ) :
    Function.Injective (secondPageMap 𝔽 f β hf n s) := by
  cases n with
  | zero => exact h.injective_bundleSequenceMap_zero h' φ f β hf hφ s
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨u, rfl⟩ := h'.surjective_powerClass hE' v
    rw [h.bundleSequenceMap_powerClass h' φ hφ' f β hf hφ] at hv
    exact (h'.powerClass_succ_eq_zero_iff (fun i hi ↦ hE' i (by omega)) u).2
      ((h.powerClass_succ_eq_zero_iff (fun i hi ↦ hE i (by omega)) u).1 hv)

end IsAssociatedBundle

end TopComb.WreathSquareSpectral
