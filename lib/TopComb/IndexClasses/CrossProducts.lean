module

public import TopComb.InvolutionSignature.TubeForm
public import TopComb.IndexClasses.ProductIndex

@[expose] public section

/-!
# Products of relative classes

For open subsets `A ⊆ X` and `B ⊆ Y` and a set `Z ⊆ A × Y ∪ X × B` there is the product

`Hᵖ(X, A; k) × H^q(Y, B; k) → Hⁿ(X × Y, Z; k)`, `(a, b) ↦ a × b`, `p + q = n`.

* `TopComb.IndexClasses.relCup_assoc`: associativity of the relative cup products of open subsets;
* `TopComb.IndexClasses.cross`: the product, natural in both variables
  (`TopComb.IndexClasses.pairPull_cross`);
* `TopComb.IndexClasses.cross_assoc`: `(a × b) × c = a × (b × c)`;
* `TopComb.IndexClasses.cross_cupPull`: `(x ⌣ a) × (y ⌣ b) = ± (x × y) ⌣ (a × b)` for absolute
  classes `x` and `y`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Topology TauCeti
open TopComb.FramedManifolds TopComb.InvolutionSignature

namespace TopComb.IndexClasses

/-- The homomorphism of a composition of maps of pairs. -/
theorem pairPull_triangle {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] {A : Set X} {B : Set Y} {C : Set W} {f : C(X, Y)} (hf : MapsTo f A B)
    {g : C(Y, W)} (hg : MapsTo g B C) {e : C(X, W)} (he : MapsTo e A C)
    (h : ∀ x, g (f x) = e x) (n : ℕ) (a : PairH ℝ W C n) :
    pairPull f hf n (pairPull g hg n a) = pairPull e he n a := by
  obtain rfl : g.comp f = e := ContinuousMap.ext h
  exact pairPull_pairPull f hf g hg n a

/-- The homomorphisms of a map of pairs and of a left inverse. -/
theorem pairPull_pairPull_of_leftInverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {f : C(X, Y)} (hf : MapsTo f A B) {g : C(Y, X)} (hg : MapsTo g B A)
    (h : ∀ x, g (f x) = x) (n : ℕ) (a : PairH ℝ X A n) :
    pairPull f hf n (pairPull g hg n a) = a :=
  (pairPull_triangle hf hg (e := ContinuousMap.id X) (fun _ hx ↦ hx) h n a).trans
    (pairPull_id _ n a)

/-- Two factorizations of the same map of pairs induce the same homomorphism. -/
theorem pairPull_square {X Y Y' W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace W] {A : Set X} {B : Set Y} {B' : Set Y'} {C : Set W}
    {f : C(X, Y)} (hf : MapsTo f A B) {g : C(Y, W)} (hg : MapsTo g B C) {f' : C(X, Y')}
    (hf' : MapsTo f' A B') {g' : C(Y', W)} (hg' : MapsTo g' B' C) (h : ∀ x, g (f x) = g' (f' x))
    (n : ℕ) (a : PairH ℝ W C n) :
    pairPull f hf n (pairPull g hg n a) = pairPull f' hf' n (pairPull g' hg' n a) := by
  rw [pairPull_pairPull, pairPull_pairPull]
  exact LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext h) _ _ n) a

section Assoc

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X] {A B C AB BC Z : Set X}
  {p q r m m' n : ℕ}

/-- **Associativity** of the relative products. -/
theorem relCup_assoc (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C) (hAB : IsOpen AB)
    (hBC : IsOpen BC) (h₁ : AB ⊆ A ∪ B) (h₂ : BC ⊆ B ∪ C) (hZ₁ : Z ⊆ AB ∪ C) (hZ₂ : Z ⊆ A ∪ BC)
    (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n) (a : PairH k X A p)
    (b : PairH k X B q) (c : PairH k X C r) :
    relCup hAB hC hZ₁ hmr (relCup hA hB h₁ hpq a b) c =
      relCup hA hBC hZ₂ hpm a (relCup hB hC h₂ hqr b c) := by
  have h₃ : IsExcisiveFamily (X := TopCat.of X) (ModuleCat.of k k) ![A, B, C] (A ∪ B ∪ C) := by
    refine isExcisiveFamily_of_isOpen (X := TopCat.of X) _ _ ?_
      (Fin.forall_fin_succ.2 ⟨hA.preimage continuous_subtype_val, Fin.forall_fin_two.2
        ⟨hB.preimage continuous_subtype_val, hC.preimage continuous_subtype_val⟩⟩)
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  have key (D : Set X) (hD : A ∪ B ∪ C = D) (h₄ : IsExcisiveFamily (X := TopCat.of X)
      (ModuleCat.of k k) ![A, B ∪ C] D) :
      (excisiveCup (X := TopCat.of X) k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} k))).hom h₄ p m' n hpm a (unionCup hB hC hqr b c) :
          PairH k X D n) =
        res hD.symm.subset n (unionCup (hA.union hB) hC hmr (unionCup hA hB hpq a b) c) := by
    subst hD
    rw [res_self]
    exact (excisiveCup_assoc (X := TopCat.of X) k (by monoidal) (by monoidal)
      (isExcisiveFamily_union (k := k) hA hB) (isExcisiveFamily_union (k := k) (hA.union hB) hC)
      (isExcisiveFamily_union (k := k) hB hC) h₄ h₃ hpq hmr hqr hpm a b c).symm
  have h₅ := key (A ∪ (B ∪ C)) (union_assoc A B C)
    (isExcisiveFamily_union (k := k) hA (hB.union hC))
  have h₆ : relCup hAB hC hZ₁ hmr (relCup hA hB h₁ hpq a b) c =
      relCup (hA.union hB) hC (hZ₁.trans (union_subset_union_left C h₁)) hmr
        (unionCup hA hB hpq a b) c := by
    have := unionCup_res hAB hC (hA.union hB) hC hmr h₁ subset_rfl (unionCup hA hB hpq a b) c
    rw [res_self] at this
    rw [relCup_apply, relCup_apply, relCup_apply, this, res_res]
  have h₇ : relCup hA hBC hZ₂ hpm a (relCup hB hC h₂ hqr b c) =
      relCup hA (hB.union hC) (hZ₂.trans (union_subset_union_right A h₂)) hpm a
        (unionCup hB hC hqr b c) := by
    have := unionCup_res hA hBC hA (hB.union hC) hpm subset_rfl h₂ a (unionCup hB hC hqr b c)
    rw [res_self] at this
    rw [relCup_apply, relCup_apply, relCup_apply, this, res_res]
  rw [h₆, h₇, relCup_apply, relCup_apply]
  refine Eq.trans ?_ (congrArg (res _ n) h₅).symm
  rw [res_res]

end Assoc

section Absolute

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B Z : Set X} {n p q r s m : ℕ}

/-- The product with an absolute class on the left factor. -/
theorem relCup_cupPull_left (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (hpq : p + q = m)
    (hmr : m + r = n) (hqr : q + r = s) (hps : p + s = n) (a : PairH ℝ X A q) (b : PairH ℝ X B r)
    (y : AbsH ℝ X p) :
    relCup hA hB hZ hmr (cupPull A (ContinuousMap.id X) hpq a y) b =
      cupPull Z (ContinuousMap.id X) hps (relCup hA hB hZ hqr a b) y := by
  rw [relCup_apply, relCup_apply, unionCup_cupPull_left hA hB hpq hmr hqr hps, res_cupPull]

/-- The product with an absolute class on the right factor. -/
theorem relCup_cupPull_right (hA : IsOpen A) (hB : IsOpen B) (hZ : Z ⊆ A ∪ B) (hpq : p + q = m)
    (hmr : r + m = n) (hqr : r + q = s) (hps : p + s = n) (a : PairH ℝ X A r) (b : PairH ℝ X B q)
    (y : AbsH ℝ X p) :
    relCup hA hB hZ hmr a (cupPull B (ContinuousMap.id X) hpq b y) =
      (-1 : ℤ) ^ (r * p) • cupPull Z (ContinuousMap.id X) hps (relCup hA hB hZ hqr a b) y := by
  have hZ' : Z ⊆ B ∪ A := hZ.trans (union_comm A B).subset
  rw [relCup_comm hB hA hZ' hZ ((add_comm m r).trans hmr) hmr,
    relCup_cupPull_left hB hA hZ' hpq ((add_comm m r).trans hmr) ((add_comm q r).trans hqr) hps,
    relCup_comm hA hB hZ hZ' hqr ((add_comm q r).trans hqr), map_zsmul, LinearMap.smul_apply,
    smul_smul, ← pow_add]
  congr 1
  refine neg_one_pow_congr ?_
  subst hpq
  simp only [Nat.even_add, Nat.even_mul]
  tauto

end Absolute

section Cross

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {A : Set X} {B : Set Y} {Z : Set (X × Y)} {A' : Set X'} {B' : Set Y'}
  {Z' : Set (X' × Y')} {n p q : ℕ}

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem subset_preimage_union (hZ : ∀ z ∈ Z, z.1 ∈ A ∨ z.2 ∈ B) :
    Z ⊆ (Prod.fst ⁻¹' A : Set (X × Y)) ∪ Prod.snd ⁻¹' B := hZ

theorem mapsTo_fst_preimage (A : Set X) :
    MapsTo (ContinuousMap.fst : C(X × Y, X)) (Prod.fst ⁻¹' A) A := fun _ h ↦ h

theorem mapsTo_snd_preimage (B : Set Y) :
    MapsTo (ContinuousMap.snd : C(X × Y, Y)) (Prod.snd ⁻¹' B) B := fun _ h ↦ h

/-- **The product** `a × b ∈ Hⁿ(X × Y, Z; ℝ)` of `a ∈ Hᵖ(X, A; ℝ)` and `b ∈ H^q(Y, B; ℝ)`, for open
sets `A` and `B` and `Z ⊆ A × Y ∪ X × B`. -/
def cross (hA : IsOpen A) (hB : IsOpen B) (hZ : ∀ z ∈ Z, z.1 ∈ A ∨ z.2 ∈ B) (h : p + q = n) :
    PairH ℝ X A p →ₗ[ℝ] PairH ℝ Y B q →ₗ[ℝ] PairH ℝ (X × Y) Z n :=
  (relCup (hA.preimage continuous_fst) (hB.preimage continuous_snd)
    (subset_preimage_union hZ) h).compl₁₂
    (pairPull (ContinuousMap.fst : C(X × Y, X)) (mapsTo_fst_preimage A) p)
    (pairPull (ContinuousMap.snd : C(X × Y, Y)) (mapsTo_snd_preimage B) q)

theorem cross_apply (hA : IsOpen A) (hB : IsOpen B) (hZ : ∀ z ∈ Z, z.1 ∈ A ∨ z.2 ∈ B)
    (h : p + q = n) (a : PairH ℝ X A p) (b : PairH ℝ Y B q) : cross hA hB hZ h a b =
      relCup (hA.preimage continuous_fst) (hB.preimage continuous_snd) (subset_preimage_union hZ) h
        (pairPull (ContinuousMap.fst : C(X × Y, X)) (mapsTo_fst_preimage A) p a)
        (pairPull (ContinuousMap.snd : C(X × Y, Y)) (mapsTo_snd_preimage B) q b) := rfl

/-- The pull back of a product along a map with the components `f` and `g`. -/
theorem pairPull_cross_eq {T : Type} [TopologicalSpace T] {D A₁ B₁ : Set T} (φ : C(T, X × Y))
    (hA : IsOpen A) (hB : IsOpen B) (hZ : ∀ z ∈ Z, z.1 ∈ A ∨ z.2 ∈ B) (h : p + q = n)
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁) (hD : D ⊆ A₁ ∪ B₁) (hφ : MapsTo φ D Z) (f : C(T, X))
    (g : C(T, Y)) (hf : ∀ t, (φ t).1 = f t) (hg : ∀ t, (φ t).2 = g t) (hfA : MapsTo f A₁ A)
    (hgB : MapsTo g B₁ B) (a : PairH ℝ X A p) (b : PairH ℝ Y B q) :
    pairPull φ hφ n (cross hA hB hZ h a b) =
      relCup hA₁ hB₁ hD h (pairPull f hfA p a) (pairPull g hgB q b) := by
  have hf' : ContinuousMap.fst.comp φ = f := ContinuousMap.ext hf
  have hg' : ContinuousMap.snd.comp φ = g := ContinuousMap.ext hg
  subst hf' hg'
  have h₁ : MapsTo φ A₁ (Prod.fst ⁻¹' A) := hfA
  have h₂ : MapsTo φ B₁ (Prod.snd ⁻¹' B) := hgB
  rw [cross_apply, pairPull_relCup hA₁ hB₁ hD _ _ (subset_preimage_union hZ) h φ h₁ h₂ hφ,
    pairPull_pairPull, pairPull_pairPull]

/-- **Naturality** of the products. -/
theorem pairPull_cross (hA : IsOpen A) (hB : IsOpen B) (hZ : ∀ z ∈ Z, z.1 ∈ A ∨ z.2 ∈ B)
    (hA' : IsOpen A') (hB' : IsOpen B') (hZ' : ∀ z ∈ Z', z.1 ∈ A' ∨ z.2 ∈ B') (h : p + q = n)
    (φ : C(X' × Y', X × Y)) (hφ : MapsTo φ Z' Z) (f : C(X', X)) (g : C(Y', Y))
    (hfg : ∀ z, φ z = (f z.1, g z.2)) (hf : MapsTo f A' A) (hg : MapsTo g B' B)
    (a : PairH ℝ X A p) (b : PairH ℝ Y B q) :
    pairPull φ hφ n (cross hA hB hZ h a b) =
      cross hA' hB' hZ' h (pairPull f hf p a) (pairPull g hg q b) := by
  rw [cross_apply (hZ := hZ'), pairPull_pairPull, pairPull_pairPull]
  exact pairPull_cross_eq φ hA hB hZ h _ _ (subset_preimage_union hZ') hφ (f.comp .fst)
    (g.comp .snd)
    (fun z ↦ congrArg Prod.fst (hfg z)) (fun z ↦ congrArg Prod.snd (hfg z)) _ _ a b

/-- **Associativity**: `(a × b) × c = a × (b × c)`. -/
theorem cross_assoc {V : Type} [TopologicalSpace V] {C : Set V} {r m m' : ℕ} (hA : IsOpen A)
    (hB : IsOpen B) (hC : IsOpen C) {AB : Set (X × Y)} {BC : Set (Y × V)} (hAB : IsOpen AB)
    (hBC : IsOpen BC) (h₁ : ∀ z ∈ AB, z.1 ∈ A ∨ z.2 ∈ B) (h₂ : ∀ z ∈ BC, z.1 ∈ B ∨ z.2 ∈ C)
    {D : Set ((X × Y) × V)} {D' : Set (X × Y × V)} (h₃ : ∀ z ∈ D, z.1 ∈ AB ∨ z.2 ∈ C)
    (h₄ : ∀ z ∈ D', z.1 ∈ A ∨ z.2 ∈ BC) (φ : C((X × Y) × V, X × Y × V))
    (hφ : ∀ z, φ z = (z.1.1, z.1.2, z.2)) (hφD : MapsTo φ D D') (hpq : p + q = m)
    (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n) (a : PairH ℝ X A p) (b : PairH ℝ Y B q)
    (c : PairH ℝ V C r) :
    pairPull φ hφD n (cross hA hBC h₄ hpm a (cross hB hC h₂ hqr b c)) =
      cross hAB hC h₃ hmr (cross hA hB h₁ hpq a b) c := by
  let φ₂ : C((X × Y) × V, Y × V) := ⟨fun z ↦ (z.1.2, z.2), by fun_prop⟩
  let f₁ : C((X × Y) × V, X) := ⟨fun z ↦ z.1.1, by fun_prop⟩
  let f₂ : C((X × Y) × V, Y) := ⟨fun z ↦ z.1.2, by fun_prop⟩
  have o₁ : IsOpen (f₁ ⁻¹' A) := hA.preimage f₁.continuous
  have o₂ : IsOpen (f₂ ⁻¹' B) := hB.preimage f₂.continuous
  have o₃ : IsOpen (Prod.snd ⁻¹' C : Set ((X × Y) × V)) := hC.preimage continuous_snd
  have o₄ : IsOpen (φ₂ ⁻¹' BC) := hBC.preimage φ₂.continuous
  have g₁ : D ⊆ f₁ ⁻¹' A ∪ φ₂ ⁻¹' BC := fun z hz ↦ by
    have := h₄ _ (hφD hz)
    rwa [hφ] at this
  have m₁ : MapsTo f₁ (f₁ ⁻¹' A) A := fun _ h ↦ h
  have m₂ : MapsTo f₂ (f₂ ⁻¹' B) B := fun _ h ↦ h
  have m₄ : MapsTo φ₂ (φ₂ ⁻¹' BC) BC := fun _ h ↦ h
  have e₁ := pairPull_cross_eq φ hA hBC h₄ hpm o₁ o₄ g₁ hφD f₁ φ₂
    (fun z ↦ congrArg Prod.fst (hφ z)) (fun z ↦ congrArg Prod.snd (hφ z)) m₁ m₄ a
    (cross hB hC h₂ hqr b c)
  have e₂ := pairPull_cross_eq φ₂ hB hC h₂ hqr o₂ o₃ (fun z hz ↦ h₂ (φ₂ z) hz) m₄ f₂
    ContinuousMap.snd
    (fun _ ↦ rfl) (fun _ ↦ rfl) m₂ (mapsTo_snd_preimage C) b c
  have e₃ := pairPull_cross_eq (ContinuousMap.fst : C((X × Y) × V, X × Y)) hA hB h₁ hpq o₁ o₂
    (fun z hz ↦ h₁ z.1 hz) (mapsTo_fst_preimage AB) f₁ f₂ (fun _ ↦ rfl) (fun _ ↦ rfl) m₁ m₂ a b
  rw [e₁, e₂, cross_apply hAB hC, e₃]
  exact (relCup_assoc _ _ _ _ _ _ _ _ _ hpq hmr hqr hpm _ _ _).symm

/-- **The products with absolute classes**: `(x ⌣ a) × (y ⌣ b) = (-1)^{|a| |y|} (x × y) ⌣ (a × b)`.
-/
theorem cross_cupPull {i j r s m t : ℕ} (hA : IsOpen A) (hB : IsOpen B)
    (hZ : ∀ z ∈ Z, z.1 ∈ A ∨ z.2 ∈ B) (hi : p + r = i) (hj : q + s = j) (hn : i + j = n)
    (hm : p + q = m) (ht : r + s = t) (hn' : m + t = n) (a : PairH ℝ X A r) (b : PairH ℝ Y B s)
    (x : AbsH ℝ X p) (y : AbsH ℝ Y q) :
    cross hA hB hZ hn (cupPull A (ContinuousMap.id X) hi a x)
        (cupPull B (ContinuousMap.id Y) hj b y) =
      (-1 : ℤ) ^ (r * q) • cupPull Z (ContinuousMap.id (X × Y)) hn' (cross hA hB hZ ht a b)
        (crossCup hm x y) := by
  have e₁ : pairPull (ContinuousMap.fst : C(X × Y, X)) (mapsTo_fst_preimage A) i
      (cupPull A (ContinuousMap.id X) hi a x) = cupPull _ (ContinuousMap.id (X × Y)) hi
        (pairPull (ContinuousMap.fst : C(X × Y, X)) (mapsTo_fst_preimage A) r a)
        (absPull (ContinuousMap.fst : C(X × Y, X)) p x) :=
    (pairPull_cupPull _ _ _ hi a x).trans
      (cupPull_comp (ContinuousMap.id (X × Y)) ContinuousMap.fst hi _ x)
  have e₂ : pairPull (ContinuousMap.snd : C(X × Y, Y)) (mapsTo_snd_preimage B) j
      (cupPull B (ContinuousMap.id Y) hj b y) = cupPull _ (ContinuousMap.id (X × Y)) hj
        (pairPull (ContinuousMap.snd : C(X × Y, Y)) (mapsTo_snd_preimage B) s b)
        (absPull (ContinuousMap.snd : C(X × Y, Y)) q y) :=
    (pairPull_cupPull _ _ _ hj b y).trans
      (cupPull_comp (ContinuousMap.id (X × Y)) ContinuousMap.snd hj _ y)
  rw [cross_apply, e₁, e₂, relCup_cupPull_left _ _ _ hi hn (s := r + j) rfl (by omega),
    relCup_cupPull_right _ _ _ hj rfl ht (by omega), map_zsmul, LinearMap.smul_apply,
    cupPull_cupPull (ContinuousMap.id (X × Y)) _ _ hm hn', cross_apply]
  rfl

end Cross

end TopComb.IndexClasses
