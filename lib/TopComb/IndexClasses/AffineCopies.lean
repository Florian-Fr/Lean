module

public import TopComb.IndexClasses.Integrals
public import TopComb.BaseBordism.Copies

@[expose] public section

/-!
# Integrals and Gysin homomorphisms for disjoint affine copies

Let `Aⱼ ⊆ X'` be finitely many closed bounded sets and let `Tⱼ : X' → X` be affine isomorphisms that
map open neighbourhoods `Dⱼ` of the sets `Aⱼ` to disjoint sets. Let `A` be the union of the sets
`Tⱼ(Aⱼ)`.

* `TopComb.IndexClasses.IsAffineCopies.integ_eq_sum`: if the class `y` of `(X, X ∖ A)`
  corresponds on `Dⱼ` to the class `yⱼ` of `(X', X' ∖ Aⱼ)`, then the integral of `y` is the sum of
  the integrals of the classes `yⱼ`;
* `TopComb.IndexClasses.IsAffineCopies.exists_isGysin`: if `y` is the image of `x` under the Gysin
  homomorphism, there are classes `yⱼ` with this property that are the images of the restrictions
  of `x`.
-/

noncomputable section

open Set Function Topology Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism

namespace TopComb.IndexClasses

variable {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] {n : ℕ}

/-- The affine map `T` on the open set `D`. -/
def onSet (T : X' ≃ₜ X) (D : Set X') : C(D, X) := (T : C(X', X)).comp (inclMap D)

omit [NormedSpace ℝ X] [NormedSpace ℝ X'] in
theorem mapsTo_symm_image (T : X' ≃ₜ X) (B : Set X') :
    MapsTo (T.symm : C(X, X')) (T '' B)ᶜ Bᶜ :=
  fun x hx h ↦ hx ⟨_, h, T.apply_symm_apply x⟩

/-- **Affine copies**: the closed set `A` is the disjoint union of the images of the closed bounded
sets `Aⱼ` under affine isomorphisms `Tⱼ` that map open neighbourhoods `Dⱼ` to disjoint sets. -/
structure IsAffineCopies {ι : Type} (A : Set X) (B D : ι → Set X') (T : ι → X' ≃ₜ X)
    (l : ι → X' ≃L[ℝ] X) (b : ι → X) : Prop where
  isClosed : IsClosed A
  isBounded : IsBounded A
  isClosed_piece : ∀ j, IsClosed (B j)
  isBounded_piece : ∀ j, IsBounded (B j)
  isOpen : ∀ j, IsOpen (D j)
  subset : ∀ j, B j ⊆ D j
  apply_eq : ∀ j x, T j x = l j x + b j
  disjoint : ∀ i j, ∀ x ∈ D i, ∀ y ∈ D j, T i x = T j y → i = j
  mem_iff : ∀ j, ∀ x ∈ D j, T j x ∈ A ↔ x ∈ B j
  exists_eq : ∀ x ∈ A, ∃ j, ∃ y ∈ B j, T j y = x

namespace IsAffineCopies

variable {ι : Type} {A : Set X} {B D : ι → Set X'} {T : ι → X' ≃ₜ X}
  {l : ι → X' ≃L[ℝ] X} {b : ι → X} (H : IsAffineCopies A B D T l b)

include H

theorem mapsTo_onSet (j : ι) : MapsTo (onSet (T j) (D j)) {z : D j | z.1 ∉ B j} Aᶜ :=
  fun z hz h ↦ hz ((H.mem_iff j z z.2).1 h)

theorem mapsTo_symm (j : ι) : MapsTo ((T j).symm : C(X, X')) Aᶜ (B j)ᶜ := fun x hx h ↦ hx (by
  have := (H.mem_iff j _ (H.subset j h)).2 h
  rwa [show T j (((T j).symm : C(X, X')) x) = x from (T j).apply_symm_apply x] at this)

theorem isOpenEmbedding_onSet (j : ι) : IsOpenEmbedding (onSet (T j) (D j)) :=
  (T j).isOpenEmbedding.comp (H.isOpen j).isOpenEmbedding_subtypeVal

/-- A class of `(X, X ∖ A)` is the sum of the translates of the corresponding classes. -/
theorem eq_sum [Fintype ι] (y : PairH ℝ X Aᶜ n) (z : ∀ j, PairH ℝ X' (B j)ᶜ n)
    (hz : ∀ j, pairPull (onSet (T j) (D j)) (H.mapsTo_onSet j) n y = res (D j) n (z j)) :
    y = ∑ j, pairPull ((T j).symm : C(X, X')) (H.mapsTo_symm j) n (z j) := by
  classical
  refine pairPull_family_ext (fun j ↦ H.isOpenEmbedding_onSet j)
    (fun i j x y h ↦ H.disjoint i j x x.2 y y.2 h) H.isClosed (fun x hx ↦ ?_) H.mapsTo_onSet
    (fun j x hx hx' ↦ hx ((H.mem_iff j x x.2).2 hx')) n fun j ↦ ?_
  · obtain ⟨j, y, hy, rfl⟩ := H.exists_eq x hx
    exact ⟨j, ⟨y, H.subset j hy⟩, rfl⟩
  · rw [hz, map_sum, Finset.sum_eq_single j (fun i _ hi ↦ ?_) (by simp)]
    · exact (pairPull_triangle (H.mapsTo_onSet j) (H.mapsTo_symm j) (mapsTo_res (B j) (D j))
        (fun x ↦ (T j).symm_apply_apply x) n (z j)).symm
    · rw [pairPull_pairPull]
      refine LinearMap.congr_fun (pairPull_eq_zero _ (fun x hx ↦ ?_) n) (z i)
      exact hi (H.disjoint i j _ (H.subset i hx) x x.2 ((T i).apply_symm_apply _))

theorem image_subset (j : ι) : T j '' B j ⊆ A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (H.mem_iff j x (H.subset j hx)).2 hx

/-- **The integral over affine copies** is the sum of the integrals of the corresponding classes. -/
theorem integ_eq_sum [Fintype ι] {u : PairH ℝ X {0}ᶜ n} (hu : IsGenerator u) (y : PairH ℝ X Aᶜ n)
    (z : ∀ j, PairH ℝ X' (B j)ᶜ n)
    (hz : ∀ j, pairPull (onSet (T j) (D j)) (H.mapsTo_onSet j) n y = res (D j) n (z j)) :
    integ u A y = ∑ j, integ (linPull (l j) n u) (B j) (z j) := by
  conv_lhs => rw [H.eq_sum y z hz]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : IsBounded (T j '' B j) := H.isBounded.subset (H.image_subset j)
  have h₁ : MapsTo (T j : C(X', X)) (B j)ᶜ (T j '' B j)ᶜ := by
    rintro x hx ⟨y, hy, hyx⟩
    exact hx ((T j).injective hyx ▸ hy)
  have h₂ := integ_affine hu hb (T j : C(X', X)) (l j) (b j) (H.apply_eq j) (A' := B j)
    (fun x ↦ ((T j).injective.mem_set_image).symm) h₁
    (pairPull ((T j).symm : C(X, X')) (mapsTo_symm_image (T j) (B j)) n (z j))
  have h₃ : pairPull (T j : C(X', X)) h₁ n
      (pairPull ((T j).symm : C(X, X')) (mapsTo_symm_image (T j) (B j)) n (z j)) = z j :=
    pairPull_pairPull_of_leftInverse h₁ (mapsTo_symm_image (T j) (B j)) (T j).symm_apply_apply n
      (z j)
  rw [h₃] at h₂
  rw [h₂, ← integ_widen hu (H.image_subset j) H.isBounded,
    widen_pairPull _ _ _ (H.mapsTo_symm j)]

/-- The inclusion of a copy. -/
def incl (j : ι) : C(B j, A) :=
  ⟨fun x ↦ ⟨T j x, (H.mem_iff j x (H.subset j x.2)).2 x.2⟩, by fun_prop⟩

theorem isOpenEmbedding_incl (j : ι) : IsOpenEmbedding (H.incl j) := by
  refine ⟨.of_comp (H.incl j).continuous continuous_subtype_val
    ((T j).isEmbedding.comp .subtypeVal), ?_⟩
  have h : range (H.incl j) = Subtype.val ⁻¹' (T j '' D j) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, H.subset j y.2, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, (H.mem_iff j y hy).1 (hyx ▸ x.2)⟩, Subtype.ext hyx⟩
  rw [h]
  exact ((T j).isOpenMap _ (H.isOpen j)).preimage continuous_subtype_val

theorem bijective_incl : Bijective fun z : Σ j, B j ↦ H.incl z.1 z.2 := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have h₁ : T i x = T j y := congrArg Subtype.val h
    obtain rfl := H.disjoint i j x (H.subset i x.2) y (H.subset j y.2) h₁
    exact congrArg _ (Subtype.ext ((T i).injective h₁))
  · intro x
    obtain ⟨j, y, hy, hyx⟩ := H.exists_eq x x.2
    exact ⟨⟨j, ⟨y, hy⟩⟩, Subtype.ext hyx⟩

/-- **The Gysin homomorphism of affine copies**: if `y` is the image of `x` for the class `U`, and
`U` corresponds on `Dⱼ` to `Uⱼ`, then `y` corresponds on `Dⱼ` to an image of the restriction of `x`
for the class `Uⱼ`. -/
theorem exists_isGysin {d r : ℕ} (h : d + r = n) {U : PairH ℝ X Aᶜ r}
    (j : ι) (U' : PairH ℝ X' (B j)ᶜ r)
    (hU : pairPull (onSet (T j) (D j)) (H.mapsTo_onSet j) r U = res (D j) r U')
    {x : AbsH ℝ A d} {y : PairH ℝ X Aᶜ n} (hy : IsGysin h U x y) :
    ∃ z : PairH ℝ X' (B j)ᶜ n, IsGysin h U' (absPull (H.incl j) d x) z ∧
      pairPull (onSet (T j) (D j)) (H.mapsTo_onSet j) n y = res (D j) n z := by
  obtain ⟨E, hE, hAE, c, hc, hy⟩ := hy
  obtain ⟨z, hz⟩ := (bijective_res (k := ℝ) (H.isClosed_piece j) (H.isOpen j) (H.subset j) n).2
    (pairPull (onSet (T j) (D j)) (H.mapsTo_onSet j) n y)
  refine ⟨z, ?_, hz.symm⟩
  let E' : Set X' := D j ∩ T j ⁻¹' E
  have hE'D : E' ⊆ D j := inter_subset_left
  have hBE : B j ⊆ E' := fun a ha ↦
    ⟨H.subset j ha, hAE ((H.mem_iff j a (H.subset j ha)).2 ha)⟩
  let f : C(E', E) := ⟨fun a ↦ ⟨T j a, a.2.2⟩, by fun_prop⟩
  have hf : MapsTo f {a : E' | a.1 ∉ B j} {a : E | a.1 ∉ A} :=
    fun a ha h ↦ ha ((H.mem_iff j a a.2.1).1 h)
  have key (m : ℕ) (a : PairH ℝ X Aᶜ m) (a' : PairH ℝ X' (B j)ᶜ m)
      (h : pairPull (onSet (T j) (D j)) (H.mapsTo_onSet j) m a = res (D j) m a') :
      res E' m a' = pairPull f hf m (res E m a) := by
    rw [← pairPull_inclusionMap_res hE'D, ← h]
    exact pairPull_square (mapsTo_inclusionMap (B j) hE'D) (H.mapsTo_onSet j) hf (mapsTo_res A E)
      (fun _ ↦ rfl) m a
  refine ⟨E', (H.isOpen j).inter (hE.preimage (T j).continuous), hBE, absPull f d c, ?_, ?_⟩
  · rw [← hc, absPull_absPull, absPull_absPull]
    rfl
  · rw [key n y z hz.symm, hy, pairPull_cupRel, key r U U' hU]

end IsAffineCopies

end TopComb.IndexClasses
