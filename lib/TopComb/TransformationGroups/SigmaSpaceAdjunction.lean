module

public import TopComb.GCW.Adjunction
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma

/-!
# Adjunction spaces: compactness, the Hausdorff property and maps

Complements to `TopComb.AdjunctionSpace` (the space `Y ∪_f X` obtained from `X ⊕ Y` by gluing
`a ∈ A ⊆ X` to `f a ∈ Y`), used for the `O(n)`-spaces `Σ_k^{2n-1}` of Section I.7 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972).

* `TopComb.AdjunctionSpace.compactSpace`: `Y ∪_f X` is compact when `X` and `Y` are.
* `TopComb.AdjunctionSpace.t2Space`: for `A` closed, `f` continuous, and `X`, `Y` normal `T₁`
  spaces, `Y ∪_f X` is Hausdorff. Continuous real functions on `Y ∪_f X` separate points: a
  function on `Y` extends over `X` by the Tietze extension theorem, and a function on `X` that
  vanishes on `A` extends by zero.
* `TopComb.AdjunctionSpace.inl_or_inr_compl`: every point is `inr y` or `inl x` with `x ∉ A`.
* `TopComb.AdjunctionSpace.injective_desc`, `TopComb.AdjunctionSpace.surjective_desc`: criteria
  for the map induced by compatible maps out of `X` and `Y` to be injective or surjective.
* `TopComb.AdjunctionSpace.map`: the map `Y ∪_f X → Y' ∪_{f'} X'` induced by maps `X → X'` and
  `Y → Y'` compatible with the gluing.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

namespace AdjunctionSpace

universe u v w

variable {X : Type u} {Y : Type v} {A : Set X} {f : A → Y}

/-- **Every point is `inr y` or `inl x` with `x ∉ A`.** -/
theorem inl_or_inr_compl (z : AdjunctionSpace A f) :
    (∃ x, x ∉ A ∧ inl x = z) ∨ ∃ y, inr y = z := by
  rcases inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · by_cases hx : x ∈ A
    · exact .inr ⟨f ⟨x, hx⟩, (inl_eq_inr_of_mem hx).symm⟩
    · exact .inl ⟨x, hx, rfl⟩
  · exact .inr ⟨y, rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

instance compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace (AdjunctionSpace A f) :=
  isQuotientMap_mk.surjective.compactSpace continuous_mk

/-- A space whose points are separated by continuous real functions is Hausdorff. -/
theorem t2Space_of_separating {Z : Type w} [TopologicalSpace Z]
    (h : ∀ z₁ z₂ : Z, z₁ ≠ z₂ → ∃ g : C(Z, ℝ), g z₁ ≠ g z₂) : T2Space Z := by
  refine ⟨fun z₁ z₂ hz => ?_⟩
  obtain ⟨g, hg⟩ := h z₁ z₂ hz
  obtain ⟨U, V, hU, hV, h₁, h₂, hUV⟩ := t2_separation hg
  exact ⟨g ⁻¹' U, g ⁻¹' V, hU.preimage g.continuous, hV.preimage g.continuous, h₁, h₂,
    hUV.preimage g⟩

/-- A real function on `X` vanishing on `A` together with `0` on `Y` gives a function on
`Y ∪_f X`. -/
theorem exists_desc_of_eqOn_zero (p : C(X, ℝ)) (hp : EqOn p 0 A) :
    ∃ g : C(AdjunctionSpace A f, ℝ), (∀ x, g (inl x) = p x) ∧ ∀ y, g (inr y) = 0 :=
  ⟨desc p 0 fun a => hp a.2, fun _ => rfl, fun _ => rfl⟩

/-- A real function on `Y` extends to a function on `Y ∪_f X` when `A` is closed, `f` is
continuous and `X` is normal (Tietze extension theorem). -/
theorem exists_desc_of_right [NormalSpace X] (hA : IsClosed A) (hf : Continuous f)
    (q : C(Y, ℝ)) : ∃ g : C(AdjunctionSpace A f, ℝ), ∀ y, g (inr y) = q y := by
  obtain ⟨p, hp⟩ := ContinuousMap.exists_restrict_eq hA (q.comp ⟨f, hf⟩)
  refine ⟨desc p q fun a => ?_, fun _ => rfl⟩
  exact congrArg (fun h : C(A, ℝ) => h a) hp

/-- **The Hausdorff property of adjunction spaces.** For `A` closed, `f` continuous and `X`, `Y`
normal `T₁` spaces, `Y ∪_f X` is Hausdorff. -/
theorem t2Space [NormalSpace X] [T1Space X] [NormalSpace Y] [T1Space Y] (hA : IsClosed A)
    (hf : Continuous f) : T2Space (AdjunctionSpace A f) := by
  -- a point `inl x`, `x ∉ A`, is separated from all other points by a function vanishing on `A`
  have key : ∀ x, x ∉ A → ∀ z : AdjunctionSpace A f, z ≠ inl x →
      ∃ g : C(AdjunctionSpace A f, ℝ), g (inl x) ≠ g z := by
    intro x hx z hz
    rcases inl_or_inr_compl z with ⟨x', hx', rfl⟩ | ⟨y, rfl⟩
    · have hxx' : x ≠ x' := fun h => hz (h ▸ rfl)
      obtain ⟨p, hp0, hp1, -⟩ := exists_continuous_zero_one_of_isClosed
        (hA.union (isClosed_singleton (x := x'))) (isClosed_singleton (x := x))
        (by
          rw [disjoint_singleton_right, mem_union, mem_singleton_iff, not_or]
          exact ⟨hx, hxx'⟩)
      obtain ⟨g, hgl, -⟩ := exists_desc_of_eqOn_zero (f := f) p fun a ha => hp0 (.inl ha)
      refine ⟨g, ?_⟩
      rw [hgl, hgl, hp1 rfl, hp0 (.inr rfl)]
      exact one_ne_zero
    · obtain ⟨p, hp0, hp1, -⟩ := exists_continuous_zero_one_of_isClosed hA
        (isClosed_singleton (x := x)) (disjoint_singleton_right.2 hx)
      obtain ⟨g, hgl, hgr⟩ := exists_desc_of_eqOn_zero (f := f) p hp0
      refine ⟨g, ?_⟩
      rw [hgl, hgr, hp1 rfl]
      exact one_ne_zero
  refine t2Space_of_separating fun z₁ z₂ h => ?_
  rcases inl_or_inr_compl z₁ with ⟨x, hx, rfl⟩ | ⟨y₁, rfl⟩
  · exact key x hx z₂ (Ne.symm h)
  rcases inl_or_inr_compl z₂ with ⟨x, hx, rfl⟩ | ⟨y₂, rfl⟩
  · obtain ⟨g, hg⟩ := key x hx (inr y₁) h
    exact ⟨g, Ne.symm hg⟩
  have hy : y₁ ≠ y₂ := fun hy => h (hy ▸ rfl)
  obtain ⟨q, hq0, hq1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := y₁)) (isClosed_singleton (x := y₂))
    (disjoint_singleton.2 hy)
  obtain ⟨g, hg⟩ := exists_desc_of_right hA hf q
  refine ⟨g, ?_⟩
  rw [hg, hg, hq0 rfl, hq1 rfl]
  exact zero_ne_one

variable {Z : Type w} [TopologicalSpace Z]

/-- **Injectivity of an induced map.** The map induced by compatible maps `p : X → Z` and
`q : Y → Z` is injective when `q` is injective, `p` is injective on `X ∖ A`, and `p (X ∖ A)`
does not meet `q (Y)`. -/
theorem injective_desc (p : C(X, Z)) (q : C(Y, Z)) (h : ∀ a : A, p a = q (f a))
    (hq : Function.Injective q) (hp : InjOn p Aᶜ) (hpq : ∀ x, x ∉ A → ∀ y, p x ≠ q y) :
    Function.Injective (desc p q h) := by
  intro z₁ z₂ hz
  rcases inl_or_inr_compl z₁ with ⟨x₁, hx₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
    rcases inl_or_inr_compl z₂ with ⟨x₂, hx₂, rfl⟩ | ⟨y₂, rfl⟩
  · rw [hp hx₁ hx₂ hz]
  · exact absurd hz (hpq x₁ hx₁ y₂)
  · exact absurd hz.symm (hpq x₂ hx₂ y₁)
  · rw [hq hz]

/-- **Surjectivity of an induced map.** -/
theorem surjective_desc (p : C(X, Z)) (q : C(Y, Z)) (h : ∀ a : A, p a = q (f a))
    (hpq : ∀ z, (∃ x, p x = z) ∨ ∃ y, q y = z) : Function.Surjective (desc p q h) := by
  intro z
  rcases hpq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  exacts [⟨inl x, rfl⟩, ⟨inr y, rfl⟩]

/-- **A bijective induced map from a compact adjunction space to a Hausdorff space** is a
homeomorphism. -/
def homeomorphOfDesc [CompactSpace X] [CompactSpace Y] [T2Space Z] (p : C(X, Z)) (q : C(Y, Z))
    (h : ∀ a : A, p a = q (f a)) (hb : Function.Bijective (desc p q h)) :
    AdjunctionSpace A f ≃ₜ Z :=
  (Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed (desc p q h).continuous
    (desc p q h).continuous.isClosedMap

@[simp]
theorem homeomorphOfDesc_apply [CompactSpace X] [CompactSpace Y] [T2Space Z] (p : C(X, Z))
    (q : C(Y, Z)) (h : ∀ a : A, p a = q (f a)) (hb : Function.Bijective (desc p q h))
    (z : AdjunctionSpace A f) : homeomorphOfDesc p q h hb z = desc p q h z :=
  rfl

section Map

variable {X' : Type u} {Y' : Type v} [TopologicalSpace X'] [TopologicalSpace Y'] {A' : Set X'}
  {f' : A' → Y'}

/-- **The map of adjunction spaces** `Y ∪_f X → Y' ∪_{f'} X'` induced by maps `p : X → X'` and
`q : Y → Y'` with `p (A) ⊆ A'` and `q ∘ f = f' ∘ p` on `A`. -/
def map (p : C(X, X')) (q : C(Y, Y')) (hA : MapsTo p A A')
    (h : ∀ a : A, q (f a) = f' ⟨p a, hA a.2⟩) :
    C(AdjunctionSpace A f, AdjunctionSpace A' f') :=
  desc ((⟨inl, continuous_inl⟩ : C(X', AdjunctionSpace A' f')).comp p)
    ((⟨inr, continuous_inr⟩ : C(Y', AdjunctionSpace A' f')).comp q) fun a => by
      change inl (p a) = inr (q (f a))
      rw [h]
      exact inl_coe ⟨p a, hA a.2⟩

@[simp]
theorem map_inl (p : C(X, X')) (q : C(Y, Y')) (hA : MapsTo p A A')
    (h : ∀ a : A, q (f a) = f' ⟨p a, hA a.2⟩) (x : X) :
    map (f := f) (f' := f') p q hA h (inl x) = inl (p x) :=
  rfl

@[simp]
theorem map_inr (p : C(X, X')) (q : C(Y, Y')) (hA : MapsTo p A A')
    (h : ∀ a : A, q (f a) = f' ⟨p a, hA a.2⟩) (y : Y) :
    map (f := f) (f' := f') p q hA h (inr y) = inr (q y) :=
  rfl

/-- **Homeomorphisms induce homeomorphisms of adjunction spaces**: for homeomorphisms
`p : X ≃ₜ X'` and `q : Y ≃ₜ Y'` with `p (A) = A'` and `q ∘ f = f' ∘ p` on `A`. -/
def mapHomeomorph (p : X ≃ₜ X') (q : Y ≃ₜ Y') (hA : ∀ x, p x ∈ A' ↔ x ∈ A)
    (h : ∀ a : A, q (f a) = f' ⟨p a, (hA a).2 a.2⟩) :
    AdjunctionSpace A f ≃ₜ AdjunctionSpace A' f' where
  toFun := map ⟨p, p.continuous⟩ ⟨q, q.continuous⟩ (fun x hx => (hA x).2 hx) h
  invFun := map ⟨p.symm, p.symm.continuous⟩ ⟨q.symm, q.symm.continuous⟩
    (fun x hx => by
      change p.symm x ∈ A
      rwa [← hA, p.apply_symm_apply])
    fun a => by
      change q.symm (f' a) = f ⟨p.symm a, _⟩
      rw [q.symm_apply_eq, h]
      congr
      exact Subtype.ext (p.apply_symm_apply _).symm
  left_inv z := by
    rcases inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · change inl (p.symm (p x)) = (inl x : AdjunctionSpace A f)
      rw [p.symm_apply_apply]
    · change inr (q.symm (q y)) = (inr y : AdjunctionSpace A f)
      rw [q.symm_apply_apply]
  right_inv z := by
    rcases inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · change inl (p (p.symm x)) = (inl x : AdjunctionSpace A' f')
      rw [p.apply_symm_apply]
    · change inr (q (q.symm y)) = (inr y : AdjunctionSpace A' f')
      rw [q.apply_symm_apply]
  continuous_toFun := (map _ _ _ _).continuous
  continuous_invFun := (map _ _ _ _).continuous

@[simp]
theorem mapHomeomorph_inl (p : X ≃ₜ X') (q : Y ≃ₜ Y') (hA : ∀ x, p x ∈ A' ↔ x ∈ A)
    (h : ∀ a : A, q (f a) = f' ⟨p a, (hA a).2 a.2⟩) (x : X) :
    mapHomeomorph p q hA h (inl x) = inl (p x) :=
  rfl

@[simp]
theorem mapHomeomorph_inr (p : X ≃ₜ X') (q : Y ≃ₜ Y') (hA : ∀ x, p x ∈ A' ↔ x ∈ A)
    (h : ∀ a : A, q (f a) = f' ⟨p a, (hA a).2 a.2⟩) (y : Y) :
    mapHomeomorph p q hA h (inr y) = inr (q y) :=
  rfl

end Map

end AdjunctionSpace

end TopComb
