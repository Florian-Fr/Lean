module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section

/-!
# A five lemma for directed systems of exact sequences

A *germ family* over a preordered set `I` is a family of abelian groups `P i` with restriction
maps `P i → P j` for `j ≤ i` that compose (`Cech.GermFamily`); a map of germ families is a family
of homomorphisms commuting with the restrictions (`Cech.GermHom`). Think of `I` as a system of
neighbourhoods directed downwards, and of the elements of `P i` as defined on the neighbourhood
`i`.

A map `c` of germ families is *eventually injective* (`Cech.GermHom.EventuallyInjective`) if every
element killed by `c` restricts to zero on a smaller index, and *eventually surjective*
(`Cech.GermHom.EventuallySurjective`) if every element of the target restricts on a smaller index
to an element in the image of `c`; these are injectivity and surjectivity of the induced map of
direct limits, without forming the limits.

`Cech.GermHom.eventuallyInjective_of_five` and `Cech.GermHom.eventuallySurjective_of_five` are the
two halves of the five lemma for a map of two exact sequences of germ families
`P₁ → P₂ → P₃ → P₄ → P₅` and `Q₁ → Q₂ → Q₃ → Q₄ → Q₅`. A constant family
(`Cech.GermFamily.const`) has identities as restrictions, and for maps of constant families the
eventual notions are the ordinary ones.
-/

namespace TopComb.Cech

/-- **A family of abelian groups with restrictions** over a preordered set: restrictions
`P i → P j` for `j ≤ i`, compatible with composition. -/
structure GermFamily (I : Type*) [Preorder I] where
  /-- The group over an index. -/
  obj : I → Type
  /-- The groups are abelian. -/
  [inst : ∀ i, AddCommGroup (obj i)]
  /-- The restriction maps. -/
  res : ∀ {i j : I}, j ≤ i → obj i →+ obj j
  /-- Restrictions compose. -/
  res_res : ∀ {i j k : I} (hij : j ≤ i) (hjk : k ≤ j) (x : obj i),
    res hjk (res hij x) = res (hjk.trans hij) x

attribute [instance] GermFamily.inst

namespace GermFamily

variable {I : Type*} [Preorder I]

/-- **The constant family** of an abelian group, with identities as restrictions. -/
def const (A : Type) [AddCommGroup A] : GermFamily I where
  obj _ := A
  res _ := AddMonoidHom.id A
  res_res _ _ _ := rfl

end GermFamily

/-- **A map of families of abelian groups**: homomorphisms commuting with the restrictions. -/
structure GermHom {I : Type*} [Preorder I] (P Q : GermFamily I) where
  /-- The homomorphism over an index. -/
  app : ∀ i, P.obj i →+ Q.obj i
  /-- The homomorphisms commute with the restrictions. -/
  naturality : ∀ {i j : I} (h : j ≤ i) (x : P.obj i), Q.res h (app i x) = app j (P.res h x)

namespace GermHom

variable {I : Type*} [Preorder I] {P Q : GermFamily I}

/-- **Eventual injectivity**: an element killed by the map restricts to zero on a smaller
index. -/
def EventuallyInjective (c : GermHom P Q) : Prop :=
  ∀ i (x : P.obj i), c.app i x = 0 → ∃ j, ∃ h : j ≤ i, P.res h x = 0

/-- **Eventual surjectivity**: every element of the target restricts on a smaller index to an
element of the image. -/
def EventuallySurjective (c : GermHom P Q) : Prop :=
  ∀ i (y : Q.obj i), ∃ j, ∃ h : j ≤ i, ∃ x : P.obj j, c.app j x = Q.res h y

/-- **A map of constant families** given by a single homomorphism. -/
def const {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    GermHom (GermFamily.const (I := I) A) (GermFamily.const B) where
  app _ := f
  naturality _ _ := rfl

/-- An injective homomorphism is eventually injective on constant families. -/
theorem eventuallyInjective_const {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : Function.Injective f) [Nonempty I] : (const (I := I) f).EventuallyInjective :=
  fun i _ hx => ⟨i, le_rfl, hf (hx.trans f.map_zero.symm)⟩

/-- A surjective homomorphism is eventually surjective on constant families. -/
theorem eventuallySurjective_const {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : Function.Surjective f) : (const (I := I) f).EventuallySurjective :=
  fun i y => let ⟨x, hx⟩ := hf y; ⟨i, le_rfl, x, hx⟩

/-- On constant families, eventual injectivity is injectivity. -/
theorem injective_of_eventuallyInjective_const {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} [Nonempty I] (hf : (const (I := I) f).EventuallyInjective) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  obtain ⟨_, _, h⟩ := hf (Classical.arbitrary I) x hx
  exact h

/-- On constant families, eventual surjectivity is surjectivity. -/
theorem surjective_of_eventuallySurjective_const {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} [Nonempty I] (hf : (const (I := I) f).EventuallySurjective) :
    Function.Surjective f := fun y =>
  let ⟨_, _, x, hx⟩ := hf (Classical.arbitrary I) y
  ⟨x, hx⟩

variable {P₁ P₂ P₃ P₄ P₅ Q₁ Q₂ Q₃ Q₄ Q₅ : GermFamily I}
  {f₁ : GermHom P₁ P₂} {f₂ : GermHom P₂ P₃} {f₃ : GermHom P₃ P₄} {f₄ : GermHom P₄ P₅}
  {g₁ : GermHom Q₁ Q₂} {g₂ : GermHom Q₂ Q₃} {g₃ : GermHom Q₃ Q₄} {g₄ : GermHom Q₄ Q₅}
  {c₁ : GermHom P₁ Q₁} {c₂ : GermHom P₂ Q₂} {c₃ : GermHom P₃ Q₃} {c₄ : GermHom P₄ Q₄}
  {c₅ : GermHom P₅ Q₅}

/-- **The five lemma, injectivity**: in a map of exact sequences of germ families, the middle map
is eventually injective if the first is eventually surjective and the second and fourth are
eventually injective. -/
theorem eventuallyInjective_of_five
    (hf₂ : ∀ i, Function.Exact (f₁.app i) (f₂.app i))
    (hf₃ : ∀ i, Function.Exact (f₂.app i) (f₃.app i))
    (hg₁ : ∀ i, Function.Exact (g₁.app i) (g₂.app i))
    (s₁ : ∀ i x, c₂.app i (f₁.app i x) = g₁.app i (c₁.app i x))
    (s₂ : ∀ i x, c₃.app i (f₂.app i x) = g₂.app i (c₂.app i x))
    (s₃ : ∀ i x, c₄.app i (f₃.app i x) = g₃.app i (c₃.app i x))
    (h₁ : c₁.EventuallySurjective) (h₂ : c₂.EventuallyInjective)
    (h₄ : c₄.EventuallyInjective) : c₃.EventuallyInjective := by
  intro i x hx
  obtain ⟨j, hj, hxj⟩ := h₄ i (f₃.app i x) (by rw [s₃, hx, map_zero])
  rw [f₃.naturality] at hxj
  obtain ⟨y, hy⟩ := (hf₃ j (P₃.res hj x)).1 hxj
  have hcy : g₂.app j (c₂.app j y) = 0 := by
    rw [← s₂, hy, ← c₃.naturality, hx, map_zero]
  obtain ⟨z, hz⟩ := (hg₁ j (c₂.app j y)).1 hcy
  obtain ⟨k, hk, w, hw⟩ := h₁ j z
  have hcw : c₂.app k (P₂.res hk y - f₁.app k w) = 0 := by
    rw [map_sub, ← c₂.naturality, ← hz, s₁, hw, g₁.naturality, sub_self]
  obtain ⟨l, hl, hzero⟩ := h₂ k _ hcw
  refine ⟨l, hl.trans (hk.trans hj), ?_⟩
  have e1 : P₃.res (hl.trans (hk.trans hj)) x = f₂.app l (P₂.res hl (P₂.res hk y)) := by
    rw [P₂.res_res, ← f₂.naturality, hy, P₃.res_res]
  have e2 : P₂.res hl (P₂.res hk y) = P₂.res hl (f₁.app k w) := by
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  rw [e1, e2, f₁.naturality]
  exact (hf₂ l _).2 ⟨_, rfl⟩

/-- **The five lemma, surjectivity**: in a map of exact sequences of germ families, the middle map
is eventually surjective if the second and fourth are eventually surjective and the fifth is
eventually injective. -/
theorem eventuallySurjective_of_five
    (hg₂ : ∀ i, Function.Exact (g₂.app i) (g₃.app i))
    (hg₃ : ∀ i, Function.Exact (g₃.app i) (g₄.app i))
    (s₂ : ∀ i x, c₃.app i (f₂.app i x) = g₂.app i (c₂.app i x))
    (s₃ : ∀ i x, c₄.app i (f₃.app i x) = g₃.app i (c₃.app i x))
    (s₄ : ∀ i x, c₅.app i (f₄.app i x) = g₄.app i (c₄.app i x))
    (hf₄ : ∀ i, Function.Exact (f₃.app i) (f₄.app i))
    (h₂ : c₂.EventuallySurjective) (h₄ : c₄.EventuallySurjective)
    (h₅ : c₅.EventuallyInjective) : c₃.EventuallySurjective := by
  intro i z
  obtain ⟨j, hj, w, hw⟩ := h₄ i (g₃.app i z)
  have hc5 : c₅.app j (f₄.app j w) = 0 := by
    rw [s₄, hw, g₃.naturality, (hg₃ j _).2 ⟨_, rfl⟩]
  obtain ⟨k, hk, hwk⟩ := h₅ j _ hc5
  rw [f₄.naturality] at hwk
  obtain ⟨x, hx⟩ := (hf₄ k _).1 hwk
  have hg3 : g₃.app k (c₃.app k x - Q₃.res (hk.trans hj) z) = 0 := by
    rw [map_sub, ← s₃, hx, ← c₄.naturality, hw, Q₄.res_res, ← g₃.naturality, sub_self]
  obtain ⟨u, hu⟩ := (hg₂ k _).1 hg3
  obtain ⟨l, hl, v, hv⟩ := h₂ k u
  refine ⟨l, hl.trans (hk.trans hj), P₃.res hl x - f₂.app l v, ?_⟩
  rw [map_sub, s₂, hv, ← g₂.naturality, hu, map_sub, Q₃.res_res, ← c₃.naturality,
    sub_sub_cancel]

end GermHom

/-- **The zero family**, the constant family of the trivial group. -/
abbrev GermFamily.zero {I : Type*} [Preorder I] : GermFamily I :=
  GermFamily.const PUnit

/-- **The zero map** of germ families. -/
def GermHom.zero {I : Type*} [Preorder I] (P Q : GermFamily I) : GermHom P Q where
  app _ := 0
  naturality _ _ := by simp

namespace GermHom

variable {I : Type*} [Preorder I] {P Q P' Q' : GermFamily I}

/-- **The zero map out of the zero family** is eventually injective. -/
theorem eventuallyInjective_zero_left :
    (GermHom.zero (GermFamily.zero (I := I)) Q).EventuallyInjective :=
  fun i _ _ => ⟨i, le_rfl, Subsingleton.elim (α := PUnit) _ _⟩

/-- **The zero map into the zero family** is eventually surjective. -/
theorem eventuallySurjective_zero :
    (GermHom.zero P (GermFamily.zero (I := I))).EventuallySurjective :=
  fun i _ => ⟨i, le_rfl, 0, Subsingleton.elim (α := PUnit) _ _⟩

/-- **Eventual injectivity and surjectivity transfer along isomorphisms**: if `e ≫ c' = c ≫ e'`
with `e` bijective and `e'` injective at every index, then `c` is eventually injective
(surjective) if `c'` is. -/
theorem eventuallyInjective_of_square {c : GermHom P Q} {c' : GermHom P' Q'} {e : GermHom P P'}
    {e' : GermHom Q Q'} (hs : ∀ i x, c'.app i (e.app i x) = e'.app i (c.app i x))
    (he : ∀ i, Function.Injective (e.app i)) (h : c'.EventuallyInjective) :
    c.EventuallyInjective := by
  intro i x hx
  obtain ⟨j, hj, hxj⟩ := h i (e.app i x) (by rw [hs, hx, map_zero])
  refine ⟨j, hj, (injective_iff_map_eq_zero (e.app j)).1 (he j) _ ?_⟩
  rw [← e.naturality, hxj]

/-- **Eventual surjectivity transfers along isomorphisms**: if `e ≫ c' = c ≫ e'` with `e`
surjective and `e'` injective at every index, then `c` is eventually surjective if `c'` is. -/
theorem eventuallySurjective_of_square {c : GermHom P Q} {c' : GermHom P' Q'}
    {e : GermHom P P'} {e' : GermHom Q Q'}
    (hs : ∀ i x, c'.app i (e.app i x) = e'.app i (c.app i x))
    (he : ∀ i, Function.Surjective (e.app i)) (he' : ∀ i, Function.Injective (e'.app i))
    (h : c'.EventuallySurjective) : c.EventuallySurjective := by
  intro i y
  obtain ⟨j, hj, z, hz⟩ := h i (e'.app i y)
  obtain ⟨w, rfl⟩ := he j z
  refine ⟨j, hj, w, he' j ?_⟩
  rw [← hs, hz, e'.naturality]

/-- **Composition** of maps of germ families. -/
def comp {R : GermFamily I} (c : GermHom P Q) (d : GermHom Q R) : GermHom P R where
  app i := (d.app i).comp (c.app i)
  naturality h x := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, d.naturality, c.naturality]

/-- **Eventual injectivity of a composite** with a map injective at every index. -/
theorem EventuallyInjective.comp {R : GermFamily I} {c : GermHom P Q} {d : GermHom Q R}
    (hc : c.EventuallyInjective) (hd : ∀ i, Function.Injective (d.app i)) :
    (c.comp d).EventuallyInjective := fun i x hx =>
  hc i x ((injective_iff_map_eq_zero (d.app i)).1 (hd i) _ hx)

/-- **Eventual surjectivity of a composite** with a map surjective at every index. -/
theorem EventuallySurjective.comp {R : GermFamily I} {c : GermHom P Q} {d : GermHom Q R}
    (hc : c.EventuallySurjective) (hd : ∀ i, Function.Surjective (d.app i)) :
    (c.comp d).EventuallySurjective := by
  intro i z
  obtain ⟨y, rfl⟩ := hd i z
  obtain ⟨j, hj, x, hx⟩ := hc i y
  refine ⟨j, hj, x, ?_⟩
  change d.app j (c.app j x) = _
  rw [hx, d.naturality]

end GermHom

/-- **A map of two long exact sequences of germ families**: two sequences
`relⁿ → absⁿ → innⁿ → relⁿ⁺¹ → ⋯` (the sequences of a pair, with relative, absolute and subspace
terms) starting with an injective map in degree `0`, and maps `c` between them commuting with the
maps of the sequences. -/
structure GermLadder (I : Type*) [Preorder I] where
  /-- The relative terms of the first sequence. -/
  rel : ℕ → GermFamily I
  /-- The absolute terms of the first sequence. -/
  abs : ℕ → GermFamily I
  /-- The subspace terms of the first sequence. -/
  inn : ℕ → GermFamily I
  /-- The relative terms of the second sequence. -/
  rel' : ℕ → GermFamily I
  /-- The absolute terms of the second sequence. -/
  abs' : ℕ → GermFamily I
  /-- The subspace terms of the second sequence. -/
  inn' : ℕ → GermFamily I
  /-- The maps from relative to absolute terms. -/
  f₁ : ∀ q, GermHom (rel q) (abs q)
  /-- The maps from absolute to subspace terms. -/
  f₂ : ∀ q, GermHom (abs q) (inn q)
  /-- The connecting maps. -/
  f₃ : ∀ q, GermHom (inn q) (rel (q + 1))
  /-- The maps from relative to absolute terms. -/
  g₁ : ∀ q, GermHom (rel' q) (abs' q)
  /-- The maps from absolute to subspace terms. -/
  g₂ : ∀ q, GermHom (abs' q) (inn' q)
  /-- The connecting maps. -/
  g₃ : ∀ q, GermHom (inn' q) (rel' (q + 1))
  /-- The map of relative terms. -/
  cRel : ∀ q, GermHom (rel q) (rel' q)
  /-- The map of absolute terms. -/
  cAbs : ∀ q, GermHom (abs q) (abs' q)
  /-- The map of subspace terms. -/
  cInn : ∀ q, GermHom (inn q) (inn' q)
  ex₁ : ∀ q i, Function.Exact ((f₁ q).app i) ((f₂ q).app i)
  ex₂ : ∀ q i, Function.Exact ((f₂ q).app i) ((f₃ q).app i)
  ex₃ : ∀ q i, Function.Exact ((f₃ q).app i) ((f₁ (q + 1)).app i)
  inj₀ : ∀ i, Function.Injective ((f₁ 0).app i)
  ex₁' : ∀ q i, Function.Exact ((g₁ q).app i) ((g₂ q).app i)
  ex₂' : ∀ q i, Function.Exact ((g₂ q).app i) ((g₃ q).app i)
  ex₃' : ∀ q i, Function.Exact ((g₃ q).app i) ((g₁ (q + 1)).app i)
  inj₀' : ∀ i, Function.Injective ((g₁ 0).app i)
  s₁ : ∀ q i x, (cAbs q).app i ((f₁ q).app i x) = (g₁ q).app i ((cRel q).app i x)
  s₂ : ∀ q i x, (cInn q).app i ((f₂ q).app i x) = (g₂ q).app i ((cAbs q).app i x)
  s₃ : ∀ q i x, (cRel (q + 1)).app i ((f₃ q).app i x) = (g₃ q).app i ((cInn q).app i x)

namespace GermLadder

variable {I : Type*} [Preorder I] (L : GermLadder I)

/-- A map of germ families is *eventually bijective* if it is eventually injective and eventually
surjective. -/
def Bij {P Q : GermFamily I} (c : GermHom P Q) : Prop :=
  c.EventuallyInjective ∧ c.EventuallySurjective

/-- The subspace terms shifted by one degree, with the zero family in degree `0`. -/
def innPred : ℕ → GermFamily I
  | 0 => GermFamily.zero
  | q + 1 => L.inn q

/-- The subspace terms of the second sequence shifted by one degree. -/
def innPred' : ℕ → GermFamily I
  | 0 => GermFamily.zero
  | q + 1 => L.inn' q

/-- The absolute terms shifted by one degree. -/
def absPred : ℕ → GermFamily I
  | 0 => GermFamily.zero
  | q + 1 => L.abs q

/-- The absolute terms of the second sequence shifted by one degree. -/
def absPred' : ℕ → GermFamily I
  | 0 => GermFamily.zero
  | q + 1 => L.abs' q

/-- The connecting maps into degree `q`. -/
def f₃Pred : ∀ q, GermHom (L.innPred q) (L.rel q)
  | 0 => GermHom.zero _ _
  | q + 1 => L.f₃ q

/-- The connecting maps of the second sequence into degree `q`. -/
def g₃Pred : ∀ q, GermHom (L.innPred' q) (L.rel' q)
  | 0 => GermHom.zero _ _
  | q + 1 => L.g₃ q

/-- The maps from absolute to subspace terms in degree `q - 1`. -/
def f₂Pred : ∀ q, GermHom (L.absPred q) (L.innPred q)
  | 0 => GermHom.zero _ _
  | q + 1 => L.f₂ q

/-- The maps from absolute to subspace terms of the second sequence in degree `q - 1`. -/
def g₂Pred : ∀ q, GermHom (L.absPred' q) (L.innPred' q)
  | 0 => GermHom.zero _ _
  | q + 1 => L.g₂ q

/-- The map of subspace terms in degree `q - 1`. -/
def cInnPred : ∀ q, GermHom (L.innPred q) (L.innPred' q)
  | 0 => GermHom.zero _ _
  | q + 1 => L.cInn q

/-- The map of absolute terms in degree `q - 1`. -/
def cAbsPred : ∀ q, GermHom (L.absPred q) (L.absPred' q)
  | 0 => GermHom.zero _ _
  | q + 1 => L.cAbs q

/-- **Exactness at an injective map**: `0 → B → C` is exact for `g` injective. -/
theorem exact_zero_of_injective {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Subsingleton A] (g : B →+ C) (hg : Function.Injective g) :
    Function.Exact (0 : A →+ B) g := fun y =>
  ⟨fun h => ⟨0, by rw [AddMonoidHom.zero_apply,
    (injective_iff_map_eq_zero g).1 hg y h]⟩, fun ⟨_, h⟩ => by
      rw [← h, AddMonoidHom.zero_apply, map_zero]⟩

/-- **Exactness at a trivial group**: `A → 0 → C` is exact. -/
theorem exact_of_subsingleton {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Subsingleton B] (f : A →+ B) (g : B →+ C) : Function.Exact f g := fun y =>
  ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => by rw [Subsingleton.elim y 0, map_zero]⟩

/-- **Exactness of the Čech row** at the relative term, in degree `q`. -/
theorem exact_f₃Pred (q : ℕ) (i : I) :
    Function.Exact ((L.f₃Pred q).app i) ((L.f₁ q).app i) := by
  cases q with
  | zero => exact exact_zero_of_injective (A := PUnit) _ (L.inj₀ i)
  | succ q => exact L.ex₃ q i

/-- **Exactness of the singular row** at the relative term, in degree `q`. -/
theorem exact_g₃Pred (q : ℕ) (i : I) :
    Function.Exact ((L.g₃Pred q).app i) ((L.g₁ q).app i) := by
  cases q with
  | zero => exact exact_zero_of_injective (A := PUnit) _ (L.inj₀' i)
  | succ q => exact L.ex₃' q i

/-- **Exactness of the Čech row** at the subspace term of degree `q - 1`. -/
theorem exact_f₂Pred (q : ℕ) (i : I) :
    Function.Exact ((L.f₂Pred q).app i) ((L.f₃Pred q).app i) := by
  cases q with
  | zero => exact exact_of_subsingleton (B := PUnit) _ _
  | succ q => exact L.ex₂ q i

/-- **Exactness of the singular row** at the subspace term of degree `q - 1`. -/
theorem exact_g₂Pred (q : ℕ) (i : I) :
    Function.Exact ((L.g₂Pred q).app i) ((L.g₃Pred q).app i) := by
  cases q with
  | zero => exact exact_of_subsingleton (B := PUnit) _ _
  | succ q => exact L.ex₂' q i

/-- **Commutativity of the square** of connecting maps into degree `q`. -/
theorem s₃Pred (q : ℕ) (i : I) (x) :
    (L.cRel q).app i ((L.f₃Pred q).app i x) = (L.g₃Pred q).app i ((L.cInnPred q).app i x) := by
  cases q with
  | zero => exact (map_zero ((L.cRel 0).app i)).trans rfl
  | succ q => exact L.s₃ q i x

/-- **Commutativity of the square** of restrictions to the subspace, in degree `q - 1`. -/
theorem s₂Pred (q : ℕ) (i : I) (x) :
    (L.cInnPred q).app i ((L.f₂Pred q).app i x) = (L.g₂Pred q).app i ((L.cAbsPred q).app i x) := by
  cases q with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ q => exact L.s₂ q i x

/-- **The maps of subspace terms in degree `q - 1`** are eventually bijective if those in all
degrees are. -/
theorem bij_cInnPred (h : ∀ q, Bij (L.cInn q)) (q : ℕ) : Bij (L.cInnPred q) := by
  cases q with
  | zero => exact ⟨GermHom.eventuallyInjective_zero_left, GermHom.eventuallySurjective_zero⟩
  | succ q => exact h q

/-- **The maps of absolute terms in degree `q - 1`** are eventually bijective if those in all
degrees are. -/
theorem bij_cAbsPred (h : ∀ q, Bij (L.cAbs q)) (q : ℕ) : Bij (L.cAbsPred q) := by
  cases q with
  | zero => exact ⟨GermHom.eventuallyInjective_zero_left, GermHom.eventuallySurjective_zero⟩
  | succ q => exact h q

/-- **The five lemma for the absolute terms**: if the maps of relative and of subspace terms are
eventually bijective in all degrees, so are the maps of absolute terms. -/
theorem bij_cAbs (hrel : ∀ q, Bij (L.cRel q)) (hinn : ∀ q, Bij (L.cInn q)) (q : ℕ) :
    Bij (L.cAbs q) :=
  ⟨GermHom.eventuallyInjective_of_five (L.exact_f₃Pred q) (L.ex₁ q) (L.exact_g₃Pred q)
      (L.s₃Pred q) (L.s₁ q) (L.s₂ q) (L.bij_cInnPred hinn q).2 (hrel q).1 (hinn q).1,
    GermHom.eventuallySurjective_of_five (L.ex₁' q) (L.ex₂' q) (L.s₁ q) (L.s₂ q) (L.s₃ q)
      (L.ex₂ q) (hrel q).2 (hinn q).2 (hrel (q + 1)).1⟩

/-- **The five lemma for the relative terms**: if the maps of absolute and of subspace terms are
eventually bijective in all degrees, so are the maps of relative terms. -/
theorem bij_cRel (habs : ∀ q, Bij (L.cAbs q)) (hinn : ∀ q, Bij (L.cInn q)) (q : ℕ) :
    Bij (L.cRel q) :=
  ⟨GermHom.eventuallyInjective_of_five (L.exact_f₂Pred q) (L.exact_f₃Pred q) (L.exact_g₂Pred q)
      (L.s₂Pred q) (L.s₃Pred q) (L.s₁ q) (L.bij_cAbsPred habs q).2 (L.bij_cInnPred hinn q).1
      (habs q).1,
    GermHom.eventuallySurjective_of_five (L.exact_g₃Pred q) (L.ex₁' q) (L.s₃Pred q) (L.s₁ q)
      (L.s₂ q) (L.ex₁ q) (L.bij_cInnPred hinn q).2 (habs q).2 (hinn q).1⟩

end GermLadder

end TopComb.Cech
