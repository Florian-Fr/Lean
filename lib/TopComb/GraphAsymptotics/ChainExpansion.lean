module

public import Mathlib.Order.Sigma
public import TopComb.GraphAsymptotics.OrderChains
public import TopComb.GraphBraid.VertexExpansion

/-!
# Vertex expansions on the level of chains

Let the poset `P` be a vertex expansion of `X`, `Y` and `H × Y` with the maps `e h : Y → X`,
`a : X → P`, `b : Y → P` and `c h : Y → P`, naturally in the objects of a category `𝒟`. This module
has a natural chain of quasi-isomorphisms between the chain complex of `P` and the mapping cone of
`C(H × Y) ⟶ C(X) ⊕ C(Y)`, `(h, y) ↦ (e h y, -y)`.

The poset `P` is covered by `L = a(X) ∪ c(H × Y)` and `R = b(Y) ∪ c(H × Y)`. This gives a short
exact sequence `0 ⟶ C(H × Y) ⟶ C(L) ⊕ C(R) ⟶ C(P) ⟶ 0`. The retraction `L → X` that sends `c h y` to
`e h y` and the retraction `R → Y` that sends `c h y` to `y` are strictly natural, and they induce
quasi-isomorphisms.

## Main definitions

* `TopComb.GraphAsymptotics.IsAttached`: the part of a vertex expansion that is given by `X` and
  `H × Y`.
* `TopComb.GraphAsymptotics.copowerFunctor`: the functor `d ↦ H × Y(d)`.
* `TopComb.GraphAsymptotics.attachedPart`: the functor of the subposets `L`, and its natural
  retraction `TopComb.GraphAsymptotics.attachedRetract`.
* `TopComb.GraphAsymptotics.expansionArrow`: the map `C(H × Y) ⟶ C(X) ⊕ C(Y)`.
* `TopComb.GraphAsymptotics.coverArrow`: the map `C(H × Y) ⟶ C(L) ⊕ C(R)`.

## Main results

* `TopComb.GraphAsymptotics.coverArrow_shortExact`: the short exact sequence of the cover.
* `TopComb.GraphAsymptotics.exists_coverArrow_retract`: the retractions induce a morphism of arrows
  from the arrow of the cover to the arrow of the vertex expansion, which is a quasi-isomorphism.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe v u' u

namespace TopComb.GraphAsymptotics

/-! ### Attached parts of posets -/

section Attached

variable {H X Y P : Type u} [PartialOrder X] [PartialOrder Y] [PartialOrder P]

/-- **The part of `X` and `H × Y`** in a vertex expansion: the element `c h y` is above the elements
`x ≤ e h y` of `X`. -/
structure IsAttached (e : H → Y →o X) (a : X →o P) (c : H → Y →o P) : Prop where
  /-- The order of `X`. -/
  a_le : ∀ {x x'}, a x ≤ a x' → x ≤ x'
  /-- The order of `H × Y`. -/
  c_le : ∀ {h h' y y'}, c h y ≤ c h' y' → h = h' ∧ y ≤ y'
  /-- The elements of `X` below an element of `H × Y`. -/
  a_le_c : ∀ {x h y}, a x ≤ c h y ↔ x ≤ e h y
  /-- No element of `H × Y` is below an element of `X`. -/
  not_c_le_a : ∀ {h y x}, ¬c h y ≤ a x

theorem _root_.TopComb.IsVertexExpansion.isAttached {e : H → Y →o X} {a : X →o P} {b : Y →o P}
    {c : H → Y →o P} (hP : IsVertexExpansion e a b c) : IsAttached e a c :=
  ⟨hP.a_le, hP.c_le, hP.a_le_c, hP.not_c_le_a⟩

theorem _root_.TopComb.IsVertexExpansion.isAttached_id {e : H → Y →o X} {a : X →o P} {b : Y →o P}
    {c : H → Y →o P} (hP : IsVertexExpansion e a b c) :
    IsAttached (fun _ => OrderHom.id) b c :=
  ⟨hP.b_le, hP.c_le, hP.b_le_c, hP.not_c_le_b⟩

variable {e : H → Y →o X} {a : X →o P} {c : H → Y →o P}

theorem IsAttached.exists_retract (hA : IsAttached e a c) :
    ∃ r : {p | (∃ x, a x = p) ∨ ∃ h y, c h y = p} →o X,
      (∀ x, r ⟨a x, Or.inl ⟨x, rfl⟩⟩ = x) ∧ ∀ h y, r ⟨c h y, Or.inr ⟨h, y, rfl⟩⟩ = e h y := by
  have h1 : ∀ p : {p | (∃ x, a x = p) ∨ ∃ h y, c h y = p}, ∃ x', (∀ x, a x = p.1 → x' = x) ∧
      ∀ h y, c h y = p.1 → x' = e h y := by
    rintro ⟨_, ⟨x, rfl⟩ | ⟨h, y, rfl⟩⟩
    · exact ⟨x, fun x' hx => le_antisymm (hA.a_le hx.ge) (hA.a_le hx.le),
        fun h y hy => (hA.not_c_le_a hy.le).elim⟩
    · refine ⟨e h y, fun x hx => (hA.not_c_le_a hx.ge).elim, fun h' y' hy => ?_⟩
      obtain ⟨rfl, h2⟩ := hA.c_le hy.le
      exact congrArg (e _) (le_antisymm (hA.c_le hy.ge).2 h2)
  choose r hr hr' using h1
  refine ⟨⟨r, ?_⟩, fun x => hr _ x rfl, fun h y => hr' _ h y rfl⟩
  rintro ⟨_, ⟨x, rfl⟩ | ⟨h, y, rfl⟩⟩ ⟨_, ⟨x', rfl⟩ | ⟨h', y', rfl⟩⟩ hpq
  · rw [hr _ x rfl, hr _ x' rfl]
    exact hA.a_le hpq
  · rw [hr _ x rfl, hr' _ h' y' rfl]
    exact hA.a_le_c.1 hpq
  · exact (hA.not_c_le_a hpq).elim
  · rw [hr' _ h y rfl, hr' _ h' y' rfl]
    obtain ⟨rfl, h2⟩ := hA.c_le hpq
    exact (e h).monotone h2

end Attached

/-! ### Functors of posets -/

section Functors

variable {𝒟 : Type u'} [Category.{v} 𝒟] {𝒳 𝒴 𝒵 𝒬 : 𝒟 ⥤ PartOrd.{u}} {H : Type u}

theorem partOrd_hom_ext {P Q : PartOrd.{u}} {f g : P ⟶ Q} (h : ∀ p, f p = g p) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- The functor `d ↦ H × 𝒴(d)`, where the elements for different `h` are not comparable. -/
def copowerFunctor (H : Type u) (𝒴 : 𝒟 ⥤ PartOrd.{u}) : 𝒟 ⥤ PartOrd.{u} where
  obj d := .of (Σ _ : H, 𝒴.obj d)
  map f := PartOrd.ofHom ⟨fun p => ⟨p.1, 𝒴.map f p.2⟩, by
    rintro _ _ ⟨h, y, y', hy⟩
    exact .fiber _ _ _ ((𝒴.map f).hom.monotone hy)⟩
  map_id d := partOrd_hom_ext fun p =>
    congrArg (Sigma.mk p.1) (ConcreteCategory.congr_hom (𝒴.map_id d) p.2)
  map_comp f g := partOrd_hom_ext fun p =>
    congrArg (Sigma.mk p.1) (ConcreteCategory.congr_hom (𝒴.map_comp f g) p.2)

/-- The map `H × 𝒴 ⟶ 𝒵` given by maps `𝒴 ⟶ 𝒵`. -/
def copowerDesc (f : H → (𝒴 ⟶ 𝒵)) : copowerFunctor H 𝒴 ⟶ 𝒵 where
  app d := PartOrd.ofHom ⟨fun p => (f p.1).app d p.2, by
    rintro _ _ ⟨h, y, y', hy⟩
    exact ((f h).app d).hom.monotone hy⟩
  naturality d d' g := partOrd_hom_ext fun p =>
    ConcreteCategory.congr_hom ((f p.1).naturality g) p.2

/-- The inclusion of the part for `h`. -/
def copowerIncl (𝒴 : 𝒟 ⥤ PartOrd.{u}) (h : H) : 𝒴 ⟶ copowerFunctor H 𝒴 where
  app d := PartOrd.ofHom ⟨fun y => ⟨h, y⟩, fun _ _ hy => .fiber _ _ _ hy⟩

@[simp] theorem copowerIncl_desc (f : H → (𝒴 ⟶ 𝒵)) (h : H) :
    copowerIncl 𝒴 h ≫ copowerDesc f = f h := rfl

theorem copowerDesc_comp (f : H → (𝒴 ⟶ 𝒵)) (g : 𝒵 ⟶ 𝒬) :
    copowerDesc f ≫ g = copowerDesc fun h => f h ≫ g := rfl

/-- The functor of the subposets `a(𝒳) ∪ c(H × 𝒴)` of `𝒬`. -/
def attachedPart (a : 𝒳 ⟶ 𝒬) (c : H → (𝒴 ⟶ 𝒬)) : 𝒟 ⥤ PartOrd.{u} where
  obj d := .of {p : 𝒬.obj d | (∃ x, a.app d x = p) ∨ ∃ h y, (c h).app d y = p}
  map f := PartOrd.ofHom ⟨fun p => ⟨𝒬.map f p.1, p.2.imp
    (fun ⟨x, hx⟩ => ⟨𝒳.map f x, (ConcreteCategory.congr_hom (a.naturality f) x).trans
      (congrArg (𝒬.map f) hx)⟩)
    fun ⟨h, y, hy⟩ => ⟨h, 𝒴.map f y, (ConcreteCategory.congr_hom ((c h).naturality f) y).trans
      (congrArg (𝒬.map f) hy)⟩⟩, fun _ _ hp => (𝒬.map f).hom.monotone hp⟩
  map_id d := partOrd_hom_ext fun p =>
    Subtype.ext (ConcreteCategory.congr_hom (𝒬.map_id d) p.1)
  map_comp f g := partOrd_hom_ext fun p =>
    Subtype.ext (ConcreteCategory.congr_hom (𝒬.map_comp f g) p.1)

variable (a : 𝒳 ⟶ 𝒬) (c : H → (𝒴 ⟶ 𝒬)) {e : H → (𝒴 ⟶ 𝒳)}

/-- The inclusion of the subposets. -/
def attachedIncl : attachedPart a c ⟶ 𝒬 where
  app d := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩

/-- The map `a` with values in the subposets. -/
def attachedBase : 𝒳 ⟶ attachedPart a c where
  app d := PartOrd.ofHom ⟨fun x => ⟨a.app d x, Or.inl ⟨x, rfl⟩⟩, fun _ _ h =>
    (a.app d).hom.monotone h⟩
  naturality _ _ f := partOrd_hom_ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (a.naturality f) x)

/-- The maps `c h` with values in the subposets. -/
def attachedCell (h : H) : 𝒴 ⟶ attachedPart a c where
  app d := PartOrd.ofHom ⟨fun y => ⟨(c h).app d y, Or.inr ⟨h, y, rfl⟩⟩, fun _ _ hy =>
    ((c h).app d).hom.monotone hy⟩
  naturality _ _ f := partOrd_hom_ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom ((c h).naturality f) x)

variable {a c}

/-- **The natural retraction** `a(𝒳) ∪ c(H × 𝒴) ⟶ 𝒳` that sends `c h y` to `e h y`. -/
theorem exists_attachedRetract
    (hA : ∀ d, IsAttached (fun h => ((e h).app d).hom) (a.app d).hom fun h => ((c h).app d).hom) :
    ∃ r : attachedPart a c ⟶ 𝒳, attachedBase a c ≫ r = 𝟙 _ ∧ ∀ h, attachedCell a c h ≫ r = e h := by
  choose r hr hr' using fun d => (hA d).exists_retract
  refine ⟨{ app := fun d => PartOrd.ofHom (r d), naturality := fun d d' f => ?_ }, ?_, fun h => ?_⟩
  · refine partOrd_hom_ext ?_
    rintro ⟨p, hp⟩
    rcases hp with ⟨x, rfl⟩ | ⟨h, y, rfl⟩
    · refine Eq.trans ?_ (congrArg (𝒳.map f) (hr d x).symm)
      refine (congrArg (r d') (Subtype.ext ?_)).trans (hr d' _)
      exact (ConcreteCategory.congr_hom (a.naturality f) x).symm
    · refine Eq.trans ?_ (congrArg (𝒳.map f) (hr' d h y).symm)
      refine ((congrArg (r d') (Subtype.ext ?_)).trans (hr' d' h (𝒴.map f y))).trans
        (ConcreteCategory.congr_hom ((e h).naturality f) y)
      exact (ConcreteCategory.congr_hom ((c h).naturality f) y).symm
  · exact NatTrans.ext (funext fun d => partOrd_hom_ext (hr d))
  · exact NatTrans.ext (funext fun d => partOrd_hom_ext (hr' d h))

/-! ### Chains -/

section Chains

variable (F : Type u) [Field F]

/-- The chain complexes of a functor of posets. -/
abbrev diagramChains : (𝒟 ⥤ PartOrd.{u}) ⥤ 𝒟 ⥤ ChainComplex (ModuleCat.{u} F) ℕ :=
  (Functor.whiskeringRight _ _ _).obj (orderChains F)

/-- **The arrow of a vertex expansion**: `C(H × 𝒴) ⟶ C(𝒳) ⊕ C(𝒴)`, `(h, y) ↦ (e h y, -y)`. -/
def expansionArrow (e : H → (𝒴 ⟶ 𝒳)) : (diagramChains F).obj (copowerFunctor H 𝒴) ⟶
    (diagramChains F).obj 𝒳 ⊞ (diagramChains F).obj 𝒴 :=
  biprod.lift ((diagramChains F).map (copowerDesc e))
    (-(diagramChains F).map (copowerDesc fun _ => 𝟙 𝒴))

variable (a : 𝒳 ⟶ 𝒬) (b : 𝒴 ⟶ 𝒬) (c : H → (𝒴 ⟶ 𝒬)) {e : H → (𝒴 ⟶ 𝒳)}

/-- The arrow of the cover of `𝒬` by `L = a(𝒳) ∪ c(H × 𝒴)` and `R = b(𝒴) ∪ c(H × 𝒴)`:
`C(H × 𝒴) ⟶ C(L) ⊕ C(R)`, `z ↦ (z, -z)`. -/
def coverArrow : (diagramChains F).obj (copowerFunctor H 𝒴) ⟶
    (diagramChains F).obj (attachedPart a c) ⊞ (diagramChains F).obj (attachedPart b c) :=
  biprod.lift ((diagramChains F).map (copowerDesc (attachedCell a c)))
    (-(diagramChains F).map (copowerDesc (attachedCell b c)))

/-- The map `C(L) ⊕ C(R) ⟶ C(𝒬)`. -/
def coverMap : (diagramChains F).obj (attachedPart a c) ⊞ (diagramChains F).obj (attachedPart b c) ⟶
    (diagramChains F).obj 𝒬 :=
  biprod.desc ((diagramChains F).map (attachedIncl a c)) ((diagramChains F).map (attachedIncl b c))

variable {a b c}

/-- **The short exact sequence of the cover** `0 ⟶ C(H × 𝒴) ⟶ C(L) ⊕ C(R) ⟶ C(𝒬) ⟶ 0`. -/
theorem coverArrow_shortExact (hP : ∀ d, IsVertexExpansion (fun h => ((e h).app d).hom)
      (a.app d).hom (b.app d).hom fun h => ((c h).app d).hom) :
    ∃ w, (ShortComplex.mk (coverArrow F a b c) (coverMap F a b c) w).ShortExact := by
  have h1 : IsPushout ((diagramChains F).map (copowerDesc (attachedCell a c)))
      ((diagramChains F).map (copowerDesc (attachedCell b c)))
      ((diagramChains F).map (attachedIncl a c)) ((diagramChains F).map (attachedIncl b c)) := by
    refine .of_forall_isPushout_app fun d => (isPushout_orderNerve ?_ ?_ (fun _ _ h => h)
      (fun _ _ h => h) ?_ ?_).map ((SSet.chainComplexFunctor (ModuleCat.{u} F)).obj (.of F F))
    · rfl
    · rintro ⟨h, y⟩ ⟨h', y'⟩ hy
      obtain ⟨rfl, h2⟩ := (hP d).c_le hy
      exact .fiber _ _ _ h2
    · rintro ⟨_, ⟨x, rfl⟩ | ⟨h, y, rfl⟩⟩ ⟨q, hq⟩ hxy
      · obtain rfl : a.app d x = q := hxy
        rcases hq with ⟨y, hy⟩ | ⟨h, y, hy⟩
        · exact ((hP d).not_b_le_a hy.le).elim
        · exact ((hP d).not_c_le_a hy.le).elim
      · exact ⟨⟨h, y⟩, rfl, Subtype.ext hxy⟩
    · intro p q hpq
      rcases (hP d).exists_eq p with hp | ⟨y, rfl⟩ | ⟨h, y, rfl⟩
      · refine Or.inl ⟨⟨p, Or.inl hp⟩, ⟨q, ?_⟩, rfl, rfl⟩
        obtain ⟨x, rfl⟩ := hp
        rcases (hP d).exists_eq q with hq | ⟨y, rfl⟩ | hq
        · exact Or.inl hq
        · exact ((hP d).not_a_le_b hpq).elim
        · exact Or.inr hq
      · refine Or.inr ⟨⟨_, Or.inl ⟨y, rfl⟩⟩, ⟨q, ?_⟩, rfl, rfl⟩
        rcases (hP d).exists_eq q with ⟨x, rfl⟩ | hq | hq
        · exact ((hP d).not_b_le_a hpq).elim
        · exact Or.inl hq
        · exact Or.inr hq
      · refine Or.inl ⟨⟨_, Or.inr ⟨h, y, rfl⟩⟩, ⟨q, ?_⟩, rfl, rfl⟩
        rcases (hP d).exists_eq q with hq | ⟨y, rfl⟩ | hq
        · exact Or.inl hq
        · exact ((hP d).not_c_le_b hpq).elim
        · exact Or.inr hq
  have h2 : ∀ d, Mono (((diagramChains F).map (copowerDesc (attachedCell a c))).app d) := fun d =>
    mono_orderChains_map F _ (by
      rintro ⟨h, y⟩ ⟨h', y'⟩ hy
      have h3 : (c h).app d y = (c h').app d y' := congrArg Subtype.val hy
      obtain ⟨rfl, h4⟩ := (hP d).c_le h3.le
      exact congrArg (Sigma.mk h) (le_antisymm h4 ((hP d).c_le h3.ge).2))
  have h3 : Mono ((diagramChains F).map (copowerDesc (attachedCell a c))) :=
    NatTrans.mono_of_mono_app _
  have h4 : Mono (coverArrow F a b c) := mono_of_mono_fac (biprod.lift_fst _ _)
  exact ⟨h1.shortComplex.zero, { exact := h1.exact_shortComplex, epi_g := h1.epi_shortComplex_g }⟩

/-- A direct sum of morphisms that are quasi-isomorphisms for every object. -/
theorem quasiIso_biprod_map_app {A A' B B' : 𝒟 ⥤ ChainComplex (ModuleCat.{u} F) ℕ} (f : A ⟶ A')
    (g : B ⟶ B') (hf : ∀ d, QuasiIso (f.app d)) (hg : ∀ d, QuasiIso (g.app d)) (d : 𝒟) :
    QuasiIso ((biprod.map f g).app d) := by
  let S := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd
  let S' := ShortComplex.mk (biprod.inl : A' ⟶ A' ⊞ B') biprod.snd biprod.inl_snd
  have hS : S.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact
  have hS' : S'.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct A' B').shortExact
  let θ : S ⟶ S' := { τ₁ := f, τ₂ := biprod.map f g, τ₃ := g }
  let E := (evaluation 𝒟 (ChainComplex (ModuleCat.{u} F) ℕ)).obj d
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ (E.mapShortComplex.map θ)
    (hS.map_of_exact E) (hS'.map_of_exact E) (hf d) (hg d)

/-- The retraction of `a(𝒳) ∪ c(H × 𝒴)` to `𝒳` is a quasi-isomorphism on chains. -/
theorem quasiIso_retract
    (hA : ∀ d, IsAttached (fun h => ((e h).app d).hom) (a.app d).hom fun h => ((c h).app d).hom)
    {r : attachedPart a c ⟶ 𝒳} (hr : attachedBase a c ≫ r = 𝟙 _)
    (hr' : ∀ h, attachedCell a c h ≫ r = e h) (d : 𝒟) :
    QuasiIso (((diagramChains F).map r).app d) := by
  refine quasiIso_orderChains_map F (r.app d) ((attachedBase a c).app d)
    (congrArg (fun f => f.app d) hr) (Or.inl ?_)
  rintro ⟨_, ⟨x, rfl⟩ | ⟨h, y, rfl⟩⟩
  · exact (congrArg (a.app d) (ConcreteCategory.congr_hom (congrArg (fun f => f.app d) hr) x)).le
  · have h1 : r.app d ⟨(c h).app d y, Or.inr ⟨h, y, rfl⟩⟩ = (e h).app d y :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.app d) (hr' h)) y
    exact (congrArg (a.app d) h1).trans_le ((hA d).a_le_c.2 le_rfl)

/-- **The natural retractions.** There is a morphism from the arrow of the cover to the arrow of the
vertex expansion that is the identity on `C(H × 𝒴)` and a quasi-isomorphism on the target. -/
theorem exists_coverArrow_retract (hP : ∀ d, IsVertexExpansion (fun h => ((e h).app d).hom)
      (a.app d).hom (b.app d).hom fun h => ((c h).app d).hom) :
    ∃ r : (diagramChains F).obj (attachedPart a c) ⊞ (diagramChains F).obj (attachedPart b c) ⟶
        (diagramChains F).obj 𝒳 ⊞ (diagramChains F).obj 𝒴,
      coverArrow F a b c ≫ r = expansionArrow F e ∧ ∀ d, QuasiIso (r.app d) := by
  obtain ⟨r, hr, hr'⟩ := exists_attachedRetract (e := e) (a := a) (c := c) fun d =>
    (hP d).isAttached
  obtain ⟨s, hs, hs'⟩ := exists_attachedRetract (e := fun _ => 𝟙 𝒴) (a := b) (c := c) fun d =>
    (hP d).isAttached_id
  refine ⟨biprod.map ((diagramChains F).map r) ((diagramChains F).map s), ?_,
    quasiIso_biprod_map_app F _ _ (quasiIso_retract F (fun d => (hP d).isAttached) hr hr')
      (quasiIso_retract F (fun d => (hP d).isAttached_id) hs hs')⟩
  have h1 : copowerDesc (attachedCell a c) ≫ r = copowerDesc e := by
    rw [copowerDesc_comp]
    exact congrArg copowerDesc (funext hr')
  have h2 : copowerDesc (attachedCell b c) ≫ s = copowerDesc fun _ => 𝟙 𝒴 := by
    rw [copowerDesc_comp]
    exact congrArg copowerDesc (funext hs')
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, biprod.map_fst, coverArrow, biprod.lift_fst_assoc, ← Functor.map_comp, h1,
      expansionArrow, biprod.lift_fst]
  · rw [Category.assoc, biprod.map_snd, coverArrow, biprod.lift_snd_assoc, Preadditive.neg_comp,
      ← Functor.map_comp, h2, expansionArrow, biprod.lift_snd]

end Chains

end Functors

end TopComb.GraphAsymptotics
