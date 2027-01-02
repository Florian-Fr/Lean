module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Order.Category.Preord

/-!
# Free presentations and Betti numbers of persistence modules

A persistence module over a preorder `P` is a functor `M : P ⥤ ModuleCat k`.

* `freeModule k b`: the free persistence module with births `b : ι → P`, the direct sum over `i : ι`
  of the modules that are `k` at the indices `v ≥ b i` and `0` at the other indices.
* `FreePresentation M ι₁ ι₀`: a presentation `F₁ → F₀ → M → 0` by free modules with generators
  indexed by `ι₁` and `ι₀`.
* `IsFinitelyPresented M`, `betti₀ M`, `betti₁ M`: finitely presented modules, and the least
  numbers of generators and of relations in a finite presentation. A presentation is minimal
  (`FreePresentation.IsMinimal`) if both numbers are the least ones, and then they are `betti₀ M`
  and `betti₁ M` (`FreePresentation.IsMinimal.betti₀_eq`, `FreePresentation.IsMinimal.betti₁_eq`).
* `finrank_le_betti₀`: the dimension of `M` at every index is at most `betti₀ M`.
* `FreePresentation.restrict`: the restriction of a presentation along a monotone map `Q → P` for
  which the restriction of every free summand is zero or free on one generator.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TopComb.PersistenceModules

variable {P Q : Type*} [Preorder P] [Preorder Q] (k : Type u) [Field k]

/-! ### Free modules -/

/-- The inclusion of the generators that are born at or before `v` in those that are born at or
before `w`, for `v ≤ w`. -/
def birthInclusion {ι : Type} (b : ι → P) {v w : P} (h : v ≤ w) (i : {i // b i ≤ v}) :
    {i // b i ≤ w} := ⟨i.1, i.2.trans h⟩

/-- The free persistence module with births `b : ι → P`. Its value at `v` is the vector space with
basis the indices `i` with `b i ≤ v`, and the structure maps are the inclusions of bases. -/
def freeModule {ι : Type} (b : ι → P) : P ⥤ ModuleCat.{u} k where
  obj v := ModuleCat.of k ({i // b i ≤ v} →₀ k)
  map h := ModuleCat.ofHom (Finsupp.lmapDomain k k (birthInclusion b (leOfHom h)))
  map_id v := by
    ext : 1
    exact Finsupp.lmapDomain_id k k
  map_comp f g := by
    ext : 1
    exact Finsupp.lmapDomain_comp k k (birthInclusion b (leOfHom f)) (birthInclusion b (leOfHom g))

variable {k}

theorem freeModule_map_single {ι : Type} (b : ι → P) {v w : P} (h : v ⟶ w) (i : {i // b i ≤ v})
    (a : k) : ((freeModule k b).map h).hom (Finsupp.single i a : {i // b i ≤ v} →₀ k) =
      (Finsupp.single (birthInclusion b (leOfHom h) i) a : {i // b i ≤ w} →₀ k) :=
  Finsupp.mapDomain_single

/-- The bijection of the generators in `freeModuleRestrictIso`. -/
def birthEquiv {ι ι' : Type} {b : ι → P} {b' : ι' → Q} (f : Q →o P) (g : ι' → ι)
    (hg : Function.Injective g) (h : ∀ i q, b' i ≤ q ↔ b (g i) ≤ f q)
    (h' : ∀ i q, b i ≤ f q → i ∈ Set.range g) (q : Q) : {i // b' i ≤ q} ≃ {i // b i ≤ f q} :=
  Equiv.ofBijective (fun i => ⟨g i.1, (h _ _).1 i.2⟩)
    ⟨fun _ _ hij => Subtype.ext (hg (congrArg Subtype.val hij)), fun i => by
      obtain ⟨j, hj⟩ := h' i.1 q i.2
      exact ⟨⟨j, (h _ _).2 (hj ▸ i.2)⟩, Subtype.ext hj⟩⟩

/-- The restriction of a free module along a monotone map `f : Q → P` is free, if the indices of the
summands that do not vanish on `Q` are given by an injective map `g : ι' → ι` and the restriction of
the summand of `g i` has the birth `b' i`. -/
def freeModuleRestrictIso {ι ι' : Type} {b : ι → P} {b' : ι' → Q} (f : Q →o P) (g : ι' → ι)
    (hg : Function.Injective g) (h : ∀ i q, b' i ≤ q ↔ b (g i) ≤ f q)
    (h' : ∀ i q, b i ≤ f q → i ∈ Set.range g) :
    freeModule k b' ≅ f.monotone.functor ⋙ freeModule k b :=
  NatIso.ofComponents
    (fun q => (Finsupp.domLCongr (R := k) (M := k) (birthEquiv f g hg h h' q)).toModuleIso)
    fun {q r} s => by
      ext : 1
      have key : (Finsupp.domLCongr (M := k) (birthEquiv f g hg h h' r)).toLinearMap ∘ₗ
          Finsupp.lmapDomain k k (birthInclusion b' (leOfHom s)) =
          Finsupp.lmapDomain k k (birthInclusion b (f.monotone (leOfHom s))) ∘ₗ
            (Finsupp.domLCongr (M := k) (birthEquiv f g hg h h' q)).toLinearMap := by
        refine Finsupp.lhom_ext fun i a => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Finsupp.domLCongr_single]
        rfl
      exact key

/-! ### Presentations -/

/-- A presentation of a persistence module `M` by free modules: a map `d : F₁ → F₀` of free modules,
with generators indexed by `ι₁` and `ι₀`, and a surjective map `F₀ → M` whose kernel is the range of
`d`, so that `M` is the cokernel of `d`. -/
structure FreePresentation (M : P ⥤ ModuleCat.{u} k) (ι₁ ι₀ : Type) where
  /-- The births of the generators of `F₁`. -/
  births₁ : ι₁ → P
  /-- The births of the generators of `F₀`. -/
  births₀ : ι₀ → P
  /-- The map of free modules. -/
  d : freeModule k births₁ ⟶ freeModule k births₀
  /-- The quotient map. -/
  π : freeModule k births₀ ⟶ M
  surjective (v : P) : Function.Surjective (π.app v).hom
  exact (v : P) : Function.Exact (d.app v).hom (π.app v).hom

variable {M N : P ⥤ ModuleCat.{u} k}

/-- The restriction of a presentation along a monotone map. -/
def FreePresentation.restrict {ι₁ ι₀ ι₁' ι₀' : Type} (p : FreePresentation M ι₁ ι₀) (f : Q →o P)
    {b₁ : ι₁' → Q} {b₀ : ι₀' → Q} (g₁ : ι₁' → ι₁) (g₀ : ι₀' → ι₀)
    (hg₁ : Function.Injective g₁) (hg₀ : Function.Injective g₀)
    (h₁ : ∀ i q, b₁ i ≤ q ↔ p.births₁ (g₁ i) ≤ f q) (h₀ : ∀ i q, b₀ i ≤ q ↔ p.births₀ (g₀ i) ≤ f q)
    (h₁' : ∀ i q, p.births₁ i ≤ f q → i ∈ Set.range g₁)
    (h₀' : ∀ i q, p.births₀ i ≤ f q → i ∈ Set.range g₀) :
    FreePresentation (f.monotone.functor ⋙ M) ι₁' ι₀' where
  births₁ := b₁
  births₀ := b₀
  d := (freeModuleRestrictIso f g₁ hg₁ h₁ h₁').hom ≫
    Functor.whiskerLeft f.monotone.functor p.d ≫ (freeModuleRestrictIso f g₀ hg₀ h₀ h₀').inv
  π := (freeModuleRestrictIso f g₀ hg₀ h₀ h₀').hom ≫ Functor.whiskerLeft f.monotone.functor p.π
  surjective q := (p.surjective (f q)).comp
    (((freeModuleRestrictIso f g₀ hg₀ h₀ h₀').app q).toLinearEquiv.surjective)
  exact q := by
    let e₁ := ((freeModuleRestrictIso (k := k) f g₁ hg₁ h₁ h₁').app q).toLinearEquiv
    let e₀ := ((freeModuleRestrictIso (k := k) f g₀ hg₀ h₀ h₀').app q).toLinearEquiv
    intro y
    change (p.π.app (f q)).hom (e₀ y) = 0 ↔
      y ∈ Set.range fun x => e₀.symm ((p.d.app (f q)).hom (e₁ x))
    rw [p.exact (f q) (e₀ y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e₁.symm x, by
        change e₀.symm ((p.d.app (f q)).hom (e₁ (e₁.symm x))) = y
        rw [e₁.apply_symm_apply, hx, e₀.symm_apply_apply]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e₁ x, (e₀.apply_symm_apply _).symm⟩

/-- A presentation with the generators and the relations indexed by other types. -/
def FreePresentation.reindex {ι₁ ι₀ ι₁' ι₀' : Type} (p : FreePresentation M ι₁ ι₀) (e₁ : ι₁' ≃ ι₁)
    (e₀ : ι₀' ≃ ι₀) : FreePresentation M ι₁' ι₀' :=
  p.restrict OrderHom.id (b₁ := p.births₁ ∘ e₁) (b₀ := p.births₀ ∘ e₀) e₁ e₀ e₁.injective
    e₀.injective (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun i _ _ => e₁.surjective i)
    fun i _ _ => e₀.surjective i

/-- A presentation of an isomorphic module. -/
def FreePresentation.ofIso {ι₁ ι₀ : Type} (p : FreePresentation M ι₁ ι₀) (e : M ≅ N) :
    FreePresentation N ι₁ ι₀ where
  births₁ := p.births₁
  births₀ := p.births₀
  d := p.d
  π := p.π ≫ e.hom
  surjective v := ((e.app v).toLinearEquiv.surjective).comp (p.surjective v)
  exact v y := by
    rw [← p.exact v y]
    exact (e.app v).toLinearEquiv.map_eq_zero_iff

/-- The presentation of a free module without relations. -/
def FreePresentation.free {ι : Type} (b : ι → P) :
    FreePresentation (freeModule k b) Empty ι where
  births₁ := Empty.elim
  births₀ := b
  d := { app := fun v => 0 }
  π := 𝟙 _
  surjective _ y := ⟨y, rfl⟩
  exact v y := by
    refine ⟨fun h => ⟨0, h.symm⟩, ?_⟩
    rintro ⟨x, rfl⟩
    rfl

variable (M) in
/-- A persistence module is finitely presented if it has a presentation with finitely many
generators and finitely many relations. -/
def IsFinitelyPresented : Prop := ∃ m n : ℕ, Nonempty (FreePresentation M (Fin m) (Fin n))

theorem FreePresentation.isFinitelyPresented {ι₁ ι₀ : Type} [Finite ι₁] [Finite ι₀]
    (p : FreePresentation M ι₁ ι₀) : IsFinitelyPresented M :=
  ⟨Nat.card ι₁, Nat.card ι₀, ⟨p.reindex (Finite.equivFin ι₁).symm (Finite.equivFin ι₀).symm⟩⟩

theorem IsFinitelyPresented.of_iso (h : IsFinitelyPresented M) (e : M ≅ N) :
    IsFinitelyPresented N := by
  obtain ⟨m, n, ⟨p⟩⟩ := h
  exact ⟨m, n, ⟨p.ofIso e⟩⟩

/-! ### Betti numbers -/

variable (M) in
/-- The zeroth Betti number of a persistence module: the least number of generators in a finite
presentation. -/
def betti₀ : ℕ := sInf {n | ∃ m, Nonempty (FreePresentation M (Fin m) (Fin n))}

variable (M) in
/-- The first Betti number of a persistence module: the least number of relations in a finite
presentation. -/
def betti₁ : ℕ := sInf {m | ∃ n, Nonempty (FreePresentation M (Fin m) (Fin n))}

theorem IsFinitelyPresented.exists_betti₀ (h : IsFinitelyPresented M) :
    ∃ m, Nonempty (FreePresentation M (Fin m) (Fin (betti₀ M))) :=
  Nat.sInf_mem (s := {n | ∃ m, Nonempty (FreePresentation M (Fin m) (Fin n))})
    (let ⟨m, n, p⟩ := h; ⟨n, m, p⟩)

theorem IsFinitelyPresented.exists_betti₁ (h : IsFinitelyPresented M) :
    ∃ n, Nonempty (FreePresentation M (Fin (betti₁ M)) (Fin n)) :=
  Nat.sInf_mem (s := {m | ∃ n, Nonempty (FreePresentation M (Fin m) (Fin n))})
    (let ⟨m, n, p⟩ := h; ⟨m, n, p⟩)

theorem FreePresentation.betti₀_le {ι₁ ι₀ : Type} [Finite ι₁] [Finite ι₀]
    (p : FreePresentation M ι₁ ι₀) : betti₀ M ≤ Nat.card ι₀ :=
  Nat.sInf_le ⟨Nat.card ι₁, ⟨p.reindex (Finite.equivFin ι₁).symm (Finite.equivFin ι₀).symm⟩⟩

theorem FreePresentation.betti₁_le {ι₁ ι₀ : Type} [Finite ι₁] [Finite ι₀]
    (p : FreePresentation M ι₁ ι₀) : betti₁ M ≤ Nat.card ι₁ :=
  Nat.sInf_le ⟨Nat.card ι₀, ⟨p.reindex (Finite.equivFin ι₁).symm (Finite.equivFin ι₀).symm⟩⟩

/-- A finite presentation is minimal if the numbers of its generators and of its relations are as
small as possible. -/
def FreePresentation.IsMinimal {m n : ℕ} (_ : FreePresentation M (Fin m) (Fin n)) : Prop :=
  ∀ m' n' : ℕ, Nonempty (FreePresentation M (Fin m') (Fin n')) → m ≤ m' ∧ n ≤ n'

/-- The zeroth Betti number is the number of generators of a minimal presentation. -/
theorem FreePresentation.IsMinimal.betti₀_eq {m n : ℕ} {p : FreePresentation M (Fin m) (Fin n)}
    (h : p.IsMinimal) : betti₀ M = n := by
  refine le_antisymm (Nat.sInf_le ⟨m, ⟨p⟩⟩) ?_
  obtain ⟨m', hm'⟩ := IsFinitelyPresented.exists_betti₀ ⟨m, n, ⟨p⟩⟩
  exact (h _ _ hm').2

/-- The first Betti number is the number of relations of a minimal presentation. -/
theorem FreePresentation.IsMinimal.betti₁_eq {m n : ℕ} {p : FreePresentation M (Fin m) (Fin n)}
    (h : p.IsMinimal) : betti₁ M = m := by
  refine le_antisymm (Nat.sInf_le ⟨n, ⟨p⟩⟩) ?_
  obtain ⟨n', hn'⟩ := IsFinitelyPresented.exists_betti₁ ⟨m, n, ⟨p⟩⟩
  exact (h _ _ hn').1

theorem betti₀_eq_of_iso (e : M ≅ N) : betti₀ M = betti₀ N :=
  congrArg sInf (Set.ext fun _ =>
    ⟨fun ⟨m, ⟨p⟩⟩ => ⟨m, ⟨p.ofIso e⟩⟩, fun ⟨m, ⟨p⟩⟩ => ⟨m, ⟨p.ofIso e.symm⟩⟩⟩)

theorem betti₁_eq_of_iso (e : M ≅ N) : betti₁ M = betti₁ N :=
  congrArg sInf (Set.ext fun _ =>
    ⟨fun ⟨m, ⟨p⟩⟩ => ⟨m, ⟨p.ofIso e⟩⟩, fun ⟨m, ⟨p⟩⟩ => ⟨m, ⟨p.ofIso e.symm⟩⟩⟩)

/-- The values of a finitely presented module are finite-dimensional. -/
theorem IsFinitelyPresented.finite (h : IsFinitelyPresented M) (v : P) :
    Module.Finite k (M.obj v) := by
  obtain ⟨m, n, ⟨p⟩⟩ := h
  have : Module.Finite k ((freeModule k p.births₀).obj v) :=
    inferInstanceAs (Module.Finite k ({i // p.births₀ i ≤ v} →₀ k))
  exact Module.Finite.of_surjective (p.π.app v).hom (p.surjective v)

/-- **The dimension of a finitely presented module at every index is at most its zeroth Betti
number.** -/
theorem finrank_le_betti₀ (h : IsFinitelyPresented M) (v : P) :
    Module.finrank k (M.obj v) ≤ betti₀ M := by
  classical
  obtain ⟨m, ⟨p⟩⟩ := h.exists_betti₀
  have h₁ : Module.finrank k ((freeModule k p.births₀).obj v) ≤ betti₀ M := by
    change Module.finrank k ({i // p.births₀ i ≤ v} →₀ k) ≤ _
    rw [Module.finrank_finsupp_self]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have : Module.Finite k ((freeModule k p.births₀).obj v) :=
    inferInstanceAs (Module.Finite k ({i // p.births₀ i ≤ v} →₀ k))
  exact (LinearMap.finrank_le_finrank_of_surjective (p.surjective v)).trans h₁

/-- The Betti numbers of a zero module vanish. -/
theorem betti₀_eq_zero_of_subsingleton (h : ∀ v, Subsingleton (M.obj v)) : betti₀ M = 0 := by
  have p : FreePresentation M Empty Empty :=
    { births₁ := Empty.elim
      births₀ := Empty.elim
      d := 𝟙 _
      π := { app := fun v => 0
             naturality := fun v w f => by
              ext x
              exact Subsingleton.elim _ _ }
      surjective := fun v y => ⟨0, Subsingleton.elim _ _⟩
      exact := fun v y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩ }
  simpa using p.betti₀_le

end TopComb.PersistenceModules
