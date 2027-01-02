module

import TopComb.PersistenceModules.FreePresentations
import TopComb.PersistenceModules.PreorderInterleavings

/-! Free presentations, Betti numbers and interleavings of persistence modules over a preorder. -/

open TopComb TopComb.PersistenceModules CategoryTheory

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.birthInclusion.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → {ι : Type} → (b : ι → P) → {v w : P} → v ≤ w → { i : ι // b i ≤ v } → { i
    : ι // b i ≤ w } :=
fun {P : Type u_1} [Preorder P] {ι : Type} (b : ι → P) {v w : P} (h : v ≤ w) (i : { i : ι // b i
    ≤ v }) => ⟨↑i, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.birthInclusion

/--
info: 'TopComb.PersistenceModules.birthInclusion' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.birthInclusion

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.freeModule.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → (k : Type u) → [inst_1 : Field k] → {ι : Type} → (ι → P) → P ⥤ ModuleCat
    k :=
fun {P : Type u_1} [Preorder P] (k : Type u) [Field k] {ι : Type} (b : ι → P) =>
  { obj := fun (v : P) => ↧({ i : ι // b i ≤ v } →₀ k),
    map := fun {X Y : P} (h : X ⟶ Y) => ModuleCat.ofHom (Finsupp.lmapDomain k k (birthInclusion b
    ⋯)), map_id := ⋯,
    map_comp := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.freeModule

/--
info: 'TopComb.PersistenceModules.freeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.freeModule

set_option pp.funBinderTypes true in
/--
info: structure TopComb.PersistenceModules.FreePresentation.{u, u_1} {P : Type u_1} [Preorder P]
    {k : Type u} [Field k]
  (M : P ⥤ ModuleCat k) (ι₁ ι₀ : Type) : Type (max u u_1)
number of parameters: 7
fields:
  TopComb.PersistenceModules.FreePresentation.births₁ : ι₁ → P
  TopComb.PersistenceModules.FreePresentation.births₀ : ι₀ → P
  TopComb.PersistenceModules.FreePresentation.d : freeModule k self.births₁ ⟶ freeModule k
    self.births₀
  TopComb.PersistenceModules.FreePresentation.π : freeModule k self.births₀ ⟶ M
  TopComb.PersistenceModules.FreePresentation.surjective : ∀ (v : P),
      Function.Surjective ⇑(ModuleCat.Hom.hom (self.π.app v))
  TopComb.PersistenceModules.FreePresentation.exact : ∀ (v : P),
      Function.Exact ⇑(ModuleCat.Hom.hom (self.d.app v)) ⇑(ModuleCat.Hom.hom (self.π.app v))
constructor:
  TopComb.PersistenceModules.FreePresentation.mk.{u, u_1} {P : Type u_1} [Preorder P] {k : Type
    u} [Field k]
    {M : P ⥤ ModuleCat k} {ι₁ ι₀ : Type} (births₁ : ι₁ → P) (births₀ : ι₀ → P)
    (d : freeModule k births₁ ⟶ freeModule k births₀) (π : freeModule k births₀ ⟶ M)
    (surjective : ∀ (v : P), Function.Surjective ⇑(ModuleCat.Hom.hom (π.app v)))
    (exact : ∀ (v : P), Function.Exact ⇑(ModuleCat.Hom.hom (d.app v)) ⇑(ModuleCat.Hom.hom (π.app
    v))) :
    FreePresentation M ι₁ ι₀
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation

/--
info: 'TopComb.PersistenceModules.FreePresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.FreePresentation.births₁.{u, u_1} : {P : Type
    u_1} →
  [inst : Preorder P] →
    {k : Type u} → [inst_1 : Field k] → {M : P ⥤ ModuleCat k} → {ι₁ ι₀ : Type} → FreePresentation
    M ι₁ ι₀ → ι₁ → P :=
fun (P : Type u_1) [Preorder P] (k : Type u) [Field k] (M : P ⥤ ModuleCat k) (ι₁ ι₀ : Type)
    (self : FreePresentation M ι₁ ι₀) =>
  self.1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation.births₁

/--
info: 'TopComb.PersistenceModules.FreePresentation.births₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.births₁

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.FreePresentation.births₀.{u, u_1} : {P : Type
    u_1} →
  [inst : Preorder P] →
    {k : Type u} → [inst_1 : Field k] → {M : P ⥤ ModuleCat k} → {ι₁ ι₀ : Type} → FreePresentation
    M ι₁ ι₀ → ι₀ → P :=
fun (P : Type u_1) [Preorder P] (k : Type u) [Field k] (M : P ⥤ ModuleCat k) (ι₁ ι₀ : Type)
    (self : FreePresentation M ι₁ ι₀) =>
  self.2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation.births₀

/--
info: 'TopComb.PersistenceModules.FreePresentation.births₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.births₀

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.birthEquiv.{u_1, u_2} : {P : Type u_1} →
  {Q : Type u_2} →
    [inst : Preorder P] →
      [inst_1 : Preorder Q] →
        {ι ι' : Type} →
          {b : ι → P} →
            {b' : ι' → Q} →
              (f : Q →o P) →
                (g : ι' → ι) →
                  Function.Injective g →
                    (∀ (i : ι') (q : Q), b' i ≤ q ↔ b (g i) ≤ f q) →
                      (∀ (i : ι) (q : Q), b i ≤ f q → i ∈ Set.range g) →
                        (q : Q) → { i : ι' // b' i ≤ q } ≃ { i : ι // b i ≤ f q } :=
fun {P : Type u_1} {Q : Type u_2} [Preorder P] [Preorder Q] {ι ι' : Type} {b : ι → P} {b' : ι' →
    Q} (f : Q →o P)
    (g : ι' → ι) (hg : Function.Injective g) (h : ∀ (i : ι') (q : Q), b' i ≤ q ↔ b (g i) ≤ f q)
    (h' : ∀ (i : ι) (q : Q), b i ≤ f q → i ∈ Set.range g) (q : Q) =>
  Equiv.ofBijective (fun (i : { i : ι' // b' i ≤ q }) => ⟨g ↑i, ⋯⟩) ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.birthEquiv

/--
info: 'TopComb.PersistenceModules.birthEquiv' depends on axioms:
[Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.birthEquiv

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.freeModuleRestrictIso.{u, u_1, u_2} : {P : Type u_1} →
  {Q : Type u_2} →
    [inst : Preorder P] →
      [inst_1 : Preorder Q] →
        {k : Type u} →
          [inst_2 : Field k] →
            {ι ι' : Type} →
              {b : ι → P} →
                {b' : ι' → Q} →
                  (f : Q →o P) →
                    (g : ι' → ι) →
                      Function.Injective g →
                        (∀ (i : ι') (q : Q), b' i ≤ q ↔ b (g i) ≤ f q) →
                          (∀ (i : ι) (q : Q), b i ≤ f q → i ∈ Set.range g) →
                            (freeModule k b' ≅ ⋯.functor ⋙ freeModule k b) :=
fun {P : Type u_1} {Q : Type u_2} [Preorder P] [Preorder Q] {k : Type u} [Field k] {ι ι' : Type}
    {b : ι → P}
    {b' : ι' → Q} (f : Q →o P) (g : ι' → ι) (hg : Function.Injective g)
    (h : ∀ (i : ι') (q : Q), b' i ≤ q ↔ b (g i) ≤ f q) (h' : ∀ (i : ι) (q : Q), b i ≤ f q → i ∈
    Set.range g) =>
  NatIso.ofComponents (fun (q : Q) => (Finsupp.domLCongr (birthEquiv f g hg h h' q)).toModuleIso)
    ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.freeModuleRestrictIso

/--
info: 'TopComb.PersistenceModules.freeModuleRestrictIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.freeModuleRestrictIso

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.FreePresentation.d.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] →
    {k : Type u} →
      [inst_1 : Field k] →
        {M : P ⥤ ModuleCat k} →
          {ι₁ ι₀ : Type} → (self : FreePresentation M ι₁ ι₀) → freeModule k self.births₁ ⟶
    freeModule k self.births₀ :=
fun (P : Type u_1) [Preorder P] (k : Type u) [Field k] (M : P ⥤ ModuleCat k) (ι₁ ι₀ : Type)
    (self : FreePresentation M ι₁ ι₀) =>
  self.3
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation.d

/--
info: 'TopComb.PersistenceModules.FreePresentation.d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.d

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.FreePresentation.π.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] →
    {k : Type u} →
      [inst_1 : Field k] →
        {M : P ⥤ ModuleCat k} → {ι₁ ι₀ : Type} → (self : FreePresentation M ι₁ ι₀) → freeModule k
    self.births₀ ⟶ M :=
fun (P : Type u_1) [Preorder P] (k : Type u) [Field k] (M : P ⥤ ModuleCat k) (ι₁ ι₀ : Type)
    (self : FreePresentation M ι₁ ι₀) =>
  self.4
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation.π

/--
info: 'TopComb.PersistenceModules.FreePresentation.π' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.π

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.FreePresentation.restrict.{u, u_1, u_2} : {P : Type u_1} →
  {Q : Type u_2} →
    [inst : Preorder P] →
      [inst_1 : Preorder Q] →
        {k : Type u} →
          [inst_2 : Field k] →
            {M : P ⥤ ModuleCat k} →
              {ι₁ ι₀ ι₁' ι₀' : Type} →
                (p : FreePresentation M ι₁ ι₀) →
                  (f : Q →o P) →
                    {b₁ : ι₁' → Q} →
                      {b₀ : ι₀' → Q} →
                        (g₁ : ι₁' → ι₁) →
                          (g₀ : ι₀' → ι₀) →
                            Function.Injective g₁ →
                              Function.Injective g₀ →
                                (∀ (i : ι₁') (q : Q), b₁ i ≤ q ↔ p.births₁ (g₁ i) ≤ f q) →
                                  (∀ (i : ι₀') (q : Q), b₀ i ≤ q ↔ p.births₀ (g₀ i) ≤ f q) →
                                    (∀ (i : ι₁) (q : Q), p.births₁ i ≤ f q → i ∈ Set.range g₁) →
                                      (∀ (i : ι₀) (q : Q), p.births₀ i ≤ f q → i ∈ Set.range g₀) →
                                        FreePresentation (⋯.functor ⋙ M) ι₁' ι₀' :=
fun {P : Type u_1} {Q : Type u_2} [Preorder P] [Preorder Q] {k : Type u} [Field k] {M : P ⥤
    ModuleCat k}
    {ι₁ ι₀ ι₁' ι₀' : Type} (p : FreePresentation M ι₁ ι₀) (f : Q →o P) {b₁ : ι₁' → Q} {b₀ : ι₀' →
    Q} (g₁ : ι₁' → ι₁)
    (g₀ : ι₀' → ι₀) (hg₁ : Function.Injective g₁) (hg₀ : Function.Injective g₀)
    (h₁ : ∀ (i : ι₁') (q : Q), b₁ i ≤ q ↔ p.births₁ (g₁ i) ≤ f q)
    (h₀ : ∀ (i : ι₀') (q : Q), b₀ i ≤ q ↔ p.births₀ (g₀ i) ≤ f q)
    (h₁' : ∀ (i : ι₁) (q : Q), p.births₁ i ≤ f q → i ∈ Set.range g₁)
    (h₀' : ∀ (i : ι₀) (q : Q), p.births₀ i ≤ f q → i ∈ Set.range g₀) =>
  { births₁ := b₁, births₀ := b₀,
    d :=
      (freeModuleRestrictIso f g₁ hg₁ h₁ h₁').hom ≫
        ⋯.functor.whiskerLeft p.d ≫ (freeModuleRestrictIso f g₀ hg₀ h₀ h₀').inv,
    π := (freeModuleRestrictIso f g₀ hg₀ h₀ h₀').hom ≫ ⋯.functor.whiskerLeft p.π, surjective :=
    ⋯, exact := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation.restrict

/--
info: 'TopComb.PersistenceModules.FreePresentation.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.restrict

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.IsFinitelyPresented.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → {k : Type u} → [inst_1 : Field k] → P ⥤ ModuleCat k → Prop :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] (M : P ⥤ ModuleCat k) =>
  ∃ (m : ℕ) (n : ℕ), Nonempty (FreePresentation M (Fin m) (Fin n))
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.IsFinitelyPresented

/--
info: 'TopComb.PersistenceModules.IsFinitelyPresented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsFinitelyPresented

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.betti₀.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → {k : Type u} → [inst_1 : Field k] → P ⥤ ModuleCat k → ℕ :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] (M : P ⥤ ModuleCat k) =>
  sInf {n : ℕ | ∃ (m : ℕ), Nonempty (FreePresentation M (Fin m) (Fin n))}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.betti₀

/--
info: 'TopComb.PersistenceModules.betti₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.betti₀

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.betti₁.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] → {k : Type u} → [inst_1 : Field k] → P ⥤ ModuleCat k → ℕ :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] (M : P ⥤ ModuleCat k) =>
  sInf {m : ℕ | ∃ (n : ℕ), Nonempty (FreePresentation M (Fin m) (Fin n))}
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.betti₁

/--
info: 'TopComb.PersistenceModules.betti₁' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.betti₁

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.FreePresentation.IsMinimal.{u, u_1} : {P : Type u_1} →
  [inst : Preorder P] →
    {k : Type u} → [inst_1 : Field k] → {M : P ⥤ ModuleCat k} → {m n : ℕ} → FreePresentation M
    (Fin m) (Fin n) → Prop :=
fun {P : Type u_1} [Preorder P] {k : Type u} [Field k] {M : P ⥤ ModuleCat k} {m n : ℕ}
    (x : FreePresentation M (Fin m) (Fin n)) =>
  ∀ (m' n' : ℕ), Nonempty (FreePresentation M (Fin m') (Fin n')) → m ≤ m' ∧ n ≤ n'
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.FreePresentation.IsMinimal

/--
info: 'TopComb.PersistenceModules.FreePresentation.IsMinimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.IsMinimal

set_option pp.funBinderTypes true in
/--
info: structure TopComb.PersistenceModules.Inflation.{u_1} (P : Type u_1) [Preorder P] : Type u_1
number of parameters: 2
parents:
  TopComb.PersistenceModules.Inflation.toOrderHom : P →o P
fields:
  OrderHom.toFun : P → P
  OrderHom.monotone' : Monotone self.toFun
  TopComb.PersistenceModules.Inflation.le_map : ∀ (p : P), p ≤ self.toFun p
constructor:
  TopComb.PersistenceModules.Inflation.mk.{u_1} {P : Type u_1} [Preorder P] (toOrderHom : P →o P)
    (le_map : ∀ (p : P), p ≤ toOrderHom.toFun p) : Inflation P
field notation resolution order:
  TopComb.PersistenceModules.Inflation, OrderHom
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.Inflation

/--
info: 'TopComb.PersistenceModules.Inflation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.Inflation

set_option pp.funBinderTypes true in
/--
info: structure TopComb.PersistenceModules.InterleavingIndex.{u_1} {P : Type u_1} [Preorder P] (s
    : Inflation P) : Type u_1
number of parameters: 3
fields:
  TopComb.PersistenceModules.InterleavingIndex.index : P
  TopComb.PersistenceModules.InterleavingIndex.side : Bool
constructor:
  TopComb.PersistenceModules.InterleavingIndex.mk.{u_1} {P : Type u_1} [Preorder P] {s :
    Inflation P} (index : P)
    (side : Bool) : InterleavingIndex s
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex

/--
info: 'TopComb.PersistenceModules.InterleavingIndex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.Inflation.toOrderHom.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → Inflation P → P →o P :=
fun (P : Type u_1) [Preorder P] (self : Inflation P) => self.1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.Inflation.toOrderHom

/--
info: 'TopComb.PersistenceModules.Inflation.toOrderHom' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.Inflation.toOrderHom

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.InterleavingIndex.index.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → {s : Inflation P} → InterleavingIndex s → P :=
fun (P : Type u_1) [Preorder P] (s : Inflation P) (self : InterleavingIndex s) => self.1
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex.index

/--
info: 'TopComb.PersistenceModules.InterleavingIndex.index' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex.index

set_option pp.funBinderTypes true in
/--
info: @[reducible] def TopComb.PersistenceModules.InterleavingIndex.side.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → {s : Inflation P} → InterleavingIndex s → Bool :=
fun (P : Type u_1) [Preorder P] (s : Inflation P) (self : InterleavingIndex s) => self.2
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex.side

/--
info: 'TopComb.PersistenceModules.InterleavingIndex.side' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex.side

set_option pp.funBinderTypes true in
/--
info: @[instance_reducible] def TopComb.PersistenceModules.instPreorderInterleavingIndex.{u_1} :
    {P : Type u_1} →
  [inst : Preorder P] → (s : Inflation P) → Preorder (InterleavingIndex s) :=
fun {P : Type u_1} [Preorder P] (s : Inflation P) =>
  { le := fun (a b : InterleavingIndex s) => s.toOrderHom a.index ≤ b.index ∨ a.side = b.side ∧
    a.index ≤ b.index,
    le_refl := ⋯, le_trans := ⋯, lt_iff_le_not_ge := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.instPreorderInterleavingIndex

/--
info: 'TopComb.PersistenceModules.instPreorderInterleavingIndex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.instPreorderInterleavingIndex

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.InterleavingIndex.incl.{u_1} : {P : Type u_1} →
  [inst : Preorder P] → (s : Inflation P) → Bool → P ⥤ InterleavingIndex s :=
fun {P : Type u_1} [Preorder P] (s : Inflation P) (e : Bool) => Monotone.functor ⋯
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.InterleavingIndex.incl

/--
info: 'TopComb.PersistenceModules.InterleavingIndex.incl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex.incl

set_option pp.funBinderTypes true in
/--
info: def TopComb.PersistenceModules.IsInterleaved.{u_1, v_1, u_3} : {P : Type u_1} →
  [inst : Preorder P] → {C : Type u_3} → [inst_1 : Category.{v_1, u_3} C] → Inflation P → P ⥤ C →
    P ⥤ C → Prop :=
fun {P : Type u_1} [Preorder P] {C : Type u_3} [Category.{v_1, u_3} C] (s : Inflation P) (M N : P
    ⥤ C) =>
  ∃ (Z : InterleavingIndex s ⥤ C),
    Nonempty (InterleavingIndex.incl s false ⋙ Z ≅ M) ∧ Nonempty (InterleavingIndex.incl s true ⋙
    Z ≅ N)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.PersistenceModules.IsInterleaved

/--
info: 'TopComb.PersistenceModules.IsInterleaved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.freeModule_map_single.{u, u_1} {P : Type u_1} [Preorder P] {k :
    Type u} [Field k] {ι : Type}
  (b : ι → P) {v w : P} (h : v ⟶ w) (i : { i : ι // b i ≤ v }) (a : k) :
  (ModuleCat.Hom.hom ((freeModule k b).map h)) (Finsupp.single i a) = Finsupp.single
    (birthInclusion b ⋯ i) a
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.freeModule_map_single

/--
info: 'TopComb.PersistenceModules.freeModule_map_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.freeModule_map_single

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.FreePresentation.restrict.{u, u_1, u_2} {P : Type u_1} {Q : Type
    u_2} [Preorder P]
  [Preorder Q] {k : Type u} [Field k] {M : P ⥤ ModuleCat k} {ι₁ ι₀ ι₁' ι₀' : Type} (p :
    FreePresentation M ι₁ ι₀)
  (f : Q →o P) {b₁ : ι₁' → Q} {b₀ : ι₀' → Q} (g₁ : ι₁' → ι₁) (g₀ : ι₀' → ι₀) (hg₁ :
    Function.Injective g₁)
  (hg₀ : Function.Injective g₀) (h₁ : ∀ (i : ι₁') (q : Q), b₁ i ≤ q ↔ p.births₁ (g₁ i) ≤ f q)
  (h₀ : ∀ (i : ι₀') (q : Q), b₀ i ≤ q ↔ p.births₀ (g₀ i) ≤ f q)
  (h₁' : ∀ (i : ι₁) (q : Q), p.births₁ i ≤ f q → i ∈ Set.range g₁)
  (h₀' : ∀ (i : ι₀) (q : Q), p.births₀ i ≤ f q → i ∈ Set.range g₀) : FreePresentation (⋯.functor
    ⋙ M) ι₁' ι₀'
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.FreePresentation.restrict

/--
info: 'TopComb.PersistenceModules.FreePresentation.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.restrict

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsFinitelyPresented.of_iso.{u, u_1} {P : Type u_1} [Preorder P]
    {k : Type u} [Field k]
  {M N : P ⥤ ModuleCat k} (h : IsFinitelyPresented M) (e : M ≅ N) : IsFinitelyPresented N
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsFinitelyPresented.of_iso

/--
info: 'TopComb.PersistenceModules.IsFinitelyPresented.of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsFinitelyPresented.of_iso

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₀.{u, u_1} {P : Type u_1}
    [Preorder P] {k : Type u} [Field k]
  {M : P ⥤ ModuleCat k} (h : IsFinitelyPresented M) : ∃ (m : ℕ), Nonempty (FreePresentation M
    (Fin m) (Fin (betti₀ M)))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₀

/--
info: 'TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₀' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₀

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₁.{u, u_1} {P : Type u_1}
    [Preorder P] {k : Type u} [Field k]
  {M : P ⥤ ModuleCat k} (h : IsFinitelyPresented M) : ∃ (n : ℕ), Nonempty (FreePresentation M
    (Fin (betti₁ M)) (Fin n))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₁

/--
info: 'TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₁' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsFinitelyPresented.exists_betti₁

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.FreePresentation.betti₀_le.{u, u_1} {P : Type u_1} [Preorder P]
    {k : Type u} [Field k]
  {M : P ⥤ ModuleCat k} {ι₁ ι₀ : Type} [Finite ι₁] [Finite ι₀] (p : FreePresentation M ι₁ ι₀) :
    betti₀ M ≤ Nat.card ι₀
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.FreePresentation.betti₀_le

/--
info: 'TopComb.PersistenceModules.FreePresentation.betti₀_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.betti₀_le

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.FreePresentation.betti₁_le.{u, u_1} {P : Type u_1} [Preorder P]
    {k : Type u} [Field k]
  {M : P ⥤ ModuleCat k} {ι₁ ι₀ : Type} [Finite ι₁] [Finite ι₀] (p : FreePresentation M ι₁ ι₀) :
    betti₁ M ≤ Nat.card ι₁
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.FreePresentation.betti₁_le

/--
info: 'TopComb.PersistenceModules.FreePresentation.betti₁_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.betti₁_le

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq.{u, u_1} {P : Type u_1}
    [Preorder P] {k : Type u}
  [Field k] {M : P ⥤ ModuleCat k} {m n : ℕ} {p : FreePresentation M (Fin m) (Fin n)} (h :
    p.IsMinimal) : betti₀ M = n
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq

/--
info: 'TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₀_eq

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq.{u, u_1} {P : Type u_1}
    [Preorder P] {k : Type u}
  [Field k] {M : P ⥤ ModuleCat k} {m n : ℕ} {p : FreePresentation M (Fin m) (Fin n)} (h :
    p.IsMinimal) : betti₁ M = m
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq

/--
info: 'TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.FreePresentation.IsMinimal.betti₁_eq

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.betti₀_eq_of_iso.{u, u_1} {P : Type u_1} [Preorder P] {k : Type
    u} [Field k]
  {M N : P ⥤ ModuleCat k} (e : M ≅ N) : betti₀ M = betti₀ N
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.betti₀_eq_of_iso

/--
info: 'TopComb.PersistenceModules.betti₀_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.betti₀_eq_of_iso

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.betti₁_eq_of_iso.{u, u_1} {P : Type u_1} [Preorder P] {k : Type
    u} [Field k]
  {M N : P ⥤ ModuleCat k} (e : M ≅ N) : betti₁ M = betti₁ N
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.betti₁_eq_of_iso

/--
info: 'TopComb.PersistenceModules.betti₁_eq_of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.betti₁_eq_of_iso

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.finrank_le_betti₀.{u, u_1} {P : Type u_1} [Preorder P] {k : Type
    u} [Field k]
  {M : P ⥤ ModuleCat k} (h : IsFinitelyPresented M) (v : P) : Module.finrank k ↑(M.obj v) ≤
    betti₀ M
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.finrank_le_betti₀

/--
info: 'TopComb.PersistenceModules.finrank_le_betti₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.finrank_le_betti₀

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.betti₀_eq_zero_of_subsingleton.{u, u_1} {P : Type u_1} [Preorder
    P] {k : Type u} [Field k]
  {M : P ⥤ ModuleCat k} (h : ∀ (v : P), Subsingleton ↑(M.obj v)) : betti₀ M = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.betti₀_eq_zero_of_subsingleton

/--
info: 'TopComb.PersistenceModules.betti₀_eq_zero_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.betti₀_eq_zero_of_subsingleton

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.InterleavingIndex.le_iff.{u_1} {P : Type u_1} [Preorder P] {s :
    Inflation P}
  {a b : InterleavingIndex s} : a ≤ b ↔ s.toOrderHom a.index ≤ b.index ∨ a.side = b.side ∧
    a.index ≤ b.index
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.InterleavingIndex.le_iff

/--
info: 'TopComb.PersistenceModules.InterleavingIndex.le_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.InterleavingIndex.le_iff

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsInterleaved.refl.{u_1, v_1, u_3} {P : Type u_1} [Preorder P]
    {C : Type u_3}
  [Category.{v_1, u_3} C] (s : Inflation P) (M : P ⥤ C) : IsInterleaved s M M
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsInterleaved.refl

/--
info: 'TopComb.PersistenceModules.IsInterleaved.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved.refl

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsInterleaved.symm.{u_1, v_1, u_3} {P : Type u_1} [Preorder P]
    {C : Type u_3}
  [Category.{v_1, u_3} C] {s : Inflation P} {M N : P ⥤ C} (h : IsInterleaved s M N) :
    IsInterleaved s N M
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsInterleaved.symm

/--
info: 'TopComb.PersistenceModules.IsInterleaved.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved.symm

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsInterleaved.of_iso.{u_1, v_1, u_3} {P : Type u_1} [Preorder P]
    {C : Type u_3}
  [Category.{v_1, u_3} C] {s : Inflation P} {M N M' N' : P ⥤ C} (h : IsInterleaved s M N) (e : M
    ≅ M') (e' : N ≅ N') :
  IsInterleaved s M' N'
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsInterleaved.of_iso

/--
info: 'TopComb.PersistenceModules.IsInterleaved.of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved.of_iso

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsInterleaved.comp.{u_1, v_1, u_3, v_2, u_4} {P : Type u_1}
    [Preorder P] {C : Type u_3}
  {D : Type u_4} [Category.{v_1, u_3} C] [Category.{v_2, u_4} D] {s : Inflation P} {M N : P ⥤ C}
  (h : IsInterleaved s M N) (F : C ⥤ D) : IsInterleaved s (M ⋙ F) (N ⋙ F)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsInterleaved.comp

/--
info: 'TopComb.PersistenceModules.IsInterleaved.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved.comp

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsInterleaved.precomp.{u_1, u_2, v_1, u_3} {P : Type u_1} {Q :
    Type u_2} [Preorder P]
  [Preorder Q] {C : Type u_3} [Category.{v_1, u_3} C] {s : Inflation P} {M N : P ⥤ C} (h :
    IsInterleaved s M N)
  {t : Inflation Q} (f : Q →o P) (hf : ∀ (q : Q), s.toOrderHom (f q) ≤ f (t.toOrderHom q)) :
  IsInterleaved t (⋯.functor ⋙ M) (⋯.functor ⋙ N)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsInterleaved.precomp

/--
info: 'TopComb.PersistenceModules.IsInterleaved.precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved.precomp

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsInterleaved.exists_factorization.{u_1, v_1, u_3} {P : Type
    u_1} [Preorder P] {C : Type u_3}
  [Category.{v_1, u_3} C] {s : Inflation P} {M N : P ⥤ C} (h : IsInterleaved s M N) (p : P) :
  ∃ (f : N.obj p ⟶ M.obj (s.toOrderHom p)) (g : M.obj (s.toOrderHom p) ⟶ N.obj (s.toOrderHom
    (s.toOrderHom p))),
    f ≫ g = N.map (homOfLE ⋯)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsInterleaved.exists_factorization

/--
info: 'TopComb.PersistenceModules.IsInterleaved.exists_factorization' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved.exists_factorization

set_option pp.funBinderTypes true in
/--
info: TopComb.PersistenceModules.IsInterleaved.finrank_range_le.{u, u_1} {P : Type u_1} [Preorder
    P] {s : Inflation P}
  {k : Type u} [Field k] {M N : P ⥤ ModuleCat k} (h : IsInterleaved s M N) (p : P)
  [Module.Finite k ↑(M.obj (s.toOrderHom p))] :
  Module.finrank k ↥(ModuleCat.Hom.hom (N.map (homOfLE ⋯))).range ≤ Module.finrank k ↑(M.obj
    (s.toOrderHom p))
-/
#guard_msgs (whitespace := lax) in
#check TopComb.PersistenceModules.IsInterleaved.finrank_range_le

/--
info: 'TopComb.PersistenceModules.IsInterleaved.finrank_range_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PersistenceModules.IsInterleaved.finrank_range_le

/-! The two inclusions of the index set in the index set of an interleaving. -/

example {P : Type*} [Preorder P] (s : Inflation P) (e : Bool) (p : P) :
    (InterleavingIndex.incl s e).obj p = ⟨p, e⟩ := rfl

/-! The restriction along a monotone map, in the statements on `FreePresentation.restrict`. -/

example {P Q : Type*} [Preorder P] [Preorder Q] {k : Type*} [Field k] (M : P ⥤ ModuleCat k)
    (f : Q →o P) (q : Q) : (f.monotone.functor ⋙ M).obj q = M.obj (f q) := rfl
