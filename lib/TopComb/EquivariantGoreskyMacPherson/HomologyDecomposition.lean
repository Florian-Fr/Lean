module

public import TopComb.EquivariantGoreskyMacPherson.ConeSuspension
public import TopComb.Arrangement.ComplementHomology

/-!
# The decomposition of the homology of the complement of a system of subspaces

Let `W` be a system of subspaces of `V`, indexed by a finite lattice `L` (ordered by inclusion) with
`W ⊤ = V`. For `x ∈ L` let `A.upperOpen x` be the complement of the union of the `W a` with
`x ≤ a < ⊤`; for `x = ⊥` this is the complement `M` of the arrangement. Let `F` be an abelian group.
The submodule `A.localPart F q x` of `H_q(A.upperOpen x; F)` consists of the classes that are mapped
to zero in `H_q(A.upperOpen y; F)` for all `y > x`.

* `TopComb.FlatSystem.exists_equiv_pi_localPart`: `H_q(M; F)` is isomorphic to the product of the
  modules `A.localPart F q x`. The kernel of `H_q(M; F) → H_q(A.upperOpen y; F)` corresponds to the
  families that vanish at all `z ≥ y`.
* `TopComb.FlatSystem.map_localPart`: a linear automorphism `g` with `g (W a) = W (γ a)` maps
  `A.localPart F q x` onto `A.localPart F q (γ x)`.
* `TopComb.FlatSystem.exists_localPart_bot_equiv`: for `W ⊥ = 0` and `d = dim V - q - 2` the module
  `A.localPart F q ⊥` is isomorphic to the reduced cohomology `H̃ᵈ(Δ(⊥, ⊤); F)`, and `g` acts on it
  as the automorphism `γ` of the order complex and the sign of the determinant of `g`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology TopologicalSpace SSet Module TauCeti
open scoped OnePoint

namespace TopComb.FlatSystem

open Cech EquivariantGM AlexanderDuality

section Opens

variable {L V : Type} [Lattice L] [BoundedOrder L] [Finite L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V)

/-- The complement of the union of the subspaces `W a` with `x ≤ a < ⊤`. -/
def upperOpen (x : L) : Opens V :=
  ⟨{v | ∀ a, x ≤ a → a < ⊤ → v ∉ A.space a}, by
    have : {v | ∀ a, x ≤ a → a < ⊤ → v ∉ A.space a} =
        (⋃ a ∈ {a | x ≤ a ∧ a < ⊤}, (A.space a : Set V))ᶜ := by
      ext v
      simp
    rw [this]
    exact (Finite.isClosed_biUnion (toFinite _)
      fun a _ => (A.space a).isClosed_of_finiteDimensional).isOpen_compl⟩

variable {A}

theorem mem_upperOpen {x : L} {v : V} :
    v ∈ A.upperOpen x ↔ ∀ a, x ≤ a → a < ⊤ → v ∉ A.space a := Iff.rfl

variable (A)

theorem upperOpen_mono {x y : L} (h : x ≤ y) : A.upperOpen x ≤ A.upperOpen y :=
  fun _ hv a ha => hv a (h.trans ha)

/-- The complement of `A.upperOpen x` in the one-point compactification. -/
theorem outside_upperOpen (x : L) : outside (A.upperOpen x : Set V) = A.unionPart (belowSet x) := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true infty_mem_outside (A.infty_mem_unionPart _)
  | coe v =>
    rw [coe_mem_outside, A.coe_mem_unionPart]
    change ¬ (∀ a, x ≤ a → a < ⊤ → v ∉ A.space a) ↔ _
    push Not
    constructor
    · rintro ⟨a, h₁, h₂, h₃⟩
      exact ⟨a, mem_belowSet_of_le h₁ h₂, h₃⟩
    · rintro ⟨a, ⟨b, h₁, h₂, h₃⟩, hv⟩
      exact ⟨b, h₁, h₂, A.mono h₃ hv⟩

/-- For the smallest element the space `A.upperOpen ⊥` is the complement of the arrangement. -/
theorem coe_upperOpen_bot : (A.upperOpen ⊥ : Set V) = A.complement := by
  ext v
  rw [A.mem_complement]
  exact ⟨fun h a ha => h a bot_le ha, fun h a _ ha => h a ha⟩

variable (F : ModuleCat.{0} ℤ) (q : ℕ)

/-- The homomorphism `H_q(A.upperOpen x; F) → H_q(A.upperOpen y; F)` of the inclusion, `x ≤ y`. -/
def restrictHomology {x y : L} (h : x ≤ y) :
    singularHomology F q (TopCat.of (A.upperOpen x)) →ₗ[ℤ]
      singularHomology F q (TopCat.of (A.upperOpen y)) :=
  (singularHomologyMap F q (TopCat.ofHom (openIncl (A.upperOpen_mono h)))).hom

/-- **The part of the homology at `x`**: the classes in `H_q(A.upperOpen x; F)` that are mapped to
zero in `H_q(A.upperOpen y; F)` for all `y > x`. -/
def localPart (x : L) : Submodule ℤ (singularHomology F q (TopCat.of (A.upperOpen x))) :=
  ⨅ y : Ioi x, LinearMap.ker (A.restrictHomology F q y.2.le)

variable {F q}

theorem mem_localPart {x : L} {c : singularHomology F q (TopCat.of (A.upperOpen x))} :
    c ∈ A.localPart F q x ↔ ∀ y, ∀ h : x < y, A.restrictHomology F q h.le c = 0 := by
  simp only [localPart, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, mem_Ioi]

/-! ### Linear automorphisms -/

section Linear

variable {γ : L ≃o L} {g : V ≃L[ℝ] V}

variable {A} in
theorem mem_upperOpen_iff (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a)) {x y : L}
    (h : γ x = y) (v : V) : v ∈ A.upperOpen x ↔ g v ∈ A.upperOpen y := by
  subst h
  refine Iff.trans ?_ (γ.surjective.forall (p := fun a => γ x ≤ a → a < ⊤ →
    g v ∉ A.space a)).symm
  refine forall_congr' fun a => ?_
  rw [γ.le_iff_le, ← hg, ← γ.map_top, γ.lt_iff_lt, γ.map_top]

variable (F q) in
/-- The homomorphism `g_* : H_q(A.upperOpen x; F) → H_q(A.upperOpen (γ x); F)`. -/
def linearHomology (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a)) {x y : L} (h : γ x = y) :
    singularHomology F q (TopCat.of (A.upperOpen x)) →ₗ[ℤ]
      singularHomology F q (TopCat.of (A.upperOpen y)) :=
  (singularHomologyMap F q (TopCat.ofHom (restrictLinear g (mem_upperOpen_iff hg h)))).hom

theorem singularHomologyMap_comp_apply {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : singularHomology F q X) :
    singularHomologyMap F q g (singularHomologyMap F q f c) = singularHomologyMap F q (f ≫ g) c :=
  (ConcreteCategory.congr_hom
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj F).map_comp f g) c).symm

variable (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a))

theorem restrictHomology_linearHomology {x y x' y' : L} (h : γ x = x') (h' : γ y = y') (hxy : x ≤ y)
    (hxy' : x' ≤ y') (c : singularHomology F q (TopCat.of (A.upperOpen x))) :
    A.restrictHomology F q hxy' (A.linearHomology F q hg h c) =
      A.linearHomology F q hg h' (A.restrictHomology F q hxy c) :=
  (singularHomologyMap_comp_apply _ _ c).trans (singularHomologyMap_comp_apply
    (TopCat.ofHom (openIncl (A.upperOpen_mono hxy)))
    (TopCat.ofHom (restrictLinear g (mem_upperOpen_iff hg h'))) c).symm

theorem bijective_linearHomology {x y : L} (h : γ x = y) :
    Function.Bijective (A.linearHomology F q hg h) := by
  have h₁ := mem_upperOpen_iff hg h
  have h₂ : ∀ v, v ∈ A.upperOpen y ↔ g.symm v ∈ A.upperOpen x := fun v => by
    rw [h₁, g.apply_symm_apply]
  refine Function.bijective_iff_has_inverse.2
    ⟨singularHomologyMap F q (TopCat.ofHom (restrictLinear g.symm h₂)), fun c => ?_, fun c => ?_⟩
  · refine (singularHomologyMap_comp_apply _ _ c).trans ?_
    have h₃ : TopCat.ofHom (restrictLinear g h₁) ≫ TopCat.ofHom (restrictLinear g.symm h₂) =
        𝟙 (TopCat.of (A.upperOpen x)) :=
      ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (g.symm_apply_apply v.1)
    rw [h₃]
    exact ConcreteCategory.congr_hom
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj F).map_id _) c
  · refine (singularHomologyMap_comp_apply _ _ c).trans ?_
    have h₃ : TopCat.ofHom (restrictLinear g.symm h₂) ≫ TopCat.ofHom (restrictLinear g h₁) =
        𝟙 (TopCat.of (A.upperOpen y)) :=
      ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (g.apply_symm_apply v.1)
    rw [h₃]
    exact ConcreteCategory.congr_hom
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj F).map_id _) c

/-- **Linear automorphisms permute the parts of the homology**: for `g (W a) = W (γ a)` the
homomorphism `g_*` maps the part at `x` onto the part at `γ x`. -/
theorem map_localPart {x y : L} (h : γ x = y) :
    (A.localPart F q x).map (A.linearHomology F q hg h) = A.localPart F q y := by
  subst h
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨c, hc, rfl⟩
    refine A.mem_localPart.2 fun y hy => ?_
    have hy' : x < γ.symm y := by rwa [γ.lt_symm_apply]
    rw [A.restrictHomology_linearHomology hg rfl (γ.apply_symm_apply y) hy'.le,
      A.mem_localPart.1 hc _ hy', map_zero]
  · obtain ⟨c, rfl⟩ := (A.bijective_linearHomology hg rfl).2 c
    refine ⟨c, A.mem_localPart.2 fun y hy => ?_, rfl⟩
    refine (injective_iff_map_eq_zero _).1 (A.bijective_linearHomology hg (rfl : γ y = _)).1 _ ?_
    rw [← A.restrictHomology_linearHomology hg rfl rfl hy.le (γ.monotone hy.le)]
    exact A.mem_localPart.1 hc _ (γ.lt_iff_lt.2 hy)

end Linear

end Opens

section Duality

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) {n : ℕ}
  (o : HomologicalOrientation V V n) (hn : finrank ℝ V = n) (F : ModuleCat.{0} ℤ) {p q : ℕ}
  (h : p + q = n)

omit [Fintype L] in
theorem mapsTo_outside_upperOpen [Finite L] (x : L) : MapsTo (ContinuousMap.id (OnePoint V))
    (outside (A.upperOpen x : Set V)) (A.unionPart (belowSet x)) :=
  (A.outside_upperOpen x).le

/-- The duality isomorphism `Ȟᵖ(V⁺, U_x⁺; F) ≅ H_q(A.upperOpen x; F)`, `p + q = dim V`. -/
def flatDuality (x : L) : A.PairClasses F p (belowSet x) →ₗ[ℤ]
    singularHomology F q (TopCat.of (A.upperOpen x)) :=
  (openDuality o hn F p q h (A.upperOpen x)).hom ∘ₗ
    pairPull F p (ContinuousMap.id _) (A.mapsTo_outside_upperOpen x)

theorem bijective_flatDuality (x : L) : Function.Bijective (A.flatDuality o hn F h x) :=
  (bijective_openDuality o hn F p q h (A.upperOpen x)).comp
    (bijective_pairPull_homeomorph (Homeomorph.refl _) (A.mapsTo_outside_upperOpen x)
      (A.outside_upperOpen x).ge)

variable {F}

theorem flatDuality_flatRestrict {x y : L} (hxy : x ≤ y) (w : A.PairClasses F p (belowSet x)) :
    A.flatDuality o hn F h y (A.flatRestrict F p (belowSet_anti hxy) w) =
      A.restrictHomology F q hxy (A.flatDuality o hn F h x w) := by
  have h₁ : MapsTo (ContinuousMap.id (OnePoint V)) (outside (A.upperOpen y : Set V))
      (A.unionPart (belowSet x)) :=
    (A.outside_upperOpen y).le.trans (A.unionPart_mono (belowSet_anti hxy))
  refine Eq.trans ?_ (openDuality_restrict o hn F h (A.upperOpen_mono hxy) _)
  refine congrArg (openDuality o hn F p q h (A.upperOpen y)) ?_
  exact (pairPull_pairPull (k := ContinuousMap.id _) (fun _ => rfl) _ _ h₁ w).trans
    (pairPull_pairPull (k := ContinuousMap.id _) (fun _ => rfl) _ _ h₁ w).symm

theorem flatDuality_mem_localPart {x : L} (w : A.PairClasses F p (belowSet x)) :
    A.flatDuality o hn F h x w ∈ A.localPart F q x ↔ w ∈ A.flatKernel F p x := by
  rw [mem_localPart, mem_flatKernel]
  refine forall₂_congr fun y hy => ?_
  rw [← flatDuality_flatRestrict]
  exact map_eq_zero_iff _ (A.bijective_flatDuality o hn F h y).1

/-- **Duality and linear automorphisms**, for the spaces `A.upperOpen x`. -/
theorem flatDuality_linear {γ : L ≃o L} {g : V ≃L[ℝ] V}
    (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a)) {x y : L} (hxy : γ x = y)
    (w : A.PairClasses F p (belowSet y)) :
    A.flatDuality o hn F h y w = (SignType.sign (g : V →L[ℝ] V).det : ℤ) •
      A.linearHomology F q hg hxy (A.flatDuality o hn F h x
        (pairPull F p (onePointLinear g) (mapsTo_onePointLinear_belowSet hg hxy) w)) := by
  refine (openDuality_linear o hn F h g (mem_upperOpen_iff hg hxy) _).trans ?_
  refine congrArg (fun z => (SignType.sign (g : V →L[ℝ] V).det : ℤ) •
    A.linearHomology F q hg hxy (openDuality o hn F p q h (A.upperOpen x) z)) ?_
  have h₁ : MapsTo (onePointLinear g) (outside (A.upperOpen x : Set V))
      (A.unionPart (belowSet y)) := fun z hz =>
    mapsTo_onePointLinear_belowSet hg hxy (A.mapsTo_outside_upperOpen x hz)
  exact (pairPull_pairPull (k := onePointLinear g) (fun _ => rfl) _ _ h₁ w).trans
    (pairPull_pairPull (k := onePointLinear g) (fun _ => rfl) _ _ h₁ w).symm

end Duality

section Main

/-- A `ℤ`-linear equivalence, for any `ℤ`-module structures, as an additive equivalence. -/
def intLinearEquivToAddEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] {m : Module ℤ M}
    {n : Module ℤ N} (e : M ≃ₗ[ℤ] N) : M ≃+ N := e.toAddEquiv

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) (F : ModuleCat.{0} ℤ) (q : ℕ)

omit [Fintype L] in
/-- The homology vanishes above the dimension. -/
theorem subsingleton_homology_upperOpen [Finite L] (hq : finrank ℝ V < q) (x : L) :
    Subsingleton (singularHomology F q (TopCat.of (A.upperOpen x))) :=
  ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomology_of_lt (M := A.upperOpen x) (E := V) F rfl hq)

/-- **The decomposition of the homology of the complement**: for a system of subspaces indexed by a
finite lattice, `H_q(M; F)` is isomorphic to the product over `x` of the modules
`A.localPart F q x`. A class is mapped to zero in `H_q(A.upperOpen y; F)` if and only if its
coordinates at all `z ≥ y` vanish. The coordinate at `x` of a class that is mapped to zero in
`H_q(A.upperOpen y; F)` for all `y > x` is its image in `H_q(A.upperOpen x; F)`. -/
theorem exists_equiv_pi_localPart (htop : A.space ⊤ = ⊤) :
    ∃ e : singularHomology F q (TopCat.of (A.upperOpen ⊥)) ≃+ ∀ x, A.localPart F q x,
      (∀ c y, A.restrictHomology F q (bot_le (a := y)) c = 0 ↔ ∀ z, y ≤ z → e c z = 0) ∧
      ∀ c x, (∀ y, x < y → A.restrictHomology F q (bot_le (a := y)) c = 0) →
        (e c x : singularHomology F q (TopCat.of (A.upperOpen x))) =
          A.restrictHomology F q bot_le c := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  rcases le_or_gt q (finrank ℝ V) with hq | hq
  · have h : finrank ℝ V - q + q = finrank ℝ V := Nat.sub_add_cancel hq
    obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) (E := V)
      (d := finrank ℝ V) rfl
    let p := finrank ℝ V - q
    obtain ⟨e, he₁, he₂⟩ := A.exists_equiv_pi_flatKernel F p htop
    have hbot : belowSet (⊥ : L) ⊆ Iio ⊤ := belowSet_subset_Iio _
    have hbot' : Iio (⊤ : L) ⊆ belowSet ⊥ := fun a ha => mem_belowSet_of_le bot_le ha
    let D := fun x => LinearEquiv.ofBijective _ (A.bijective_flatDuality o rfl F h x)
    let r : A.PairClasses F p (Iio ⊤) ≃ₗ[ℤ] A.PairClasses F p (belowSet ⊥) :=
      LinearEquiv.ofBijective (A.flatRestrict F p hbot)
        (bijective_pairPull_homeomorph (Homeomorph.refl _) (A.unionPart_mono hbot)
          (A.unionPart_mono hbot'))
    have hK : ∀ x (w : A.flatKernel F p x), D x w ∈ A.localPart F q x := fun x w =>
      (A.flatDuality_mem_localPart o rfl h w.1).2 w.2
    let K : ∀ x, A.flatKernel F p x →+ A.localPart F q x := fun x =>
      { toFun := fun w => ⟨D x w, hK x w⟩
        map_zero' := Subtype.ext (map_zero (D x))
        map_add' := fun w w' => Subtype.ext (map_add (D x) w.1 w'.1) }
    have hKb : ∀ x, Function.Bijective (K x) := fun x => by
      refine ⟨fun w w' hw => Subtype.ext ((D x).injective ?_), fun c => ?_⟩
      · exact (Subtype.ext_iff.1 hw :)
      obtain ⟨w, hw⟩ := (D x).surjective c.1
      exact ⟨⟨w, (A.flatDuality_mem_localPart o rfl h w).1 (by
        have h₁ : A.flatDuality o rfl F h x w = c.1 := hw
        rw [h₁]
        exact c.2)⟩, Subtype.ext hw⟩
    let E := (r ≪≫ₗ D ⊥).symm.toAddEquiv.trans ((intLinearEquivToAddEquiv e).trans
      (AddEquiv.piCongrRight fun x => AddEquiv.ofBijective (K x) (hKb x)))
    have hE : ∀ w x, (E (D ⊥ (r w)) x : singularHomology F q (TopCat.of (A.upperOpen x))) =
        D x (e w x) := fun w x => by
      have h₁ : (r ≪≫ₗ D ⊥).symm (D ⊥ (r w)) = w := (r ≪≫ₗ D ⊥).symm_apply_apply w
      change D x (e ((r ≪≫ₗ D ⊥).symm (D ⊥ (r w))) x) = _
      rw [h₁]
    have hR : ∀ w y, A.restrictHomology F q (bot_le (a := y)) (D ⊥ (r w)) =
        D y (A.flatRestrict F p (belowSet_subset_Iio y) w) := fun w y => by
      refine (A.flatDuality_flatRestrict o rfl h (bot_le (a := y)) (r w)).symm.trans ?_
      exact congrArg (D y) (A.flatRestrict_flatRestrict hbot (belowSet_anti bot_le) w)
    have hz : ∀ w x, E (D ⊥ (r w)) x = 0 ↔ e w x = 0 := fun w x => by
      rw [← Submodule.coe_eq_zero, hE, LinearEquiv.map_eq_zero_iff, Submodule.coe_eq_zero]
    refine ⟨E, fun c y => ?_, fun c x hc => ?_⟩
    · obtain ⟨w, rfl⟩ := (r ≪≫ₗ D ⊥).surjective c
      refine Iff.trans ?_ ((he₁ w y).trans (forall₂_congr fun z _ => (hz w z).symm))
      change A.restrictHomology F q (bot_le (a := y)) (D ⊥ (r w)) = 0 ↔ _
      rw [hR, LinearEquiv.map_eq_zero_iff]
    · obtain ⟨w, rfl⟩ := (r ≪≫ₗ D ⊥).surjective c
      refine (hE w x).trans (Eq.trans ?_ (hR w x).symm)
      refine congrArg (D x) (he₂ w x fun y hy => ?_)
      have h₁ := hc y hy
      change A.restrictHomology F q (bot_le (a := y)) (D ⊥ (r w)) = 0 at h₁
      rwa [hR, LinearEquiv.map_eq_zero_iff] at h₁
  · have h := A.subsingleton_homology_upperOpen F q hq
    exact ⟨⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => funext fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => funext fun _ => Subsingleton.elim _ _⟩, fun _ _ => ⟨fun _ _ _ =>
        Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _⟩

/-- **The part at the smallest flat**: let `W ⊥ = 0`, `W ⊤ = V`, `⊥ ≠ ⊤` and `d = dim V - q - 2`.
There is an isomorphism of the part of `H_q(M; F)` at `⊥` with the reduced cohomology
`H̃ᵈ(Δ(⊥, ⊤); F)` of the order complex of the proper part of `L`. For every linear automorphism `g`
of `V` and every automorphism `γ` of `L` with `g (W a) = W (γ a)`, the action of `g` on the part at
`⊥` corresponds to the action of `γ` on the order complex, multiplied by the sign of `det g`. -/
theorem exists_localPart_bot_equiv (F : Type) [AddCommGroup F] (htop : A.space ⊤ = ⊤)
    (hbot : A.space ⊥ = ⊥) (hL : (⊥ : L) < ⊤) (d : ℤ) (hd : d + 2 + q = finrank ℝ V) :
    ∃ e : A.localPart (ModuleCat.of ℤ F) q ⊥ ≃+
        augCellCohomology ℤ F (nerve (Ioo (⊥ : L) ⊤)) d,
      ∀ (γ : L ≃o L) (g : V ≃L[ℝ] V) (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a))
        (c c' : A.localPart (ModuleCat.of ℤ F) q ⊥),
        A.linearHomology (ModuleCat.of ℤ F) q hg γ.map_bot c.1 = c'.1 →
          orderReducedMap ℤ F (properMap γ) d (e c') =
            (SignType.sign (g : V →L[ℝ] V).det : ℤ) • e c := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  rcases lt_or_ge (finrank ℝ V) q with hq | hq
  · have h₁ := A.subsingleton_homology_upperOpen (ModuleCat.of ℤ F) q hq ⊥
    have h₂ := subsingleton_augCellCohomology_of_lt ℤ F (nerve (Ioo (⊥ : L) ⊤)) (d := d) (by lia)
    exact ⟨⟨⟨0, 0, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩,
        fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, d + 2 = p := ⟨finrank ℝ V - q, by lia⟩
  have h : p + q = finrank ℝ V := by lia
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) (E := V)
    (d := finrank ℝ V) rfl
  obtain ⟨E, hE⟩ := exists_coneReducedEquiv (L := L) ℤ F hL p d hp
  let F' := ModuleCat.of ℤ F
  let D := LinearEquiv.ofBijective _ (A.bijective_flatDuality o rfl F' h ⊥)
  have hK : ∀ w : A.flatKernel F' p ⊥, D w ∈ A.localPart F' q ⊥ := fun w =>
    (A.flatDuality_mem_localPart o rfl h w.1).2 w.2
  let K : A.flatKernel F' p ⊥ →+ A.localPart F' q ⊥ :=
    { toFun := fun w => ⟨D w, hK w⟩
      map_zero' := Subtype.ext (map_zero D)
      map_add' := fun w w' => Subtype.ext (map_add D w.1 w'.1) }
  have hKb : Function.Bijective K := by
    refine ⟨fun w w' hw => Subtype.ext (D.injective ?_), fun c => ?_⟩
    · exact (Subtype.ext_iff.1 hw :)
    obtain ⟨w, hw⟩ := D.surjective c.1
    exact ⟨⟨w, (A.flatDuality_mem_localPart o rfl h w).1 (by
      have h₁ : A.flatDuality o rfl F' h ⊥ w = c.1 := hw
      rw [h₁]
      exact c.2)⟩, Subtype.ext hw⟩
  let C := LinearEquiv.ofBijective _ (A.bijective_conePull_flatKernel F' p hbot htop)
  let e₀ := (AddEquiv.ofBijective K hKb).symm.trans
    ((intLinearEquivToAddEquiv C).trans E.toAddEquiv)
  have he : ∀ w, e₀ (K w) = E (A.conePull F' p w) := fun w => by
    change E (C ((AddEquiv.ofBijective K hKb).symm (K w))) = _
    have h₁ : (AddEquiv.ofBijective K hKb).symm (K w) = w :=
      (AddEquiv.ofBijective K hKb).symm_apply_apply w
    rw [h₁]
    rfl
  refine ⟨e₀, fun γ g hg c c' hc => ?_⟩
  change orderReducedMap ℤ F (properMap γ) d (e₀ c') = _ • e₀ c
  obtain ⟨w, rfl⟩ := hKb.2 c'
  -- the pullback of the class of `c'`
  have hgw : MapsTo (onePointLinear g) (A.unionPart (belowSet ⊥)) (A.unionPart (belowSet ⊥)) :=
    mapsTo_onePointLinear_belowSet hg γ.map_bot
  let s : ℤ := SignType.sign (g : V →L[ℝ] V).det
  have hs : s * s = 1 := by
    have h₁ : (g : V →L[ℝ] V).det ≠ 0 := g.toLinearEquiv.isUnit_det'.ne_zero
    rcases lt_or_gt_of_ne h₁ with h₁ | h₁
    · simp [s, sign_neg h₁]
    · simp [s, sign_pos h₁]
  have h₁ : D (w : A.PairClasses F' p (belowSet ⊥)) = s • A.linearHomology F' q hg γ.map_bot
      (D (pairPull F' p (onePointLinear g) hgw w)) :=
    A.flatDuality_linear o rfl h hg γ.map_bot w.1
  have h₂ : (c : singularHomology F' q (TopCat.of (A.upperOpen ⊥))) =
      s • D (pairPull F' p (onePointLinear g) hgw w) := by
    refine (A.bijective_linearHomology hg γ.map_bot).1 ?_
    rw [map_zsmul, hc]
    exact h₁
  have h₃ : s • (c : singularHomology F' q (TopCat.of (A.upperOpen ⊥))) =
      D (pairPull F' p (onePointLinear g) hgw w) := by
    rw [h₂, smul_smul, hs, one_smul]
  have h₄ : pairPull F' p (onePointLinear g) hgw w ∈ A.flatKernel F' p ⊥ := by
    refine (A.flatDuality_mem_localPart o rfl h _).1 ?_
    change D _ ∈ _
    rw [← h₃]
    exact zsmul_mem c.2 s
  have h₅ : s • c = K ⟨_, h₄⟩ := Subtype.ext h₃
  rw [← map_zsmul, h₅, he, he]
  refine Eq.trans ?_ (congrArg E (A.conePull_linear hg w.2).symm)
  exact (hE γ _).symm

end Main

end TopComb.FlatSystem
