module

public import TopComb.Connectivity.ProductHomology
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# Integral singular homology and Mayer–Vietoris sequences by elements

* `TopComb.IntegralHomology q X`: the group `H_q(X; ℤ)`, and `TopComb.IntegralHomology.push q f` the
  homomorphism `f_*` induced by a map `f`, with the calculus of induced maps.
* `TopComb.IntegralHomology.push_prod_add`: a map out of a product of highly connected spaces.
* `TopComb.IntegralHomology.nonempty_addEquiv_zero`, `TopComb.IntegralHomology.bijective_push_zero`:
  `H₀(X) = ℤ` for path connected `X`, and maps of path connected spaces are isomorphisms on `H₀`.
* `TopComb.IntegralHomology.push_eq_push_iff_of_cover`,
  `TopComb.IntegralHomology.exists_connecting_of_cover`: the Mayer–Vietoris sequence of an open
  cover.
* `TopComb.IntegralHomology.exists_connecting`, `TopComb.IntegralHomology.push_eq_push_iff`: the
  same sequence for spaces `S₁`, `S₂`, `T` homotopy equivalent to the two open sets and to their
  intersection.

Reference: A. Hatcher, *Algebraic Topology*, Section 2.2.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory MonoidalCategory TopologicalSpace Module TauCeti

namespace TopComb

/-- **Integral singular homology** `H_q(X; ℤ)`. -/
def IntegralHomology (q : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology q

instance (q : ℕ) (X : Type) [TopologicalSpace X] : AddCommGroup (IntegralHomology q X) :=
  inferInstanceAs (AddCommGroup (((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology q))

namespace IntegralHomology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map `f_* : H_q(X; ℤ) → H_q(Y; ℤ)` induced by a map `f : X → Y`. -/
def push (q : ℕ) (f : C(X, Y)) : IntegralHomology q X →+ IntegralHomology q Y :=
  (ContinuousMap.singularHomologyMap ℤ q f).toAddMonoidHom

theorem push_comp (q : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (z : IntegralHomology q X) :
    push q (g.comp f) z = push q g (push q f z) :=
  ContinuousMap.singularHomologyMap_comp g f z

theorem push_id (q : ℕ) (z : IntegralHomology q X) : push q (.id X) z = z :=
  ContinuousMap.singularHomologyMap_id z

/-- A constant map induces zero in positive degrees. -/
theorem push_const {q : ℕ} (hq : q ≠ 0) (y : Y) (z : IntegralHomology q X) :
    push q (.const X y) z = 0 :=
  congrArg (fun φ => φ.hom z) (singH_map_const_eq_zero X y hq)

/-- A map which acts as the integer `c` on reduced homology in a positive degree acts as `c` on
homology. -/
theorem push_eq_smul_of_reduced {k : ℕ} {f : C(X, X)} {c : ℤ}
    (h : (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (k + 1)).map
      (TopCat.ofHom f) = c • 𝟙 _) (z : IntegralHomology (k + 1) X) :
    push (k + 1) f z = c • z := by
  let e := (TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).app (TopCat.of X)
  have hn := (TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).hom.naturality
    (TopCat.ofHom f)
  have key : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f) = c • 𝟙 _ := by
    rw [← cancel_epi e.hom]
    refine hn.symm.trans ?_
    rw [h, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
    rfl
  exact congrArg (fun φ => φ.hom z) key

/-- **Maps out of a product of highly connected spaces.** For `X`, `Y` of connectivity at least
`a - 1` and `b - 1` and `1 ≤ q ≤ a + b - 1`, the map induced on `H_q(X × Y)` by `f : X × Y → Z` is
the sum of the maps induced by `f(·, y₀)` and `f(x₀, ·)`, composed with the projections. -/
theorem push_prod_add {a b k : ℕ} (hX : IsConnBelow a X) (hY : IsConnBelow b Y) (x₀ : X) (y₀ : Y)
    (hk : k + 2 ≤ a + b) (f : C(X × Y, Z)) (z : IntegralHomology (k + 1) (X × Y)) :
    push (k + 1) f z =
      push (k + 1) (f.comp (.prodMk (.id X) (.const X y₀))) (push (k + 1) ContinuousMap.fst z) +
      push (k + 1) (f.comp (.prodMk (.const Y x₀) (.id Y))) (push (k + 1) ContinuousMap.snd z) := by
  have h := congrArg (fun φ => φ.hom z) (singularHomology_map_prod_add hX hY x₀ y₀ hk)
  have h' : push (k + 1) (.prodMk ContinuousMap.fst (.const (X × Y) y₀)) z +
      push (k + 1) (.prodMk (.const (X × Y) x₀) ContinuousMap.snd) z = z := h
  rw [← push_comp, ← push_comp]
  conv_lhs => rw [← h', map_add, ← push_comp, ← push_comp]
  rfl

/-- A homotopy equivalence induces isomorphisms in homology. -/
def equivOfHomotopyEquiv (q : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    IntegralHomology q X ≃+ IntegralHomology q Y :=
  AddEquiv.ofBijective (push q e.toFun) (e.bijective_singularHomologyMap ℤ q)

@[simp] theorem equivOfHomotopyEquiv_apply (q : ℕ) (e : ContinuousMap.HomotopyEquiv X Y)
    (z : IntegralHomology q X) : equivOfHomotopyEquiv q e z = push q e.toFun z :=
  rfl

/-- Homotopic maps induce the same map in homology. -/
theorem push_congr_of_homotopic (q : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    push q f = push q g :=
  congrArg LinearMap.toAddMonoidHom (ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ q h)

/-- `H₀(X; ℤ) = ℤ` for a path connected space, with the class of a point `x₀` as a generator. -/
theorem exists_addEquiv_zero [PathConnectedSpace X] (x₀ : X) :
    ∃ e : ℤ ≃+ IntegralHomology 0 X, e 1 =
      (singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of X) x₀).hom (1 : ℤ) := by
  let R := ModuleCat.of ℤ ℤ
  have h : IsIso (singularHomology₀Section R (X := TopCat.of X) x₀) :=
    ⟨(TopCat.of X).singularHomology₀ε R,
      singularHomology₀Section_singularHomology₀ε R (X := TopCat.of X) x₀,
      singularHomology₀ε_singularHomology₀Section R (X := TopCat.of X) x₀⟩
  exact ⟨(asIso (singularHomology₀Section R (X := TopCat.of X) x₀)).toLinearEquiv.toAddEquiv, rfl⟩

/-- **`H₀(X; ℤ) = ℤ`** for a path connected space `X`. -/
theorem nonempty_addEquiv_zero (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Nonempty (IntegralHomology 0 X ≃+ ℤ) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  exact ⟨(exists_addEquiv_zero x₀).choose.symm⟩

/-- A map between path connected spaces is an isomorphism on `H₀`. -/
theorem bijective_push_zero [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) :
    Function.Bijective (push 0 f) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨eX, hX⟩ := exists_addEquiv_zero x₀
  obtain ⟨eY, hY⟩ := exists_addEquiv_zero (f x₀)
  have h : (push 0 f).comp (eX : ℤ →+ IntegralHomology 0 X) = eY := by
    refine AddMonoidHom.ext_int ?_
    have hn := singularHomology₀Section_naturality (ModuleCat.of ℤ ℤ)
      (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom f) x₀
    refine (congrArg (push 0 f) hX).trans (Eq.trans ?_ hY.symm)
    exact congrArg (fun φ => φ.hom (1 : ℤ)) hn
  have h' : ⇑(push 0 f) = eY ∘ eX.symm := funext fun z => by
    have := DFunLike.congr_fun h (eX.symm z)
    simpa using this
  rw [h']
  exact eY.bijective.comp eX.symm.bijective

/-- A finitely generated free homology group of rank one is `ℤ`. -/
theorem nonempty_addEquiv_int_of_finrank {M : ModuleCat.{0} ℤ} [Module.Free ℤ M]
    [Module.Finite ℤ M] (h : finrank ℤ M = 1) : Nonempty (M ≃+ ℤ) :=
  ⟨((LinearEquiv.ofFinrankEq M ℤ (by rw [h, finrank_self]))).toAddEquiv⟩

/-! ### The Mayer–Vietoris sequence -/

section Algebra

open Limits

variable {A B C D : ModuleCat.{0} ℤ}

/-- An element of `B ⊞ C` is the sum of its components. -/
theorem biprod_total_apply (w : (B ⊞ C : ModuleCat.{0} ℤ)) :
    (biprod.inl : B ⟶ B ⊞ C).hom ((biprod.fst : B ⊞ C ⟶ B).hom w) +
      (biprod.inr : C ⟶ B ⊞ C).hom ((biprod.snd : B ⊞ C ⟶ C).hom w) = w :=
  congrArg (fun φ : (B ⊞ C) ⟶ (B ⊞ C) => φ.hom w) (biprod.total (X := B) (Y := C))

theorem toBiprod_apply_eq_zero_iff {f : A ⟶ B} {g : A ⟶ C} {φ : A ⟶ B ⊞ C}
    (hf : φ ≫ biprod.fst = f) (hg : φ ≫ biprod.snd = -g) (a : A) :
    φ.hom a = 0 ↔ f.hom a = 0 ∧ g.hom a = 0 := by
  have h₁ : (biprod.fst : B ⊞ C ⟶ B).hom (φ.hom a) = f.hom a :=
    congrArg (fun χ : A ⟶ B => χ.hom a) hf
  have h₂ : (biprod.snd : B ⊞ C ⟶ C).hom (φ.hom a) = -g.hom a :=
    congrArg (fun χ : A ⟶ C => χ.hom a) hg
  constructor
  · intro ha
    rw [ha, map_zero] at h₁ h₂
    exact ⟨h₁.symm, neg_eq_zero.1 h₂.symm⟩
  · rintro ⟨hf, hg⟩
    rw [← biprod_total_apply (φ.hom a), h₁, h₂, hf, hg, neg_zero, map_zero, map_zero, add_zero]

theorem fromBiprod_apply {h : B ⟶ D} {k : C ⟶ D} {ψ : B ⊞ C ⟶ D}
    (hh : biprod.inl ≫ ψ = h) (hk : biprod.inr ≫ ψ = k) (w : (B ⊞ C : ModuleCat.{0} ℤ)) :
    ψ.hom w = h.hom ((biprod.fst : B ⊞ C ⟶ B).hom w) +
      k.hom ((biprod.snd : B ⊞ C ⟶ C).hom w) := by
  conv_lhs => rw [← biprod_total_apply w, map_add]
  rw [← hh, ← hk]
  rfl

/-- The element of `B ⊞ C` with the components `x` and `y`. -/
theorem exists_biprod_mk (x : B) (y : C) : ∃ w : (B ⊞ C : ModuleCat.{0} ℤ),
    (biprod.fst : B ⊞ C ⟶ B).hom w = x ∧ (biprod.snd : B ⊞ C ⟶ C).hom w = y := by
  refine ⟨(biprod.inl : B ⟶ B ⊞ C).hom x + (biprod.inr : C ⟶ B ⊞ C).hom y, ?_, ?_⟩
  · rw [map_add]
    exact (congrArg₂ (· + ·) (congrArg (fun φ => φ.hom x) (biprod.inl_fst (X := B) (Y := C)))
      (congrArg (fun φ => φ.hom y) (biprod.inr_fst (X := B) (Y := C)))).trans (add_zero x)
  · rw [map_add]
    exact (congrArg₂ (· + ·) (congrArg (fun φ => φ.hom x) (biprod.inl_snd (X := B) (Y := C)))
      (congrArg (fun φ => φ.hom y) (biprod.inr_snd (X := B) (Y := C)))).trans (zero_add y)

end Algebra

section Cover

variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)

include hU hV hUV

/-- **Exactness of the Mayer–Vietoris sequence at `H_q(U) ⊕ H_q(V)`**: classes of `U` and `V` have
the same image in `X = U ∪ V` if and only if they come from one class of `U ∩ V`. -/
theorem push_eq_push_iff_of_cover (q : ℕ) (x : IntegralHomology q U) (y : IntegralHomology q V) :
    push q (.subtypeVal U) x = push q (.subtypeVal V) y ↔
      ∃ a : IntegralHomology q (U ∩ V : Set X), push q (.inclusion inter_subset_left) a = x ∧
        push q (.inclusion inter_subset_right) a = y := by
  constructor
  · intro h
    have hex := (ShortComplex.moduleCat_exact_iff _).1
      (TopCat.mayerVietoris_exact₂ (ModuleCat.of ℤ ℤ) (X := TopCat.of X) hU hV hUV q)
    obtain ⟨w, hw₁, hw₂⟩ := exists_biprod_mk
      (B := (TopCat.toSSet.obj (TopCat.of U)).homology (ModuleCat.of ℤ ℤ) q)
      (C := (TopCat.toSSet.obj (TopCat.of V)).homology (ModuleCat.of ℤ ℤ) q) x (-y)
    obtain ⟨a, ha⟩ := hex w (by
      refine (fromBiprod_apply (SSet.inl_mayerVietorisFromBiprod _ _ _ q)
        (SSet.inr_mayerVietorisFromBiprod _ _ _ q) w).trans ?_
      rw [hw₁, hw₂]
      change push q (.subtypeVal U) x + push q (.subtypeVal V) (-y) = 0
      rw [map_neg, h, add_neg_cancel])
    refine ⟨a, ?_, ?_⟩
    · refine Eq.trans ?_ hw₁
      rw [← ha]
      exact (ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_fst _ _ _ q) a).symm
    · refine neg_injective (Eq.trans ?_ hw₂)
      rw [← ha]
      exact (ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_snd _ _ _ q) a).symm
  · rintro ⟨a, rfl, rfl⟩
    rw [← push_comp, ← push_comp]
    rfl

/-- **The connecting homomorphism of the Mayer–Vietoris sequence** `H_{q+1}(X) → H_q(U ∩ V)` of an
open cover `X = U ∪ V`: its image consists of the classes which vanish in `U` and in `V`, its
kernel of the sums of classes of `U` and `V`. -/
theorem exists_connecting_of_cover (q : ℕ) :
    ∃ δ : IntegralHomology (q + 1) X →+ IntegralHomology q (U ∩ V : Set X),
      (∀ a, (∃ z, δ z = a) ↔ push q (.inclusion inter_subset_left) a = 0 ∧
        push q (.inclusion inter_subset_right) a = 0) ∧
      ∀ z, δ z = 0 ↔
        ∃ x y, push (q + 1) (.subtypeVal U) x + push (q + 1) (.subtypeVal V) y = z := by
  let δ := TopCat.mayerVietorisδ (ModuleCat.of ℤ ℤ) (X := TopCat.of X) hU hV hUV (q + 1) q
  have h₁ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.mayerVietoris_exact₁ (ModuleCat.of ℤ ℤ) (X := TopCat.of X) hU hV hUV (q + 1) q)
  have h₃ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.mayerVietoris_exact₃ (ModuleCat.of ℤ ℤ) (X := TopCat.of X) hU hV hUV (q + 1) q)
  refine ⟨δ.hom.toAddMonoidHom, fun a => ⟨?_, fun h => ?_⟩, fun z => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact (toBiprod_apply_eq_zero_iff (SSet.mayerVietorisToBiprod_fst _ _ _ q)
      (SSet.mayerVietorisToBiprod_snd _ _ _ q) _).1 (ConcreteCategory.congr_hom
        (TopCat.mayerVietorisδ_toBiprod (ModuleCat.of ℤ ℤ) (X := TopCat.of X) hU hV hUV (q + 1) q)
        z)
  · exact h₁ a ((toBiprod_apply_eq_zero_iff (SSet.mayerVietorisToBiprod_fst _ _ _ q)
      (SSet.mayerVietorisToBiprod_snd _ _ _ q) _).2 h)
  · obtain ⟨w, hw⟩ := h₃ z h
    exact ⟨_, _, (fromBiprod_apply (SSet.inl_mayerVietorisFromBiprod _ _ _ (q + 1))
      (SSet.inr_mayerVietorisFromBiprod _ _ _ (q + 1)) w).symm.trans hw⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨w, hw₁, hw₂⟩ := exists_biprod_mk
      (B := (TopCat.toSSet.obj (TopCat.of U)).homology (ModuleCat.of ℤ ℤ) (q + 1))
      (C := (TopCat.toSSet.obj (TopCat.of V)).homology (ModuleCat.of ℤ ℤ) (q + 1)) x y
    have hw := fromBiprod_apply
      (SSet.inl_mayerVietorisFromBiprod (ModuleCat.of ℤ ℤ)
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) (q + 1))
      (SSet.inr_mayerVietorisFromBiprod _ _ _ (q + 1)) w
    rw [hw₁, hw₂] at hw
    refine (congrArg δ.hom hw.symm).trans ?_
    exact ConcreteCategory.congr_hom (TopCat.mayerVietorisFromBiprod_δ (ModuleCat.of ℤ ℤ)
      (X := TopCat.of X) hU hV hUV (q + 1) q) w

variable {S₁ S₂ T : Type} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace T]
  (e₁ : ContinuousMap.HomotopyEquiv S₁ U) (e₂ : ContinuousMap.HomotopyEquiv S₂ V)
  (e : ContinuousMap.HomotopyEquiv T (U ∩ V : Set X)) {α : C(T, S₁)} {β : C(T, S₂)}
  (hα : (e₁.toFun.comp α).Homotopic
    ((ContinuousMap.inclusion inter_subset_left : C((U ∩ V : Set X), U)).comp e.toFun))
  (hβ : (e₂.toFun.comp β).Homotopic
    ((ContinuousMap.inclusion inter_subset_right : C((U ∩ V : Set X), V)).comp e.toFun))

include hα hβ

/-- **The Mayer–Vietoris sequence of two pieces**, exactness in the middle. Let `X = U ∪ V` with
`U`, `V` open, let `S₁ → U`, `S₂ → V`, `T → U ∩ V` be homotopy equivalences and let `α : T → S₁`,
`β : T → S₂` correspond to the inclusions up to homotopy. Classes `x` of `S₁` and `y` of `S₂` have
the same image in `X` if and only if `x = α_* a`, `y = β_* a` for some `a`. -/
theorem push_eq_push_iff (q : ℕ) (x : IntegralHomology q S₁) (y : IntegralHomology q S₂) :
    push q ((ContinuousMap.subtypeVal U).comp e₁.toFun) x =
        push q ((ContinuousMap.subtypeVal V).comp e₂.toFun) y ↔
      ∃ a, push q α a = x ∧ push q β a = y := by
  rw [push_comp, push_comp, push_eq_push_iff_of_cover hU hV hUV]
  have h₁ := push_congr_of_homotopic q hα
  have h₂ := push_congr_of_homotopic q hβ
  constructor
  · rintro ⟨b, hb₁, hb₂⟩
    obtain ⟨a, rfl⟩ := (equivOfHomotopyEquiv q e).surjective b
    refine ⟨a, (equivOfHomotopyEquiv q e₁).injective ?_, (equivOfHomotopyEquiv q e₂).injective ?_⟩
    · exact ((push_comp _ _ _ _).symm.trans (DFunLike.congr_fun h₁ a)).trans
        ((push_comp _ _ _ _).trans hb₁)
    · exact ((push_comp _ _ _ _).symm.trans (DFunLike.congr_fun h₂ a)).trans
        ((push_comp _ _ _ _).trans hb₂)
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨push q e.toFun a, ?_, ?_⟩
    · exact ((push_comp _ _ _ _).symm.trans (DFunLike.congr_fun h₁ a).symm).trans
        (push_comp _ _ _ _)
    · exact ((push_comp _ _ _ _).symm.trans (DFunLike.congr_fun h₂ a).symm).trans
        (push_comp _ _ _ _)

/-- **The Mayer–Vietoris sequence of two pieces**, the connecting homomorphism. In the situation of
`TopComb.IntegralHomology.push_eq_push_iff` there is a homomorphism `δ : H_{q+1}(X) → H_q(T)` with
image `ker α_* ∩ ker β_*` and with kernel the sum of the images of `H_{q+1}(S₁)` and
`H_{q+1}(S₂)`. -/
theorem exists_connecting (q : ℕ) :
    ∃ δ : IntegralHomology (q + 1) X →+ IntegralHomology q T,
      (∀ a, (∃ z, δ z = a) ↔ push q α a = 0 ∧ push q β a = 0) ∧
      ∀ z, δ z = 0 ↔ ∃ x y, push (q + 1) ((ContinuousMap.subtypeVal U).comp e₁.toFun) x +
        push (q + 1) ((ContinuousMap.subtypeVal V).comp e₂.toFun) y = z := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := exists_connecting_of_cover hU hV hUV q
  have h₁ := push_congr_of_homotopic q hα
  have h₂ := push_congr_of_homotopic q hβ
  refine ⟨((equivOfHomotopyEquiv q e).symm : _ →+ IntegralHomology q T).comp δ, fun a => ?_,
    fun z => ?_⟩
  · have h₃ : (∃ z, (equivOfHomotopyEquiv q e).symm (δ z) = a) ↔
        ∃ z, δ z = equivOfHomotopyEquiv q e a :=
      exists_congr fun z => AddEquiv.symm_apply_eq _
    refine h₃.trans ((hδ₁ _).trans (and_congr ?_ ?_))
    · rw [equivOfHomotopyEquiv_apply, ← push_comp, ← h₁, push_comp]
      exact (equivOfHomotopyEquiv q e₁).map_eq_zero_iff
    · rw [equivOfHomotopyEquiv_apply, ← push_comp, ← h₂, push_comp]
      exact (equivOfHomotopyEquiv q e₂).map_eq_zero_iff
  · refine ((equivOfHomotopyEquiv q e).symm.map_eq_zero_iff).trans ((hδ₂ z).trans ?_)
    constructor
    · rintro ⟨x, y, h⟩
      obtain ⟨x, rfl⟩ := (equivOfHomotopyEquiv (q + 1) e₁).surjective x
      obtain ⟨y, rfl⟩ := (equivOfHomotopyEquiv (q + 1) e₂).surjective y
      exact ⟨x, y, by rw [push_comp, push_comp]; exact h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨push (q + 1) e₁.toFun x, push (q + 1) e₂.toFun y, by
        rw [← push_comp, ← push_comp]; exact h⟩

end Cover

end IntegralHomology

end TopComb
