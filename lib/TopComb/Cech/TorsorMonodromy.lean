module

public import TopComb.Cech.AbelianTorsors
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality

@[expose] public section

/-!
# Monodromy of principal bundles with discrete abelian groups

A principal bundle over `X` with a discrete abelian group `A` is given by torsor data `t`
(`TopComb.Cech.IsTorsorData`). This file studies its sections along maps `f : Y → X`
(`TopComb.Cech.IsSectionAlong`) and its monodromy along paths.

* `TopComb.Cech.monodromy`: the change of the sections along a path. It is invariant under
  homotopies and additive (`TopComb.Cech.IsTorsorData.monodromy_eq_of_homotopic`,
  `TopComb.Cech.IsTorsorData.monodromy_trans`).
* `TopComb.Cech.IsTorsorData.exists_isTorsorSection`: a bundle without monodromy is trivial.
* `TopComb.Cech.loopHomology`: the class of a loop in `H₁(X; ℤ)`; all classes have this form
  (`TopComb.Cech.exists_loopHomology_eq`).
* `TopComb.Cech.IsTorsorData.exists_homology_addMonoidHom`: the monodromy as a homomorphism
  `H₁(X; ℤ) → A`.
* `TopComb.Cech.trivialTorsorsOn_of_isZero_singularHomology_one`: all bundles are trivial if
  `H₁(X; ℤ) = 0`.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopComb.Cech

variable {A : Type*} [AddCommGroup A] {X : Type*} [TopologicalSpace X] {t : X → X → A}

/-- `n` is a section along `f : Y → X` of the principal bundle with the trivializations `t`. -/
abbrev IsSectionAlong {Y : Type*} [TopologicalSpace Y] (t : X → X → A) (f : Y → X) (n : Y → A) :
    Prop :=
  IsTorsorSection univ (fun s s' => t (f s) (f s')) n

section Along

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

omit [TopologicalSpace X] in
/-- Sections along `f` pull back to sections along `f ∘ g`. -/
theorem IsSectionAlong.comp {f : Y → X} {n : Y → A} (h : IsSectionAlong t f n) {g : Z → Y}
    (hg : Continuous g) : IsSectionAlong t (f ∘ g) (n ∘ g) := fun s _ =>
  hg.continuousAt.eventually (h (g s) (mem_univ _))

/-- Along maps of simply connected spaces there are sections. -/
theorem IsTorsorData.exists_isSectionAlong (ht : IsTorsorData univ t) [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {f : Y → X} (hf : Continuous f) : ∃ n, IsSectionAlong t f n :=
  trivialTorsorsOn_univ_of_simplyConnected A Y _ (ht.comp hf)

omit [TopologicalSpace X] in
/-- Two sections along a map of a connected space differ by a constant. -/
theorem IsSectionAlong.sub_eq [PreconnectedSpace Y] {f : Y → X} {n n' : Y → A}
    (h : IsSectionAlong t f n) (h' : IsSectionAlong t f n') (y z : Y) :
    n y - n' y = n z - n' z := by
  have h1 : IsLocallyConstant fun y => n y - n' y := (IsLocallyConstant.iff_eventually_eq _).2
    fun y => IsTorsorSection.eventually_sub_eq h h' (mem_univ y) (mem_univ y)
  exact h1.apply_eq_of_preconnectedSpace y z

omit [TopologicalSpace X] in
/-- A section along a constant map is constant. -/
theorem IsSectionAlong.eq_of_forall_eq [PreconnectedSpace Y] {f : Y → X} {n : Y → A} {x : X}
    (h : IsSectionAlong t f n) (hf : ∀ y, f y = x) (y z : Y) : n y = n z := by
  have h1 : IsSectionAlong t f fun _ => (0 : A) := fun s _ => .of_forall fun s' => by
    simp only [hf]
  simpa using h.sub_eq h1 y z

end Along

instance contractibleSpace_unitInterval : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

instance locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

variable (t) in
open Classical in
/-- **The monodromy** of a principal bundle along a path: the change of the sections along the
path. The fibres over all points are identified with `A`. -/
def monodromy {x y : X} (γ : Path x y) : A :=
  if h : ∃ n, IsSectionAlong t γ n then h.choose 1 - h.choose 0 else 0

section Monodromy

variable {x y z : X}

theorem monodromy_eq {γ : Path x y} {n : I → A} (h : IsSectionAlong t γ n) :
    monodromy t γ = n 1 - n 0 := by
  have h1 : ∃ n, IsSectionAlong t γ n := ⟨n, h⟩
  rw [monodromy, dite_eq_left h1, sub_eq_sub_iff_sub_eq_sub]
  exact h1.choose_spec.sub_eq h 1 0

/-- The monodromy along a path given by a function on the line. -/
theorem monodromy_eq_real {γ : Path x y} {f : ℝ → X} (hγ : ∀ s : I, γ s = f s) {n : ℝ → A}
    (h : IsSectionAlong t f n) : monodromy t γ = n 1 - n 0 := by
  have h1 : IsSectionAlong t γ fun s : I => n s := by
    have h2 := h.comp (g := ((↑) : I → ℝ)) continuous_subtype_val
    rwa [show f ∘ ((↑) : I → ℝ) = γ from funext fun s => (hγ s).symm] at h2
  simpa using monodromy_eq h1

/-- Homotopic paths have the same monodromy. -/
theorem IsTorsorData.monodromy_eq_of_homotopic (ht : IsTorsorData univ t) {γ γ' : Path x y}
    (h : γ.Homotopic γ') : monodromy t γ = monodromy t γ' := by
  obtain ⟨F⟩ := h
  obtain ⟨n, hn⟩ := ht.exists_isSectionAlong (f := F) F.continuous
  have h0 : IsSectionAlong t γ fun s => n (0, s) := by
    have := hn.comp (g := fun s : I => ((0 : I), s)) (by fun_prop)
    rwa [show F ∘ (fun s : I => ((0 : I), s)) = γ from funext fun s => F.apply_zero s] at this
  have h1 : IsSectionAlong t γ' fun s => n (1, s) := by
    have := hn.comp (g := fun s : I => ((1 : I), s)) (by fun_prop)
    rwa [show F ∘ (fun s : I => ((1 : I), s)) = γ' from funext fun s => F.apply_one s] at this
  have hs := (hn.comp (g := fun s : I => (s, (0 : I))) (by fun_prop)).eq_of_forall_eq
    (fun s => F.source s) 0 1
  have he := (hn.comp (g := fun s : I => (s, (1 : I))) (by fun_prop)).eq_of_forall_eq
    (fun s => F.target s) 0 1
  simp only [Function.comp_apply] at hs he
  rw [monodromy_eq h0, monodromy_eq h1, hs, he]

theorem monodromy_refl : monodromy t (Path.refl x) = 0 := by
  have h : IsSectionAlong t (Path.refl x) fun _ => (0 : A) := fun s _ => .of_forall fun s' => rfl
  simpa using monodromy_eq h

theorem IsTorsorData.monodromy_trans (ht : IsTorsorData univ t) (γ : Path x y) (γ' : Path y z) :
    monodromy t (γ.trans γ') = monodromy t γ + monodromy t γ' := by
  obtain ⟨n, hn⟩ := ht.exists_isSectionAlong (γ.trans γ').continuous
  let a : I → I := fun s => ⟨s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
  let b : I → I := fun s => ⟨(s + 1) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
  have ha : IsSectionAlong t γ (n ∘ a) := by
    have := hn.comp (g := a) (by fun_prop)
    rwa [show (γ.trans γ') ∘ a = γ from funext fun s => by
      rw [Function.comp_apply, Path.trans_apply, dite_eq_left (by
        change (s : ℝ) / 2 ≤ 1 / 2
        linarith [s.2.2])]
      congr 1
      ext
      change 2 * ((s : ℝ) / 2) = s
      ring] at this
  have hb : IsSectionAlong t γ' (n ∘ b) := by
    have := hn.comp (g := b) (by fun_prop)
    rwa [show (γ.trans γ') ∘ b = γ' from funext fun s => by
      by_cases hs : (s : ℝ) = 0
      · obtain rfl : s = 0 := Subtype.ext hs
        rw [Function.comp_apply, Path.trans_apply, dite_eq_left (by simp [b])]
        have : (⟨2 * ((b 0 : I) : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨(b 0).2.1, by simp [b]⟩⟩ : I) = 1 := by ext; simp [b]
        rw [this, γ.target, γ'.source]
      · rw [Function.comp_apply, Path.trans_apply, dite_eq_right (by
          change ¬((s : ℝ) + 1) / 2 ≤ 1 / 2
          have := lt_of_le_of_ne s.2.1 (Ne.symm hs)
          linarith)]
        congr 1
        ext
        change 2 * (((s : ℝ) + 1) / 2) - 1 = s
        ring] at this
  have h1 : a 1 = b 0 := by ext; simp [a, b]
  have h2 : a 0 = 0 := by ext; simp [a]
  have h3 : b 1 = 1 := by ext; simp [b]
  rw [monodromy_eq hn, monodromy_eq ha, monodromy_eq hb]
  simp only [Function.comp_apply]
  rw [h1, h2, h3]
  abel

theorem IsTorsorData.monodromy_symm (ht : IsTorsorData univ t) (γ : Path x y) :
    monodromy t γ.symm = -monodromy t γ := by
  rw [eq_neg_iff_add_eq_zero, ← ht.monodromy_trans, ← monodromy_refl (t := t) (x := y)]
  exact ht.monodromy_eq_of_homotopic ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩

/-- A section over `X` has the monodromy as differences. -/
theorem monodromy_eq_sub {m : X → A} (hm : IsTorsorSection univ t m) (γ : Path x y) :
    monodromy t γ = m y - m x := by
  have h : IsSectionAlong t γ (m ∘ γ) := fun s _ =>
    γ.continuous.continuousAt.eventually (hm (γ s) (mem_univ _))
  simpa using monodromy_eq h

/-- **A principal bundle without monodromy is trivial**, over a path connected and locally path
connected space. -/
theorem IsTorsorData.exists_isTorsorSection (ht : IsTorsorData univ t) [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (x : X) (h : ∀ γ : Path x x, monodromy t γ = 0) :
    ∃ m, IsTorsorSection univ t m := by
  let m : X → A := fun y => monodromy t (PathConnectedSpace.somePath x y)
  have hm : ∀ {y : X} (γ : Path x y), monodromy t γ = m y := fun {y} γ => by
    have := h (γ.trans (PathConnectedSpace.somePath x y).symm)
    rwa [ht.monodromy_trans, ht.monodromy_symm, ← sub_eq_add_neg, sub_eq_zero] at this
  refine ⟨m, fun y _ => ?_⟩
  obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 (ht y (mem_univ y))
  obtain ⟨V, hV, hVN⟩ := (LocallyPathConnectedSpace.path_connected_basis y).mem_iff.1
    (hNo.mem_nhds hyN)
  filter_upwards [hV.1] with z hz
  obtain ⟨γ, hγ⟩ := hV.2.joinedIn y (mem_of_mem_nhds hV.1) z hz
  -- `-t y` is a section along `γ`
  have h1 : IsSectionAlong t γ fun s => -t y (γ s) := fun s _ => by
    filter_upwards [γ.continuous.continuousAt.eventually (hN (γ s) (hVN (hγ s)))] with s' hs'
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← neg_sub, hs', neg_sub]
  have h2 := monodromy_eq h1
  have h3 := hm ((PathConnectedSpace.somePath x y).trans γ)
  rw [ht.monodromy_trans, h2] at h3
  simp only [γ.source, γ.target] at h3
  rw [← h3]
  change t y z + (m y + (-t y z - -t y y)) = t y y + m y
  abel

/-- The monodromy as a homomorphism of the fundamental group. -/
def IsTorsorData.monodromyHom (ht : IsTorsorData univ t) (x : X) :
    FundamentalGroup X x →* Multiplicative A where
  toFun a := Multiplicative.ofAdd (Quotient.liftOn a.toPath (monodromy t (x := x) (y := x))
    fun _ _ h => ht.monodromy_eq_of_homotopic h)
  map_one' := monodromy_refl (t := t) (x := x)
  map_mul' a b := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
    change Multiplicative.ofAdd (Quotient.liftOn (b.toPath.trans a.toPath) _ _) =
      Multiplicative.ofAdd (Quotient.liftOn a.toPath _ _ + Quotient.liftOn b.toPath _ _)
    rw [← hγ, ← hγ', ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg _ ((ht.monodromy_trans γ' γ).trans (add_comm _ _))

end Monodromy

section Homology

open CategoryTheory CategoryTheory.Limits TauCeti

variable {A : Type} [AddCommGroup A] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The first singular homology group with integer coefficients. -/
abbrev HOneInt (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X)

/-- The homology class of a loop. -/
def loopHomology {x : X} (γ : Path x x) : HOneInt X :=
  HurewiczOne.H₁AddEquivHomology (TopCat.of X) (HurewiczOne.loopClass (X := TopCat.of X) γ)

/-- Every class in the first homology of a path connected space is the class of a loop. -/
theorem exists_loopHomology_eq [PathConnectedSpace X] (x : X) (c : HOneInt X) :
    ∃ γ : Path x x, loopHomology γ = c := by
  have : PathConnectedSpace (TopCat.of X) := ‹_›
  obtain ⟨a, rfl⟩ := (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of X) x).surjective c
  obtain ⟨b, hb⟩ := Group.Abelianization.surjective_of _ a.toMul
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  refine ⟨γ, ?_⟩
  rw [loopHomology, ← HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of X)]
  refine congrArg _ (congrArg Additive.ofMul (Eq.trans ?_ hb))
  rw [hγ]

/-- **The monodromy as a homomorphism on the first homology group.** -/
theorem IsTorsorData.exists_homology_addMonoidHom {t : X → X → A} (ht : IsTorsorData univ t) :
    ∃ h : HOneInt X →+ A, ∀ (x : X) (γ : Path x x), h (loopHomology γ) = monodromy t γ := by
  let f : ∀ {y z : TopCat.of X}, Path.Homotopic.Quotient y z → A := fun {y z} q =>
    Quotient.liftOn q (monodromy t (x := y) (y := z)) fun _ _ h => ht.monodromy_eq_of_homotopic h
  have hf : ∀ {y z w : TopCat.of X} (p : Path.Homotopic.Quotient y z)
      (q : Path.Homotopic.Quotient z w), f (p.trans q) = f p + f q := by
    intro y z w p q
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk γ' =>
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact ht.monodromy_trans γ γ'
  refine ⟨(HurewiczOne.H₁.liftPathClass hf).comp
    (HurewiczOne.H₁AddEquivHomology (TopCat.of X)).symm.toAddMonoidHom, fun x γ => ?_⟩
  exact (congrArg (HurewiczOne.H₁.liftPathClass hf) (AddEquiv.symm_apply_apply _ _)).trans
    (HurewiczOne.H₁.liftPathClass_loopClass hf (x := x) γ)

/-- **Principal bundles over spaces without first homology are trivial.** If `H₁(X; ℤ) = 0`, then
all principal bundles over the path connected and locally path connected space `X` with a discrete
abelian group are trivial. -/
theorem trivialTorsorsOn_of_isZero_singularHomology_one [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : IsZero (HOneInt X)) :
    TrivialTorsorsOn A (univ : Set X) := fun t ht => by
  obtain ⟨x⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨φ, hφ⟩ := ht.exists_homology_addMonoidHom
  have := ModuleCat.subsingleton_of_isZero h
  refine ht.exists_isTorsorSection x fun γ => ?_
  rw [← hφ, Subsingleton.elim (loopHomology γ) 0, map_zero]

end Homology

end TopComb.Cech
