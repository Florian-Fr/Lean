module

public import TopComb.GCW.Cylinder

/-!
# `G`-homotopy sets and the equivariant Whitehead theorem

T. tom Dieck, *Transformation Groups*, II(2.6) and II(2.7):

* `TopComb.GMap G X Y`, the `G`-maps; `TopComb.IsGHomotopic G φ ψ`, `G`-homotopy (an equivalence
  relation, compatible with composition); `TopComb.GHomotopySet G X Y = [X, Y]_G`, the set of
  `G`-homotopy classes, with `GHomotopySet.mapRight f = f_*`.
* **(2.6)** `TopComb.RelGCWComplex.surjective_mapRight`, `bijective_mapRight`: for a `G`-complex
  `X` and a `ν`-equivalence `f : Y → Z`, `f_* : [X, Y]_G → [X, Z]_G` is surjective if
  `Dim X ≤ ν` and bijective if `Dim X < ν`. Surjectivity is II(2.5) for `(X, ∅)`, injectivity
  II(2.5) for the cylinder `(X × I, X × ∂I)` (`RelGCWComplex.cylinder`).
* **(2.7)** `TopComb.RelGCWComplex.exists_gHomotopyEquiv`: a `G`-map between `G`-complexes whose
  restrictions `f^H` to the fixed point sets of the closed subgroups are homotopy equivalences is a
  `G`-homotopy equivalence (the Yoneda argument of the book).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v

variable {G : Type v} [Group G] {W X Y Z : Type*} [MulAction G W] [MulAction G X]
  [MulAction G Y] [MulAction G Z] [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

variable (G X Y) in
/-- The continuous `G`-maps `X → Y`. -/
def GMap : Type _ := {φ : C(X, Y) // ∀ (g : G) x, φ (g • x) = g • φ x}

variable (G) in
/-- Two maps are **`G`-homotopic** if they are joined by a homotopy through `G`-maps. -/
def IsGHomotopic (φ ψ : C(X, Y)) : Prop :=
  ∃ F : C(I × X, Y), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ x, F (0, x) = φ x) ∧
    ∀ x, F (1, x) = ψ x

namespace IsGHomotopic

theorem refl (φ : GMap G X Y) : IsGHomotopic G φ.1 φ.1 :=
  ⟨φ.1.comp ContinuousMap.snd, fun g _ x ↦ φ.2 g x, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem symm {φ ψ : C(X, Y)} (h : IsGHomotopic G φ ψ) : IsGHomotopic G ψ φ := by
  obtain ⟨F, hG, h0, h1⟩ := h
  refine ⟨F.comp ⟨fun p ↦ (σ p.1, p.2), by fun_prop⟩, fun g t x ↦ hG g _ x, fun x ↦ ?_,
    fun x ↦ ?_⟩
  · simpa using h1 x
  · simpa using h0 x

/-- The `G`-homotopy given by `F`, as a homotopy. -/
private def toHomotopy {φ ψ : C(X, Y)} (F : C(I × X, Y)) (h0 : ∀ x, F (0, x) = φ x)
    (h1 : ∀ x, F (1, x) = ψ x) : φ.Homotopy ψ :=
  { toContinuousMap := F, map_zero_left := h0, map_one_left := h1 }

theorem trans {φ ψ χ : C(X, Y)} (h : IsGHomotopic G φ ψ) (h' : IsGHomotopic G ψ χ) :
    IsGHomotopic G φ χ := by
  obtain ⟨F, hG, h0, h1⟩ := h
  obtain ⟨F', hG', h0', h1'⟩ := h'
  let H := (toHomotopy F h0 h1).trans (toHomotopy F' h0' h1')
  refine ⟨H.toContinuousMap, fun g t x ↦ ?_, fun x ↦ H.apply_zero x, fun x ↦ H.apply_one x⟩
  change H (t, g • x) = g • H (t, x)
  simp only [H, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hG g _ x
  · exact hG' g _ x

theorem comp_left {φ ψ : C(X, Y)} (h : IsGHomotopic G φ ψ) (α : GMap G Y Z) :
    IsGHomotopic G (α.1.comp φ) (α.1.comp ψ) := by
  obtain ⟨F, hG, h0, h1⟩ := h
  exact ⟨α.1.comp F, fun g t x ↦ by simp [hG, α.2], fun x ↦ by simp [h0],
    fun x ↦ by simp [h1]⟩

theorem comp_right {φ ψ : C(X, Y)} (h : IsGHomotopic G φ ψ) (β : GMap G W X) :
    IsGHomotopic G (φ.comp β.1) (ψ.comp β.1) := by
  obtain ⟨F, hG, h0, h1⟩ := h
  exact ⟨F.comp ⟨fun p ↦ (p.1, β.1 p.2), by fun_prop⟩, fun g t x ↦ by simp [β.2, hG],
    fun x ↦ by simp [h0], fun x ↦ by simp [h1]⟩

end IsGHomotopic

variable (G X Y) in
/-- `G`-homotopy as a setoid on `G`-maps. -/
def gHomotopySetoid : Setoid (GMap G X Y) where
  r φ ψ := IsGHomotopic G φ.1 ψ.1
  iseqv := ⟨IsGHomotopic.refl, IsGHomotopic.symm, IsGHomotopic.trans⟩

variable (G X Y) in
/-- The set `[X, Y]_G` of `G`-homotopy classes of `G`-maps. -/
def GHomotopySet : Type _ := Quotient (gHomotopySetoid G X Y)

namespace GMap

/-- The composite of `G`-maps. -/
def comp (f : GMap G Y Z) (φ : GMap G X Y) : GMap G X Z :=
  ⟨f.1.comp φ.1, fun g x ↦ by simp [φ.2, f.2]⟩

/-- The identity `G`-map. -/
def id : GMap G X X := ⟨ContinuousMap.id X, fun _ _ ↦ rfl⟩

end GMap

/-- The map `f_* : [X, Y]_G → [X, Z]_G` induced by a `G`-map `f : Y → Z`. -/
def GHomotopySet.mapRight (f : GMap G Y Z) : GHomotopySet G X Y → GHomotopySet G X Z :=
  Quotient.map (f.comp) fun _ _ h ↦ h.comp_left f

theorem GHomotopySet.mapRight_mk (f : GMap G Y Z) (φ : GMap G X Y) :
    mapRight f (Quotient.mk _ φ : GHomotopySet G X Y) = Quotient.mk _ (f.comp φ) := rfl

namespace RelGCWComplex

variable [TopologicalSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z]

omit [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z] in
/-- If `f` is a `ν`-equivalence and `X` is nonempty, then so is `Y`: the image of a point of a
`0`-connected `f^H` reaches every fixed point. -/
private theorem nonempty_fun (K : RelGCWComplex G (univ : Set X) ∅) {ν : Subgroup G → ℕ∞}
    (f : GMap G Y Z) (hf : IsNuEquivalence f.1 f.2 ν) (φ : GMap G X Z) : Nonempty (X → Y) := by
  by_cases hX : IsEmpty X
  · exact ⟨fun x ↦ (hX.false x).elim⟩
  obtain ⟨x⟩ := not_isEmpty_iff.1 hX
  obtain h | ⟨n, j, -⟩ := K.mem_iff.1 (mem_univ x)
  · exact h.elim
  set x' := K.charMap n j (CubeDisk.center n)
  have hx' : φ.1 x' ∈ MulAction.fixedPoints (K.isotropy n j) Z := by
    intro k
    change (k : G) • φ.1 x' = φ.1 x'
    rw [← φ.2]
    exact congrArg φ.1 ((K.cells n).smul_charMap j k k.2 _)
  obtain ⟨y, -⟩ := (hf _ ((K.cells n).isClosed_isotropy j) 0 (by simp)).exists_joined
    ⟨φ.1 x', hx'⟩
  exact ⟨fun _ ↦ y⟩

/-- **tom Dieck II(2.6), surjectivity.** For a `G`-complex `X` with `Dim X ≤ ν` and a
`ν`-equivalence `f : Y → Z`, `f_* : [X, Y]_G → [X, Z]_G` is surjective. -/
theorem surjective_mapRight (K : RelGCWComplex G (univ : Set X) ∅) {ν : Subgroup G → ℕ∞}
    (hdim : K.DimLE ν) (f : GMap G Y Z) (hf : IsNuEquivalence f.1 f.2 ν) :
    Function.Surjective (GHomotopySet.mapRight (X := X) f) := by
  intro q
  induction q using Quotient.inductionOn with
  | h φ =>
  obtain ⟨κ⟩ := K.nonempty_fun f hf φ
  obtain ⟨H, L, hHc, hHG, hHh, hLc, hLG, -, hfL⟩ := K.exists_extend_lift_of_isNuEquivalence hdim
    f.1 f.2 hf (fun p ↦ φ.1 p.2) (φ.1.continuous.comp continuous_snd).continuousOn
    (fun g _ x _ ↦ φ.2 g x) κ (by simp) (by simp) (by simp)
  have hHcont : Continuous H := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hHc
  have hLcont : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc
  refine ⟨Quotient.mk _ ⟨⟨L, hLcont⟩, fun g x ↦ hLG g x (mem_univ x)⟩, Quotient.sound ?_⟩
  refine IsGHomotopic.symm ⟨⟨H, hHcont⟩, fun g t x ↦ hHG g t x (mem_univ x),
    fun x ↦ hHh (0, x) (.inl ⟨rfl, mem_univ x⟩), fun x ↦ (hfL x (mem_univ x)).symm⟩

/-- **tom Dieck II(2.6), bijectivity.** For a `G`-complex `X` with `Dim X < ν` and a
`ν`-equivalence `f : Y → Z`, `f_* : [X, Y]_G → [X, Z]_G` is bijective. -/
theorem bijective_mapRight [IsTopologicalGroup G] (K : RelGCWComplex G (univ : Set X) ∅)
    {ν : Subgroup G → ℕ∞} (hdim : K.DimLT ν) (f : GMap G Y Z) (hf : IsNuEquivalence f.1 f.2 ν) :
    Function.Bijective (GHomotopySet.mapRight (X := X) f) := by
  refine ⟨fun q₀ q₁ hq ↦ ?_, K.surjective_mapRight hdim.dimLE f hf⟩
  induction q₀ using Quotient.inductionOn with
  | h g₀ =>
  induction q₁ using Quotient.inductionOn with
  | h g₁ =>
  obtain ⟨F, hFG, hF0, hF1⟩ := Quotient.exact hq
  -- Lift the homotopy `f g₀ ≃ f g₁` over the cylinder `X × I` relative to `X × ∂I`.
  let κ : GCyl X → Y := fun p ↦ if p.1 = 0 then g₀.1 p.2 else g₁.1 p.2
  have hκ : ContinuousOn κ (cylBase (C := (univ : Set X)) (D := ∅)) := by
    have hsub : cylBase (C := (univ : Set X)) (D := ∅) ⊆
        {p : GCyl X | p.1 = 0} ∪ {p : GCyl X | p.1 = 1} := by
      rintro p (⟨h | h, -⟩ | h)
      exacts [.inl h, .inr h, h.elim]
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const)
      (isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const)) hsub
    · exact (g₀.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr
        fun p hp ↦ ite_eq_left hp
    · refine (g₁.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr
        fun p hp ↦ ?_
      have : p.1 ≠ 0 := by
        rw [show p.1 = 1 from hp]
        exact one_ne_zero
      exact ite_eq_right this
  obtain ⟨-, L, -, -, -, hLc, hLG, hLκ, -⟩ :=
    K.cylinder.exists_extend_lift_of_isNuEquivalence hdim.cylinder_dimLE f.1 f.2 hf
      (fun q ↦ F (q.2.1, q.2.2)) (F.continuous.comp (continuous_snd (X := I) (Y := GCyl X))
        ).continuousOn (fun g _ p _ ↦ hFG g p.1 p.2) κ hκ
      (fun g p _ ↦ by
        change (if p.1 = 0 then g₀.1 (g • p.2) else g₁.1 (g • p.2)) = g • κ p
        simp only [κ]
        split_ifs
        exacts [g₀.2 g p.2, g₁.2 g p.2])
      (by
        rintro p (⟨h | h, -⟩ | h)
        · simp only [κ, ite_eq_left h]
          rw [h]
          exact (hF0 p.2).symm
        · have : p.1 ≠ 0 := by
            rw [h]
            exact one_ne_zero
          simp only [κ, ite_eq_right this]
          rw [h]
          exact (hF1 p.2).symm
        · exact h.elim)
  have hLcont : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc.mono fun p _ ↦ mem_univ p.2
  refine Quotient.sound ⟨⟨fun p ↦ L p, hLcont⟩, fun g t x ↦ hLG g (t, x) (mem_univ x),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · change L (0, x) = g₀.1 x
    rw [hLκ (0, x) (.inl ⟨.inl rfl, mem_univ x⟩)]
    exact ite_eq_left rfl
  · change L (1, x) = g₁.1 x
    rw [hLκ (1, x) (.inl ⟨.inr rfl, mem_univ x⟩)]
    exact ite_eq_right one_ne_zero

/-- **tom Dieck II(2.7): the equivariant Whitehead theorem.** A `G`-map `f : Y → Z` between
`G`-complexes such that `f^H : Y^H → Z^H` is a homotopy equivalence for every closed subgroup `H`
is a `G`-homotopy equivalence. -/
theorem exists_gHomotopyEquiv [IsTopologicalGroup G] (KY : RelGCWComplex G (univ : Set Y) ∅)
    (KZ : RelGCWComplex G (univ : Set Z) ∅) (f : GMap G Y Z)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (MulAction.fixedPoints H Y)
        (MulAction.fixedPoints H Z),
        e.toFun = fixedSetMap f.1 f.2 H) :
    ∃ g : GMap G Z Y, IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id Y) ∧
      IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Z) := by
  have hν : IsNuEquivalence f.1 f.2 fun _ ↦ ⊤ := by
    intro H hH m _
    obtain ⟨e, he⟩ := hf H hH
    rw [← he]
    exact e.isWeakHomotopyEquivalence.isNConnected m
  have hdimY : KY.DimLT fun _ ↦ ⊤ := fun _ _ _ _ ↦ ENat.natCast_lt_top _
  have hdimZ : KZ.DimLT fun _ ↦ ⊤ := fun _ _ _ _ ↦ ENat.natCast_lt_top _
  obtain ⟨q, hq⟩ := KZ.surjective_mapRight hdimZ.dimLE f hν
    (Quotient.mk _ (GMap.id : GMap G Z Z))
  induction q using Quotient.inductionOn with
  | h g =>
  have hfg : IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Z) := Quotient.exact hq
  refine ⟨g, ?_, hfg⟩
  have hinj := (KY.bijective_mapRight hdimY f hν).1
  have := hinj (a₁ := Quotient.mk _ (g.comp f)) (a₂ := Quotient.mk _ (GMap.id : GMap G Y Y))
    (Quotient.sound (hfg.comp_right f))
  exact Quotient.exact this

end RelGCWComplex

end TopComb
