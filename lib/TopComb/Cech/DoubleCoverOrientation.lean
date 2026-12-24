module

public import TopComb.Cech.OrientationCoeff
public import TopComb.Cech.DoubleCoverTrivial

@[expose] public section

/-!
# Trivial double covers and orientability

A Hausdorff space that is locally Euclidean of dimension `n` and has only trivial double covers is
orientable (`Cech.TrivialDoubleCoversOn.isOrientable`). A choice of a generator of
`Ȟⁿ(X⁺, X⁺ − U_x; ℤ) ≅ ℤ` for a cell `U_x` around every point `x` gives sheet data of the
orientation double cover: `y ↦ t x y` compares the generators of `U_x` and `U_y` near `y`
(`Cech.relSign`). A section corrects the signs, and every cell has exactly one generator that agrees
with the corrected signs at all its points.
-/

noncomputable section

open Set Filter Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u

/-- The generators of a `ℤ`-module isomorphic to `ℤ`. -/
def IsGen {N : Type*} [AddCommGroup N] [Module ℤ N] (g : N) : Prop :=
  Function.Bijective (LinearMap.toSpanSingleton ℤ N g)

open Classical in
/-- The sign that compares two generators, with values in `ZMod 2`. -/
def genSign {N : Type*} (g h : N) : ZMod 2 :=
  if g = h then 0 else 1

section Generators

variable {N N' : Type*} [AddCommGroup N] [Module ℤ N] [AddCommGroup N'] [Module ℤ N']

omit [AddCommGroup N] [Module ℤ N] in
theorem genSign_self (g : N) : genSign g g = 0 :=
  ite_eq_left rfl

omit [AddCommGroup N] [Module ℤ N] in
theorem eq_of_genSign_eq_zero {g h : N} (hgh : genSign g h = 0) : g = h := by
  by_contra h'
  rw [genSign, ite_eq_right h'] at hgh
  exact one_ne_zero hgh

omit [AddCommGroup N] [Module ℤ N] [AddCommGroup N'] [Module ℤ N'] in
theorem genSign_map {f : N → N'} (hf : Function.Injective f) (g h : N) :
    genSign (f g) (f h) = genSign g h := by
  classical
  exact if_congr hf.eq_iff rfl rfl

theorem IsGen.neg {g : N} (hg : IsGen g) : IsGen (-g) :=
  bijective_toSpanSingleton_neg hg

theorem IsGen.map (e : N ≃ₗ[ℤ] N') {g : N} (hg : IsGen g) : IsGen (e g) := by
  have h : ⇑(LinearMap.toSpanSingleton ℤ N' (e g)) = e ∘ LinearMap.toSpanSingleton ℤ N g :=
    funext fun r => (e.toLinearMap.map_smul r g).symm
  rw [IsGen, h]
  exact e.bijective.comp hg

theorem isGen_symm_one (e : N ≃ₗ[ℤ] ℤ) : IsGen (e.symm 1) := by
  have h : ⇑(LinearMap.toSpanSingleton ℤ N (e.symm 1)) = e.symm :=
    funext fun r => (e.symm.toLinearMap.map_smul r 1).symm.trans
      (congrArg e.symm (mul_one r))
  rw [IsGen, h]
  exact e.symm.bijective

/-- Signs of generators add up. -/
theorem genSign_add (e : N ≃ₗ[ℤ] ℤ) {a b c : N} (ha : IsGen a) (hb : IsGen b) (hc : IsGen c) :
    genSign a b + genSign b c = genSign a c := by
  rw [← genSign_map e.injective a, ← genSign_map e.injective b, ← genSign_map e.injective a]
  rcases linearEquiv_int_eq_one_or (e := e) ha with h | h <;>
    rcases linearEquiv_int_eq_one_or (e := e) hb with h' | h' <;>
      rcases linearEquiv_int_eq_one_or (e := e) hc with h'' | h'' <;>
        rw [h, h', h''] <;> simp [genSign] <;> decide

/-- Opposite generators have sign `1`. -/
theorem genSign_neg_self (e : N ≃ₗ[ℤ] ℤ) {a : N} (ha : IsGen a) : genSign (-a) a = 1 := by
  rw [← genSign_map e.injective, map_neg]
  rcases linearEquiv_int_eq_one_or (e := e) ha with h | h <;> rw [h] <;> simp [genSign]

end Generators

section Cells

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ}

/-- The groups `Ȟⁿ(X⁺, X⁺ − U; ℤ)`. -/
abbrev intCompact (n : ℕ) (U : Set X) :=
  compactCohomology X U (Smith.fieldCoeff.{0, u} ℤ) n

/-- The extension between nested cells as an isomorphism. -/
def extendEquiv [LocallyCompactSpace X] {C U : Set X} (hC : IsOpenCell n C) (hU : IsOpenCell n U)
    (h : C ⊆ U) : intCompact n C ≃ₗ[ℤ] intCompact n U :=
  LinearEquiv.ofBijective _ (bijective_extendMap_of_isOpenCell _ hC hU h)

theorem extendEquiv_trans [LocallyCompactSpace X] {D C U : Set X} (hD : IsOpenCell n D)
    (hC : IsOpenCell n C) (hU : IsOpenCell n U) (h : D ⊆ C) (h' : C ⊆ U) (z : intCompact n D) :
    extendEquiv hC hU h' (extendEquiv hD hC h z) = extendEquiv hD hU (h.trans h') z :=
  extendMap_extendMap_apply _ n h h' (h.trans h') z

theorem extendEquiv_self [LocallyCompactSpace X] {U : Set X} (hU : IsOpenCell n U)
    (z : intCompact n U) : extendEquiv hU hU subset_rfl z = z :=
  extendMap_self_apply _ n U z

/-- `Ȟⁿ(X⁺, X⁺ − U; ℤ) ≅ ℤ` for a cell `U`. -/
def intCellEquiv [LocallyCompactSpace X] {U : Set X} (hU : IsOpenCell n U) :
    intCompact n U ≃ₗ[ℤ] ℤ :=
  (cellEquiv (Smith.fieldCoeff.{0, u} ℤ) hU).trans ULift.moduleEquiv

/-- The sign that compares classes of two cells `U`, `V` at a common point `x`, on a small cell
around `x`. -/
def relSign [LocallyCompactSpace X] {U V : Set X} (hU : IsOpenCell n U) (hV : IsOpenCell n V)
    (a : intCompact n U) (b : intCompact n V) (x : X) : ZMod 2 :=
  open Classical in
  if ∃ (C : Set X) (hC : IsOpenCell n C) (hCU : C ⊆ U) (hCV : C ⊆ V), x ∈ C ∧
    (extendEquiv hC hU hCU).symm a = (extendEquiv hC hV hCV).symm b then 0 else 1

variable [LocallyCompactSpace X] {U V W : Set X} {hU : IsOpenCell n U} {hV : IsOpenCell n V}
  {hW : IsOpenCell n W} {a : intCompact n U} {b : intCompact n V} {c : intCompact n W}

theorem symm_extendEquiv_trans {D C U : Set X} (hD : IsOpenCell n D)
    (hC : IsOpenCell n C) (hU : IsOpenCell n U) (h : D ⊆ C) (h' : C ⊆ U) (z : intCompact n U) :
    (extendEquiv hD hC h).symm ((extendEquiv hC hU h').symm z) =
      (extendEquiv hD hU (h.trans h')).symm z := by
  rw [LinearEquiv.eq_symm_apply, ← extendEquiv_trans hD hC hU h h', LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- `Cech.relSign` can be computed on any cell around the point. -/
theorem relSign_eq (hX : IsLocallyEuclidean n X) {C : Set X} (hC : IsOpenCell n C) (hCU : C ⊆ U)
    (hCV : C ⊆ V) {x : X} (hx : x ∈ C) : relSign hU hV a b x =
      genSign ((extendEquiv hC hU hCU).symm a) ((extendEquiv hC hV hCV).symm b) := by
  classical
  rw [relSign, genSign]
  refine if_congr ⟨?_, fun h => ⟨C, hC, hCU, hCV, hx, h⟩⟩ rfl rfl
  rintro ⟨D, hD, hDU, hDV, hxD, h⟩
  obtain ⟨E, L, hE, hxE, -, hEL, hL⟩ := hX.exists_isOpenCell_subset
    (Filter.inter_mem (hC.isOpen.mem_nhds hx) (hD.isOpen.mem_nhds hxD))
  have hEC : E ⊆ C := hEL.trans (hL.trans inter_subset_left)
  have hED : E ⊆ D := hEL.trans (hL.trans inter_subset_right)
  apply (extendEquiv hE hC hEC).symm.injective
  rw [symm_extendEquiv_trans, symm_extendEquiv_trans]
  have h' := congrArg (extendEquiv hE hD hED).symm h
  rwa [symm_extendEquiv_trans, symm_extendEquiv_trans] at h'

/-- The sign is locally constant. -/
theorem eventually_relSign_eq (hX : IsLocallyEuclidean n X) {x : X} (hxU : x ∈ U) (hxV : x ∈ V) :
    ∀ᶠ y in 𝓝 x, relSign hU hV a b y = relSign hU hV a b x := by
  obtain ⟨C, L, hC, hxC, -, hCL, hL⟩ := hX.exists_isOpenCell_subset
    (Filter.inter_mem (hU.isOpen.mem_nhds hxU) (hV.isOpen.mem_nhds hxV))
  have h := hCL.trans hL
  filter_upwards [hC.isOpen.mem_nhds hxC] with y hy
  rw [relSign_eq hX hC (h.trans inter_subset_left) (h.trans inter_subset_right) hy,
    relSign_eq hX hC (h.trans inter_subset_left) (h.trans inter_subset_right) hxC]

/-- Signs at a common point of three cells add up. -/
theorem relSign_add (hX : IsLocallyEuclidean n X) {x : X} (hxU : x ∈ U) (hxV : x ∈ V)
    (hxW : x ∈ W) (ha : IsGen a) (hb : IsGen b) (hc : IsGen c) :
    relSign hU hV a b x + relSign hV hW b c x = relSign hU hW a c x := by
  obtain ⟨C, L, hC, hxC, -, hCL, hL⟩ := hX.exists_isOpenCell_subset
    (Filter.inter_mem (hU.isOpen.mem_nhds hxU)
      (Filter.inter_mem (hV.isOpen.mem_nhds hxV) (hW.isOpen.mem_nhds hxW)))
  have h := hCL.trans hL
  have hCU : C ⊆ U := h.trans inter_subset_left
  have hCV : C ⊆ V := h.trans (inter_subset_right.trans inter_subset_left)
  have hCW : C ⊆ W := h.trans (inter_subset_right.trans inter_subset_right)
  rw [relSign_eq hX hC hCU hCV hxC, relSign_eq hX hC hCV hCW hxC, relSign_eq hX hC hCU hCW hxC]
  exact genSign_add (intCellEquiv hC) (ha.map _) (hb.map _) (hc.map _)

/-- In one cell, the sign compares the classes. -/
theorem relSign_self (hX : IsLocallyEuclidean n X) {a b : intCompact n U} {x : X} (hx : x ∈ U) :
    relSign hU hU a b x = genSign a b := by
  rw [relSign_eq hX hU subset_rfl subset_rfl hx, genSign_map (LinearEquiv.injective _)]

/-- A class and its extension have sign `0`. -/
theorem relSign_extendEquiv (hX : IsLocallyEuclidean n X) {x : X} (hx : x ∈ U) (h : U ⊆ V) :
    relSign hU hV a (extendEquiv hU hV h a) x = 0 := by
  rw [relSign_eq hX hU subset_rfl h hx, LinearEquiv.symm_apply_apply]
  have h1 : (extendEquiv hU hU subset_rfl).symm a = a := by
    rw [LinearEquiv.symm_apply_eq, extendEquiv_self]
  rw [h1, genSign_self]

/-- **Orientations from sections**: let every point `x` lie in a cell `U x`, with a generator `g x`
of `Ȟⁿ(X⁺, X⁺ − U x; ℤ)`. If the double cover given by the signs of these generators has a section
`m`, then `X` is orientable. -/
theorem isOrientable_of_isSheetSection (hX : IsLocallyEuclidean n X) {U : X → Set X}
    (hU : ∀ x, IsOpenCell n (U x)) (hxU : ∀ x, x ∈ U x) {g : ∀ x, intCompact n (U x)}
    (hg : ∀ x, IsGen (g x)) {m : X → ZMod 2}
    (hm : IsSheetSection univ (fun x y => relSign (hU x) (hU y) (g x) (g y) y) m) :
    IsOrientable ℤ n X := by
  let t : X → X → ZMod 2 := fun x y => relSign (hU x) (hU y) (g x) (g y) y
  have ht0 : ∀ x, t x x = 0 := fun x => by
    simp only [t]
    rw [relSign_self hX (hxU x), genSign_self]
  have two := CharTwo.two_eq_zero (R := ZMod 2)
  -- the defect of a generator of a cell is constant on the cell
  let s : ∀ {V : Set X}, IsOpenCell n V → intCompact n V → X → ZMod 2 := fun hV a x =>
    relSign hV (hU x) a (g x) x + m x
  have hs : ∀ {V : Set X} (hV : IsOpenCell n V) (a : intCompact n V), IsGen a →
      ∀ x ∈ V, ∀ y ∈ V, s hV a y = s hV a x := by
    intro V hV a ha x hx y hy
    refine eq_of_eventually_eq hV.isPreconnected (fun z hz => ?_) hx hy
    refine mem_nhdsWithin_of_mem_nhds ?_
    have hmz : ∀ᶠ y in 𝓝 z, t z y + m y = t z z + m z := hm z (mem_univ z)
    filter_upwards [hmz, hV.isOpen.mem_nhds hz, (hU z).isOpen.mem_nhds (hxU z),
      eventually_relSign_eq (hU := hV) (hV := hU z) (a := a) (b := g z) hX hz (hxU z)]
      with w h1 h2 h3 h4
    have h5 := relSign_add (hU := hV) (hV := hU z) (hW := hU w) hX h2 h3 (hxU w)
      ha (hg z) (hg w)
    rw [ht0] at h1
    simp only [t] at h1
    simp only [s]
    linear_combination h1 + h4 - h5
  -- every cell has a generator with defect zero
  have hex : ∀ (V : Set X) (hV : IsOpenCell n V), ∃ a : intCompact n V, IsGen a ∧
      ∀ x ∈ V, s hV a x = 0 := by
    intro V hV
    obtain ⟨a, ha⟩ : ∃ a : intCompact n V, IsGen a := ⟨_, isGen_symm_one (intCellEquiv hV)⟩
    obtain ⟨x, hx⟩ := hV.nonempty
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (s hV a x) with h0 | h1
    · exact ⟨a, ha, fun y hy => (hs hV a ha x hx y hy).trans h0⟩
    · refine ⟨-a, ha.neg, fun y hy => (hs hV _ ha.neg x hx y hy).trans ?_⟩
      have h2 := relSign_add (hU := hV) (hV := hV) (hW := hU x) hX hx hx (hxU x) ha.neg ha (hg x)
      rw [relSign_self hX hx, genSign_neg_self (intCellEquiv hV) ha] at h2
      simp only [s] at h1 ⊢
      linear_combination h1 - h2 + two
  choose ε hε hε0 using hex
  refine ⟨ε, hε, fun V V' hV hV' hVV' => ?_⟩
  obtain ⟨x, hx⟩ := hV.nonempty
  refine eq_of_genSign_eq_zero (g := extendEquiv hV hV' hVV' (ε V hV)) ?_
  have h1 := hε0 V hV x hx
  have h2 := hε0 V' hV' x (hVV' hx)
  have h3 := relSign_extendEquiv (hU := hV) (hV := hV') (a := ε V hV) hX hx hVV'
  have h4 := relSign_add (hU := hV) (hV := hV') (hW := hV') hX hx (hVV' hx) (hVV' hx) (hε V hV)
    ((hε V hV).map (extendEquiv hV hV' hVV')) (hε V' hV')
  have h5 := relSign_add (hU := hV) (hV := hV') (hW := hU x) hX hx (hVV' hx) (hxU x) (hε V hV)
    (hε V' hV') (hg x)
  rw [← relSign_self (hU := hV') hX (hVV' hx)]
  simp only [s] at h1 h2
  linear_combination h4 + h5 - h3 + h1 - h2

/-- **Trivial double covers give orientations**: a Hausdorff space that is locally Euclidean of
dimension `n` and has only trivial double covers is orientable. -/
theorem TrivialDoubleCoversOn.isOrientable (h : TrivialDoubleCoversOn (univ : Set X))
    (hX : IsLocallyEuclidean n X) : IsOrientable ℤ n X := by
  choose U hU hxU using hX
  have hX : IsLocallyEuclidean n X := fun x => ⟨U x, hU x, hxU x⟩
  have hg : ∀ x, ∃ g : intCompact n (U x), IsGen g := fun x =>
    ⟨_, isGen_symm_one (intCellEquiv (hU x))⟩
  choose g hg using hg
  obtain ⟨m, hm⟩ := h (fun x y => relSign (hU x) (hU y) (g x) (g y) y) fun x _ => by
    filter_upwards [(hU x).isOpen.mem_nhds (hxU x)] with y hy
    filter_upwards [(hU x).isOpen.mem_nhds hy, (hU y).isOpen.mem_nhds (hxU y),
      eventually_relSign_eq (hU := hU x) (hV := hU y) (a := g x) (b := g y) hX hy (hxU y)]
      with z hz hz' hz''
    have h1 := relSign_add (hU := hU x) (hV := hU y) (hW := hU z) hX hz hz' (hxU z)
      (hg x) (hg y) (hg z)
    rw [relSign_self hX (hxU y), genSign_self]
    linear_combination hz'' - h1
  exact isOrientable_of_isSheetSection hX hU hxU hg hm

end Cells

end TopComb.Cech
