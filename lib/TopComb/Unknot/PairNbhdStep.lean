module

public import TopComb.Unknot.PairNbhdChain
public import TopComb.PLMfd.Absorb

@[expose] public section

/-!
# C4: one located pair step through a chart

An elementary prism collapse `X = Y ∪ C` inside the core of a standard chart
`e : (crossBall q, coordSub q n) ≅ (U, U ∩ D)`, on a cell where `e⁻¹` is affine, satisfies expansion
invariance *relative to `D`*.

## The model input

`TopComb.S0PairStmt` is the codimension-0 supported step in a model space `ℝᵐ` with a pair
clause: it preserves the common zero set of finitely many affine functionals vanishing on the
prism. It is an **interface statement**, proved with the pair absorption
`TopComb.exists_plEquiv_absCup_of_corner` (`TopComb.s0PairStmt`).

## Main results

* `TopComb.exists_plEquiv_sublevel_glue` (**T1**): a sublevel-set equivalence on a piece `Uc ⊆ P`,
  the identity off a set `O` away from the relative frontier of `Uc`, extends by the identity.
* `TopComb.expansionInv_of_chart` (**T2**): the located pair step, from `S0PairStmt`.
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb

/-- **The supported model step with a pair clause** (the supported step with a preserved affine
subspace; interface statement, proved with the pair absorption). For an elementary prism collapse
`X = Y ∪ φ(prism)` in a compact polyhedron `P ⊆ ℝᵐ`, with the prism in the interior of `P`, an
open `W ⊇ φ(prism)`, finitely many affine functionals `g` vanishing on the prism, and a
neighbourhood function `ψ'` of `Y`: there is a neighbourhood function `ψ` of `X`, equal to `ψ'`
off `W`, such that for all small `ε` the sublevel sets are PL homeomorphic by a map that is the
identity off `W` and preserves the common zero set of the `g`. -/
def S0PairStmt : Prop :=
  ∀ (m : ℕ) (P X Y : Set (Fin m → ℝ)) (k : ℕ) (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ), IsCompactPolyhedron P → IsPrismCollapse X Y k φ a b →
    X ⊆ P → φ '' prism a b ⊆ interior P →
    ∀ (κ : Type) [Fintype κ] (g : κ → (Fin m → ℝ) →ᴬ[ℝ] ℝ),
      (∀ p ∈ prism a b, ∀ i, g i (φ p) = 0) →
    ∀ W : Set (Fin m → ℝ), IsOpen W → φ '' prism a b ⊆ W →
    ∀ ψ' : (Fin m → ℝ) → ℝ, IsNbhdFn P Y ψ' →
      ∃ ψ : (Fin m → ℝ) → ℝ, IsNbhdFn P X ψ ∧ (∀ x ∈ P, x ∉ W → ψ x = ψ' x) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ x ≤ ε} {x ∈ P | ψ' x ≤ ε},
          (∀ x : {x ∈ P | ψ x ≤ ε}, (x : Fin m → ℝ) ∉ W →
            (Φ.toHomeomorph x : Fin m → ℝ) = x) ∧
          ∀ x : {x ∈ P | ψ x ≤ ε}, ((∀ i, g i (Φ.toHomeomorph x : Fin m → ℝ) = 0) ↔ ∀ i, g i (x : Fin m → ℝ) = 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### T1: gluing a local sublevel equivalence with the identity -/

open Classical in
/-- **T1.** Let `Uc ⊆ P` be compact polyhedra and `O ⊆ Uc` a set missing the relative frontier
`Uc ∩ cl(P − Uc)`. Let `ψ_in` (PL on `Uc`) agree with `ψ_Y` (PL on `P`) on `Uc − O`, both `≥ 0`.
A PL homeomorphism `Φ` of the sublevel sets in `Uc`, the identity off `O` and preserving `D`,
extends by the identity to the sublevel sets in `P` of `ψ = Uc.piecewise ψ_in ψ_Y` and `ψ_Y`. -/
theorem exists_plEquiv_sublevel_glue {P Uc O D : Set E} {ψin ψY : E → ℝ}
    (hP : IsCompactPolyhedron P) (hUc : IsCompactPolyhedron Uc) (hUcP : Uc ⊆ P)
    (hfr : ∀ y ∈ O, y ∉ closure (P \ Uc)) (hagree : ∀ y ∈ Uc, y ∉ O → ψin y = ψY y)
    (hin : TauCeti.IsPLOn ψin Uc) (hYpl : TauCeti.IsPLOn ψY P) (hin0 : ∀ y ∈ Uc, 0 ≤ ψin y)
    (hY0 : ∀ y ∈ P, 0 ≤ ψY y) {ε : ℝ} (Φ : PLEquiv {y ∈ Uc | ψin y ≤ ε} {y ∈ Uc | ψY y ≤ ε})
    (hΦO : ∀ y : {y ∈ Uc | ψin y ≤ ε}, (y : E) ∉ O → (Φ.toHomeomorph y : E) = y)
    (hΦD : ∀ y : {y ∈ Uc | ψin y ≤ ε}, (Φ.toHomeomorph y : E) ∈ D ↔ (y : E) ∈ D) :
    ∃ Φ' : PLEquiv {y ∈ P | Uc.piecewise ψin ψY y ≤ ε} {y ∈ P | ψY y ≤ ε},
      ∀ y, (Φ'.toHomeomorph y : E) ∈ D ↔ (y : E) ∈ D := by
  classical
  set Q := closure (P \ Uc) with hQdef
  have hQ : IsCompactPolyhedron Q := hP.closure_sdiff hUc
  have hQP : Q ⊆ P := closure_minimal sdiff_subset hP.isCompact.isClosed
  have hPUQ : P = Uc ∪ Q := by
    apply Subset.antisymm
    · intro y hy
      by_cases hyU : y ∈ Uc
      · exact Or.inl hyU
      · exact Or.inr (subset_closure ⟨hy, hyU⟩)
    · exact union_subset hUcP hQP
  set ψ := Uc.piecewise ψin ψY with hψdef
  have hψU : ∀ y ∈ Uc, ψ y = ψin y := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hψQ : ∀ y ∈ Q, ψ y = ψY y := fun y hy => by
    by_cases hyU : y ∈ Uc
    · rw [hψU y hyU]
      exact hagree y hyU fun hyO => hfr y hyO hy
    · exact piecewise_eq_of_notMem _ _ _ hyU
  set X₂ := {y ∈ Q | ψY y ≤ ε}
  have hX₁ : IsCompactPolyhedron {y ∈ Uc | ψin y ≤ ε} :=
    isCompactPolyhedron_sublevel hUc hin hin0 ε
  have hX₂ : IsCompactPolyhedron X₂ :=
    isCompactPolyhedron_sublevel hQ (hYpl.mono hQP) (fun y hy => hY0 y (hQP hy)) ε
  obtain ⟨Φ₀, hΦ₁, hΦ₂⟩ := PLEquiv.exists_union (Y₁ := {y ∈ Uc | ψY y ≤ ε}) (Y₂ := X₂) hX₁ hX₂ Φ
    (PLEquiv.refl X₂)
    (fun y h₁ h₂ => by
      have hyO : y ∉ O := fun hyO => hfr y hyO h₂.1
      rw [hΦO ⟨y, h₁⟩ hyO]; rfl)
    (fun y hy => by
      have hyO : y ∉ O := fun hyO => hfr y hyO hy.2.1
      have h₁ : y ∈ {y ∈ Uc | ψin y ≤ ε} := ⟨hy.1.1, by rw [hagree y hy.1.1 hyO]; exact hy.1.2⟩
      exact ⟨y, h₁, ⟨hy.2.1, hy.2.2⟩, by rw [hΦO ⟨y, h₁⟩ hyO]⟩)
  have hdom : {y ∈ Uc | ψin y ≤ ε} ∪ X₂ = {y ∈ P | ψ y ≤ ε} := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact ⟨hUcP hy.1, by rw [hψU y hy.1]; exact hy.2⟩
      · exact ⟨hQP hy.1, by rw [hψQ y hy.1]; exact hy.2⟩
    · rintro ⟨hyP, hyε⟩
      rcases (hPUQ ▸ hyP : y ∈ Uc ∪ Q) with hyU | hyQ
      · exact Or.inl ⟨hyU, by rw [← hψU y hyU]; exact hyε⟩
      · exact Or.inr ⟨hyQ, by rw [← hψQ y hyQ]; exact hyε⟩
  have hcod : {y ∈ Uc | ψY y ≤ ε} ∪ X₂ = {y ∈ P | ψY y ≤ ε} := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact ⟨hUcP hy.1, hy.2⟩
      · exact ⟨hQP hy.1, hy.2⟩
    · rintro ⟨hyP, hyε⟩
      rcases (hPUQ ▸ hyP : y ∈ Uc ∪ Q) with hyU | hyQ
      · exact Or.inl ⟨hyU, hyε⟩
      · exact Or.inr ⟨hyQ, hyε⟩
  have hmem : ∀ y : {y ∈ P | ψ y ≤ ε}, (y : E) ∈ {y ∈ Uc | ψin y ≤ ε} ∪ X₂ := fun y => by
    rw [hdom]; exact y.2
  have hcast : ∀ y : {y ∈ P | ψ y ≤ ε},
      ((Φ₀.cast hdom hcod).toHomeomorph y : E) = Φ₀.toHomeomorph ⟨y, hmem y⟩ :=
    fun y => PLEquiv.cast_apply _ _ _ _
  refine ⟨Φ₀.cast hdom hcod, fun y => ?_⟩
  rw [hcast]
  rcases hmem y with hy | hy
  · rw [show (⟨y, hmem y⟩ : ({y ∈ Uc | ψin y ≤ ε} ∪ X₂ : Set E)) = ⟨y, Or.inl hy⟩ from rfl,
      hΦ₁ y hy]
    exact hΦD ⟨y, hy⟩
  · rw [show (⟨y, hmem y⟩ : ({y ∈ Uc | ψin y ≤ ε} ∪ X₂ : Set E)) = ⟨y, Or.inr hy⟩ from rfl,
      hΦ₂ y hy]
    rfl

/-! ### T2: the located pair step through a chart -/

section Chart

variable {q : ℕ}

/-- The closed `ℓ¹` ball of radius `r`. -/
def l1Ball (q : ℕ) (r : ℝ) : Set (Fin q → ℝ) := {p | l1Norm p ≤ r}

theorem isCompactPolyhedron_l1Ball {r : ℝ} (hr : 0 < r) : IsCompactPolyhedron (l1Ball q r) := by
  have : l1Ball q r = (fun p : Fin q → ℝ => r • p) '' crossBall q := by
    ext p
    constructor
    · intro hp
      refine ⟨r⁻¹ • p, ?_, by simp [smul_smul, hr.ne']⟩
      rw [mem_crossBall, l1Norm_smul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr, mul_one]
      exact hp
    · rintro ⟨p, hp, rfl⟩
      show l1Norm (r • p) ≤ r
      rw [l1Norm_smul, abs_of_pos hr]
      nlinarith [mem_crossBall.1 hp, l1Norm_nonneg p]
  rw [this]
  exact (isCompactPolyhedron_crossBall q).image (isPLOn_continuousAffineMap
    (r • ContinuousLinearMap.id ℝ (Fin q → ℝ)).toContinuousAffineMap _)

/-- `coordSub` is the common zero set of the coordinates of index `≥ n`. -/
theorem mem_coordSub_iff_proj {n : ℕ} (p : Fin q → ℝ) :
    p ∈ coordSub q n ↔ ∀ i : {i : Fin q // n ≤ (i : ℕ)},
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) (i : Fin q)).toContinuousAffineMap
        p = 0 :=
  ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

end Chart

open Classical in
/-- `ψ = Uc.piecewise ψin ψY` is PL on `P` when `ψin = ψY` on `Uc − O` and `O` misses the
relative frontier. -/
theorem isPLOn_piecewise_glue {P Uc O : Set E} {ψin ψY : E → ℝ} (hP : IsCompactPolyhedron P)
    (hUc : IsCompactPolyhedron Uc) (hUcP : Uc ⊆ P) (hfr : ∀ y ∈ O, y ∉ closure (P \ Uc))
    (hagree : ∀ y ∈ Uc, y ∉ O → ψin y = ψY y) (hin : TauCeti.IsPLOn ψin Uc) (hYpl : TauCeti.IsPLOn ψY P) :
    TauCeti.IsPLOn (Uc.piecewise ψin ψY) P := by
  set Q := closure (P \ Uc)
  have hQ : IsCompactPolyhedron Q := hP.closure_sdiff hUc
  have hQP : Q ⊆ P := closure_minimal sdiff_subset hP.isCompact.isClosed
  have hPUQ : P = Uc ∪ Q := by
    apply Subset.antisymm
    · intro y hy
      by_cases hyU : y ∈ Uc
      · exact Or.inl hyU
      · exact Or.inr (subset_closure ⟨hy, hyU⟩)
    · exact union_subset hUcP hQP
  rw [hPUQ]
  refine isPLOn_union hUc hQ (hin.congr fun y hy => piecewise_eq_of_mem _ _ _ hy)
    ((hYpl.mono hQP).congr fun y hy => ?_)
  by_cases hyU : y ∈ Uc
  · rw [piecewise_eq_of_mem _ _ _ hyU]
    exact hagree y hyU fun hyO => hfr y hyO hy
  · exact piecewise_eq_of_notMem _ _ _ hyU

/-- **T2, the located pair step.** Let `e : (crossBall q, coordSub q n) ≅ (U, U ∩ D)` be a chart
with `U ⊆ P` a neighbourhood in `P` of the image of the open model ball, and `A` an affine map with
`e⁻¹ = A` on `U ∩ Δ`. An elementary prism collapse `X = Y ∪ φ(prism)` whose prism lies in `D`, in
`Δ`, and in the image of the `ℓ¹` ball of radius `1/4`, satisfies expansion invariance relative
to `D` (given `S0PairStmt`). -/
theorem expansionInv_of_chart (hS0 : S0PairStmt) {q n : ℕ} {P D U X Y Δ : Set E}
    (hP : IsCompactPolyhedron P) (hD : IsCompactPolyhedron D) (hDP : D ⊆ P)
    (e : PLEquiv (crossBall q) U) (hUP : U ⊆ P) (heD : e.MapsPair (coordSub q n) D)
    (hopen : ∀ p : crossBall q, l1Norm (p : Fin q → ℝ) < 1 → U ∈ 𝓝[P] (e.toHomeomorph p : E))
    (A : E →ᴬ[ℝ] (Fin q → ℝ))
    (hA : ∀ y : U, (y : E) ∈ Δ → (e.toHomeomorph.symm y : Fin q → ℝ) = A y)
    {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (hc : IsPrismCollapse X Y k φ a b)
    (hCD : φ '' prism a b ⊆ D) (hCΔ : φ '' prism a b ⊆ Δ)
    (hCcore : ∀ p ∈ prism a b, ∃ z : crossBall q, l1Norm (z : Fin q → ℝ) ≤ 1 / 4 ∧
      (e.toHomeomorph z : E) = φ p) :
    ExpansionInv P X Y D := by
  classical
  obtain ⟨had, hinj, hYc, hXeq, hkept⟩ := hc
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hgU : ∀ y (hy : y ∈ U), g y = (e.toHomeomorph.symm ⟨y, hy⟩ : (Fin q → ℝ)) := fun y hy => hge ⟨y, hy⟩
  have hfB : ∀ p (hp : p ∈ crossBall q), f p = (e.toHomeomorph ⟨p, hp⟩ : E) := fun p hp =>
    hfe ⟨p, hp⟩
  have hgB : ∀ y ∈ U, g y ∈ crossBall q := fun y hy => by rw [hgU y hy]; exact Subtype.coe_prop _
  have hfU : ∀ p ∈ crossBall q, f p ∈ U := fun p hp => by rw [hfB p hp]; exact Subtype.coe_prop _
  have hfg : ∀ y ∈ U, f (g y) = y := fun y hy => by
    rw [hfB _ (hgB y hy)]
    have : (⟨g y, hgB y hy⟩ : crossBall q) = e.toHomeomorph.symm ⟨y, hy⟩ := Subtype.ext (hgU y hy)
    rw [this]; simp
  have hgf : ∀ p ∈ crossBall q, g (f p) = p := fun p hp => by
    rw [hgU _ (hfU p hp)]
    have : (⟨f p, hfU p hp⟩ : U) = e.toHomeomorph ⟨p, hp⟩ := Subtype.ext (hfB p hp)
    rw [this]; simp
  -- the prism in the chart
  have hCU : ∀ p ∈ prism a b, φ p ∈ U := fun p hp => by
    obtain ⟨z, -, hz⟩ := hCcore p hp
    rw [← hz]; exact Subtype.coe_prop _
  have hgC : ∀ p ∈ prism a b, g (φ p) = A (φ p) := fun p hp => by
    rw [hgU _ (hCU p hp)]
    exact hA ⟨_, hCU p hp⟩ (hCΔ ⟨p, hp, rfl⟩)
  have hgCball : ∀ p ∈ prism a b, l1Norm (g (φ p)) ≤ 1 / 4 := fun p hp => by
    obtain ⟨z, hz, hzφ⟩ := hCcore p hp
    rw [← hzφ, hgU _ (by rw [hzφ]; exact hCU p hp)]
    simpa using hz
  set φ' : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] (Fin q → ℝ) := A.toAffineMap.comp φ with hφ'
  have hφ'p : ∀ p ∈ prism a b, φ' p = g (φ p) := fun p hp => by
    rw [hgC p hp]; rfl
  set Y' : Set (Fin q → ℝ) := {p ∈ crossBall q | f p ∈ Y} with hY'
  set X' : Set (Fin q → ℝ) := Y' ∪ φ' '' prism a b with hX'
  have hginj : ∀ y ∈ U, ∀ y' ∈ U, g y = g y' → y = y' := fun y hy y' hy' h => by
    rw [← hfg y hy, h, hfg y' hy']
  have hcm : IsPrismCollapse X' Y' k φ' a b := by
    refine ⟨had, fun p hp p' hp' h => hinj hp hp' (hginj _ (hCU p hp) _ (hCU p' hp')
      (by rw [← hφ'p p hp, ← hφ'p p' hp', h])), ?_, rfl, ?_⟩
    · exact (hf.continuousOn.preimage_isClosed_of_isClosed
        (isCompactPolyhedron_crossBall q).isCompact.isClosed hYc)
    · ext z
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hzB, hzY⟩
        rw [hφ'p p hp, hfg _ (hCU p hp)] at hzY
        obtain ⟨p', hp', hpp'⟩ : φ p ∈ φ '' prismKept a b := hkept ▸ ⟨⟨p, hp, rfl⟩, hzY⟩
        have := hinj hp'.1 hp hpp'
        subst this
        exact ⟨p', hp', hφ'p p' hp'.1 ▸ rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hpφ : φ p ∈ φ '' prism a b ∩ Y := hkept ▸ ⟨p, hp, rfl⟩
        refine ⟨⟨p, hp.1, rfl⟩, ?_, ?_⟩
        · rw [hφ'p p hp.1]; exact hgB _ (hCU p hp.1)
        · rw [hφ'p p hp.1, hfg _ (hCU p hp.1)]; exact hpφ.2
  have hX'B : X' ⊆ crossBall q := by
    rintro z (hz | ⟨p, hp, rfl⟩)
    · exact hz.1
    · rw [hφ'p p hp]; exact hgB _ (hCU p hp)
  have hC'int : φ' '' prism a b ⊆ interior (crossBall q) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [interior_crossBall, mem_ofPred_eq, hφ'p p hp]
    linarith [hgCball p hp]
  have hgvan : ∀ p ∈ prism a b, ∀ i : {i : Fin q // n ≤ (i : ℕ)},
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) (i : Fin q)).toContinuousAffineMap
        (φ' p) = 0 := fun p hp => by
    rw [← mem_coordSub_iff_proj, hφ'p p hp, hgU _ (hCU p hp), ← heD]
    simpa using hCD ⟨p, hp, rfl⟩
  set W' : Set (Fin q → ℝ) := {p | l1Norm p < 1 / 2}
  have hW'o : IsOpen W' := isOpen_lt continuous_l1Norm continuous_const
  have hCW' : φ' '' prism a b ⊆ W' := by
    rintro _ ⟨p, hp, rfl⟩
    show l1Norm _ < 1 / 2
    rw [hφ'p p hp]; linarith [hgCball p hp]
  set Uc : Set E := f '' l1Ball q (3 / 4)
  have hBB : l1Ball q (3 / 4) ⊆ crossBall q := fun p hp => by
    show l1Norm p ≤ 1; linarith [show l1Norm p ≤ 3 / 4 from hp]
  have hUc : IsCompactPolyhedron Uc :=
    (isCompactPolyhedron_l1Ball (by norm_num)).image (hf.mono hBB)
  have hUcU : Uc ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact hfU p (hBB hp)
  have hmemUc : ∀ y ∈ U, (y ∈ Uc ↔ l1Norm (g y) ≤ 3 / 4) := fun y hy => by
    constructor
    · rintro ⟨p, hp, rfl⟩; rw [hgf p (hBB hp)]; exact hp
    · intro h; exact ⟨g y, h, hfg y hy⟩
  set O : Set E := f '' W' ∩ Uc
  have hfr : ∀ y ∈ O, y ∉ closure (P \ Uc) := by
    rintro y ⟨⟨p, hp, rfl⟩, hyUc⟩ hcl
    have hp' : p ∈ crossBall q := by
      show l1Norm p ≤ 1; linarith [show l1Norm p < 1 / 2 from hp]
    have hUn := hopen ⟨p, hp'⟩ (by show l1Norm p < 1; linarith [show l1Norm p < 1 / 2 from hp])
    rw [← hfB p hp'] at hUn
    -- `{w | l1Norm (g w) < 3/4}` is open in `U`
    have hgc : ContinuousOn g U := hg.continuousOn
    obtain ⟨V, hVo, hpV, hVU⟩ : ∃ V : Set E, IsOpen V ∧ f p ∈ V ∧ V ∩ U ⊆ Uc := by
      obtain ⟨V, hVo, hV⟩ := (continuousOn_iff'.1 hgc) {z | l1Norm z < 3 / 4}
        (isOpen_lt continuous_l1Norm continuous_const)
      refine ⟨V, hVo, ?_, fun w hw => ?_⟩
      · have : f p ∈ g ⁻¹' {z | l1Norm z < 3 / 4} ∩ U :=
          ⟨by show l1Norm (g (f p)) < 3 / 4; rw [hgf p hp']; linarith [show l1Norm p < 1 / 2 from hp],
            hfU p hp'⟩
        rw [hV] at this; exact this.1
      · have : w ∈ g ⁻¹' {z | l1Norm z < 3 / 4} ∩ U := by rw [hV]; exact ⟨hw.1, hw.2⟩
        exact (hmemUc w hw.2).2 (le_of_lt this.1)
    obtain ⟨V', hV'U, hV'⟩ : ∃ V', V' ∩ P ⊆ U ∧ IsOpen V' ∧ f p ∈ V' := by
      obtain ⟨V', hV'o, hpV', hV'U⟩ := mem_nhdsWithin.1 hUn
      exact ⟨V', hV'U, hV'o, hpV'⟩
    obtain ⟨w, hwV, hwPU⟩ := mem_closure_iff.1 hcl (V ∩ V') (hVo.inter hV'.1) ⟨hpV, hV'.2⟩
    exact hwPU.2 (hVU ⟨hwV.1, hV'U ⟨hwV.2, hwPU.1⟩⟩)
  have hψmodel : ∀ ψY : E → ℝ, IsNbhdFn P Y ψY →
      IsNbhdFn (crossBall q) Y' (fun p => ψY (f p)) := fun ψY hψY =>
    ⟨hψY.1.comp hf (fun p hp => hUP (hfU p hp)), fun p hp => hψY.2.1 _ (hUP (hfU p hp)),
      fun p hp => by
        rw [hψY.2.2 _ (hUP (hfU p hp))]
        exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩⟩
  intro ψX ψY hψX hψY
  obtain ⟨ψm, hψm, hψmW, hev⟩ := hS0 q (crossBall q) X' Y' k φ' a b
    (isCompactPolyhedron_crossBall q) hcm hX'B hC'int {i : Fin q // n ≤ (i : ℕ)}
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ)
      (i : Fin q)).toContinuousAffineMap) hgvan W' hW'o hCW' _ (hψmodel ψY hψY)
  set ψin : E → ℝ := fun y => ψm (g y) with hψin
  have hagree : ∀ y ∈ Uc, y ∉ O → ψin y = ψY y := fun y hy hyO => by
    have hyU := hUcU hy
    have hgW : g y ∉ W' := fun hW => hyO ⟨⟨g y, hW, hfg y hyU⟩, hy⟩
    show ψm (g y) = ψY y
    rw [hψmW _ (hgB y hyU) hgW, hfg y hyU]
  have hin : TauCeti.IsPLOn ψin Uc := hψm.1.comp (hg.mono hUcU) (fun y hy => hgB y (hUcU hy))
  have hin0 : ∀ y ∈ Uc, 0 ≤ ψin y := fun y hy => hψm.2.1 _ (hgB y (hUcU hy))
  have hψpl : TauCeti.IsPLOn (Uc.piecewise ψin ψY) P :=
    isPLOn_piecewise_glue hP hUc (hUcU.trans hUP) hfr hagree hin hψY.1
  have hCUc : φ '' prism a b ⊆ Uc := by
    rintro _ ⟨p, hp, rfl⟩; rw [hmemUc _ (hCU p hp)]; linarith [hgCball p hp]
  have hgX : ∀ y ∈ U, (g y ∈ X' ↔ y ∈ X) := fun y hy => by
    rw [hXeq]
    constructor
    · rintro (h | ⟨p, hp, hpy⟩)
      · exact Or.inl (by rw [← hfg y hy]; exact h.2)
      · right
        refine ⟨p, hp, ?_⟩
        rw [hφ'p p hp] at hpy
        exact hginj _ (hCU p hp) _ hy hpy
    · rintro (h | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨hgB _ hy, by rw [hfg _ hy]; exact h⟩
      · exact Or.inr ⟨p, hp, hφ'p p hp⟩
  have hψ : IsNbhdFn P X (Uc.piecewise ψin ψY) := by
    refine ⟨hψpl, fun y hy => ?_, fun y hy => ?_⟩
    · by_cases hyU : y ∈ Uc
      · rw [piecewise_eq_of_mem _ _ _ hyU]; exact hin0 y hyU
      · rw [piecewise_eq_of_notMem _ _ _ hyU]; exact hψY.2.1 y hy
    · by_cases hyU : y ∈ Uc
      · rw [piecewise_eq_of_mem _ _ _ hyU]
        show ψm (g y) = 0 ↔ y ∈ X
        rw [hψm.2.2 _ (hgB y (hUcU hyU)), hgX y (hUcU hyU)]
      · rw [piecewise_eq_of_notMem _ _ _ hyU, hψY.2.2 y hy, hXeq]
        exact ⟨Or.inl, fun h => h.resolve_right fun hC => hyU (hCUc hC)⟩
  have hC1 := eventually_exists_sublevel_plEquiv_rel hP hψX.1 hψ.1 hψX.2.1 hψ.2.1
    (fun y hy => by rw [hψX.2.2 y hy, hψ.2.2 y hy]) (V := fun _ : Unit => D) (fun _ => hD)
    (fun _ => hDP)
  filter_upwards [hC1, hev] with ε ⟨Φ1, h1⟩ ⟨Φm, hΦmW, hΦmg⟩
  -- the model map preserves the ball of radius `3/4`
  have hinvW : ∀ z : {x ∈ crossBall q | ψY (f x) ≤ ε}, (z : Fin q → ℝ) ∉ W' →
      (Φm.toHomeomorph.symm z : Fin q → ℝ) = z := fun z hz => by
    have hzdom : (z : Fin q → ℝ) ∈ {x ∈ crossBall q | ψm x ≤ ε} :=
      ⟨z.2.1, by rw [hψmW _ z.2.1 hz]; exact z.2.2⟩
    have h2 : Φm.toHomeomorph ⟨z, hzdom⟩ = z := Subtype.ext (hΦmW ⟨z, hzdom⟩ hz)
    have h3 : Φm.toHomeomorph.symm z = ⟨z, hzdom⟩ := Φm.toHomeomorph.symm_apply_eq.2 h2.symm
    rw [h3]
  have hl1 : ∀ x : {x ∈ crossBall q | ψm x ≤ ε},
      (l1Norm (Φm.toHomeomorph x : Fin q → ℝ) ≤ 3 / 4 ↔ l1Norm (x : Fin q → ℝ) ≤ 3 / 4) :=
    fun x => by
    by_cases hx : (x : Fin q → ℝ) ∈ W'
    · have hΦx : (Φm.toHomeomorph x : Fin q → ℝ) ∈ W' := by
        by_contra hn
        have := hinvW (Φm.toHomeomorph x) hn
        rw [Homeomorph.symm_apply_apply] at this
        rw [this] at hx
        exact hn hx
      have a1 : l1Norm (x : Fin q → ℝ) < 1 / 2 := hx
      have a2 : l1Norm (Φm.toHomeomorph x : Fin q → ℝ) < 1 / 2 := hΦx
      constructor <;> intro <;> linarith
    · rw [hΦmW x hx]
  set Bm : Set (Fin q → ℝ) := {p | p ∈ crossBall q ∧ ψm p ≤ ε ∧ l1Norm p ≤ 3 / 4}
  set Bm' : Set (Fin q → ℝ) := {p | p ∈ crossBall q ∧ ψY (f p) ≤ ε ∧ l1Norm p ≤ 3 / 4}
  have hball : Φm.MapsPair Bm Bm' := fun x =>
    ⟨fun h => ⟨x.2.1, x.2.2, (hl1 x).1 h.2.2⟩,
      fun h => ⟨(Φm.toHomeomorph x).2.1, (Φm.toHomeomorph x).2.2, (hl1 x).2 h.2.2⟩⟩
  let Φm' := Φm.restrictPair (A := Bm) (B := Bm') (fun p hp => ⟨hp.1, hp.2.1⟩) (fun p hp => ⟨hp.1, hp.2.1⟩) hball
  have hge' : ∀ p : crossBall q, g (e.toHomeomorph p : E) = p := fun p => by
    rw [← hfB p p.2]; exact hgf p p.2
  have hmapA : e.MapsPair Bm {y ∈ Uc | ψin y ≤ ε} := fun p => by
    show ((e.toHomeomorph p : E) ∈ Uc ∧ ψm (g (e.toHomeomorph p)) ≤ ε) ↔
      ((p : Fin q → ℝ) ∈ crossBall q ∧ ψm p ≤ ε ∧ l1Norm (p : Fin q → ℝ) ≤ 3 / 4)
    rw [hmemUc _ (e.toHomeomorph p).2, hge' p]
    exact ⟨fun h => ⟨p.2, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
  have hmapB : e.MapsPair Bm' {y ∈ Uc | ψY y ≤ ε} := fun p => by
    show ((e.toHomeomorph p : E) ∈ Uc ∧ ψY (e.toHomeomorph p) ≤ ε) ↔
      ((p : Fin q → ℝ) ∈ crossBall q ∧ ψY (f p) ≤ ε ∧ l1Norm (p : Fin q → ℝ) ≤ 3 / 4)
    rw [hmemUc _ (e.toHomeomorph p).2, hge' p, hfB p p.2]
    exact ⟨fun h => ⟨p.2, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
  let eA := e.restrictPair (A := Bm) (B := {y ∈ Uc | ψin y ≤ ε}) (fun p hp => hp.1) (fun y hy => hUcU hy.1) hmapA
  let eB := e.restrictPair (A := Bm') (B := {y ∈ Uc | ψY y ≤ ε}) (fun p hp => hp.1) (fun y hy => hUcU hy.1) hmapB
  let Φin := eA.symm.trans (Φm'.trans eB)
  have heB : ∀ x : Bm', (eB.toHomeomorph x : E) = e.toHomeomorph ⟨x, x.2.1⟩ := fun x =>
    PLEquiv.restrictPair_apply _ _ _ _ x
  have hΦm' : ∀ x : Bm, (Φm'.toHomeomorph x : Fin q → ℝ) =
      Φm.toHomeomorph ⟨x, ⟨x.2.1, x.2.2.1⟩⟩ := fun x => PLEquiv.restrictPair_apply _ _ _ _ x
  have heA : ∀ y : {y ∈ Uc | ψin y ≤ ε}, (eA.toHomeomorph.symm y : Fin q → ℝ) = g y := fun y => by
    have h := PLEquiv.restrictPair_apply e (A := Bm) (B := {y ∈ Uc | ψin y ≤ ε}) (fun p hp => hp.1) (fun y hy => hUcU hy.1) hmapA
      (eA.toHomeomorph.symm y)
    have h' : (eA.toHomeomorph (eA.toHomeomorph.symm y) : E) = y := by simp
    rw [h'] at h
    rw [h, hge']
  have hΦin : ∀ y : {y ∈ Uc | ψin y ≤ ε}, (Φin.toHomeomorph y : E) =
      e.toHomeomorph ⟨Φm.toHomeomorph ⟨g y, hgB _ (hUcU y.2.1), y.2.2⟩,
        (Φm.toHomeomorph _).2.1⟩ := by
    intro y
    show (eB.toHomeomorph (Φm'.toHomeomorph (eA.toHomeomorph.symm y)) : E) = _
    rw [heB]
    congr 2
    apply Subtype.ext
    rw [hΦm']
    congr 2
    exact Subtype.ext (heA y)
  have hΦO : ∀ y : {y ∈ Uc | ψin y ≤ ε}, (y : E) ∉ O → (Φin.toHomeomorph y : E) = y := by
    intro y hyO
    have hyU : (y : E) ∈ U := hUcU y.2.1
    have hgW : g y ∉ W' := fun hW => hyO ⟨⟨g y, hW, hfg _ hyU⟩, y.2.1⟩
    rw [hΦin]
    have := hΦmW ⟨g y, hgB _ hyU, y.2.2⟩ hgW
    rw [← hfB _ (Φm.toHomeomorph _).2.1, this, hfg _ hyU]
  have hΦD : ∀ y : {y ∈ Uc | ψin y ≤ ε}, (Φin.toHomeomorph y : E) ∈ D ↔ (y : E) ∈ D := by
    intro y
    have hyU : (y : E) ∈ U := hUcU y.2.1
    rw [hΦin, heD, mem_coordSub_iff_proj, hΦmg, ← mem_coordSub_iff_proj]
    have h2 := heD ⟨g y, hgB _ hyU⟩
    rw [← h2, ← hfB _ (hgB _ hyU), hfg _ hyU]
  obtain ⟨Φ', hΦ'⟩ := exists_plEquiv_sublevel_glue hP hUc (hUcU.trans hUP) hfr hagree hin hψY.1
    hin0 hψY.2.1 Φin hΦO hΦD
  refine ⟨Φ1.trans Φ', fun x => ?_⟩
  show (Φ'.toHomeomorph (Φ1.toHomeomorph x) : E) ∈ D ↔ _
  rw [hΦ', h1 ()]

end TopComb
