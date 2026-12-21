module

public import TopComb.GCW.CellAttachment
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Attaching equivariant cells preserves the Hausdorff property

T. tom Dieck, *Transformation Groups*, II(1.4) (Exercise II.1.17.7): if `B` is obtained from a
closed Hausdorff subspace `A` by attaching equivariant cells `G/H_j × Dⁿ` (closed subgroups `H_j`),
then `B` is Hausdorff (`TopComb.GCellAttachment.t2Space`).

Open subsets of `B` are built from the pushout description:

* `cellSet O`, the image of subsets `O j` of `G × int Dⁿ` that are open and saturated for the
  right action of `H_j`; its complement in `B` is closed (`IsCellOpen.isClosed_diff`);
* the radial thickening `thicken U` of a subset `U` of `A` with closed complement in `A`: `U`
  together with the points `g • φ_j x` of the cells with `1/2 < |x| < 1` whose radial projection
  `g • φ_j (x / |x|)` lies in `U`. It meets `A` in `U`, has closed complement in `B`
  (`isClosed_diff_thicken`), and thickenings of disjoint sets are disjoint (`disjoint_thicken`).

Two points of `A` are separated by the thickenings of disjoint neighbourhoods in `A`, a point of
`A` and a point of an open cell by the part of the cells above and below some radius, and two
points of open cells by the Hausdorff property of `G/H_j × int Dⁿ`. The thickening is also the step
of the proof that relative `G`-CW complexes with Hausdorff base are Hausdorff, tom Dieck II(1.6)(i).
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace TopComb

universe u v w

/-- The radial projection `x ↦ x / |x|` of the cube onto its boundary (and `0 ↦ 0`). -/
def CubeDisk.radial {n : ℕ} (x : CubeDisk n) : CubeDisk n :=
  ⟨‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    by_cases hx : ‖(x : Fin n → ℝ)‖ = 0
    · simp [hx]
    · rw [inv_mul_cancel₀ hx]⟩

theorem CubeDisk.norm_radial {n : ℕ} {x : CubeDisk n} (hx : ‖(x : Fin n → ℝ)‖ ≠ 0) :
    ‖((CubeDisk.radial x : CubeDisk n) : Fin n → ℝ)‖ = 1 := by
  simp only [CubeDisk.radial, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ hx

theorem CubeDisk.radial_of_norm_eq_one {n : ℕ} {x : CubeDisk n} (hx : ‖(x : Fin n → ℝ)‖ = 1) :
    CubeDisk.radial x = x :=
  Subtype.ext (by simp [CubeDisk.radial, hx])

theorem CubeDisk.continuousOn_radial (n : ℕ) :
    ContinuousOn (CubeDisk.radial (n := n)) {x | ‖(x : Fin n → ℝ)‖ ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hv : Continuous fun x : {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ ≠ 0} ↦
      ((x : CubeDisk n) : Fin n → ℝ) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_norm.comp hv).inv₀ fun x ↦ x.2).smul hv |>.subtype_mk _

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)

/-! ### Images of saturated open subsets of the open cells -/

/-- The image of subsets `O j ⊆ G × Dⁿ` under the characteristic maps. -/
def cellSet (O : c.ι → Set (G × CubeDisk n)) : Set X :=
  {y | ∃ j, ∃ p ∈ O j, c.cellMap j p = y}

/-- Subsets `O j ⊆ G × int Dⁿ` that are open and saturated for the right action of `H_j`. -/
structure IsCellOpen (O : c.ι → Set (G × CubeDisk n)) : Prop where
  isOpen : ∀ j, IsOpen (O j)
  norm_lt : ∀ j, ∀ p ∈ O j, ‖(p.2 : Fin n → ℝ)‖ < 1
  mul_mem : ∀ j, ∀ p ∈ O j, ∀ h ∈ c.isotropy j, (p.1 * h, p.2) ∈ O j

variable {c}

theorem IsCellOpen.cellMap_mem_iff {O : c.ι → Set (G × CubeDisk n)} (hO : c.IsCellOpen O) {j : c.ι}
    {p : G × CubeDisk n} : c.cellMap j p ∈ c.cellSet O ↔ p ∈ O j := by
  refine ⟨?_, fun hp ↦ ⟨j, p, hp, rfl⟩⟩
  rintro ⟨j', p', hp', hpp'⟩
  rcases CubeDisk.norm_lt_one_or_eq_one p.2 with hp | hp
  · obtain ⟨rfl, h2, h3⟩ := c.injective (hO.norm_lt j' p' hp') hp hpp'
    have := hO.mul_mem j' p' hp' _ h3
    rwa [mul_inv_cancel_left, h2] at this
  · refine absurd ((c.cellMap_mem_base_iff j p).2 hp) ?_
    rw [← hpp', c.cellMap_mem_base_iff]
    exact (hO.norm_lt j' p' hp').ne

theorem cellSet_subset (O : c.ι → Set (G × CubeDisk n)) : c.cellSet O ⊆ B := by
  rintro _ ⟨j, p, -, rfl⟩
  exact c.cellMap_mem j p

theorem IsCellOpen.disjoint_base {O : c.ι → Set (G × CubeDisk n)} (hO : c.IsCellOpen O) :
    Disjoint (c.cellSet O) A := by
  rw [disjoint_left]
  rintro _ ⟨j, p, hp, rfl⟩ h
  exact (hO.norm_lt j p hp).ne ((c.cellMap_mem_base_iff j p).1 h)

theorem IsCellOpen.disjoint {O O' : c.ι → Set (G × CubeDisk n)} (hO' : c.IsCellOpen O')
    (h : ∀ j, Disjoint (O j) (O' j)) :
    Disjoint (c.cellSet O) (c.cellSet O') := by
  rw [disjoint_left]
  rintro _ ⟨j, p, hp, rfl⟩ h'
  exact disjoint_left.1 (h j) hp (hO'.cellMap_mem_iff.1 h')

/-- A set made of `A` and the images of `O j` has closed complement in `B` if each
`{|x| = 1} ∪ O j` is open. -/
theorem IsCellOpen.isClosed_diff_union {O : c.ι → Set (G × CubeDisk n)} (hO : c.IsCellOpen O)
    (hopen : ∀ j, IsOpen ({p : G × CubeDisk n | ‖(p.2 : Fin n → ℝ)‖ = 1} ∪ O j)) :
    IsClosed (B \ (A ∪ c.cellSet O)) := by
  refine c.isClosed_diff_of (by rw [sdiff_eq_empty.2 subset_union_left]; exact isClosed_empty)
    fun j ↦ ?_
  convert hopen j using 1
  ext p
  exact or_congr (c.cellMap_mem_base_iff j p) hO.cellMap_mem_iff

theorem IsCellOpen.isClosed_diff {O : c.ι → Set (G × CubeDisk n)} (hO : c.IsCellOpen O)
    (hA : IsClosed A) : IsClosed (B \ c.cellSet O) := by
  refine c.isClosed_diff_of ?_ fun j ↦ ?_
  · rwa [sdiff_eq_left.2 hO.disjoint_base.symm]
  · convert hO.isOpen j using 1
    ext p
    exact hO.cellMap_mem_iff

/-- Translating the group element by an element of the isotropy group does not change the
characteristic map. -/
theorem cellMap_eq_of_inv_mul_mem {j : c.ι} {g g' : G} (h : g⁻¹ * g' ∈ c.isotropy j)
    (x : CubeDisk n) : c.cellMap j (g', x) = c.cellMap j (g, x) := by
  change g' • c.charMap j x = g • c.charMap j x
  conv_rhs => rw [← c.smul_charMap j _ h x, smul_smul, mul_inv_cancel_left]

/-! ### Radial thickening -/

variable (c) in
/-- The radial thickening of a subset `U ⊆ A` into the cells. -/
def thicken (U : Set X) : Set X :=
  U ∪ {y | ∃ j, ∃ p : G × CubeDisk n, 1 / 2 < ‖(p.2 : Fin n → ℝ)‖ ∧ ‖(p.2 : Fin n → ℝ)‖ < 1 ∧
    c.cellMap j p = y ∧ c.cellMap j (p.1, CubeDisk.radial p.2) ∈ U}

theorem subset_thicken (U : Set X) : U ⊆ c.thicken U := subset_union_left

theorem cellMap_mem_thicken_iff {U : Set X} (hU : U ⊆ A) {j : c.ι} {p : G × CubeDisk n} :
    c.cellMap j p ∈ c.thicken U ↔
      1 / 2 < ‖(p.2 : Fin n → ℝ)‖ ∧ c.cellMap j (p.1, CubeDisk.radial p.2) ∈ U := by
  rcases CubeDisk.norm_lt_one_or_eq_one p.2 with hp | hp
  · constructor
    · rintro (h | ⟨j', p', h1, h2, h3, h4⟩)
      · exact absurd (hU h) ((c.cellMap_mem_base_iff j p).not.2 hp.ne)
      · obtain ⟨rfl, h5, h6⟩ := c.injective h2 hp h3
        refine ⟨h5 ▸ h1, ?_⟩
        rw [← h5, c.cellMap_eq_of_inv_mul_mem h6]
        exact h4
    · rintro ⟨h1, h2⟩
      exact .inr ⟨j, p, h1, hp, rfl, h2⟩
  · rw [CubeDisk.radial_of_norm_eq_one hp, hp]
    refine ⟨fun h ↦ ⟨by norm_num, ?_⟩, fun h ↦ .inl h.2⟩
    rcases h with h | ⟨j', p', -, h2, h3, -⟩
    · exact h
    · refine absurd ((c.cellMap_mem_base_iff j p).2 hp) ?_
      rw [← h3, c.cellMap_mem_base_iff]
      exact h2.ne

theorem thicken_inter_base {U : Set X} (hU : U ⊆ A) : c.thicken U ∩ A = U := by
  refine Subset.antisymm ?_ fun y hy ↦ ⟨subset_thicken U hy, hU hy⟩
  rintro y ⟨h | ⟨j, p, -, h2, rfl, -⟩, hyA⟩
  · exact h
  · exact absurd hyA ((c.cellMap_mem_base_iff j p).not.2 h2.ne)

theorem thicken_subset {U : Set X} (hU : U ⊆ A) : c.thicken U ⊆ B := by
  rintro y (h | ⟨j, p, -, -, rfl, -⟩)
  exacts [c.subset (hU h), c.cellMap_mem j p]

theorem disjoint_thicken {U V : Set X} (hU : U ⊆ A) (hV : V ⊆ A) (h : Disjoint U V) :
    Disjoint (c.thicken U) (c.thicken V) := by
  rw [disjoint_left]
  intro y hyU hyV
  by_cases hyA : y ∈ A
  · rw [← c.thicken_inter_base hU] at h
    rw [← c.thicken_inter_base hV] at h
    exact disjoint_left.1 h ⟨hyU, hyA⟩ ⟨hyV, hyA⟩
  · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq y (c.thicken_subset hU hyU) hyA
    have h1 := (c.cellMap_mem_thicken_iff hU (p := (g, x))).1 hyU
    have h2 := (c.cellMap_mem_thicken_iff hV (p := (g, x))).1 hyV
    exact disjoint_left.1 h h1.2 h2.2

/-- The thickening of a subset of `A` with closed complement in `A` has closed complement in
`B`. -/
theorem isClosed_diff_thicken [ContinuousSMul G X] {U : Set X} (hU : U ⊆ A)
    (hUA : IsClosed (A \ U)) : IsClosed (B \ c.thicken U) := by
  refine c.isClosed_diff_of ?_ fun j ↦ ?_
  · have : A \ c.thicken U = A \ U := by
      ext y
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (subset_thicken U h)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      intro h
      exact h2 (c.thicken_inter_base hU ▸ ⟨h, h1⟩)
    rwa [this]
  · have : {p : G × CubeDisk n | c.cellMap j p ∈ c.thicken U} =
        {p : G × CubeDisk n | 1 / 2 < ‖(p.2 : Fin n → ℝ)‖} ∩
          (fun p : G × CubeDisk n ↦ c.cellMap j (p.1, CubeDisk.radial p.2)) ⁻¹' (A \ U)ᶜ := by
      ext p
      simp only [mem_ofPred_eq, c.cellMap_mem_thicken_iff hU, mem_inter_iff, mem_preimage,
        mem_compl_iff, mem_sdiff, not_and, not_not]
      refine and_congr_right fun hp ↦ ⟨fun h _ ↦ h, fun h ↦ h ?_⟩
      rw [c.cellMap_mem_base_iff]
      exact CubeDisk.norm_radial (by intro h0; norm_num [h0] at hp)
    rw [this]
    refine ContinuousOn.isOpen_inter_preimage ?_ ?_ hUA.isOpen_compl
    · refine (c.continuous_cellMap j).comp_continuousOn
        (continuous_fst.continuousOn.prodMk ((CubeDisk.continuousOn_radial n).comp
          continuous_snd.continuousOn fun p hp ↦ ?_))
      intro h0
      simp only [mem_ofPred_eq, h0] at hp
      norm_num at hp
    · exact isOpen_lt continuous_const (continuous_norm.comp
        (continuous_subtype_val.comp continuous_snd))

/-! ### Separating points -/

section Separation

variable [ContinuousSMul G X]

/-- Two subsets of `X` with closed complements in `B`, separating two points. -/
def Separates (B : Set X) (x y : X) : Prop :=
  ∃ U V : Set X, x ∈ U ∧ y ∈ V ∧ Disjoint U V ∧ IsClosed (B \ U) ∧ IsClosed (B \ V)

theorem Separates.symm {x y : X} (h : Separates B x y) : Separates B y x := by
  obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V, U, h2, h1, h3.symm, h5, h4⟩

variable (c)
include c

theorem separates_of_mem_base [T2Space A] {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hA : IsClosed A) : Separates B x y := by
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    t2_separation (show (⟨x, hx⟩ : A) ≠ ⟨y, hy⟩ from fun h ↦ hxy (congrArg Subtype.val h))
  have himg : ∀ w : Set A, IsOpen w → (↑) '' w ⊆ A ∧ IsClosed (A \ (↑) '' w) := by
    intro w hw
    refine ⟨by rintro _ ⟨a, -, rfl⟩; exact a.2, ?_⟩
    have : A \ (↑) '' w = (↑) '' wᶜ := by
      ext z
      refine ⟨fun ⟨hz, hzw⟩ ↦ ⟨⟨z, hz⟩, fun h ↦ hzw ⟨_, h, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, fun ⟨a', ha', h⟩ ↦ ha (Subtype.ext h ▸ ha')⟩
    rw [this]
    exact hA.isClosedMap_subtype_val _ hw.isClosed_compl
  obtain ⟨hu1, hu2⟩ := himg u hu
  obtain ⟨hv1, hv2⟩ := himg v hv
  refine ⟨c.thicken ((↑) '' u), c.thicken ((↑) '' v), c.subset_thicken _ ⟨_, hxu, rfl⟩,
    c.subset_thicken _ ⟨_, hyv, rfl⟩, c.disjoint_thicken hu1 hv1 ?_,
    c.isClosed_diff_thicken hu1 hu2, c.isClosed_diff_thicken hv1 hv2⟩
  exact (disjoint_image_iff Subtype.val_injective).2 huv

omit [ContinuousSMul G X] in
theorem separates_of_mem_base_of_notMem {x y : X} (hx : x ∈ A) (hy : y ∈ B) (hyA : y ∉ A)
    (hA : IsClosed A) : Separates B x y := by
  obtain ⟨j₀, g₀, z₀, hz₀, rfl⟩ := c.exists_eq y hy hyA
  set ρ : ℝ := (‖(z₀ : Fin n → ℝ)‖ + 1) / 2
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ0 : ‖(z₀ : Fin n → ℝ)‖ < ρ := by simp only [ρ]; linarith
  have hcont : Continuous fun p : G × CubeDisk n ↦ ‖((p.2 : CubeDisk n) : Fin n → ℝ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  let Oin : c.ι → Set (G × CubeDisk n) := fun j ↦ {p | j = j₀ ∧ ‖(p.2 : Fin n → ℝ)‖ < ρ}
  let Oout : c.ι → Set (G × CubeDisk n) :=
    fun _ ↦ {p | ρ < ‖(p.2 : Fin n → ℝ)‖ ∧ ‖(p.2 : Fin n → ℝ)‖ < 1}
  have hin : c.IsCellOpen Oin := by
    refine ⟨fun j ↦ ?_, fun j p hp ↦ hp.2.trans hρ1, fun j p hp h _ ↦ hp⟩
    by_cases hj : j = j₀
    · simpa [Oin, hj] using isOpen_lt hcont continuous_const
    · simp [Oin, hj]
  have hout : c.IsCellOpen Oout :=
    ⟨fun j ↦ (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const),
      fun j p hp ↦ hp.2, fun j p hp h _ ↦ hp⟩
  refine ⟨A ∪ c.cellSet Oout, c.cellSet Oin, .inl hx, ⟨j₀, (g₀, z₀), ⟨rfl, hρ0⟩, rfl⟩, ?_,
    hout.isClosed_diff_union fun j ↦ ?_, hin.isClosed_diff hA⟩
  · refine disjoint_union_left.2 ⟨hin.disjoint_base.symm, hin.disjoint fun j ↦ ?_⟩
    rw [disjoint_left]
    exact fun p hp1 hp2 ↦ (lt_asymm hp1.1 hp2.2)
  · convert isOpen_lt continuous_const hcont using 1
    ext p
    simp only [Oout, mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · rw [h]
        exact hρ1
      · exact h.1
    · intro h
      rcases CubeDisk.norm_lt_one_or_eq_one p.2 with h' | h'
      exacts [.inr ⟨h, h'⟩, .inl h']

omit [ContinuousSMul G X] in
theorem separates_of_notMem [IsTopologicalGroup G] {x y : X} (hx : x ∈ B) (hxA : x ∉ A)
    (hy : y ∈ B) (hyA : y ∉ A) (hxy : x ≠ y) (hA : IsClosed A) : Separates B x y := by
  obtain ⟨j₁, g₁, z₁, hz₁, rfl⟩ := c.exists_eq x hx hxA
  obtain ⟨j₂, g₂, z₂, hz₂, rfl⟩ := c.exists_eq y hy hyA
  have hcont : Continuous fun p : G × CubeDisk n ↦ ‖((p.2 : CubeDisk n) : Fin n → ℝ)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  by_cases hj : j₁ = j₂
  · subst hj
    have : IsClosed (c.isotropy j₁ : Set G) := c.isClosed_isotropy j₁
    let q : G × CubeDisk n → (G ⧸ c.isotropy j₁) × CubeDisk n := fun p ↦ (p.1, p.2)
    have hq : Continuous q := (QuotientGroup.continuous_mk.comp continuous_fst).prodMk
      continuous_snd
    have hne : q (g₁, z₁) ≠ q (g₂, z₂) := by
      intro h
      simp only [q, Prod.mk.injEq, QuotientGroup.eq] at h
      exact hxy (by rw [← h.2]; exact (c.cellMap_eq_of_inv_mul_mem h.1 z₁).symm)
    obtain ⟨P₁, P₂, hP₁, hP₂, h₁, h₂, hP⟩ := t2_separation hne
    let O : Set ((G ⧸ c.isotropy j₁) × CubeDisk n) → c.ι → Set (G × CubeDisk n) :=
      fun P j ↦ {p | j = j₁ ∧ ‖(p.2 : Fin n → ℝ)‖ < 1 ∧ q p ∈ P}
    have hO : ∀ P, IsOpen P → c.IsCellOpen (O P) := by
      intro P hP
      refine ⟨fun j ↦ ?_, fun j p hp ↦ hp.2.1, fun j p hp h hh ↦ ?_⟩
      · by_cases hj : j = j₁
        · simp only [O, hj, true_and]
          exact (isOpen_lt hcont continuous_const).inter (hP.preimage hq)
        · simp [O, hj]
      · obtain ⟨rfl, h1, h2⟩ := hp
        refine ⟨rfl, h1, ?_⟩
        simpa [q, QuotientGroup.mk_mul_of_mem _ hh] using h2
    refine ⟨c.cellSet (O P₁), c.cellSet (O P₂), ⟨j₁, (g₁, z₁), ⟨rfl, hz₁, h₁⟩, rfl⟩,
      ⟨j₁, (g₂, z₂), ⟨rfl, hz₂, h₂⟩, rfl⟩, (hO P₂ hP₂).disjoint fun j ↦ ?_,
      (hO P₁ hP₁).isClosed_diff hA, (hO P₂ hP₂).isClosed_diff hA⟩
    rw [disjoint_left]
    exact fun p hp1 hp2 ↦ disjoint_left.1 hP hp1.2.2 hp2.2.2
  · let O : c.ι → c.ι → Set (G × CubeDisk n) := fun j' j ↦ {p | j = j' ∧ ‖(p.2 : Fin n → ℝ)‖ < 1}
    have hO : ∀ j', c.IsCellOpen (O j') := by
      intro j'
      refine ⟨fun j ↦ ?_, fun j p hp ↦ hp.2, fun j p hp h _ ↦ hp⟩
      by_cases hj : j = j'
      · simpa [O, hj] using isOpen_lt hcont continuous_const
      · simp [O, hj]
    refine ⟨c.cellSet (O j₁), c.cellSet (O j₂), ⟨j₁, (g₁, z₁), ⟨rfl, hz₁⟩, rfl⟩,
      ⟨j₂, (g₂, z₂), ⟨rfl, hz₂⟩, rfl⟩, (hO j₂).disjoint fun j ↦ ?_,
      (hO j₁).isClosed_diff hA, (hO j₂).isClosed_diff hA⟩
    rw [disjoint_left]
    exact fun p hp1 hp2 ↦ hj (hp1.1.symm.trans hp2.1)

/-- Any two distinct points of `B` are separated by subsets with closed complements in `B`. -/
theorem separates [IsTopologicalGroup G] [T2Space A] (hA : IsClosed A) {x y : X} (hx : x ∈ B)
    (hy : y ∈ B) (hxy : x ≠ y) : Separates B x y := by
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · exact c.separates_of_mem_base hxA hyA hxy hA
  · exact c.separates_of_mem_base_of_notMem hxA hy hyA hA
  · exact (c.separates_of_mem_base_of_notMem hyA hx hxA hA).symm
  · exact c.separates_of_notMem hx hxA hy hyA hxy hA

/-- **tom Dieck II(1.4)** (Exercise II.1.17.7): attaching equivariant cells (with closed isotropy
groups) to a closed Hausdorff subspace gives a Hausdorff space. -/
theorem t2Space [IsTopologicalGroup G] (hA : IsClosed A) [T2Space A] : T2Space B := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨U, V, hxU, hyV, hUV, hU, hV⟩ :=
    c.separates hA x.2 y.2 fun h ↦ hxy (Subtype.ext h)
  refine ⟨(↑) ⁻¹' (B \ U)ᶜ, (↑) ⁻¹' (B \ V)ᶜ, hU.isOpen_compl.preimage continuous_subtype_val,
    hV.isOpen_compl.preimage continuous_subtype_val, fun h ↦ h.2 hxU, fun h ↦ h.2 hyV, ?_⟩
  rw [disjoint_left]
  intro z hzU hzV
  have h1 : (z : X) ∈ U := by
    by_contra h
    exact hzU ⟨z.2, h⟩
  have h2 : (z : X) ∈ V := by
    by_contra h
    exact hzV ⟨z.2, h⟩
  exact disjoint_left.1 hUV h1 h2

end Separation

end GCellAttachment

end TopComb
