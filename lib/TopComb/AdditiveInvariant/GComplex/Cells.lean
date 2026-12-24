module

public import TopComb.GCW.Quotient
public import TopComb.GCW.RelSubcomplex
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The cells of a `G`-complex do not depend on the presentation

A relative `G`-CW complex (`TopComb.RelGCWComplex`) stores its skeleta; the cells are those of a
chosen presentation. This file shows that the open cells, their number, and the conjugacy classes
of their isotropy groups are determined by the skeleta, so that cells can be counted (T. tom Dieck,
*Transformation Groups*, IV(1.2)).

* `GCellAttachment.exists_subset_openCell`: a nonempty preconnected subset of `B ∖ A` lies in one
  open cell, for a presentation of `B` as obtained from the closed set `A` by attaching cells.
* `GCellAttachment.exists_equiv`: an equivariant map `f` which restricts to a homeomorphism from
  `B' ∖ A'` onto a union of open cells of `B ∖ A` induces a bijection of the open cells of the first
  attachment with these open cells of the second; it preserves the conjugacy classes of the isotropy
  groups. For `f = id` this is the independence of the presentation.
* `RelGCWComplex.Cells`: the type `Σ n, K.cell n` of all cells, with `Cells.openCell` and the
  conjugacy class `Cells.type` of the isotropy group.
* `RelGCWComplex.cellSum w = ∑ (-1)ⁿ w(H)`, the sum over the cells `G/H × Dⁿ`, for a function `w` on
  conjugacy classes of subgroups, and its transport along bijections of cells.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace TopComb

universe u v w w' u'

/-- The interior of the cube is preconnected. -/
theorem CubeDisk.isPreconnected_interior (n : ℕ) :
    IsPreconnected {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ < 1} := by
  have h : PreconnectedSpace (ball (0 : Fin n → ℝ) 1) :=
    Subtype.preconnectedSpace (convex_ball (0 : Fin n → ℝ) 1).isPreconnected
  have : {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ < 1} =
      range (Set.inclusion (ball_subset_closedBall (x := (0 : Fin n → ℝ)) (ε := 1))) := by
    ext x
    refine ⟨fun hx ↦ ⟨⟨x, mem_ball_zero_iff.2 hx⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact mem_ball_zero_iff.1 y.2
  rw [this]
  exact isPreconnected_range (continuous_inclusion _)

variable {G : Type v} {X : Type u} {X' : Type u'} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace X'] [MulAction G X']

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)

/-- The stabilizer of a point of an open cell. -/
theorem smul_eq_self_iff (j : c.ι) {g a : G} {x : CubeDisk n} (hx : ‖(x : Fin n → ℝ)‖ < 1) :
    a • g • c.charMap j x = g • c.charMap j x ↔ g⁻¹ * a * g ∈ c.isotropy j := by
  rw [smul_smul, eq_comm, c.smul_charMap_eq_iff hx hx]
  simp [mul_assoc]

/-- The complement in `B` of a union of open cells is closed. -/
theorem isClosed_diff_iUnion_openCell (hA : IsClosed A) (J : Set c.ι) :
    IsClosed (B \ ⋃ j ∈ J, c.openCell j) := by
  refine c.isClosed_diff_of ?_ fun j ↦ ?_
  · have : A \ ⋃ j ∈ J, c.openCell j = A := by
      refine sdiff_eq_left.2 (disjoint_iUnion₂_right.2 fun j _ ↦ ?_)
      exact (c.openCell_disjoint_base j).symm
    rwa [this]
  · by_cases hj : j ∈ J
    · have : {p : G × CubeDisk n | c.cellMap j p ∈ ⋃ j ∈ J, c.openCell j} =
          {p | ‖((p.2 : CubeDisk n) : Fin n → ℝ)‖ < 1} := by
        ext p
        constructor
        · intro hp
          obtain ⟨j', -, hp⟩ := mem_iUnion₂.1 hp
          refine (CubeDisk.norm_lt_one_or_eq_one p.2).resolve_right fun h ↦ ?_
          exact disjoint_left.1 (c.openCell_disjoint_base j') hp ((c.cellMap_mem_base_iff j p).2 h)
        · exact fun hp ↦ mem_iUnion₂.2 ⟨j, hj, c.smul_charMap_mem_openCell j p.1 hp⟩
      rw [this]
      exact isOpen_lt (by fun_prop) continuous_const
    · have : {p : G × CubeDisk n | c.cellMap j p ∈ ⋃ j ∈ J, c.openCell j} = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp ↦ ?_
        obtain ⟨j', hj', hp⟩ := mem_iUnion₂.1 hp
        rcases CubeDisk.norm_lt_one_or_eq_one p.2 with h | h
        · exact hj ((c.mem_openCell_iff_of_norm_lt_one h).1 hp ▸ hj')
        · exact disjoint_left.1 (c.openCell_disjoint_base j') hp ((c.cellMap_mem_base_iff j p).2 h)
      rw [this]
      exact isOpen_empty

/-- A nonempty preconnected subset of `B ∖ A` lies in one open cell. -/
theorem exists_subset_openCell (hA : IsClosed A) {S : Set X} (hS : IsPreconnected S)
    (hne : S.Nonempty) (hSB : S ⊆ B \ A) : ∃ j, S ⊆ c.openCell j := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨j, hj⟩ := c.exists_mem_openCell (hSB hy).1 (hSB hy).2
  refine ⟨j, fun z hz ↦ ?_⟩
  by_contra hzj
  obtain ⟨j', hj'⟩ := c.exists_mem_openCell (hSB hz).1 (hSB hz).2
  have hne : j' ≠ j := fun h ↦ hzj (h ▸ hj')
  obtain ⟨x, hx, hx1, hx2⟩ := hS _ _
    (c.isClosed_diff_iUnion_openCell hA {j}).isOpen_compl
    (c.isClosed_diff_iUnion_openCell hA {j}ᶜ).isOpen_compl
    (fun x hx ↦ by
      obtain ⟨i, hi⟩ := c.exists_mem_openCell (hSB hx).1 (hSB hx).2
      by_cases h : i = j
      · exact .inl fun h' ↦ h'.2 (mem_iUnion₂.2 ⟨i, h, hi⟩)
      · exact .inr fun h' ↦ h'.2 (mem_iUnion₂.2 ⟨i, h, hi⟩))
    ⟨y, hy, fun h' ↦ h'.2 (mem_iUnion₂.2 ⟨j, rfl, hj⟩)⟩
    ⟨z, hz, fun h' ↦ h'.2 (mem_iUnion₂.2 ⟨j', hne, hj'⟩)⟩
  have h1 : x ∈ ⋃ j' ∈ ({j} : Set c.ι), c.openCell j' := by
    by_contra h
    exact hx1 ⟨(hSB hx).1, h⟩
  have h2 : x ∈ ⋃ j' ∈ ({j}ᶜ : Set c.ι), c.openCell j' := by
    by_contra h
    exact hx2 ⟨(hSB hx).1, h⟩
  obtain ⟨i, rfl, hi⟩ := mem_iUnion₂.1 h1
  obtain ⟨i', hi', hi''⟩ := mem_iUnion₂.1 h2
  exact disjoint_left.1 (c.disjoint_openCell (Ne.symm hi')) hi hi''

variable {A' B' : Set X'} (d : GCellAttachment.{u', v, w'} G A' B' n)

/-- An equivariant map continuous on `B' ∖ A'` with values in `B ∖ A` maps each open cell into an
open cell. -/
theorem exists_image_openCell_subset (hA : IsClosed A) {f : X' → X}
    (hf : ContinuousOn f (B' \ A')) (hfG : ∀ (g : G), ∀ x ∈ B' \ A', f (g • x) = g • f x)
    (hfB : MapsTo f (B' \ A') (B \ A)) (i : d.ι) : ∃ j, f '' d.openCell i ⊆ c.openCell j := by
  set T : Set (CubeDisk n) := {x | ‖(x : Fin n → ℝ)‖ < 1}
  have hT : MapsTo (d.charMap i) T (B' \ A') := fun x hx ↦
    ⟨d.charMap_mem i x, d.charMap_notMem_base i x hx⟩
  obtain ⟨j, hj⟩ := c.exists_subset_openCell hA (S := (fun x ↦ f (d.charMap i x)) '' T)
    ((CubeDisk.isPreconnected_interior n).image _
      (hf.comp (d.charMap i).continuous.continuousOn hT))
    ⟨_, CubeDisk.center n, by simp [T], rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hfB (hT hx))
  refine ⟨j, ?_⟩
  rintro _ ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
  rw [hfG g _ (hT hx)]
  exact c.smul_mem_openCell_iff.2 (hj ⟨x, hx, rfl⟩)

/-- **Cells are determined by the skeleta.** Let `f` be an equivariant map which restricts to a
homeomorphism, with inverse `r`, from `B' ∖ A'` onto a union `P ⊆ B ∖ A` of open cells of `c`. Then
`f` maps the open cells of `d` bijectively to the open cells of `c` in `P`, and corresponding cells
have conjugate isotropy groups. -/
theorem exists_equiv (hA : IsClosed A) (hA' : IsClosed A') {f : X' → X} {r : X → X'} {P : Set X}
    (hf : ContinuousOn f (B' \ A')) (hr : ContinuousOn r P)
    (hfG : ∀ (g : G), ∀ x ∈ B' \ A', f (g • x) = g • f x)
    (hfP : f '' (B' \ A') = P) (hrf : ∀ x ∈ B' \ A', r (f x) = x) (hPB : P ⊆ B \ A)
    (hP : ∀ j, (c.openCell j ∩ P).Nonempty → c.openCell j ⊆ P) :
    ∃ e : d.ι ≃ {j : c.ι // c.openCell j ⊆ P}, ∀ i, f '' d.openCell i = c.openCell (e i) ∧
      OrbitType.mk (d.isotropy i) = OrbitType.mk (c.isotropy (e i)) := by
  have hopen : ∀ i, d.openCell i ⊆ B' \ A' := fun i x hx ↦
    ⟨d.openCell_subset i hx, disjoint_left.1 (d.openCell_disjoint_base i) hx⟩
  have hPG : ∀ (g : G), ∀ y ∈ P, g • y ∈ P ∧ r (g • y) = g • r y := by
    intro g y hy
    rw [← hfP] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hgx : g • x ∈ B' \ A' := ⟨d.smul_mem hx.1, fun h ↦ hx.2 (d.smul_mem_base_iff.1 h)⟩
    rw [← hfG g x hx, hrf _ hgx, hrf _ hx]
    exact ⟨hfP ▸ ⟨_, hgx, rfl⟩, rfl⟩
  have hrP : ∀ y ∈ P, r y ∈ B' \ A' ∧ f (r y) = y := by
    intro y hy
    rw [← hfP] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hrf x hx]
    exact ⟨hx, rfl⟩
  choose e he using fun i ↦ c.exists_image_openCell_subset d hA hf hfG
    (fun x hx ↦ hPB (hfP ▸ ⟨x, hx, rfl⟩)) i
  have heP : ∀ i, c.openCell (e i) ⊆ P := fun i ↦ hP _ (by
    obtain ⟨x, hx⟩ := d.openCell_nonempty i
    exact ⟨f x, he i ⟨x, hx, rfl⟩, hfP ▸ ⟨x, hopen i hx, rfl⟩⟩)
  -- the inverse maps open cells in `P` into open cells
  have hback : ∀ j, c.openCell j ⊆ P → ∃ i, r '' c.openCell j ⊆ d.openCell i := by
    intro j hj
    set T : Set (CubeDisk n) := {x | ‖(x : Fin n → ℝ)‖ < 1}
    have hT : MapsTo (c.charMap j) T P := fun x hx ↦
      hj (by simpa using c.smul_charMap_mem_openCell j 1 hx)
    obtain ⟨i, hi⟩ := d.exists_subset_openCell hA' (S := (fun x ↦ r (c.charMap j x)) '' T)
      ((CubeDisk.isPreconnected_interior n).image _
        (hr.comp (c.charMap j).continuous.continuousOn hT))
      ⟨_, CubeDisk.center n, by simp [T], rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact (hrP _ (hT hx)).1)
    refine ⟨i, ?_⟩
    rintro _ ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
    rw [(hPG g _ (hT hx)).2]
    exact d.smul_mem_openCell_iff.2 (hi ⟨x, hx, rfl⟩)
  have himg : ∀ i, f '' d.openCell i = c.openCell (e i) := by
    intro i
    refine Subset.antisymm (he i) fun y hy ↦ ?_
    obtain ⟨i', hi'⟩ := hback _ (heP i)
    obtain ⟨x, hx⟩ := d.openCell_nonempty i
    have hxi' : x ∈ d.openCell i' := by
      have := hi' ⟨f x, he i ⟨x, hx, rfl⟩, rfl⟩
      rwa [hrf x (hopen i hx)] at this
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (d.disjoint_openCell hne) hx hxi'
    exact ⟨r y, hi' ⟨y, hy, rfl⟩, (hrP y (heP i hy)).2⟩
  refine ⟨Equiv.ofBijective (fun i ↦ ⟨e i, heP i⟩) ⟨fun i i' h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩,
    fun i ↦ ⟨himg i, ?_⟩⟩
  · have h' : e i = e i' := congrArg Subtype.val h
    obtain ⟨x, hx⟩ := d.openCell_nonempty i
    have h1 : f x ∈ f '' d.openCell i' := by
      rw [himg, ← h', ← himg]
      exact ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hxx'⟩ := h1
    have : x' = x := by rw [← hrf x' (hopen i' hx'), hxx', hrf x (hopen i hx)]
    by_contra hne
    exact disjoint_left.1 (d.disjoint_openCell hne) hx (this ▸ hx')
  · obtain ⟨i, hi⟩ := hback j hj
    refine ⟨i, Subtype.ext ?_⟩
    obtain ⟨y, hy⟩ := c.openCell_nonempty j
    have h1 : y ∈ c.openCell (e i) := by
      rw [← himg]
      exact ⟨r y, hi ⟨y, hy, rfl⟩, (hrP y (hj hy)).2⟩
    by_contra hne
    exact disjoint_left.1 (c.disjoint_openCell hne) h1 hy
  · set y := d.charMap i (CubeDisk.center n)
    have hy : y ∈ d.openCell i := by
      simpa using d.smul_charMap_mem_openCell i 1 (x := CubeDisk.center n) (by simp)
    obtain ⟨g, x, hx, hgx⟩ := he i ⟨y, hy, rfl⟩
    refine (OrbitType.mk_eq_mk_iff).2 (Subgroup.isConjugate_symm ⟨g, ?_⟩)
    ext a
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have h1 : (MulAut.conj g)⁻¹ • a = g⁻¹ * a * g := by
      rw [← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    have h2 : a • f y = f y ↔ g⁻¹ * a * g ∈ c.isotropy (e i) := by
      rw [← hgx]
      exact c.smul_eq_self_iff (e i) hx
    have h3 : a • y = y ↔ a ∈ d.isotropy i := by
      have := d.smul_eq_self_iff i (g := 1) (a := a) (x := CubeDisk.center n) (by simp)
      simpa using this
    change (MulAut.conj g)⁻¹ • a ∈ c.isotropy (e i) ↔ _
    rw [h1, ← h2, ← h3, ← hfG a y (hopen i hy)]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hay : a • y ∈ B' \ A' := hopen i (d.smul_mem_openCell_iff.2 hy)
    rw [← hrf _ hay, h, hrf _ (hopen i hy)]

end GCellAttachment

namespace RelGCWComplex

variable {C D : Set X} (K : RelGCWComplex G C D)

/-- All cells of a relative `G`-complex, of all dimensions. -/
abbrev Cells : Type u := Σ n, K.cell n

variable {K}

/-- The dimension `n` of the cell `G/H × Dⁿ`. -/
abbrev Cells.dim (p : K.Cells) : ℕ := p.1

/-- The open cell. -/
def Cells.openCell (p : K.Cells) : Set X := K.openCell p.1 p.2

/-- The type `(H)` of the cell `G/H × Dⁿ`, the conjugacy class of `H`. -/
def Cells.type (p : K.Cells) : OrbitType G := OrbitType.mk (K.isotropy p.1 p.2)

theorem Cells.openCell_nonempty (p : K.Cells) : p.openCell.Nonempty :=
  (K.cells p.1).openCell_nonempty p.2

theorem Cells.disjoint_openCell {p q : K.Cells} (h : p ≠ q) : Disjoint p.openCell q.openCell :=
  K.disjoint_openCell h

theorem Cells.eq_of_mem {p q : K.Cells} {x : X} (hp : x ∈ p.openCell) (hq : x ∈ q.openCell) :
    p = q := by
  by_contra h
  exact disjoint_left.1 (Cells.disjoint_openCell h) hp hq

theorem Cells.openCell_injective : Function.Injective (Cells.openCell (K := K)) := fun p q h ↦ by
  obtain ⟨x, hx⟩ := p.openCell_nonempty
  exact Cells.eq_of_mem hx (h ▸ hx)

/-- The type of a cell is the conjugacy class of the stabilizer of each point of the open cell. -/
theorem Cells.type_eq_of_mem {p : K.Cells} {x : X} (hx : x ∈ p.openCell) :
    p.type = OrbitType.mk (MulAction.stabilizer G x) := by
  obtain ⟨g, y, hy, rfl⟩ := hx
  refine OrbitType.mk_eq_mk_iff.2 ⟨g, ?_⟩
  ext a
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAction.mem_stabilizer_iff,
    (K.cells p.1).smul_eq_self_iff p.2 hy, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]

variable (K)

/-- The sum `∑ (-1)ⁿ w(H)` over the cells `G/H × Dⁿ` of a relative `G`-complex, for a function `w`
on conjugacy classes of subgroups. It is meaningful for complexes with finitely many cells. -/
def cellSum {M : Type*} [AddCommGroup M] (w : OrbitType G → M) : M :=
  ∑ᶠ p : K.Cells, (-1 : ℤ) ^ p.dim • w p.type

variable {K}

/-- Transport of cell sums along a bijection of cells preserving dimensions and types. -/
theorem cellSum_congr {C' D' : Set X'} {K' : RelGCWComplex G C' D'} (e : K.Cells ≃ K'.Cells)
    (hdim : ∀ p, (e p).dim = p.dim) (htype : ∀ p, (e p).type = p.type) {M : Type*}
    [AddCommGroup M] (w : OrbitType G → M) : K.cellSum w = K'.cellSum w :=
  finsum_eq_of_bijective e e.bijective fun p ↦ by rw [hdim, htype]

/-- **Comparison of cells.** Let `f` be an equivariant map such that, for every `n`, it restricts to
a homeomorphism (with inverse `r`) from `X'_n ∖ X'_{n-1}` onto the part of `X_n ∖ X_{n-1}` in an
invariant set `P` which contains every open cell it meets. Then the cells of `K'` correspond
bijectively to the cells of `K` in `P`. -/
theorem exists_cellsEquiv {C' D' : Set X'} (K' : RelGCWComplex G C' D') (f : X' → X) (r : X → X')
    (P : Set X) (hf : ∀ n, ContinuousOn f (K'.skeletonLT (n + 1) \ K'.skeletonLT n))
    (hr : ∀ n, ContinuousOn r ((K.skeletonLT (n + 1) \ K.skeletonLT n) ∩ P))
    (hfG : ∀ (g : G) x, x ∉ D' → f (g • x) = g • f x)
    (hfP : ∀ n, f '' (K'.skeletonLT (n + 1) \ K'.skeletonLT n) =
      (K.skeletonLT (n + 1) \ K.skeletonLT n) ∩ P)
    (hrf : ∀ x, x ∉ D' → r (f x) = x)
    (hP : ∀ p : K.Cells, (p.openCell ∩ P).Nonempty → p.openCell ⊆ P) :
    ∃ e : K'.Cells ≃ {p : K.Cells // p.openCell ⊆ P}, ∀ p, (e p).1.dim = p.dim ∧
      (e p).1.type = p.type ∧ f '' p.openCell = (e p).1.openCell := by
  have hsub : ∀ n (j : K.cell n), K.openCell n j ⊆ K.skeletonLT (n + 1) \ K.skeletonLT n :=
    fun n j x hx ↦ ⟨K.openCell_subset_skeletonLT n j hx,
      disjoint_left.1 (K.disjoint_openCell_skeletonLT le_rfl j) hx⟩
  choose e he using fun n ↦ (K.cells n).exists_equiv (K'.cells n) (K.isClosed_skeletonLT n)
    (K'.isClosed_skeletonLT n) (hf n) (hr n)
    (fun g x hx ↦ hfG g x fun h ↦ hx.2 (K'.base_subset_skeletonLT n h)) (hfP n)
    (fun x hx ↦ hrf x fun h ↦ hx.2 (K'.base_subset_skeletonLT n h)) inter_subset_left
    (fun j ⟨x, hx, hx'⟩ ↦ subset_inter (hsub n j) (hP ⟨n, j⟩ ⟨x, hx, hx'.2⟩))
  let e₁ : ∀ n, K'.cell n ≃ {j : K.cell n // K.openCell n j ⊆ P} := fun n ↦
    (e n).trans (Equiv.subtypeEquivRight fun j ↦
      ⟨fun h ↦ h.trans inter_subset_right, fun h ↦ subset_inter (hsub n j) h⟩)
  let e₂ : (Σ n, {j : K.cell n // K.openCell n j ⊆ P}) ≃ {p : K.Cells // p.openCell ⊆ P} :=
    { toFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      invFun := fun q ↦ ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨(Equiv.sigmaCongrRight e₁).trans e₂,
    fun ⟨n, j⟩ ↦ ⟨rfl, (he n j).2.symm, (he n j).1⟩⟩

/-- **Independence of the presentation.** Two relative `G`-complexes in the same space with the
same skeleta have the same open cells, of the same dimensions and types. -/
theorem exists_cellsEquiv_of_skeletonLT_eq {C' D' : Set X} (K' : RelGCWComplex G C' D')
    (h : ∀ n, K'.skeletonLT n = K.skeletonLT n) :
    ∃ e : K'.Cells ≃ K.Cells, ∀ p, (e p).dim = p.dim ∧ (e p).type = p.type ∧
      p.openCell = (e p).openCell := by
  obtain ⟨e, he⟩ := exists_cellsEquiv (K := K) K' id id univ (fun _ ↦ continuousOn_id)
    (fun _ ↦ continuousOn_id) (fun _ _ _ ↦ rfl) (fun n ↦ by simp [h]) (fun _ _ ↦ rfl)
    (fun _ _ ↦ subset_univ _)
  refine ⟨e.trans (Equiv.subtypeUnivEquiv fun _ ↦ subset_univ _), fun p ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := he p
  exact ⟨h1, h2, by simpa using h3⟩

/-- The open cells of a complex are the open cells of any presentation. -/
theorem exists_openCell_eq_iff {n : ℕ} {A B : Set X} (c : GCellAttachment.{u, v, w} G A B n)
    (hA : A = K.skeletonLT n) (hB : B = K.skeletonLT (n + 1)) :
    (∀ j : K.cell n, ∃ i, c.openCell i = K.openCell n j) ∧
      ∀ i, ∃ j : K.cell n, K.openCell n j = c.openCell i := by
  subst hA hB
  have hsub : ∀ i, c.openCell i ⊆ K.skeletonLT (n + 1) \ K.skeletonLT n := fun i x hx ↦
    ⟨c.openCell_subset i hx, disjoint_left.1 (c.openCell_disjoint_base i) hx⟩
  obtain ⟨e, he⟩ := c.exists_equiv (K.cells n) (K.isClosed_skeletonLT n) (K.isClosed_skeletonLT n)
    (f := id) (r := id) continuousOn_id continuousOn_id (fun _ _ _ ↦ rfl) (image_id _)
    (fun _ _ ↦ rfl) Subset.rfl (fun j _ ↦ hsub j)
  refine ⟨fun j ↦ ⟨(e j).1, by rw [← (he j).1, image_id]⟩, fun i ↦ ⟨e.symm ⟨i, hsub i⟩, ?_⟩⟩
  have := (he (e.symm ⟨i, hsub i⟩)).1
  rwa [image_id, e.apply_symm_apply] at this

/-- The closed cells lie in the closure of the open cells. -/
theorem closedCell_subset_closure [ContinuousSMul G X] (n : ℕ) (j : K.cell n) :
    K.closedCell n j ⊆ closure (K.openCell n j) := by
  rintro _ ⟨⟨g, x⟩, rfl⟩
  have hx : x ∈ closure {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ < 1} := by
    rw [closure_subtype]
    have : ((↑) '' {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ < 1} : Set (Fin n → ℝ)) = ball 0 1 := by
      ext y
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_ball_zero_iff.2 hy
      · exact fun hy ↦ ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, rfl⟩
    rw [this, closure_ball _ one_ne_zero]
    exact x.2
  have hc : Continuous fun x : CubeDisk n ↦ (K.cells n).cellMap j (g, x) :=
    ((K.cells n).continuous_cellMap j).comp (by fun_prop)
  exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨g, y, hy, rfl⟩)
    (image_closure_subset_closure_image hc ⟨x, hx, rfl⟩)

/-- A closed invariant subset which contains every open cell it meets is a subcomplex. -/
theorem IsSubcomplex.of_openCell [ContinuousSMul G X] {E E₀ : Set X} (hEC : E ⊆ C)
    (hE : IsClosed E) (hE₀ : E ∩ D = E₀) (hG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E)
    (h : ∀ p : K.Cells, (p.openCell ∩ E).Nonempty → p.openCell ⊆ E) : K.IsSubcomplex E E₀ where
  subset := hEC
  inter_base := hE₀
  isClosed_base := hE₀ ▸ hE.inter K.isClosed_base
  smul_mem := hG
  closedCell_subset n j hj := (K.closedCell_subset_closure n j).trans
    ((closure_mono (h ⟨n, j⟩ hj)).trans hE.closure_eq.subset)

/-- The intersection of two subcomplexes of a `G`-complex. -/
theorem IsSubcomplex.inter [ContinuousSMul G X] {K : GCWComplex G C} {E F : Set X}
    (hE : K.IsSubcomplex E ∅) (hF : K.IsSubcomplex F ∅) : K.IsSubcomplex (E ∩ F) ∅ :=
  .of_openCell (inter_subset_left.trans hE.subset) (hE.isClosed.inter hF.isClosed) (inter_empty _)
    (fun g x hx ↦ ⟨hE.smul_mem g x hx.1, hF.smul_mem g x hx.2⟩)
    fun _ ⟨x, hx, hxE⟩ ↦ subset_inter (hE.openCell_subset ⟨x, hx, hxE.1⟩)
      (hF.openCell_subset ⟨x, hx, hxE.2⟩)

/-- The union of two subcomplexes of a `G`-complex. -/
theorem IsSubcomplex.union [ContinuousSMul G X] {K : GCWComplex G C} {E F : Set X}
    (hE : K.IsSubcomplex E ∅) (hF : K.IsSubcomplex F ∅) : K.IsSubcomplex (E ∪ F) ∅ :=
  .of_openCell (union_subset hE.subset hF.subset) (hE.isClosed.union hF.isClosed) (inter_empty _)
    (fun g x hx ↦ hx.imp (hE.smul_mem g x) (hF.smul_mem g x))
    fun _ ⟨x, hx, hxE⟩ ↦ hxE.elim
      (fun h ↦ (hE.openCell_subset ⟨x, hx, h⟩).trans subset_union_left)
      fun h ↦ (hF.openCell_subset ⟨x, hx, h⟩).trans subset_union_right

/-- The cells of a subcomplex `E` are the cells of the complex in `E`. -/
theorem IsSubcomplex.exists_cellsEquiv [ContinuousSMul G X] {E E₀ : Set X}
    (hE : K.IsSubcomplex E E₀) :
    ∃ e : hE.toRelGCWComplex.Cells ≃ {p : K.Cells // p.openCell ⊆ E}, ∀ p,
      (e p).1.dim = p.dim ∧ (e p).1.type = p.type ∧ p.openCell = (e p).1.openCell := by
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv (K := K) hE.toRelGCWComplex id id E
    (fun _ ↦ continuousOn_id) (fun _ ↦ continuousOn_id) (fun _ _ _ ↦ rfl)
    (fun n ↦ by
      ext x
      simp only [image_id, IsSubcomplex.toRelGCWComplex_skeletonLT, mem_sdiff, mem_inter_iff]
      tauto) (fun _ _ ↦ rfl) (fun p h ↦ hE.openCell_subset h)
  refine ⟨e, fun p ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := he p
  exact ⟨h1, h2, by simpa using h3⟩

end RelGCWComplex

/-! ### The quotient map outside the collapsed set -/

namespace Collapse

variable {E : SubMulAction G X}

omit [TopologicalSpace G] in
/-- A map which is continuous on `X/E ∖ pt` as soon as it is so on `X ∖ E`: the quotient map is an
open embedding there. -/
theorem continuousOn_of_comp_mk (hE : IsClosed (E : Set X)) {Z : Type*} [TopologicalSpace Z]
    {r : Collapse E → Z} (h : ContinuousOn (r ∘ mk E) (E : Set X)ᶜ) :
    ContinuousOn r {pt E}ᶜ := by
  have ho := AdjunctionSpace.isOpenEmbedding_inl_compl (f := fun _ ↦ PUnit.unit.{u + 1}) hE
  intro z hz
  obtain ⟨x, rfl⟩ := (mk_or_pt z).resolve_right hz
  have hx : x ∈ (E : Set X)ᶜ := fun h' ↦ hz (mk_of_mem h')
  refine ContinuousAt.continuousWithinAt ?_
  have := ho.continuousAt_iff (g := r) (x := (⟨x, hx⟩ : ((E : Set X)ᶜ : Set X)))
  exact this.1 (h.domRestrict.continuousAt)

end Collapse

namespace RelGCWComplex

variable [ContinuousSMul G X] {D E : Set X} {K : RelGCWComplex G (univ : Set X) D}
  (hE : K.IsSubcomplex E D)

/-- The cells of the quotient `X/E` are the cells of the complex outside `E`. -/
theorem exists_cellsEquiv_quotient :
    ∃ e : (quotient hE).Cells ≃ {p : K.Cells // p.openCell ⊆ Eᶜ}, ∀ p,
      (e p).1.dim = p.dim ∧ (e p).1.type = p.type ∧
        Collapse.mk _ '' (e p).1.openCell = p.openCell := by
  classical
  set S := hE.toSubMulAction
  have hS : (S : Set X) = E := rfl
  -- a section of the quotient map outside the base point
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h1 : ∀ p : K.Cells, False := fun p ↦ by
      obtain ⟨x, -⟩ := p.openCell_nonempty
      exact hX.false x
    have h2 : ∀ p : (quotient hE).Cells, False := fun ⟨n, j⟩ ↦ by
      obtain ⟨z, hz⟩ := Cells.openCell_nonempty ⟨n, j⟩
      rcases Collapse.mk_or_pt z with ⟨x, -⟩ | rfl
      · exact hX.false x
      · exact disjoint_left.1 ((quotient hE).disjoint_openCell_base n j) hz rfl
    exact ⟨⟨fun p ↦ (h2 p).elim, fun p ↦ (h1 p.1).elim, fun p ↦ (h2 p).elim,
      fun p ↦ (h1 p.1).elim⟩, fun p ↦ (h2 p).elim⟩
  have hSc : IsClosed (S : Set X) := hE.isClosed
  let s : Collapse S → X := fun z ↦ if h : ∃ x, x ∉ E ∧ Collapse.mk S x = z then h.choose else x₀
  have hs : ∀ x, x ∉ E → s (Collapse.mk S x) = x := by
    intro x hx
    have h : ∃ x', x' ∉ E ∧ Collapse.mk S x' = Collapse.mk S x := ⟨x, hx, rfl⟩
    simp only [s, h, ↓reduceDIte]
    exact (Collapse.mk_eq_mk_iff h.choose_spec.1).1 h.choose_spec.2
  have hz : ∀ z, z ∉ ({Collapse.pt S} : Set (Collapse S)) → ∃ x, x ∉ E ∧ Collapse.mk S x = z := by
    intro z hz
    obtain ⟨x, rfl⟩ := (Collapse.mk_or_pt z).resolve_right hz
    exact ⟨x, fun h ↦ hz (Collapse.mk_of_mem (E := S) h), rfl⟩
  have hsc : ContinuousOn s {Collapse.pt S}ᶜ :=
    Collapse.continuousOn_of_comp_mk hSc (continuousOn_id.congr fun x hx ↦ hs x hx)
  have hmem : ∀ n x, x ∉ E →
      (Collapse.mk S x ∈ (quotient hE).skeletonLT n ↔ x ∈ K.skeletonLT n) := by
    intro n x hx
    constructor
    · rintro (⟨y, hy, hyx⟩ | h)
      · rwa [(Collapse.mk_eq_mk_iff hx).1 hyx.symm]
      · exact absurd (Collapse.mk_eq_pt_iff.1 h) hx
    · exact fun h ↦ .inl ⟨x, h, rfl⟩
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv (K := K) (quotient hE) s (Collapse.mk S) Eᶜ
    (fun n ↦ hsc.mono fun z hz h ↦ hz.2 ((quotient hE).base_subset_skeletonLT n h))
    (fun _ ↦ Collapse.continuous_mk.continuousOn)
    (fun g z h ↦ by
      obtain ⟨x, hx, rfl⟩ := hz z h
      rw [Collapse.smul_mk, hs x hx, hs _ fun h' ↦ hx (by simpa using hE.smul_mem g⁻¹ _ h')])
    (fun n ↦ by
      ext x
      constructor
      · rintro ⟨z, hzn, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hz z fun h ↦ hzn.2 ((quotient hE).base_subset_skeletonLT n h)
        rw [mem_sdiff, hmem _ x hx, hmem _ x hx] at hzn
        rw [hs x hx]
        exact ⟨hzn, hx⟩
      · rintro ⟨hx, hxE⟩
        refine ⟨Collapse.mk S x, ?_, hs x hxE⟩
        rw [mem_sdiff, hmem _ x hxE, hmem _ x hxE]
        exact hx)
    (fun z h ↦ by
      obtain ⟨x, hx, rfl⟩ := hz z h
      rw [hs x hx])
    (fun p ⟨x, hxp, hxE⟩ y hy hyE ↦ hxE (hE.openCell_subset ⟨y, hy, hyE⟩ hxp))
  refine ⟨e, fun p ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := he p
  refine ⟨h1, h2, ?_⟩
  rw [← h3, image_image]
  refine (image_congr fun z hzp ↦ ?_).trans (image_id _)
  obtain ⟨x, hx, rfl⟩ := hz z (disjoint_left.1 ((quotient hE).disjoint_openCell_base p.1 p.2) hzp)
  rw [hs x hx]
  rfl

/-- **Additivity of cell sums.** The cells of a complex are the cells of a subcomplex `E` and the
cells of the quotient by `E`. -/
theorem cellSum_eq_add_quotient [Finite K.Cells] {M : Type*} [AddCommGroup M]
    (w : OrbitType G → M) :
    K.cellSum w = hE.toRelGCWComplex.cellSum w + (quotient hE).cellSum w := by
  obtain ⟨e₁, he₁⟩ := hE.exists_cellsEquiv
  obtain ⟨e₂, he₂⟩ := exists_cellsEquiv_quotient hE
  have h1 : hE.toRelGCWComplex.cellSum w =
      ∑ᶠ p : {p : K.Cells // p.openCell ⊆ E}, (-1 : ℤ) ^ p.1.dim • w p.1.type :=
    finsum_eq_of_bijective e₁ e₁.bijective fun p ↦ by rw [(he₁ p).1, (he₁ p).2.1]
  have h2 : (quotient hE).cellSum w =
      ∑ᶠ p : {p : K.Cells // p.openCell ⊆ Eᶜ}, (-1 : ℤ) ^ p.1.dim • w p.1.type :=
    finsum_eq_of_bijective e₂ e₂.bijective fun p ↦ by rw [(he₂ p).1, (he₂ p).2.1]
  have h3 : {p : K.Cells | p.openCell ⊆ Eᶜ} = {p | p.openCell ⊆ E}ᶜ := by
    ext p
    obtain ⟨x, hx⟩ := p.openCell_nonempty
    refine ⟨fun h h' ↦ h hx (h' hx), fun h y hy hyE ↦ h (hE.openCell_subset ⟨y, hy, hyE⟩)⟩
  rw [h1, h2, cellSum]
  rw [← finsum_mem_univ, ← union_compl_self {p : K.Cells | p.openCell ⊆ E},
    finsum_mem_union disjoint_compl_right (toFinite _) (toFinite _), ← h3]
  congr 1
  · exact (finsum_subtype_eq_finsum_cond (fun p : K.Cells ↦ p.openCell ⊆ E)
      (f := fun p ↦ (-1 : ℤ) ^ p.dim • w p.type)).symm
  · exact (finsum_subtype_eq_finsum_cond (fun p : K.Cells ↦ p.openCell ⊆ Eᶜ)
      (f := fun p ↦ (-1 : ℤ) ^ p.dim • w p.type)).symm

end RelGCWComplex

end TopComb
