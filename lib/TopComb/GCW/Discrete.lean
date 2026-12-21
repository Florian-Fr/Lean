module

public import TopComb.GCW.Basic
public import TauCeti.Topology.CWComplex.Classical.CellAction
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# `G`-CW complexes for discrete groups

T. tom Dieck, *Transformation Groups*, pp. 101–102, for a discrete group `G`:

* (1.15) a CW complex with a cellular action of `G` (`TopComb.IsCellularAction`: translations
  carry open cells onto open cells of the same dimension, and an element carrying an open cell onto
  itself fixes it pointwise) is a `G`-complex with the same skeleta
  (`TopComb.IsCellularAction.toGCWComplex`, `toGCWComplex_skeletonLT`). The `n`-cells of the
  `G`-complex are the orbits of `G` on the `n`-cells, of type `G/H` for the stabilizer `H` of a
  representative.
* (1.16) a `G`-complex is, by restriction, an `H`-complex for every subgroup `H`, with the same
  skeleta (`TopComb.RelGCWComplex.restrict`): a cell `G/K × Dⁿ` splits into the cells
  `H/(H ∩ gKg⁻¹) × Dⁿ`, one for each double coset `HgK`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped Pointwise

namespace TopComb

universe u v

/-- A subset of `G × Y`, for a discrete space `G`, is closed if all its slices `{y | (g, y) ∈ P}`
are closed. -/
theorem isClosed_of_isClosed_slices {G Y : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace Y] {P : Set (G × Y)} (h : ∀ g, IsClosed {y | (g, y) ∈ P}) : IsClosed P := by
  have : Pᶜ = ⋃ g, ({g} : Set G) ×ˢ {y | (g, y) ∈ P}ᶜ := by
    ext ⟨g, y⟩
    simp only [mem_compl_iff, mem_iUnion, mem_prod, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨g, rfl, hp⟩, fun ⟨g', hg, hp⟩ ↦ hg ▸ hp⟩
  rw [← isOpen_compl_iff, this]
  exact isOpen_iUnion fun g ↦ (isOpen_discrete _).prod (h g).isOpen_compl

section Cellular

open Topology.RelCWComplex

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]

variable (G) in
/-- A **cellular action** on a CW complex (tom Dieck, p. 101): every translation carries each
open cell onto an open cell (of the same dimension), and an element carrying an open cell onto
itself fixes it pointwise. -/
structure IsCellularAction (C : Set X) [CWComplex C] : Prop where
  smul_openCell : ∀ (g : G) (n : ℕ) (i : cell C n), ∃ j : cell C n, g • openCell n i = openCell n j
  eq_of_smul_openCell : ∀ (g : G) (n : ℕ) (i : cell C n), g • openCell n i = openCell n i →
    ∀ x ∈ openCell n i, g • x = x

namespace IsCellularAction

variable {C : Set X} [CWComplex C] (h : IsCellularAction G C)
include h

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- An element carrying an open cell onto itself fixes the closed cell pointwise. -/
theorem smul_eq_of_mem_closedCell {g : G} {n : ℕ} {i : cell C n}
    (hg : g • openCell n i = openCell n i) {x : X} (hx : x ∈ closedCell n i) : g • x = x := by
  have hcl : IsClosed {y : X | g • y = y} := isClosed_eq (continuous_const_smul g) continuous_id
  rw [← closure_openCell_eq_closedCell] at hx
  exact (hcl.closure_subset_iff.2 fun y hy ↦ h.eq_of_smul_openCell g n i hg y hy) hx

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul G X] in
theorem smul_mem_skeletonLT (g : G) {m : ℕ∞} {x : X} (hx : x ∈ (skeletonLT C m : Set X)) :
    g • x ∈ (skeletonLT C m : Set X) :=
  TauCeti.smul_mem_skeletonLT g (h.smul_openCell g) hx

/-- The `G`-cells of dimension `n`: orbits of `G` on the `n`-cells. -/
def gCells (n : ℕ) :
    GCellAttachment.{u, v, u} G (skeletonLT C n : Set X) (skeletonLT C ((n + 1 : ℕ) : ℕ∞)) n :=
  letI := TauCeti.cellMulAction h.smul_openCell n
  have hsmul : ∀ (g : G) (i : cell C n), g • openCell n i = openCell n (g • i) :=
    TauCeti.smul_openCell h.smul_openCell
  have hout : ∀ i : cell C n, ∃ g : G,
      i = g • (Quotient.mk (MulAction.orbitRel G (cell C n)) i).out := by
    intro i
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel G (cell C n)) i
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  have hfix : ∀ (i : cell C n), ∀ g ∈ MulAction.stabilizer G i, ∀ x ∈ closedCell n i,
      g • x = x := fun i g hg x hx ↦ h.smul_eq_of_mem_closedCell (by
        rw [hsmul, MulAction.mem_stabilizer_iff.1 hg]) hx
  { ι := MulAction.orbitRel.Quotient G (cell C n)
    isotropy := fun α ↦ MulAction.stabilizer G α.out
    isClosed_isotropy := fun _ ↦ isClosed_discrete _
    charMap := fun α ↦
      ⟨(closedBall 0 1).domRestrict (map n α.out), (continuousOn n α.out).domRestrict⟩
    smul_charMap := fun α g hg x ↦ hfix _ g hg _ (mem_image_of_mem _ x.2)
    subset := skeletonLT_mono (by exact_mod_cast Nat.le_succ n)
    smul_mem_base := fun g _ hx ↦ h.smul_mem_skeletonLT g hx
    smul_charMap_mem := fun α g x ↦ h.smul_mem_skeletonLT g
      (closedCell_subset_skeletonLT n α.out (mem_image_of_mem _ x.2))
    charMap_mem_base := fun α x hx ↦ cellFrontier_subset_skeletonLT n α.out
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hx))
    charMap_notMem_base := fun α x hx hmem ↦ disjoint_left.1
      (disjoint_skeletonLT_openCell (C := C) (n := n) (j := α.out) le_rfl) hmem
      (mem_image_of_mem _ (mem_ball_zero_iff.2 hx))
    injective := fun {α β g g' x x'} hx hx' hxx' ↦ by
      change g • map n α.out x = g' • map n β.out x' at hxx'
      have h1 : g • map n α.out x ∈ openCell n (g • α.out) :=
        hsmul g α.out ▸ smul_mem_smul_set (mem_image_of_mem _ (mem_ball_zero_iff.2 hx))
      have h2 : g • map n α.out x ∈ openCell n (g' • β.out) :=
        hxx' ▸ hsmul g' β.out ▸ smul_mem_smul_set (mem_image_of_mem _ (mem_ball_zero_iff.2 hx'))
      have heq : g • α.out = g' • β.out := by
        by_contra hne
        exact disjoint_left.1 (disjoint_openCell_of_ne (by simpa using hne)) h1 h2
      have hαβ : α = β := by
        rw [← Quotient.out_eq α, ← Quotient.out_eq β]
        refine Quotient.sound ⟨g⁻¹ * g', ?_⟩
        change (g⁻¹ * g') • β.out = α.out
        rw [mul_smul, ← heq, inv_smul_smul]
      subst hαβ
      have hstab : g⁻¹ * g' ∈ MulAction.stabilizer G α.out := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, ← heq, inv_smul_smul]
      refine ⟨rfl, ?_, hstab⟩
      have : map n α.out x = (g⁻¹ * g') • map n α.out x' := by
        rw [mul_smul, ← hxx', inv_smul_smul]
      rw [hfix _ _ hstab _ (mem_image_of_mem _ x'.2)] at this
      apply Subtype.ext
      refine (map n α.out).injOn ?_ ?_ this <;> rw [source_eq] <;> exact mem_ball_zero_iff.2 ‹_›
    exists_eq := fun y hy hyn ↦ by
      obtain ⟨m, hm, i, hi⟩ := (CWComplex.mem_skeletonLT_iff).1 hy
      have hmn : m = n := by
        rcases lt_or_ge m n with h' | h'
        · exact absurd (openCell_subset_skeletonLT m i |>.trans
            (skeletonLT_mono (by exact_mod_cast h')) hi) hyn
        · have : m < n + 1 := by exact_mod_cast hm
          omega
      subst hmn
      obtain ⟨g, hg⟩ := hout i
      rw [hg, ← hsmul] at hi
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hi
      exact ⟨Quotient.mk (MulAction.orbitRel G (cell C m)) i, g, ⟨x, ball_subset_closedBall hx⟩,
        mem_ball_zero_iff.1 hx, rfl⟩
    isClosed_of := fun S hS hSn hcell ↦ by
      refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C)
        (hS.trans (skeletonLT C _).subset_complex) (by simp) fun m _ j ↦ ?_
      rcases lt_trichotomy m n with hmn | rfl | hmn
      · refine .inr ?_
        have : S ∩ closedCell m j = (S ∩ skeletonLT C n) ∩ closedCell m j := by
          rw [inter_assoc, inter_eq_right.2 (show closedCell m j ⊆ (skeletonLT C n : Set X) from
            (closedCell_subset_skeletonLT m j).trans (skeletonLT_mono (by exact_mod_cast hmn)))]
        rw [this]
        exact hSn.inter isClosed_closedCell
      · refine .inr ?_
        obtain ⟨g, hg⟩ := hout j
        set α : MulAction.orbitRel.Quotient G (cell C m) :=
          Quotient.mk (MulAction.orbitRel G (cell C m)) j
        have hcl : closedCell m j = (fun x : CubeDisk m ↦ g • map m α.out x) '' univ := by
          rw [hg, ← TauCeti.smul_closedCell h.smul_openCell g α.out]
          ext y
          simp only [mem_smul_set, mem_image, mem_univ, true_and, closedCell]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨⟨x, hx⟩, rfl⟩
          · rintro ⟨x, rfl⟩
            exact ⟨_, ⟨x, x.2, rfl⟩, rfl⟩
        have : S ∩ closedCell m j = (fun x : CubeDisk m ↦ g • map m α.out x) ''
            {x | (g, x) ∈ {p : G × CubeDisk m | p.1 • map m α.out p.2 ∈ S}} := by
          rw [hcl]
          ext y
          simp only [mem_inter_iff, mem_image, mem_univ, true_and, mem_ofPred_eq]
          constructor
          · rintro ⟨hy, x, rfl⟩
            exact ⟨x, hy, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨hx, x, rfl⟩
        rw [this]
        refine (IsCompact.image ?_ ?_).isClosed
        · exact ((hcell α).preimage (continuous_const.prodMk continuous_id)).isCompact
        · exact (continuous_const_smul g).comp (continuousOn m α.out).domRestrict
      · refine .inl ?_
        exact (disjoint_skeletonLT_openCell (C := C) (by exact_mod_cast hmn)).mono_left hS }

/-- **tom Dieck II(1.15).** A CW complex with a cellular action of a discrete group `G` is a
`G`-complex with the same skeleta. -/
@[simps]
def toGCWComplex : GCWComplex G C where
  skeletonLT m := skeletonLT C m
  skeletonLT_zero := by simp [CWComplex.skeletonLT_zero_eq_empty]
  isGCellAttachment n := (h.gCells n).isGCellAttachment
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := CWComplex.iUnion_skeletonLT_eq_complex
  isClosed_of_inter S hS hSm := by
    refine (RelCWComplex.closed C S hS).2 ⟨fun m j ↦ ?_, by simp⟩
    have : S ∩ closedCell m j = (S ∩ skeletonLT C ((m + 1 : ℕ) : ℕ∞)) ∩ closedCell m j := by
      rw [inter_assoc, inter_eq_right.2 (show closedCell m j ⊆
        (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) by
          exact_mod_cast closedCell_subset_skeletonLT m j)]
    rw [this]
    exact (hSm (m + 1)).inter isClosed_closedCell

end IsCellularAction

end Cellular

section Restrict

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

namespace GCellAttachment

variable {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, u} G A B n) (H : Subgroup G)

/-- A representative `g` of an `H`-orbit `HgK` in `G/K`, `K` the isotropy group of the cell `j`. -/
def restrictRep (j : c.ι) (β : MulAction.orbitRel.Quotient H (G ⧸ c.isotropy j)) : G :=
  (Quotient.out β : G ⧸ c.isotropy j).out

omit [DiscreteTopology G] [ContinuousConstSMul G X] in
theorem mk_restrictRep (j : c.ι) (β : MulAction.orbitRel.Quotient H (G ⧸ c.isotropy j)) :
    ((c.restrictRep H j β : G) : G ⧸ c.isotropy j) = Quotient.out β :=
  QuotientGroup.out_eq' _

omit [DiscreteTopology G] [ContinuousConstSMul G X] in
/-- Every translate `g • φ_j` of the characteristic map of a cell is `h • r • φ_j` for some
`h ∈ H` and the representative `r` of the double coset `HgK`. -/
theorem exists_smul_charMap_eq (j : c.ι) (g : G) :
    ∃ h : H, ∀ x, g • c.charMap j x = (h : G) • c.restrictRep H j
      (Quotient.mk (MulAction.orbitRel H (G ⧸ c.isotropy j)) (g : G ⧸ c.isotropy j)) •
        c.charMap j x := by
  set β := Quotient.mk (MulAction.orbitRel H (G ⧸ c.isotropy j)) (g : G ⧸ c.isotropy j)
  obtain ⟨h, hh⟩ := Quotient.mk_out (s := MulAction.orbitRel H (G ⧸ c.isotropy j))
    (g : G ⧸ c.isotropy j)
  -- `h • gK = rK`
  have hr : ((h : G) * g : G ⧸ c.isotropy j) = (c.restrictRep H j β : G ⧸ c.isotropy j) := by
    rw [mk_restrictRep, ← hh]
    rfl
  obtain hk := QuotientGroup.eq.1 hr
  refine ⟨h⁻¹, fun x ↦ ?_⟩
  have : ((h⁻¹ : H) : G) * c.restrictRep H j β =
      g * (((h : G) * g)⁻¹ * c.restrictRep H j β) := by
    simp only [Subgroup.coe_inv]
    group
  rw [smul_smul, this, mul_smul, c.smul_charMap j _ hk x]

/-- **tom Dieck II(1.16), one dimension.** For a discrete group, the `G`-cells `G/K × Dⁿ` give
`H`-cells `H/(H ∩ rKr⁻¹) × Dⁿ`, one for each double coset `HrK`. -/
def restrict : GCellAttachment.{u, v, max u v} H A B n where
  ι := Σ j : c.ι, MulAction.orbitRel.Quotient H (G ⧸ c.isotropy j)
  isotropy q := ((c.isotropy q.1).map
    (MulAut.conj (c.restrictRep H q.1 q.2)).toMonoidHom).comap H.subtype
  isClosed_isotropy _ := isClosed_discrete _
  charMap q := ⟨fun x ↦ c.restrictRep H q.1 q.2 • c.charMap q.1 x,
    (continuous_const_smul _).comp (c.charMap q.1).continuous⟩
  smul_charMap q h hh x := by
    obtain ⟨k, hk, hkh⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hh)
    change (h : G) • c.restrictRep H q.1 q.2 • c.charMap q.1 x =
      c.restrictRep H q.1 q.2 • c.charMap q.1 x
    have hkh' : (h : G) = c.restrictRep H q.1 q.2 * k * (c.restrictRep H q.1 q.2)⁻¹ := by
      rw [← MulAut.conj_apply]
      exact hkh.symm
    rw [hkh', smul_smul, inv_mul_cancel_right, mul_smul, c.smul_charMap q.1 k hk]
  subset := c.subset
  smul_mem_base h a ha := c.smul_mem_base (h : G) a ha
  smul_charMap_mem q h x := by
    change (h : G) • c.restrictRep H q.1 q.2 • c.charMap q.1 x ∈ B
    rw [smul_smul]
    exact c.smul_charMap_mem _ _ x
  charMap_mem_base q x hx := c.smul_mem_base _ _ (c.charMap_mem_base q.1 x hx)
  charMap_notMem_base q x hx h := c.charMap_notMem_base q.1 x hx (c.smul_mem_base_iff.1 h)
  injective := fun {q q' h h' x x'} hx hx' hxx' ↦ by
    obtain ⟨j, β⟩ := q
    obtain ⟨j', β'⟩ := q'
    change (h : G) • c.restrictRep H j β • c.charMap j x =
      (h' : G) • c.restrictRep H j' β' • c.charMap j' x' at hxx'
    rw [smul_smul, smul_smul] at hxx'
    obtain ⟨rfl, rfl, hk⟩ := c.injective hx hx' hxx'
    have hββ : β = β' := by
      rw [← Quotient.out_eq β, ← Quotient.out_eq β']
      refine Quotient.sound ⟨h⁻¹ * h', ?_⟩
      change (h⁻¹ * h') • Quotient.out β' = Quotient.out β
      rw [← mk_restrictRep, ← mk_restrictRep, Subgroup.smul_def, MulAction.Quotient.smul_mk,
        QuotientGroup.eq]
      convert inv_mem hk using 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, smul_eq_mul]
      group
    subst hββ
    refine ⟨rfl, rfl, Subgroup.mem_comap.2 (Subgroup.mem_map.2 ⟨_, hk, ?_⟩)⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype, Subgroup.coe_mul,
      Subgroup.coe_inv]
    group
  exists_eq y hy hyA := by
    obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy hyA
    obtain ⟨h, hh⟩ := c.exists_smul_charMap_eq H j g
    exact ⟨⟨j, _⟩, h, x, hx, (hh x).symm⟩
  isClosed_of S hS hSA hcell := by
    refine c.isClosed_of S hS hSA fun j ↦ isClosed_of_isClosed_slices fun g ↦ ?_
    obtain ⟨h, hh⟩ := c.exists_smul_charMap_eq H j g
    have : {x : CubeDisk n | (g, x) ∈ {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S}} =
        (fun x ↦ (h, x)) ⁻¹' {p : H × CubeDisk n | p.1 • (c.restrictRep H j
          (Quotient.mk (MulAction.orbitRel H (G ⧸ c.isotropy j)) (g : G ⧸ c.isotropy j)) •
            c.charMap j p.2) ∈ S} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, hh x]
      rfl
    rw [this]
    exact (hcell ⟨j, _⟩).preimage (continuous_const.prodMk continuous_id)

end GCellAttachment

namespace RelGCWComplex

/-- **tom Dieck II(1.16).** For a discrete group `G` and a subgroup `H`, a relative `G`-complex is
a relative `H`-complex with the same skeleta. -/
@[simps]
def restrict {C D : Set X} (K : RelGCWComplex G C D) (H : Subgroup G) : RelGCWComplex H C D where
  skeletonLT := K.skeletonLT
  skeletonLT_zero := K.skeletonLT_zero
  isGCellAttachment n := ((K.cells n).restrict H).isGCellAttachment
  isClosed_base := K.isClosed_base
  iUnion_skeletonLT := K.iUnion_skeletonLT
  isClosed_of_inter := K.isClosed_of_inter

end RelGCWComplex

end Restrict

end TopComb
