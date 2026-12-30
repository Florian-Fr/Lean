module

public import TopComb.PathResolution.Coordinates

/-!
# The path resolution of an upset

For the staircase of §2 of arXiv:2512.08652 a vertex records a minimal grade.
An edge relates consecutive vertices at the join of their grades. Paths from the first
vertex give a left inverse of the incidence map in ambient coordinates. On the kernel
of the augmentation the inverse respects both grading parameters.
-/

@[expose] public section

noncomputable section

namespace TopComb.PathResolution

open BigradedReduction (Grade)

/-- A graded family of cells with the ordered minimal grades of their upsets. The
indices are zero-based, so a cell has `last σ + 1` generators and `last σ` relations. -/
structure Staircase (I : Type) where
  /-- Dimension of each cell. -/
  dim : I → ℕ
  /-- Index of the final vertex of the path for each cell. -/
  last : I → ℕ
  /-- Minimal grades of each cell, ordered by their first coordinates. -/
  grade (σ : I) : Fin (last σ + 1) → Grade
  increasing (σ : I) : StrictMono fun j ↦ (grade σ j).1
  decreasing (σ : I) : StrictAnti fun j ↦ (grade σ j).2

namespace Staircase

variable {I : Type} (A : Staircase I)

/-- A generator consists of a cell and one of its births. -/
abbrev Gen := Σ σ, Fin (A.last σ + 1)

/-- A relation records the index of the left endpoint of an edge. -/
abbrev Rel := Σ σ, Fin (A.last σ)

/-- Cell dimension in the integer indexing of the complex. -/
def degree (σ : I) : ℤ := A.dim σ

/-- A generator lies in the dimension of the underlying cell. -/
def genDegree (g : A.Gen) : ℤ := A.degree g.1

/-- The row of a relation is indexed by the dimension of the underlying cell. -/
def relDegree (r : A.Rel) : ℤ := A.degree r.1

/-- The bidegree of a generator. -/
def birth (g : A.Gen) : Grade := A.grade g.1 g.2

/-- Left endpoint of a relation. -/
def left (r : A.Rel) : A.Gen := ⟨r.1, r.2.castSucc⟩

/-- Right endpoint of a relation. -/
def right (r : A.Rel) : A.Gen := ⟨r.1, r.2.succ⟩

/-- The edge is born at the join of its two endpoints. -/
def join (r : A.Rel) : Grade := A.birth (A.left r) ⊔ A.birth (A.right r)

/-- A cell occurs on the union of its principal upsets. -/
def present (σ : I) (s : Grade) : Prop := ∃ j, A.grade σ j ≤ s

/-- The staircase lists exactly the minimal grades of its support (§2 of
arXiv:2512.08652). -/
theorem minimal_iff (σ : I) (s : Grade) :
    Minimal (A.present σ) s ↔ ∃ j, A.grade σ j = s := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h.1
    exact ⟨j, hj.antisymm (h.2 ⟨j, le_rfl⟩ hj)⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j, le_rfl⟩, ?_⟩
    rintro t ⟨k, hk⟩ ht
    have h := hk.trans ht
    rcases lt_trichotomy j k with h' | h' | h'
    · exact (not_le_of_gt (A.increasing σ h') h.1).elim
    · exact h'.symm ▸ hk
    · exact (not_le_of_gt (A.decreasing σ h') h.2).elim

/-- The input spaces `Cᵢ` are direct sums of the upset modules of the cells. -/
def cells (i : ℤ) (s : Grade) : Submodule K (Vec I) :=
  Finsupp.supported K K {σ | A.degree σ = i ∧ A.present σ s}

/-- Generators `Gᵢ`. -/
def generators := piece A.genDegree A.birth

/-- Relations `Rᵢ`, before shifting by one in the total complex. -/
def relations := piece A.relDegree A.join

theorem cells_of_neg {i : ℤ} (hi : i < 0) (s : Grade) : A.cells i s = ⊥ := by
  have he : {σ | A.degree σ = i ∧ A.present σ s} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun σ h ↦ hi.not_ge ?_
    exact h.1 ▸ (Nat.cast_nonneg (A.dim σ) : (0 : ℤ) ≤ A.degree σ)
  rw [cells, he, Finsupp.supported_empty]

theorem generators_of_neg {i : ℤ} (hi : i < 0) (s : Grade) : A.generators i s = ⊥ := by
  have he : available A.genDegree A.birth i s = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun g h ↦ hi.not_ge ?_
    rw [← h.1]
    exact Nat.cast_nonneg _
  rw [generators, piece, he, Finsupp.supported_empty]

theorem relations_of_neg {i : ℤ} (hi : i < 0) (s : Grade) : A.relations i s = ⊥ := by
  have he : available A.relDegree A.join i s = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r h ↦ hi.not_ge ?_
    rw [← h.1]
    exact Nat.cast_nonneg _
  rw [relations, piece, he, Finsupp.supported_empty]

theorem cells_mono (i : ℤ) : Monotone (A.cells i) := by
  intro s t h
  apply Finsupp.supported_mono
  rintro σ ⟨hd, j, hj⟩
  exact ⟨hd, j, hj.trans h⟩

/-- The augmentation identifies the copies of each cell. -/
def aug : Vec A.Gen →ₗ[K] Vec I := columns fun g ↦ unit g.1

/-- Incidence map `p¹` of the paths in diagram (4). -/
def incidence : Vec A.Rel →ₗ[K] Vec A.Gen :=
  columns fun r ↦ unit (A.left r) + unit (A.right r)

@[simp]
theorem aug_unit (g : A.Gen) : A.aug (unit g) = unit g.1 := columns_unit _ g

@[simp]
theorem incidence_unit (r : A.Rel) :
    A.incidence (unit r) = unit (A.left r) + unit (A.right r) := columns_unit _ r

theorem aug_mem {i : ℤ} {s : Grade} {x : Vec A.Gen} (hx : x ∈ A.generators i s) :
    A.aug x ∈ A.cells i s := by
  refine map_supported _ (fun g hg ↦ ?_) hx
  rw [aug_unit]
  exact Finsupp.single_mem_supported K _ ⟨hg.1, g.2, hg.2⟩

theorem incidence_mem {i : ℤ} {s : Grade} {r : Vec A.Rel} (hr : r ∈ A.relations i s) :
    A.incidence r ∈ A.generators i s := by
  refine map_supported _ (fun a ha ↦ ?_) hr
  rw [incidence_unit]
  have hb : A.join a ≤ s := ha.2
  exact Submodule.add_mem _ (unit_mem_piece ha.1 (le_sup_left.trans hb))
    (unit_mem_piece ha.1 (le_sup_right.trans hb))

@[simp]
theorem aug_incidence (r : Vec A.Rel) : A.aug (A.incidence r) = 0 := by
  suffices A.aug.comp A.incidence = 0 from LinearMap.congr_fun this r
  apply eq_of_unit
  intro a
  rw [LinearMap.comp_apply, incidence_unit, map_add, aug_unit, aug_unit]
  exact twice (unit a.1)

/-- Edges on the initial segment ending at vertex `j`. -/
def initial (σ : I) (j : Fin (A.last σ + 1)) : Finset (Fin (A.last σ)) :=
  Finset.univ.filter fun r ↦ r.val < j.val

@[simp]
theorem mem_initial (σ : I) (j : Fin (A.last σ + 1)) (r : Fin (A.last σ)) :
    r ∈ A.initial σ j ↔ r.val < j.val := by simp [initial]

/-- Linear extension of the path from the first copy of a cell to the specified copy. -/
def fill : Vec A.Gen →ₗ[K] Vec A.Rel :=
  columns fun g ↦ ∑ r ∈ A.initial g.1 g.2, unit (I := A.Rel) ⟨g.1, r⟩

theorem fill_unit (σ : I) (j : Fin (A.last σ + 1)) :
    A.fill (unit ⟨σ, j⟩) = ∑ r ∈ A.initial σ j, unit (I := A.Rel) ⟨σ, r⟩ :=
  columns_unit _ _

theorem fill_succ (σ : I) (r : Fin (A.last σ)) :
    A.fill (unit ⟨σ, r.succ⟩) = unit ⟨σ, r⟩ + A.fill (unit ⟨σ, r.castSucc⟩) := by
  have he : A.initial σ r.succ = insert r (A.initial σ r.castSucc) := by
    ext t
    rw [mem_initial, Finset.mem_insert, mem_initial, Fin.ext_iff]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [fill_unit, fill_unit, he, Finset.sum_insert]
  simp

@[simp]
theorem fill_incidence (r : Vec A.Rel) : A.fill (A.incidence r) = r := by
  suffices A.fill.comp A.incidence = LinearMap.id from LinearMap.congr_fun this r
  apply eq_of_unit
  rintro ⟨σ, t⟩
  rw [LinearMap.comp_apply, incidence_unit, map_add]
  change A.fill (unit ⟨σ, t.castSucc⟩) + A.fill (unit ⟨σ, t.succ⟩) = unit ⟨σ, t⟩
  rw [fill_succ, add_comm, twice_right]

theorem incidence_injective : Function.Injective A.incidence :=
  Function.LeftInverse.injective (A.fill_incidence)

theorem incidence_fill_unit (σ : I) (j : Fin (A.last σ + 1)) :
    A.incidence (A.fill (unit ⟨σ, j⟩)) = unit ⟨σ, j⟩ + unit ⟨σ, 0⟩ := by
  induction j using Fin.induction with
  | zero => simp [fill_unit, initial, twice]
  | succ r ih =>
    rw [fill_succ, map_add, incidence_unit, ih]
    change unit (I := A.Gen) ⟨σ, r.castSucc⟩ + unit ⟨σ, r.succ⟩ +
      (unit ⟨σ, r.castSucc⟩ + unit ⟨σ, 0⟩) = _
    rw [add_comm (unit (I := A.Gen) ⟨σ, r.castSucc⟩) _, add_assoc, twice_left]

theorem incidence_fill {x : Vec A.Gen} (hx : A.aug x = 0) :
    A.incidence (A.fill x) = x := by
  let first : Vec I →ₗ[K] Vec A.Gen := columns fun σ ↦ unit ⟨σ, 0⟩
  have he : A.incidence.comp A.fill = LinearMap.id + first.comp A.aug := by
    apply eq_of_unit
    rintro ⟨σ, j⟩
    simp only [LinearMap.comp_apply, incidence_fill_unit, LinearMap.add_apply,
      LinearMap.id_apply, aug_unit, first, columns_unit]
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hx, map_zero,
    add_zero] using LinearMap.congr_fun he x

/-- The path connecting two copies of the same cell. -/
def path (σ : I) (j k : Fin (A.last σ + 1)) :=
  A.fill (unit ⟨σ, j⟩ + unit ⟨σ, k⟩)

/-- For ordered endpoints the path consists exactly of the successive edges
from `j` up to, and excluding, `k`. -/
theorem path_eq_sum (σ : I) {j k : Fin (A.last σ + 1)} (h : j ≤ k) :
    A.path σ j k = ∑ r ∈ A.initial σ k \ A.initial σ j, unit (I := A.Rel) ⟨σ, r⟩ := by
  have hs : A.initial σ j ⊆ A.initial σ k := fun r hr ↦
    (A.mem_initial σ k r).mpr (lt_of_lt_of_le ((A.mem_initial σ j r).mp hr) h)
  rw [path, map_add, fill_unit, fill_unit,
    ← Finset.sum_sdiff (f := fun r ↦ unit (I := A.Rel) ⟨σ, r⟩) hs, add_comm, twice_right]

/-- Lemma 1 of arXiv:2512.08652. Over `ℤ/2`, a relation vector records a set
of distinct edges. The unique solution is the path in `path_eq_sum`. -/
theorem path_unique (σ : I) (j k : Fin (A.last σ + 1)) (r : Vec A.Rel) :
    A.incidence r = unit ⟨σ, j⟩ + unit ⟨σ, k⟩ ↔ r = A.path σ j k := by
  have he : A.incidence (A.path σ j k) = unit ⟨σ, j⟩ + unit ⟨σ, k⟩ := by
    apply A.incidence_fill
    rw [map_add, aug_unit, aug_unit]
    exact twice (unit σ)
  exact ⟨fun h ↦ A.incidence_injective (h.trans he.symm), fun h ↦ h.symm ▸ he⟩

/-- Lemma 1 of arXiv:2512.08652, with the path represented as a finite set
of distinct relations. -/
theorem existsUnique_path (σ : I) (j k : Fin (A.last σ + 1)) :
    ∃! S : Finset A.Rel,
      A.incidence (∑ r ∈ S, unit r) = unit ⟨σ, j⟩ + unit ⟨σ, k⟩ := by
  let e : Fin (A.last σ) ↪ A.Rel :=
    ⟨fun r ↦ ⟨σ, r⟩, sigma_mk_injective (β := fun a ↦ Fin (A.last a))⟩
  have hsum (a b : Fin (A.last σ + 1)) (h : a ≤ b) :
      ∃ S : Finset A.Rel, ∑ r ∈ S, unit r = A.path σ a b := by
    refine ⟨(A.initial σ b \ A.initial σ a).map e, ?_⟩
    rw [A.path_eq_sum σ h, Finset.sum_map]
    rfl
  obtain ⟨S, hS⟩ : ∃ S : Finset A.Rel, ∑ r ∈ S, unit r = A.path σ j k := by
    rcases le_total j k with h | h
    · exact hsum j k h
    · rw [path, add_comm]
      exact hsum k j h
  refine ⟨S, (A.path_unique σ j k _).mpr hS, fun T hT ↦ ?_⟩
  have he := ((A.path_unique σ j k _).mp hT).trans hS.symm
  simpa only [sum_unit_support] using congrArg Finsupp.support he

private theorem path_mem_of_le {σ : I} {j k : Fin (A.last σ + 1)} {s : Grade} {i : ℤ}
    (hd : A.degree σ = i) (hj : A.grade σ j ≤ s) (hk : A.grade σ k ≤ s) (h : j ≤ k) :
    A.path σ j k ∈ A.relations i s := by
  rw [A.path_eq_sum σ h]
  refine Submodule.sum_mem _ fun r hr ↦ ?_
  rw [Finset.mem_sdiff, mem_initial, mem_initial] at hr
  have hjr : j ≤ r.castSucc := Nat.le_of_not_lt hr.2
  have hrk : r.succ ≤ k := Nat.succ_le_of_lt hr.1
  have hrr : r.castSucc ≤ r.succ := Nat.le_succ _
  have hbetween (x : Fin (A.last σ + 1)) (hx : j ≤ x) (hx' : x ≤ k) : A.grade σ x ≤ s :=
    ⟨((A.increasing σ).monotone hx').trans hk.1, ((A.decreasing σ).antitone hx).trans hj.2⟩
  exact unit_mem_piece hd (sup_le (hbetween _ hjr (hrr.trans hrk))
    (hbetween _ (hjr.trans hrr) hrk))

/-- The whole path is present at any grade containing both endpoints. -/
theorem path_mem {σ : I} {j k : Fin (A.last σ + 1)} {s : Grade} {i : ℤ}
    (hd : A.degree σ = i) (hj : A.grade σ j ≤ s) (hk : A.grade σ k ≤ s) :
    A.path σ j k ∈ A.relations i s := by
  rcases le_total j k with h | h
  · exact A.path_mem_of_le hd hj hk h
  · rw [path, add_comm]
    exact A.path_mem_of_le hd hk hj h

open scoped Classical in
/-- A representative of every cell at a fixed grade. Only present cells are used. -/
def representative (s : Grade) (σ : I) : Fin (A.last σ + 1) :=
  if h : A.present σ s then h.choose else 0

theorem representative_le {s : Grade} {σ : I} (h : A.present σ s) :
    A.grade σ (A.representative s σ) ≤ s := by
  rw [representative, dite_eq_left h]
  exact h.choose_spec

/-- A section of the augmentation at a fixed grade. -/
def sectionAt (s : Grade) : Vec I →ₗ[K] Vec A.Gen :=
  columns fun σ ↦ unit ⟨σ, A.representative s σ⟩

@[simp]
theorem aug_sectionAt (s : Grade) (x : Vec I) : A.aug (A.sectionAt s x) = x := by
  suffices A.aug.comp (A.sectionAt s) = LinearMap.id from LinearMap.congr_fun this x
  apply eq_of_unit
  intro σ
  rw [LinearMap.comp_apply, sectionAt, columns_unit, aug_unit]
  rfl

theorem sectionAt_mem {s : Grade} {i : ℤ} {x : Vec I} (hx : x ∈ A.cells i s) :
    A.sectionAt s x ∈ A.generators i s := by
  refine map_supported _ (fun σ hσ ↦ ?_) hx
  rw [sectionAt, columns_unit]
  exact unit_mem_piece hσ.1 (A.representative_le hσ.2)

/-- On the kernel of the augmentation, the path inverse preserves grades. It is
enough to connect each available generator to one available copy of its cell. -/
theorem fill_mem {i : ℤ} {s : Grade} {x : Vec A.Gen} (hx : x ∈ A.generators i s)
    (h : A.aug x = 0) : A.fill x ∈ A.relations i s := by
  let f := A.fill.comp (LinearMap.id + (A.sectionAt s).comp A.aug)
  have hf : f x = A.fill x := by
    simp only [f, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, h, map_zero,
      add_zero]
  rw [← hf]
  refine map_supported f (fun g hg ↦ ?_) hx
  simp only [f, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, aug_unit,
    sectionAt, columns_unit]
  exact A.path_mem hg.1 hg.2 (A.representative_le ⟨g.2, hg.2⟩)

/-- Exactness of diagram (4) of arXiv:2512.08652, summed over the cells in one degree. -/
theorem exact_row (i : ℤ) (s : Grade) :
    Function.Injective A.incidence ∧
    (∀ x ∈ A.generators i s, A.aug x = 0 ↔ ∃ r ∈ A.relations i s, A.incidence r = x) ∧
    (∀ y ∈ A.cells i s, ∃ x ∈ A.generators i s, A.aug x = y) := by
  refine ⟨A.incidence_injective, ?_, fun y hy ↦
    ⟨_, A.sectionAt_mem hy, A.aug_sectionAt s y⟩⟩
  intro x hx
  constructor
  · exact fun h ↦ ⟨_, A.fill_mem hx h, A.incidence_fill h⟩
  · rintro ⟨r, _, rfl⟩
    exact A.aug_incidence r

end Staircase

end TopComb.PathResolution
