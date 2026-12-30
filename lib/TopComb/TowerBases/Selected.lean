module

public import TopComb.TowerBases.Basic

/-!
# Counting the summands of projective covers

For a projective cover, the columns born at a fixed grade give a basis
of the target at that grade modulo its radical. This applies to the
relations and to the relations among relations as well as the generators.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- Radicals commute with taking the image of a surjection. -/
theorem map_rad {f : X ⟶ Y} (h : Onto f) (s : P) :
    (rad X s).map (f.app s).hom = rad Y s := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (rad_le.mpr fun t ht x => ?_)
    rw [Submodule.mem_comap, app_structureMap]
    exact from_below ht _
  · refine rad_le.mpr fun t ht x => ?_
    obtain ⟨y,rfl⟩ := h t x
    exact ⟨_,from_below ht y,app_structureMap f ht.le y⟩

theorem Cover.preimage {f : X ⟶ Y} (h : Cover f) (s : P) {x : X.obj s} :
    (f.app s).hom x ∈ rad Y s ↔ x ∈ rad X s := by
  rw [← map_rad h.1]
  refine ⟨?_, fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,hey⟩
  have hxy : x - y ∈ rad X s := h.2 s (LinearMap.mem_ker.mpr (by rw [map_sub, hey, sub_self]))
  exact sub_add_cancel x y ▸ (rad X s).add_mem hxy hy

/-- Quotient columns for the births at `s`. -/
def birthVector (f : X ⟶ Y) (A : Grading X) (s : P) (i : {i // A.birth i = s}) :
    Y.obj s ⧸ rad Y s :=
  (rad Y s).mkQ ((f.app s).hom (A.columns.gen s i.val))

theorem birth_independent {f : X ⟶ Y} (h : Cover f) (A : Grading X) (s : P) :
    LinearIndependent k (birthVector f A s) := by
  refine linearIndependent_iff'.mpr fun S g hg i hi => ?_
  have hz : (f.app s).hom (∑ j ∈ S, g j • A.columns.gen s j.val) ∈ rad Y s := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simpa only [birthVector, map_sum, map_smul] using hg
  have hh := LinearMap.mem_ker.mp (coord_rad A _ i.2 ((h.preimage s).mp hz))
  rw [map_sum, Finset.sum_eq_single_of_mem i hi] at hh
  · simpa only [map_smul, A.columns.coord_gen_self i.2.le, smul_eq_mul, mul_one] using hh
  · intro j _ hji
    rw [map_smul, A.columns.coord_gen_of_ne _ (mt Subtype.ext hji), smul_zero]

theorem birth_span {f : X ⟶ Y} (h : Onto f) (A : Grading X) (s : P) :
    ⊤ ≤ Submodule.span k (Set.range (birthVector f A s)) := by
  let U := Submodule.span k (Set.range (birthVector f A s))
  let L := (rad Y s).mkQ ∘ₗ (f.app s).hom
  intro y _
  obtain ⟨y,rfl⟩ := (rad Y s).mkQ_surjective y
  obtain ⟨x,rfl⟩ := h s y
  change x ∈ U.comap L
  refine A.columns.mem_of_gen_mem fun i hi => ?_
  have hle : A.birth i ≤ s := A.columns.mem_of_coord_ne_zero hi
  rcases hle.eq_or_lt with he | hl
  · change birthVector f A s ⟨i,he⟩ ∈ U
    exact Submodule.subset_span (Set.mem_range_self _)
  · have hin : A.columns.gen s i ∈ rad X s := by
      rw [A.columns.gen_of_mem hle, ← A.columns.map_basis_of_mem hle i le_rfl hle]
      exact from_below hl _
    rw [Submodule.mem_comap, show L (A.columns.gen s i) = 0 by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← map_rad h]
      exact ⟨_,hin,rfl⟩]
    exact U.zero_mem

/-- The images of the columns born at `s` form a basis modulo the radical. -/
def Cover.basis {f : X ⟶ Y} (h : Cover f) (A : Grading X) (s : P) :
    Basis {i // A.birth i = s} k (Y.obj s ⧸ rad Y s) :=
  Basis.mk (birth_independent h A s) (birth_span h.1 A s)

theorem Cover.count {f : X ⟶ Y} (h : Cover f) (A : Grading X) (s : P) :
    Nat.card {i // A.birth i = s} = finrank k (Y.obj s ⧸ rad Y s) :=
  (finrank_eq_nat_card_basis (h.basis A s)).symm

theorem label_count (A : Grading X) (s : P) :
    Nat.card {i // A.birth i = s} = finrank k (X.obj s ⧸ rad X s) := by
  have h : Cover (𝟙 X) :=
    ⟨fun _ x => ⟨x,rfl⟩, fun _ x hx => (show x = 0 from hx) ▸ Submodule.zero_mem _⟩
  exact h.count A s

theorem kernel_cover {f : X ⟶ Y} {g : Y ⟶ Z} (hex : Exact f g)
    (h : ∀ s, LinearMap.ker (f.app s).hom ≤ rad X s) :
    Cover (toKer f g hex.zero) := by
  constructor
  · intro s x
    obtain ⟨y,hy⟩ := hex.preimage (LinearMap.mem_ker.mp x.2)
    exact ⟨y,Subtype.ext hy⟩
  · intro s x hx
    have he := LinearMap.mem_ker.mp hx
    exact h s (LinearMap.mem_ker.mpr (congrArg Subtype.val he))

theorem kernel_count {f : X ⟶ Y} {g : Y ⟶ Z} (hex : Exact f g)
    (h : ∀ s, LinearMap.ker (f.app s).hom ≤ rad X s) (A : Grading X) (s : P) :
    Nat.card {i // A.birth i = s} = finrank k ((ker g).obj s ⧸ rad (ker g) s) :=
  (kernel_cover hex h).count A s

end TopComb.TowerBases
