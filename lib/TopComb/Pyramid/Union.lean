module

public import TopComb.Pyramid.Correspondence
public import TopComb.ThinBands.Labels

/-!
# Splitting the degree-zero diagram into two extended diagrams

When all vertices of the sweep have zero positive-degree homology,
every occurrence belongs to degree zero of the level-set barcode.
The degree shift partitions the occurrences into extended degrees
zero and one. The bijection respects the folded endpoints.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance TopComb.BandPairs

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {s : ℕ → ℝ} {hs : Monotone s} {n p : ℕ}
    (f : Height X (s n)) (lo : ∀ x, s 0 ≤ f.val x) (hi : ∀ x, f.val x < s n)
    (G : Grid k β f.val hs n) (ok : ∀ z, (β z).Interior n)

variable {f} (D : Diagrams k f.val hs n)

/-- Disjoint union, so occurrences with equal endpoints are kept separate. -/
abbrev Both :=
  {z // 0 = (parse D z).shifted} ⊕ {z // 1 = (parse D z).shifted}

/-- Forget the color of an extended point, retaining its label. -/
def forget : Both D → Occ D := Sum.elim Subtype.val Subtype.val

theorem injective_forget : Function.Injective (forget D) := by
  rintro (⟨x,h⟩|⟨x,h⟩) (⟨y,g⟩|⟨y,g⟩) hxy <;> change x = y at hxy <;> subst y
  · rfl
  · exact (Nat.zero_ne_one (h.trans g.symm)).elim
  · exact (Nat.zero_ne_one (g.trans h.symm)).elim
  rfl

variable (hz : ∀ z : Occ D, z.1 = 0)
include hz in
theorem bijective_forget : Function.Bijective (forget D) := by
  refine ⟨injective_forget D,fun z => ?_⟩
  have he : (parse D z).degree = 0 := hz z
  by_cases h : (parse D z).first % 2 = 0
  · exact ⟨.inr ⟨z,by rw [Bar.shifted,ite_eq_left h,he]⟩,rfl⟩
  exact ⟨.inl ⟨z,by rw [Bar.shifted,ite_eq_right h,he]⟩,rfl⟩

include hz in
theorem zero_all : Function.Bijective (fun i : (D 0).Label => (⟨0,i⟩ : Occ D)) := by
  refine ⟨fun i j h => eq_of_heq (Sigma.mk.inj h).2,?_⟩
  rintro ⟨p,i⟩
  have e : p = 0 := hz ⟨p,i⟩
  subst p
  exact ⟨i,rfl⟩

/-- Union of the two extended diagrams as a bijection of occurrences. -/
def split : (D 0).Label ≃ Both D :=
  (Equiv.ofBijective _ (zero_all D hz)).trans (Equiv.ofBijective _ (bijective_forget D hz)).symm

theorem split_label (i : (D 0).Label) : forget D (split D hz i) = ⟨0,i⟩ := by
  exact (Equiv.ofBijective _ (bijective_forget D hz)).apply_symm_apply _

/-- Statement for a fixed sweep, with no labels in higher degrees. -/
def UnionDiagram (f : Height X (s n)) (hs : Monotone s) (D : Diagrams k f.val hs n) :=
  Correspondence f hs D ∧ (∀ z : Occ D, z.1 = 0) ∧
  ∃ e : (D 0).Label ≃ Both D, ∀ i,
    let x := parse D (forget D (e i))
    let y := parse D ⟨0,i⟩
    forget D (e i) = ⟨0,i⟩ ∧ (support x n).Nonempty ∧
      min (Bar.fold n (x.start n)) (Bar.fold n (x.stop n)) = y.low ∧
      max (Bar.fold n (x.start n)) (Bar.fold n (x.stop n)) = y.high

include hz in
theorem union_diagram (hc : Correspondence f hs D) : UnionDiagram f hs D := by
  refine ⟨hc,hz,split D hz,fun i => ?_⟩
  dsimp only
  rw [split_label D hz i]
  exact ⟨rfl,nonempty _ (hc.1 _),Bar.fold_endpoints _ (hc.1 _)⟩

end TopComb.Pyramid
