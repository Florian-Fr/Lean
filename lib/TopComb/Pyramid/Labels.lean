module

public import TopComb.Pyramid.Array

/-!
# Interval labels from a level-set barcode

Take a disjoint union over the homological degrees of the original
sweep. The degree and the two occupied endpoint positions determine
the support in the whole triangle.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {f : X → ℝ} {s : ℕ → ℝ} {i j a b l r n : ℕ}

open TopComb.ZigzagDistance TopComb.PersistenceModules

/-- Natural traversal timestamps. -/
def clock (x : Band n) : ℝ := x.index

/-- A choice of interval decomposition in each degree of the sweep. -/
abbrev Diagrams (k : Type u) [Field k] (f : X → ℝ) {s : ℕ → ℝ} (hs : Monotone s) (n : ℕ) :=
  ∀ p, Barcode clock (homology k p (sweep f n hs))

variable {hs : Monotone s} (D : Diagrams k f hs n)

/-- Occurrences in all degrees, keeping repeated intervals separate. -/
abbrev Occ := Σ p, (D p).Label

/-- The two endpoints as positions on the alternating path. -/
def parse (z : Occ D) : Bar :=
  ⟨z.1,⌊((D z.1).point z.2).birth⌋₊,⌊((D z.1).point z.2).death⌋₊,
    Nat.floor_mono ((D z.1).point z.2).ordered⟩

theorem endpoints (p : ℕ) (z : (D p).Label) :
    (((parse D ⟨p,z⟩).first : ℕ) : ℝ) = ((D p).point z).birth ∧
    (((parse D ⟨p,z⟩).last : ℕ) : ℝ) = ((D p).point z).death ∧
    (parse D ⟨p,z⟩).last ≤ 2*n := by
  obtain ⟨x,hx⟩ := (D p).birth z
  obtain ⟨y,hy⟩ := (D p).death z
  simp only [parse,← hx,← hy,clock,Nat.floor_natCast]
  exact ⟨trivial,trivial,y.bound⟩

theorem sweep_iff (x : Band n) (p : ℕ) (z : (D p).Label) :
    Labels (parse D) p x.left x.right ⟨p,z⟩ ↔ x ∈ trace clock ((D p).point z) := by
  obtain ⟨hb,hd,_⟩ := endpoints D p z
  change (parse D ⟨p,z⟩).atBand p x.left x.right ↔
    ((D p).point z).birth ≤ clock x ∧ clock x ≤ ((D p).point z).death
  rw [Bar.thin _ (by unfold Band.left Band.right; omega)
      (by unfold Band.left Band.right; omega),
    show x.left + x.right = x.index by unfold Band.left Band.right; omega,← hb,← hd]
  simp [clock,show (parse D ⟨p,z⟩).degree = p from rfl]

theorem unique_degree (x : Band n) (p : ℕ) (z : Occ D)
    (h : Labels (parse D) p x.left x.right z) : p = z.1 :=
  (((parse D z).thin (by unfold Band.left Band.right; omega)
    (by unfold Band.left Band.right; omega)).mp h).1

/-- Relabel a basis from the sweep by its occurrences in the full diagram. -/
def reindex (x : Band n) (p : ℕ) :
    {z // x ∈ trace clock ((D p).point z)} ≃ {z // Labels (parse D) p x.left x.right z} :=
  Equiv.ofBijective (fun z => ⟨⟨p,z.val⟩,(sweep_iff D x p z.val).mpr z.property⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
    rintro ⟨⟨q,z⟩,h⟩
    have e : p = q := unique_degree D x p _ h
    subst q
    exact ⟨⟨z,(sweep_iff D x p z).mp h⟩,rfl⟩)

/-- Basis on each original vertex of the level-set zigzag. -/
def sweepFrame (x : Band n) : Slice k (parse D) f s x.left x.right :=
  fun p => ⟨((D p).decomposition.basis x).reindex (reindex D x p)⟩

theorem sweep_vec (x : Band n) (p : ℕ) (z : (D p).Label) :
    (sweepFrame D x p).vec ⟨p,z⟩ = (D p).decomposition.gen x z := by
  by_cases h : x ∈ trace clock ((D p).point z)
  · rw [Frame.on _ ((sweep_iff D x p z).mpr h)]
    refine Eq.trans ?_ ((D p).decomposition.gen_of_mem (a := z) h).symm
    change ((((D p).decomposition.basis x).reindex (reindex D x p))
      ((reindex D x p) ⟨z,h⟩)) = _
    erw [Basis.reindex_apply,Equiv.symm_apply_apply]
    rfl
  rw [Frame.off _ (mt (sweep_iff D x p z).mp h)]
  exact ((D p).decomposition.gen_of_notMem (a := z) h).symm

theorem sweep_fits {x y : Band n} (h : x ≤ y) :
    Fits hs (sweepFrame D x) (sweepFrame D y) h.1 h.2 := by
  rintro p ⟨q,z⟩ hz
  have e : p = q := unique_degree D x p _ hz
  subst q
  rw [sweep_vec,sweep_vec]
  exact (D p).decomposition.structureMap_gen h ((sweep_iff D x p z).mp hz)

end TopComb.Pyramid
