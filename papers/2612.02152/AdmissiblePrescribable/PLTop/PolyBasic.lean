module

public import AdmissiblePrescribable.PLTop.PLVocab
public import AdmissiblePrescribable.PLTop.Margin
public import TauCeti.Topology.PL.Simplicial
public import TauCeti.Topology.PL.Product
public import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
public import TauCeti.Analysis.Convex.Polyhedron.Simplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

@[expose] public section

/-!
# Polyhedra and PL maps (Thm 6.1)

The PL constructions of Thm 6.1 cut regions out of `|K|` and out of cubes as sublevel sets
`{φ ≤ 0}` of PL functions `φ` and glue PL maps along them. This file provides the bookkeeping, for
TauCeti's `IsPiecewiseAffineOn` (finitely many convex polyhedra, affine on each).

* Polyhedra (`IsPolyhedron`, finite unions of convex polyhedra): closed under finite unions,
  finite intersections, affine preimages and PL preimages (`IsPolyhedron.inter_preimage`); they
  are closed sets. Sublevel and superlevel sets of PL functions on polyhedra are polyhedra.
* PL maps: on a polyhedron the cells of a decomposition can be taken inside it
  (`IsPiecewiseAffineOn.exists_cells_eq`); two PL maps that agree on the overlap of two polyhedra
  glue (`IsPiecewiseAffineOn.piecewise`), in particular along a sublevel set
  (`IsPiecewiseAffineOn.glue_le`); sums, negatives, maxima and minima of PL functions are PL.
* The bridge to `PL/Intersection.lean`: the closed faces of `Δ_N` are convex polyhedra
  (`isConvexPolyhedron_face`) and cells (`isPolytopeLE_face`), and `IsPLOn K f` (affine on the
  simplices of a finite cover of `|K|`) is `IsPiecewiseAffineOn f |K|`
  (`isPLOn_iff_isPiecewiseAffineOn`). The converse direction subdivides each face of `K` along the
  cells of the decomposition (TauCeti's
  `Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty`).
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-! ### Polyhedra -/

section Polyhedron

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {S T : Set E}

/-- A convex polyhedron is a polyhedron. -/
theorem isPolyhedron_of_isConvexPolyhedron (h : TauCeti.IsConvexPolyhedron S) : IsPolyhedron S :=
  ⟨1, fun _ => S, fun _ => h, (iUnion_const S).symm⟩

/-- A finite union of convex polyhedra, over any finite index type, is a polyhedron. -/
theorem isPolyhedron_iUnion_of_isConvexPolyhedron {ι : Type*} [Finite ι] {C : ι → Set E}
    (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) : IsPolyhedron (⋃ i, C i) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨m, fun k => C (e.symm k), fun k => hC _, (e.symm.surjective.iUnion_comp C).symm⟩

theorem isPolyhedron_empty : IsPolyhedron (∅ : Set E) :=
  ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem isPolyhedron_univ : IsPolyhedron (univ : Set E) :=
  isPolyhedron_of_isConvexPolyhedron TauCeti.isConvexPolyhedron_univ

/-- A finite union of polyhedra is a polyhedron. -/
theorem isPolyhedron_iUnion {ι : Type*} [Finite ι] {S : ι → Set E}
    (h : ∀ i, IsPolyhedron (S i)) : IsPolyhedron (⋃ i, S i) := by
  choose n C hC hS using h
  have : (⋃ i, S i) = ⋃ p : Σ i, Fin (n i), C p.1 p.2 := by
    rw [iUnion_sigma]
    exact iUnion_congr fun i => hS i
  rw [this]
  exact isPolyhedron_iUnion_of_isConvexPolyhedron fun p => hC p.1 p.2

theorem IsPolyhedron.union (hS : IsPolyhedron S) (hT : IsPolyhedron T) :
    IsPolyhedron (S ∪ T) := by
  rw [union_eq_iUnion]
  exact isPolyhedron_iUnion fun b => by cases b <;> assumption

theorem IsPolyhedron.inter (hS : IsPolyhedron S) (hT : IsPolyhedron T) :
    IsPolyhedron (S ∩ T) := by
  obtain ⟨n, C, hC, rfl⟩ := hS
  obtain ⟨m, D, hD, rfl⟩ := hT
  have : (⋃ i, C i) ∩ (⋃ j, D j) = ⋃ i, ⋃ j, C i ∩ D j := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨i, j, hi, hj⟩
    · rintro ⟨i, j, hi, hj⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [this]
  exact isPolyhedron_iUnion fun i => isPolyhedron_iUnion fun j =>
    isPolyhedron_of_isConvexPolyhedron ((hC i).inter (hD j))

/-- The preimage of a polyhedron under a continuous affine map is a polyhedron. -/
theorem IsPolyhedron.preimage {S : Set F} (hS : IsPolyhedron S) (A : E →ᴬ[ℝ] F) :
    IsPolyhedron (A ⁻¹' S) := by
  obtain ⟨n, C, hC, rfl⟩ := hS
  rw [preimage_iUnion]
  exact ⟨n, fun i => A ⁻¹' C i, fun i => (hC i).preimage A, rfl⟩

/-- A polyhedron is closed. -/
theorem IsPolyhedron.isClosed (hS : IsPolyhedron S) : IsClosed S := by
  obtain ⟨n, C, hC, rfl⟩ := hS
  exact isClosed_iUnion_of_finite fun i => (hC i).isClosed

/-- The part of a polyhedron `P` that a PL map on `P` sends into a polyhedron `S` is a
polyhedron. -/
theorem IsPolyhedron.inter_preimage {g : E → F} {P : Set E} {S : Set F} (hP : IsPolyhedron P)
    (hg : TauCeti.IsPiecewiseAffineOn g P) (hS : IsPolyhedron S) :
    IsPolyhedron (P ∩ g ⁻¹' S) := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hg
  have : P ∩ g ⁻¹' S = ⋃ i, P ∩ (C i ∩ A i ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hxP, hxS⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hxP)
      refine mem_iUnion.2 ⟨i, hxP, hi, ?_⟩
      rw [mem_preimage, ← heq i ⟨hxP, hi⟩]
      exact hxS
    · intro hx
      obtain ⟨i, hxP, hi, hxS⟩ := mem_iUnion.1 hx
      refine ⟨hxP, ?_⟩
      rw [mem_preimage, heq i ⟨hxP, hi⟩]
      exact hxS
  rw [this]
  exact isPolyhedron_iUnion fun i =>
    hP.inter ((isPolyhedron_of_isConvexPolyhedron (hC i)).inter (hS.preimage (A i)))

theorem isConvexPolyhedron_Iic (c : ℝ) : TauCeti.IsConvexPolyhedron (Iic c) := by
  convert TauCeti.isConvexPolyhedron_setOf_le
    ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ ℝ c)
    using 1
  ext x
  simp

theorem isConvexPolyhedron_Ici (c : ℝ) : TauCeti.IsConvexPolyhedron (Ici c) := by
  convert TauCeti.isConvexPolyhedron_setOf_le
    (ContinuousAffineMap.const ℝ ℝ c - (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap)
    using 1
  ext x
  simp

/-- A sublevel set of a PL function on a polyhedron is a polyhedron. -/
theorem IsPolyhedron.inter_sublevel {φ : E → ℝ} {P : Set E} (hP : IsPolyhedron P)
    (hφ : TauCeti.IsPiecewiseAffineOn φ P) (c : ℝ) : IsPolyhedron (P ∩ {x | φ x ≤ c}) :=
  hP.inter_preimage hφ (isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_Iic c))

/-- A superlevel set of a PL function on a polyhedron is a polyhedron. -/
theorem IsPolyhedron.inter_superlevel {φ : E → ℝ} {P : Set E} (hP : IsPolyhedron P)
    (hφ : TauCeti.IsPiecewiseAffineOn φ P) (c : ℝ) : IsPolyhedron (P ∩ {x | c ≤ φ x}) :=
  hP.inter_preimage hφ (isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_Ici c))

end Polyhedron

/-! ### PL maps -/

section PL

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {f g : E → F} {P Q : Set E}

/-- On a polyhedron, the cells of a PL decomposition can be taken inside the polyhedron, covering
it exactly. -/
theorem _root_.TauCeti.IsPiecewiseAffineOn.exists_cells_eq (hP : IsPolyhedron P)
    (hf : TauCeti.IsPiecewiseAffineOn f P) :
    ∃ (n : ℕ) (C : Fin n → Set E) (A : Fin n → (E →ᴬ[ℝ] F)),
      (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧ P = ⋃ i, C i ∧ ∀ i, EqOn f (A i) (C i) := by
  obtain ⟨m, D, hD, rfl⟩ := hP
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin m × Fin n)
  refine ⟨k, fun l => D (e.symm l).1 ∩ C (e.symm l).2, fun l => A (e.symm l).2,
    fun l => (hD _).inter (hC _), ?_, fun l x hx => heq _ ⟨mem_iUnion.2 ⟨_, hx.1⟩, hx.2⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨e (i, j), by simpa using ⟨hi, hj⟩⟩
  · intro hx
    obtain ⟨l, hl, -⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨_, hl⟩

/-- **Gluing.** Two PL maps on polyhedra `P` and `Q` that agree on `P ∩ Q` glue to a PL map on
`P ∪ Q`. -/
theorem _root_.TauCeti.IsPiecewiseAffineOn.piecewise [DecidablePred (· ∈ P)]
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (hf : TauCeti.IsPiecewiseAffineOn f P)
    (hg : TauCeti.IsPiecewiseAffineOn g Q) (hfg : EqOn f g (P ∩ Q)) :
    TauCeti.IsPiecewiseAffineOn (P.piecewise f g) (P ∪ Q) := by
  obtain ⟨n, C, A, hC, rfl, hA⟩ := hf.exists_cells_eq hP
  obtain ⟨m, D, B, hD, rfl, hB⟩ := hg.exists_cells_eq hQ
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin n ⊕ Fin m) (C := Sum.elim C D)
    (A := Sum.elim A B) (fun i => by cases i <;> simp [hC, hD]) ?_ ?_
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨.inr j, hj⟩
  · rintro (i | j) x ⟨-, hx⟩
    · have hxP : x ∈ ⋃ i, C i := mem_iUnion.2 ⟨i, hx⟩
      simp only [Sum.elim_inl, Set.piecewise_eq_of_mem _ _ _ hxP]
      exact hA i hx
    · have hxQ : x ∈ ⋃ j, D j := mem_iUnion.2 ⟨j, hx⟩
      simp only [Sum.elim_inr]
      by_cases hxP : x ∈ ⋃ i, C i
      · rw [Set.piecewise_eq_of_mem _ _ _ hxP, hfg ⟨hxP, hxQ⟩]
        exact hB j hx
      · rw [Set.piecewise_eq_of_notMem _ _ _ hxP]
        exact hB j hx

/-- A map PL on two polyhedra is PL on their union. -/
theorem _root_.TauCeti.IsPiecewiseAffineOn.union (hP : IsPolyhedron P) (hQ : IsPolyhedron Q)
    (hf : TauCeti.IsPiecewiseAffineOn f P) (hf' : TauCeti.IsPiecewiseAffineOn f Q) :
    TauCeti.IsPiecewiseAffineOn f (P ∪ Q) := by
  classical
  refine (hf.piecewise hP hQ hf' fun _ _ => rfl).congr fun x _ => ?_
  by_cases hx : x ∈ P
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]

/-- **Gluing along a sublevel set.** On a polyhedron `S`, a PL map on `{φ ≤ 0}` and one on
`{φ ≥ 0}` that agree on `{φ = 0}` glue to a PL map. -/
theorem _root_.TauCeti.IsPiecewiseAffineOn.glue_le {S : Set E} {φ : E → ℝ}
    (hS : IsPolyhedron S) (hφ : TauCeti.IsPiecewiseAffineOn φ S)
    (hf : TauCeti.IsPiecewiseAffineOn f (S ∩ {x | φ x ≤ 0}))
    (hg : TauCeti.IsPiecewiseAffineOn g (S ∩ {x | 0 ≤ φ x}))
    (hfg : ∀ x ∈ S, φ x = 0 → f x = g x) :
    TauCeti.IsPiecewiseAffineOn (fun x => if φ x ≤ 0 then f x else g x) S := by
  classical
  have hP := hS.inter_sublevel hφ 0
  have hQ := hS.inter_superlevel hφ 0
  have hU : S ∩ {x | φ x ≤ 0} ∪ S ∩ {x | 0 ≤ φ x} = S := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases le_total (φ x) 0 with h' | h'
      · exact .inl ⟨h, h'⟩
      · exact .inr ⟨h, h'⟩
  have := hf.piecewise hP hQ hg fun x hx => hfg x hx.1.1 (le_antisymm hx.1.2 hx.2.2)
  rw [hU] at this
  refine this.congr fun x hx => ?_
  by_cases h : φ x ≤ 0
  · rw [ite_eq_left h,
      Set.piecewise_eq_of_mem _ _ _ (show x ∈ S ∩ {x | φ x ≤ 0} from ⟨hx, h⟩)]
  · rw [ite_eq_right h, Set.piecewise_eq_of_notMem _ _ _
      fun (h' : x ∈ S ∩ {x | φ x ≤ 0}) => h h'.2]

end PL

section PLFun

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {φ ψ : E → ℝ}
  {S : Set E}

theorem _root_.TauCeti.IsPiecewiseAffineOn.add (hφ : TauCeti.IsPiecewiseAffineOn φ S)
    (hψ : TauCeti.IsPiecewiseAffineOn ψ S) :
    TauCeti.IsPiecewiseAffineOn (fun x => φ x + ψ x) S := by
  have h := hφ.prodMk hψ
  have hadd : TauCeti.IsPiecewiseAffineOn (fun p : ℝ × ℝ => p.1 + p.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
      univ
  exact hadd.comp h (mapsTo_univ _ _)

theorem _root_.TauCeti.IsPiecewiseAffineOn.neg (hφ : TauCeti.IsPiecewiseAffineOn φ S) :
    TauCeti.IsPiecewiseAffineOn (fun x => -φ x) S :=
  (TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (-(ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap univ).comp hφ (mapsTo_univ _ _)

theorem _root_.TauCeti.IsPiecewiseAffineOn.sub (hφ : TauCeti.IsPiecewiseAffineOn φ S)
    (hψ : TauCeti.IsPiecewiseAffineOn ψ S) :
    TauCeti.IsPiecewiseAffineOn (fun x => φ x - ψ x) S := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

theorem _root_.TauCeti.isPiecewiseAffineOn_const (c : ℝ) (S : Set E) :
    TauCeti.IsPiecewiseAffineOn (fun _ : E => c) S :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) S

/-- The maximum of two PL functions is PL: on each pair of cells, split along `A = B`. -/
theorem _root_.TauCeti.IsPiecewiseAffineOn.max (hφ : TauCeti.IsPiecewiseAffineOn φ S)
    (hψ : TauCeti.IsPiecewiseAffineOn ψ S) :
    TauCeti.IsPiecewiseAffineOn (fun x => max (φ x) (ψ x)) S := by
  obtain ⟨n, C, A, hC, hcov, hA⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hφ
  obtain ⟨m, D, B, hD, hDcov, hB⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hψ
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin n × Fin m × Bool)
    (C := fun p => C p.1 ∩ D p.2.1 ∩
      {x | cond p.2.2 (B p.2.1 x - A p.1 x) (A p.1 x - B p.2.1 x) ≤ 0})
    (A := fun p => cond p.2.2 (A p.1) (B p.2.1)) (fun p => ?_) ?_ ?_
  · refine ((hC _).inter (hD _)).inter ?_
    cases p.2.2
    · exact TauCeti.isConvexPolyhedron_setOf_le (A p.1 - B p.2.1)
    · exact TauCeti.isConvexPolyhedron_setOf_le (B p.2.1 - A p.1)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hDcov hx)
    rcases le_total (A i x) (B j x) with h | h
    · exact mem_iUnion.2 ⟨(i, j, false), ⟨hi, hj⟩, by simpa [sub_nonpos] using h⟩
    · exact mem_iUnion.2 ⟨(i, j, true), ⟨hi, hj⟩, by simpa [sub_nonpos] using h⟩
  · rintro ⟨i, j, b⟩ x ⟨hxS, ⟨hi, hj⟩, hx⟩
    have hφx : φ x = A i x := hA i ⟨hxS, hi⟩
    have hψx : ψ x = B j x := hB j ⟨hxS, hj⟩
    change cond b (B j x - A i x) (A i x - B j x) ≤ 0 at hx
    change Max.max (φ x) (ψ x) = (cond b (A i) (B j)) x
    rw [hφx, hψx]
    cases b
    · simp only [Bool.cond_false, sub_nonpos] at hx ⊢
      exact max_eq_right hx
    · simp only [Bool.cond_true, sub_nonpos] at hx ⊢
      exact max_eq_left hx

theorem _root_.TauCeti.IsPiecewiseAffineOn.min (hφ : TauCeti.IsPiecewiseAffineOn φ S)
    (hψ : TauCeti.IsPiecewiseAffineOn ψ S) :
    TauCeti.IsPiecewiseAffineOn (fun x => min (φ x) (ψ x)) S := by
  have := (hφ.neg.max hψ.neg).neg
  refine this.congr fun x _ => ?_
  simp only [max_neg_neg, neg_neg]

end PLFun

/-! ### Faces of `Δ_N` and the bridge to `IsPLOn K` -/

section Faces

variable {N d : ℕ}

theorem zero_of_mem_face {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ)
    {v : Fin (N + 1)} (hv : v ∉ σ) : x v = 0 := by
  by_contra hne
  exact hv (hx.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))

theorem sum_face {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) :
    ∑ v ∈ σ, x v = 1 := by
  rw [← hx.1.2]
  exact Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => zero_of_mem_face hx hv

theorem sum_smul_single_eq {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hzero : ∀ v ∉ σ, x v = 0) : ∑ v ∈ σ, x v • (Pi.single v 1 : Fin (N + 1) → ℝ) = x := by
  ext w
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq]
  split_ifs with hw
  · rfl
  · exact (hzero w hw).symm

/-- A closed face of `Δ_N` is a convex polyhedron: `x ≥ 0`, `x_v ≤ 0` off `σ`, `∑ x = 1`. -/
theorem isConvexPolyhedron_face (σ : Finset (Fin (N + 1))) :
    TauCeti.IsConvexPolyhedron (face σ) := by
  classical
  let coord : Fin (N + 1) → ((Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ) := fun v =>
    (ContinuousLinearMap.proj v : (Fin (N + 1) → ℝ) →L[ℝ] ℝ).toContinuousAffineMap
  let tot : (Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ :=
    (∑ v, (ContinuousLinearMap.proj v : (Fin (N + 1) → ℝ) →L[ℝ] ℝ)).toContinuousAffineMap
  let one : (Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ _ 1
  let g : Fin (N + 1) ⊕ Fin (N + 1) ⊕ Bool → ((Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun v => -coord v) (Sum.elim (fun v => if v ∈ σ then 0 else coord v)
      fun b => cond b (tot - one) (one - tot))
  have htot : ∀ x, tot x = ∑ v, x v := fun x => by simp [tot]
  have hcoord : ∀ v x, coord v x = x v := fun v x => rfl
  have hone : ∀ x, one x = 1 := fun x => rfl
  have hg1 : ∀ v x, g (.inl v) x = -x v := fun v x => by simp [g, hcoord]
  have hg2 : ∀ v x, g (.inr (.inl v)) x = if v ∈ σ then 0 else x v := fun v x => by
    by_cases hv : v ∈ σ <;> simp [g, hv, hcoord]
  have hg3 : ∀ x, g (.inr (.inr true)) x = ∑ v, x v - 1 := fun x => by
    simp [g, htot, hone]
  have hg4 : ∀ x, g (.inr (.inr false)) x = 1 - ∑ v, x v := fun x => by
    simp [g, htot, hone]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [mem_ofPred_eq, Sum.forall, Bool.forall_bool, hg1, hg2, hg3, hg4, neg_nonpos,
    sub_nonpos]
  constructor
  · intro hx
    refine ⟨hx.1.1, fun v => ?_, hx.1.2.ge, hx.1.2.le⟩
    by_cases hv : v ∈ σ
    · simp [hv]
    · simp [hv, zero_of_mem_face hx hv]
  · rintro ⟨h0, hσ, h1, h2⟩
    refine ⟨⟨h0, le_antisymm h2 h1⟩, fun v hv => ?_⟩
    by_contra hvσ
    have := hσ v
    rw [ite_eq_right hvσ] at this
    exact (Finset.mem_filter.1 hv).2 (le_antisymm this (h0 v))

/-- The closed face `σ` is the convex hull of its vertices. -/
theorem face_eq_convexHull (σ : Finset (Fin (N + 1))) :
    face σ = convexHull ℝ ((fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) '' σ) := by
  classical
  refine Subset.antisymm (fun x hx => ?_) (convexHull_min ?_ (isConvexPolyhedron_face σ).convex)
  · rw [← sum_smul_single_eq (x := x) fun v hv => zero_of_mem_face hx hv]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) (sum_face hx)
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨fun w => ?_, ?_⟩, fun w hw => ?_⟩
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply] at hw
      by_cases h : w = v
      · rw [h]
        exact hv
      · simp [h] at hw

/-- A closed face of `Δ_N` is a cell of dimension `≤ #σ - 1`. -/
theorem isPolytopeLE_face {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) :
    IsPolytopeLE (face σ) (σ.card - 1) := by
  classical
  refine ⟨isConvexPolyhedron_face σ, isCompact_closedFace σ, ?_⟩
  have heq : vectorSpan ℝ (face σ) =
      vectorSpan ℝ ((fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) '' σ) := by
    rw [face_eq_convexHull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [heq]
  have hcard : σ.card = (σ.card - 1) + 1 := (Nat.sub_add_cancel hσ.card_pos).symm
  have := finrank_vectorSpan_image_finset_le ℝ
    (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) σ hcard
  rwa [Finset.coe_image] at this

/-- `|K|` is a polyhedron. -/
theorem isPolyhedron_space (K : Cx N) : IsPolyhedron K.space := by
  rw [Cx.space_eq_biUnion_face]
  have hfin : (K.faces).Finite := Set.toFinite _
  have : (⋃ σ ∈ K.faces, face σ) = ⋃ σ : hfin.toFinset, face (σ : Finset (Fin (N + 1))) := by
    ext x
    simp
  rw [this]
  exact isPolyhedron_iUnion fun σ => isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_face _)

/-- An affine map on a finite-dimensional space is PL on every set. -/
theorem isPiecewiseAffineOn_affineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E →ᵃ[ℝ] F)
    (V : Set E) : TauCeti.IsPiecewiseAffineOn g V :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap ⟨g, g.continuous_of_finiteDimensional⟩ V

/-- `IsPLOn K f` (affine on the simplices of a finite cover of `|K|`) gives a TauCeti
decomposition: simplices are convex polyhedra. -/
theorem IsPLOn.isPiecewiseAffineOn {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsPLOn K f) : TauCeti.IsPiecewiseAffineOn f K.space := by
  obtain ⟨T, hind, hcov, haff⟩ := hf
  choose g hg using haff
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := T)
    (C := fun P => convexHull ℝ ((P : Finset (Fin (N + 1) → ℝ)) : Set (Fin (N + 1) → ℝ)))
    (A := fun P => ⟨g P P.2, (g P P.2).continuous_of_finiteDimensional⟩)
    (fun P => (hind P P.2).isConvexPolyhedron_convexHull) ?_ ?_
  · intro x hx
    rw [← hcov] at hx
    obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨⟨P, hP⟩, hxP⟩
  · intro P x hx
    exact hg P P.2 hx.2

/-- The vertices of a face are affinely independent. -/
theorem affineIndependent_vertices (σ : Finset (Fin (N + 1))) :
    AffineIndependent ℝ ((↑) : ((fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) ''
      (σ : Set (Fin (N + 1))) : Set (Fin (N + 1) → ℝ)) → Fin (N + 1) → ℝ) := by
  have hind : AffineIndependent ℝ (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) := by
    convert (Pi.basisFun ℝ (Fin (N + 1))).linearIndependent.affineIndependent using 1
    ext v : 1
    simp
  exact hind.range.mono (by
    rintro _ ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩)

/-- A closed face of `Δ_N` is the space of a finite geometric simplicial complex (the simplex on
its vertices, with all of its faces). -/
theorem exists_simplicialComplex_face (σ : Finset (Fin (N + 1))) :
    ∃ L : Geometry.SimplicialComplex ℝ (Fin (N + 1) → ℝ), L.faces.Finite ∧ L.space = face σ := by
  classical
  let V : Finset (Fin (N + 1) → ℝ) := σ.image fun v => Pi.single v 1
  have hV : (V : Set (Fin (N + 1) → ℝ)) =
      (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) '' σ := by
    simp [V]
  have hind : AffineIndependent ℝ ((↑) : ↥(V : Set (Fin (N + 1) → ℝ)) → Fin (N + 1) → ℝ) := by
    rw [hV]
    exact affineIndependent_vertices σ
  let L : Geometry.SimplicialComplex ℝ (Fin (N + 1) → ℝ) :=
    Geometry.SimplicialComplex.ofAffineIndependent (PreAbstractSimplicialComplex.simplex V)
      (hind.mono (iUnion₂_subset fun s hs =>
        Finset.coe_subset.2 (PreAbstractSimplicialComplex.mem_simplex.1 hs).2))
  refine ⟨L, PreAbstractSimplicialComplex.finite_faces_simplex V, ?_⟩
  rw [face_eq_convexHull, ← hV]
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    exact convexHull_mono
      (Finset.coe_subset.2 (PreAbstractSimplicialComplex.mem_simplex.1 hs).2) hys
  · rcases V.eq_empty_or_nonempty with h | h
    · simp [h]
    · exact Geometry.SimplicialComplex.convexHull_subset_space (K := L)
        (PreAbstractSimplicialComplex.mem_simplex.2 ⟨h, subset_rfl⟩)

/-- **The bridge, converse direction.** A map PL on `|K|` in TauCeti's sense is `IsPLOn K`:
subdivide each face of `K` along the cells of the decomposition. -/
theorem isPLOn_of_isPiecewiseAffineOn {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : TauCeti.IsPiecewiseAffineOn f K.space) : IsPLOn K f := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  have hface : ∀ σ ∈ K.faces, ∃ T : Finset (Finset (Fin (N + 1) → ℝ)),
      (∀ P ∈ T, AffineIndependent ℝ ((↑) : P → Fin (N + 1) → ℝ)) ∧
      (⋃ P ∈ T, convexHull ℝ (P : Set (Fin (N + 1) → ℝ))) = face σ ∧
      ∀ P ∈ T, ∃ g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), EqOn f g (convexHull ℝ ↑P) := by
    intro σ hσ
    have hσK : face σ ⊆ K.space := by
      rw [Cx.space_eq_biUnion_face]
      exact subset_biUnion_of_mem hσ
    obtain ⟨L, hLfin, hLsp⟩ := exists_simplicialComplex_face σ
    obtain ⟨L', hL'L, hL'fin, hL'C⟩ :=
      Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hLfin hC
    refine ⟨hL'fin.toFinset, fun P hP => L'.indep (hL'fin.mem_toFinset.1 hP), ?_, fun P hP => ?_⟩
    · rw [← hLsp, ← hL'L.space_eq]
      ext x
      simp only [mem_iUnion, Set.Finite.mem_toFinset, exists_prop,
        Geometry.SimplicialComplex.mem_space_iff]
    · have hP' := hL'fin.mem_toFinset.1 hP
      have hPK : convexHull ℝ (P : Set (Fin (N + 1) → ℝ)) ⊆ K.space :=
        (hL'L.space_eq ▸ Geometry.SimplicialComplex.convexHull_subset_space hP').trans
          (hLsp ▸ hσK)
      obtain ⟨x, hx⟩ := ((Finset.coe_nonempty.2 (L'.nonempty_of_mem_faces hP')).convexHull
        (𝕜 := ℝ)).intrinsicInterior (convex_convexHull ℝ _)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (hPK (intrinsicInterior_subset hx)))
      exact ⟨(A j).toAffineMap, fun y hy => heq j ⟨hPK hy, hL'C P hP' j ⟨x, hx, hj⟩ hy⟩⟩
  choose! T hTind hTcov hTaff using hface
  have hfin : K.faces.Finite := Set.toFinite _
  refine ⟨hfin.toFinset.biUnion T, fun P hP => ?_, ?_, fun P hP => ?_⟩
  · obtain ⟨σ, hσ, hP⟩ := Finset.mem_biUnion.1 hP
    exact hTind σ (hfin.mem_toFinset.1 hσ) P hP
  · rw [Cx.space_eq_biUnion_face]
    ext x
    simp only [mem_iUnion, Finset.mem_biUnion, Set.Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨P, ⟨σ, hσ, hP⟩, hx⟩
      refine ⟨σ, hσ, ?_⟩
      rw [← hTcov σ hσ]
      exact mem_iUnion₂.2 ⟨P, hP, hx⟩
    · rintro ⟨σ, hσ, hx⟩
      rw [← hTcov σ hσ] at hx
      obtain ⟨P, hP, hxP⟩ := mem_iUnion₂.1 hx
      exact ⟨P, ⟨σ, hσ, hP⟩, hxP⟩
  · obtain ⟨σ, hσ, hP⟩ := Finset.mem_biUnion.1 hP
    exact hTaff σ (hfin.mem_toFinset.1 hσ) P hP

/-- **The bridge.** `IsPLOn K f` (affine on the simplices of a finite cover of `|K|`) is TauCeti's
`IsPiecewiseAffineOn f |K|`. -/
theorem isPLOn_iff_isPiecewiseAffineOn {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} :
    IsPLOn K f ↔ TauCeti.IsPiecewiseAffineOn f K.space :=
  ⟨IsPLOn.isPiecewiseAffineOn, isPLOn_of_isPiecewiseAffineOn⟩

end Faces

end AdmissiblePrescribable

end
