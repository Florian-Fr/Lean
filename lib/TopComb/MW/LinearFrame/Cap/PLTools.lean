module

public import TauCeti.Topology.PL.Product
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Closure properties of piecewise-linear maps used by the junction cap

TauCeti's `TauCeti.IsPLOn` is closed under composition and pairing (`TauCeti.IsPLOn.comp`,
`TauCeti.IsPLOn.prodMk`). This file adds the few closure properties that the junction cap
formula needs, all on normed spaces:

* sums and differences, scalar functions times a fixed vector, `min` and `max` of real PL
  functions;
* gluing: a map that agrees on each cell of a finite polyhedral cover of the whole space with a PL
  map is PL;
* the sup norm on `Fin 2 → ℝ` is PL.

## Main results

* `TopComb.MW.LinearFrame.Cap.isPLOn_add`, `_sub`, `_smul_const`, `_min`, `_max`.
* `TopComb.MW.LinearFrame.Cap.isPLOn_univ_of_cover`.
* `TopComb.MW.LinearFrame.Cap.isPLOn_norm_fin2`.
-/

namespace TopComb.MW.LinearFrame.Cap

open Set Filter Topology TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}

/-- Continuous linear maps are PL. -/
theorem isPLOn_clm (L : E →L[ℝ] F) (s : Set E) : TauCeti.IsPLOn (⇑L) s :=
  isPLOn_continuousAffineMap L.toContinuousAffineMap s

/-- Linear maps out of a finite-dimensional space are PL. -/
theorem isPLOn_linearMap [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) (s : Set E) : TauCeti.IsPLOn (⇑L) s :=
  isPLOn_clm (LinearMap.toContinuousLinearMap L) s

/-- Constants are PL. -/
theorem isPLOn_const (c : F) (s : Set E) : TauCeti.IsPLOn (fun _ : E => c) s :=
  isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) s

/-- Sums of PL maps are PL. -/
theorem isPLOn_add {f g : E → F} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => f x + g x) s :=
  (isPLOn_clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) univ).comp
    (hf.prodMk hg) (fun _ _ => mem_univ _)

/-- Negations of PL maps are PL. -/
theorem isPLOn_neg {f : E → F} (hf : TauCeti.IsPLOn f s) : TauCeti.IsPLOn (fun x => -f x) s :=
  (isPLOn_clm (-ContinuousLinearMap.id ℝ F) univ).comp hf (fun _ _ => mem_univ _)

/-- Differences of PL maps are PL. -/
theorem isPLOn_sub {f g : E → F} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => f x - g x) s := by
  simpa [sub_eq_add_neg] using isPLOn_add hf (isPLOn_neg hg)

/-- A real PL function times a fixed vector is PL. -/
theorem isPLOn_smul_const {f : E → ℝ} (hf : TauCeti.IsPLOn f s) (v : F) :
    TauCeti.IsPLOn (fun x => f x • v) s :=
  (isPLOn_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v) univ).comp hf (fun _ _ => mem_univ _)

/-- `min` on `ℝ × ℝ` is PL. -/
theorem isPLOn_min_prod : TauCeti.IsPLOn (fun p : ℝ × ℝ => min p.1 p.2) univ := by
  let D : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  refine (isPiecewiseAffineOn_of_finite (ι := Bool)
    (C := fun b => if b then {p | D.toContinuousAffineMap p ≤ 0}
      else {p | (-D).toContinuousAffineMap p ≤ 0})
    (A := fun b => if b then (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
      else (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap) ?_ ?_ ?_).isPLOn
  · intro b
    cases b
    · exact isConvexPolyhedron_setOf_le _
    · exact isConvexPolyhedron_setOf_le _
  · intro p _
    rcases le_total p.1 p.2 with h | h
    · exact mem_iUnion.2 ⟨true, by simp [D, h]⟩
    · exact mem_iUnion.2 ⟨false, by simp [D, h]⟩
  · intro b p hp
    cases b
    · simp [D] at hp
      simpa using hp
    · simp [D] at hp
      simpa using hp

/-- Minima of real PL functions are PL. -/
theorem isPLOn_min {f g : E → ℝ} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => min (f x) (g x)) s :=
  isPLOn_min_prod.comp (hf.prodMk hg) (fun _ _ => mem_univ _)

/-- Maxima of real PL functions are PL. -/
theorem isPLOn_max {f g : E → ℝ} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => max (f x) (g x)) s := by
  have := isPLOn_neg (isPLOn_min (isPLOn_neg hf) (isPLOn_neg hg))
  simpa [min_neg_neg] using this

/-- **Gluing.** A map that agrees, on each cell of a finite cover of the whole space by convex
polyhedra, with a map that is PL on the whole space, is PL on the whole space. -/
theorem isPLOn_univ_of_cover {ι : Type*} [Finite ι] {S : ι → Set E}
    (hS : ∀ i, IsConvexPolyhedron (S i)) (hcov : ∀ x, ∃ i, x ∈ S i) {G : ι → E → F}
    (hG : ∀ i, TauCeti.IsPLOn (G i) univ) {f : E → F} (hf : ∀ i, EqOn f (G i) (S i)) :
    TauCeti.IsPLOn f univ := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  rw [isPLOn_iff]
  intro x _
  choose V hV hPA using fun i => (isPLOn_iff.1 (hG i)) x (mem_univ x)
  refine ⟨⋂ i, V i, ?_, ?_⟩
  · rw [nhdsWithin_univ] at hV ⊢
    exact iInter_mem.2 fun i => by simpa using hV i
  choose n C A hC hcovC heq using fun i => isPiecewiseAffineOn_iff.mp (hPA i)
  refine isPiecewiseAffineOn_of_finite (ι := Σ i, Fin (n i))
    (C := fun p => C p.1 p.2 ∩ S p.1) (A := fun p => A p.1 p.2)
    (fun p => (hC p.1 p.2).inter (hS p.1)) ?_ ?_
  · intro y hy
    obtain ⟨i, hi⟩ := hcov y
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcovC i (mem_iInter.1 hy i))
    exact mem_iUnion.2 ⟨⟨i, j⟩, hj, hi⟩
  · rintro ⟨i, j⟩ y ⟨hy, hyC, hyS⟩
    rw [hf i hyS]
    exact heq i j ⟨mem_iInter.1 hy i, hyC⟩

/-- The sup norm on `Fin 2 → ℝ`. -/
theorem norm_fin2 (y : Fin 2 → ℝ) : ‖y‖ = max |y 0| |y 1| := by
  simp [Pi.norm_def, Fin.univ_succ]

/-- The coordinate projections of `Fin 2 → ℝ` are PL. -/
theorem isPLOn_coord (i : Fin 2) (s : Set (Fin 2 → ℝ)) : TauCeti.IsPLOn (fun y : Fin 2 → ℝ => y i) s :=
  isPLOn_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) s

/-- The sup norm on `Fin 2 → ℝ` is PL. -/
theorem isPLOn_norm_fin2 (s : Set (Fin 2 → ℝ)) : TauCeti.IsPLOn (fun y : Fin 2 → ℝ => ‖y‖) s := by
  have h0 : TauCeti.IsPLOn (fun y : Fin 2 → ℝ => |y 0|) s :=
    (isPLOn_abs univ).comp (isPLOn_coord 0 s) (fun _ _ => mem_univ _)
  have h1 : TauCeti.IsPLOn (fun y : Fin 2 → ℝ => |y 1|) s :=
    (isPLOn_abs univ).comp (isPLOn_coord 1 s) (fun _ _ => mem_univ _)
  simpa [norm_fin2] using isPLOn_max h0 h1

/-- Composition of a real PL function of one variable with a real PL function. -/
theorem isPLOn_comp_real {h : ℝ → ℝ} (hh : TauCeti.IsPLOn h univ) {f : E → ℝ} (hf : TauCeti.IsPLOn f s) :
    TauCeti.IsPLOn (fun x => h (f x)) s :=
  hh.comp hf (fun _ _ => mem_univ _)

end TopComb.MW.LinearFrame.Cap
