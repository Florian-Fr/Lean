module

public import TopComb.Cech.NerveMaps.Lifting
public import TopComb.CechBorel.TupleCup
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.Cohomology.BorelInvolution.Reduction

@[expose] public section

/-!
# Singular cochains as functions of maps of simplices

A singular cochain of degree `k` of a space `X` with values in a ring `R` is a function on the
continuous maps `Δᵏ → X` of the simplex with `k + 1` vertices. For such a function `c` and a map
`σ : Δˡ → X`, the values of `c` on the faces of `σ`, possibly degenerate, form a function
`onTuples c σ` of the tuples of vertices of `Δˡ`, and the coboundary and the products are those of
functions of tuples.

* `NerveMaps.scob`: the coboundary, `coboundary_onTuples`;
* `NerveMaps.coboundary_cupFun`: the Leibniz rule for functions of tuples;
* `NerveMaps.SRepresents c x`: the cocycle `c` represents the class `x ∈ Hᵏ(X; R)`, with
  `exists_sRepresents`, `SRepresents.eq_zero_iff`, `SRepresents.map` and `SRepresents.cup`.
-/

noncomputable section

open CategoryTheory Convexity Finset Opposite Simplicial
open TopComb.AlexanderSpanier TopComb.TopObstruction TopComb.Smith

namespace TopComb.NerveMaps

section Leibniz

variable {X R : Type*} [CommRing R]

/-- **The Leibniz rule for functions of tuples.** -/
theorem coboundary_cupFun {p q n : ℕ} (h : p + q = n) (c : (Fin (p + 1) → X) → R)
    (d : (Fin (q + 1) → X) → R) (a : Fin (n + 2) → X) :
    coboundary (cupFun h c d) a = cupFun (n := n + 1) (by omega) (coboundary c) d a +
      (-1 : R) ^ p * cupFun (n := n + 1) (p := p) (q := q + 1) (by omega) c (coboundary d) a := by
  subst h
  have key := CechBorel.seqProd_leibniz (LinearMap.mul R R) c d (seqExt a)
  have hcob {r : ℕ} (e : (Fin (r + 1) → X) → R) (w : ℕ → X) :
      CechBorel.seqCob R e w = coboundary e (seqSeg (r + 1) w) := by
    rw [CechBorel.seqCob, coboundary, ← Fin.sum_univ_eq_sum_range
      (fun j => (-1 : R) ^ j • e (seqSeg r (seqDel j w)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [seqSeg_comp_succAbove, neg_one_pow_zsmul R]
  have hf {r s t : ℕ} (hr : r + s = t) (a : Fin (t + 1) → X) :
      a ∘ front hr = seqSeg r (seqExt a) :=
    funext fun i => (seqExt_apply_of_le a (by omega)).symm
  have hb {r s t : ℕ} (hr : r + s = t) (a : Fin (t + 1) → X) :
      a ∘ back hr = seqSeg s fun i => seqExt a (r + i) :=
    funext fun i => (seqExt_apply_of_le a (by omega)).symm
  rw [← Fin.sum_univ_eq_sum_range (fun j => (-1 : R) ^ j •
    CechBorel.seqProd (LinearMap.mul R R) c d (seqDel j (seqExt a)))] at key
  rw [hcob, hcob] at key
  simp only [cupFun, hf, hb]
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_one_pow_zsmul R, CechBorel.seqProd]
  refine congrArg _ (congrArg₂ (fun x y => c x * d y) ?_ ?_)
  · exact (hf rfl _).trans (seqSeg_congr fun i hi => seqExt_comp_succAbove a j (by omega))
  · exact (hb rfl _).trans (seqSeg_congr fun i hi => seqExt_comp_succAbove a j (by omega))

end Leibniz

section Functions

variable {X Z R : Type*} [TopologicalSpace X] [TopologicalSpace Z] {k l m : ℕ}

/-- The map of simplices of a map of vertices. -/
def simplexMap (e : Fin k → Fin l) : C(ObSimplex k, ObSimplex l) :=
  ⟨StdSimplex.map e, StdSimplex.continuous_map ℝ e⟩

theorem simplexMap_comp (e' : Fin l → Fin m) (e : Fin k → Fin l) :
    (simplexMap e').comp (simplexMap e) = simplexMap (e' ∘ e) :=
  ContinuousMap.ext fun p => (StdSimplex.map_comp p e e').symm

theorem simplexMap_id : simplexMap (id : Fin k → Fin k) = .id _ :=
  ContinuousMap.ext fun p => StdSimplex.map_id p

/-- The values of `c` on the faces of `σ`. -/
def onTuples (c : C(ObSimplex k, X) → R) (σ : C(ObSimplex l, X)) (a : Fin k → Fin l) : R :=
  c (σ.comp (simplexMap a))

theorem onTuples_id (c : C(ObSimplex k, X) → R) (σ : C(ObSimplex k, X)) :
    onTuples c σ id = c σ := by
  rw [onTuples, simplexMap_id, ContinuousMap.comp_id]

theorem onTuples_comp (c : C(ObSimplex k, X) → R) (σ : C(ObSimplex m, X)) (e : Fin l → Fin m)
    (a : Fin k → Fin l) : onTuples c (σ.comp (simplexMap e)) a = onTuples c σ (e ∘ a) := by
  rw [onTuples, ContinuousMap.comp_assoc, simplexMap_comp]
  rfl

/-- The pullback of a cochain. -/
def spull (f : C(X, Z)) (c : C(ObSimplex k, Z) → R) : C(ObSimplex k, X) → R :=
  fun σ => c (f.comp σ)

/-- **The coboundary of a singular cochain.** -/
def scob [AddCommGroup R] (c : C(ObSimplex k, X) → R) : C(ObSimplex (k + 1), X) → R :=
  fun σ => ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ) • c (σ.comp (simplexMap j.succAbove))

theorem scob_eq [AddCommGroup R] (c : C(ObSimplex k, X) → R) (σ : C(ObSimplex (k + 1), X)) :
    scob c σ = coboundary (onTuples c σ) id := rfl

/-- The coboundary is computed on tuples. -/
theorem coboundary_onTuples [AddCommGroup R] (c : C(ObSimplex k, X) → R) (σ : C(ObSimplex l, X)) :
    coboundary (onTuples c σ) = onTuples (scob c) σ := by
  funext a
  refine Finset.sum_congr rfl fun j _ => congrArg _ (congrArg c ?_)
  rw [ContinuousMap.comp_assoc, simplexMap_comp]

theorem scob_scob [AddCommGroup R] (c : C(ObSimplex k, X) → R) : scob (scob c) = 0 := by
  funext σ
  rw [scob_eq, ← coboundary_onTuples, coboundary_coboundary]
  rfl

theorem scob_sub [AddCommGroup R] (c d : C(ObSimplex k, X) → R) :
    scob (c - d) = scob c - scob d :=
  funext fun σ => congrFun (coboundary_sub (onTuples c σ) (onTuples d σ)) id

theorem scob_spull [AddCommGroup R] (f : C(X, Z)) (c : C(ObSimplex k, Z) → R) :
    scob (spull f c) = spull f (scob c) := rfl

/-- The product with the front and the back face. -/
def scup [Mul R] {p q n : ℕ} (h : p + q = n) (c : C(ObSimplex (p + 1), X) → R)
    (d : C(ObSimplex (q + 1), X) → R) : C(ObSimplex (n + 1), X) → R :=
  fun σ => cupFun h (onTuples c σ) (onTuples d σ) id

theorem onTuples_scup [Mul R] {p q n : ℕ} (h : p + q = n) (c : C(ObSimplex (p + 1), X) → R)
    (d : C(ObSimplex (q + 1), X) → R) (σ : C(ObSimplex l, X)) :
    onTuples (scup h c d) σ = cupFun h (onTuples c σ) (onTuples d σ) := by
  funext a
  rw [onTuples, scup, cupFun, cupFun, onTuples_comp, onTuples_comp]
  rfl

theorem scup_spull [Mul R] {p q n : ℕ} (h : p + q = n) (f : C(X, Z))
    (c : C(ObSimplex (p + 1), Z) → R) (d : C(ObSimplex (q + 1), Z) → R) :
    scup h (spull f c) (spull f d) = spull f (scup h c d) := rfl

/-- The Leibniz rule for a cocycle on the right. -/
theorem scob_scup_of_right {R : Type*} [CommRing R] {p q n : ℕ} (h : p + q = n)
    (c : C(ObSimplex (p + 1), X) → R) (d : C(ObSimplex (q + 1), X) → R) (hd : scob d = 0) :
    scob (scup h c d) = scup (n := n + 1) (by omega) (scob c) d := by
  funext σ
  rw [scob_eq, onTuples_scup, coboundary_cupFun, coboundary_onTuples, coboundary_onTuples, hd]
  have : cupFun (n := n + 1) (p := p) (q := q + 1) (by omega) (onTuples c σ)
      (onTuples (0 : C(ObSimplex (q + 2), X) → R) σ) id = 0 := mul_zero _
  rw [this, mul_zero, add_zero]
  rfl

end Functions

section Classes

variable {R : Type} [CommRing R] {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {k : ℕ}

/-- Functions on maps of simplices are singular cochains. -/
def scochain : (C(ObSimplex (k + 1), X) → R) ≃+ (ResidueTwo.Cochains R (TopCat.of X)).X k where
  toFun c := ResidueTwo.values.symm fun σ => c ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ)
  invFun c σ := ResidueTwo.values c (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).symm σ)
  left_inv c := funext fun σ => by simp
  right_inv c := by simp
  map_add' c d := (map_add ResidueTwo.values.symm _ _)

theorem values_scochain (c : C(ObSimplex (k + 1), X) → R) (σ) :
    ResidueTwo.values (scochain c) σ = c ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) :=
  congrFun (AddEquiv.apply_symm_apply _ _) σ

theorem scochain_scob (c : C(ObSimplex (k + 1), X) → R) :
    (ResidueTwo.Cochains R (TopCat.of X)).d k (k + 1) (scochain c) = scochain (scob c) :=
  ResidueTwo.ext_values fun σ => by
    rw [ResidueTwo.values_d, values_scochain, scob]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (values_scochain c _)

theorem scochain_spull (f : C(X, Z)) (c : C(ObSimplex (k + 1), Z) → R) :
    ResidueTwo.pullC (TopCat.ofHom f) (scochain c) = scochain (spull f c) :=
  ResidueTwo.ext_values fun σ => by
    rw [ResidueTwo.values_pullC, values_scochain, values_scochain]
    rfl

theorem scochain_scup {p q n : ℕ} (h : p + q = n) (c : C(ObSimplex (p + 1), X) → R)
    (d : C(ObSimplex (q + 1), X) → R) :
    ResidueTwo.cupC h (scochain c) (scochain d) = scochain (scup h c d) :=
  ResidueTwo.ext_values fun σ => by
    rw [ResidueTwo.values_cupC, values_scochain, values_scochain, values_scochain, scup, cupFun]
    have he : (fun i : Fin (q + 1) => (⟨i.1 + p, by omega⟩ : Fin (n + 1))) = back h :=
      funext fun i => Fin.ext (Nat.add_comm _ _)
    exact congrArg₂ (· * ·) rfl (congrArg (fun e => d
      (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ).comp (simplexMap e))) he)

/-- **The cocycle `c` represents the class `x`** of `Hᵏ(X; R)`. -/
def SRepresents (c : C(ObSimplex (k + 1), X) → R) (x : CohomologyGroup R (TopCat.of X) k) : Prop :=
  ∃ hc, ResidueTwo.cls (scochain c) hc = x

theorem exists_sRepresents (x : CohomologyGroup R (TopCat.of X) k) :
    ∃ c : C(ObSimplex (k + 1), X) → R, SRepresents c x := by
  obtain ⟨c, hc, rfl⟩ := ResidueTwo.exists_cls x
  obtain ⟨c, rfl⟩ := scochain.surjective c
  exact ⟨c, hc, rfl⟩

theorem exists_class_of_scob {c : C(ObSimplex (k + 1), X) → R} (hc : scob c = 0) :
    ∃ x : CohomologyGroup R (TopCat.of X) k, SRepresents c x :=
  ⟨_, by rw [scochain_scob, hc, map_zero], rfl⟩

namespace SRepresents

variable {c d : C(ObSimplex (k + 1), X) → R} {x y : CohomologyGroup R (TopCat.of X) k}

theorem scob_eq_zero (h : SRepresents c x) : scob c = 0 := by
  obtain ⟨hc, -⟩ := h
  rw [scochain_scob, ← map_zero scochain] at hc
  exact scochain.injective hc

/-- Two cocycles have the same class if and only if they differ by a coboundary. -/
theorem eq_iff {c d : C(ObSimplex (k + 2), X) → R} {x y : CohomologyGroup R (TopCat.of X) (k + 1)}
    (h : SRepresents c x) (h' : SRepresents d y) :
    x = y ↔ ∃ b : C(ObSimplex (k + 1), X) → R, scob b = c - d := by
  obtain ⟨hc, rfl⟩ := h
  obtain ⟨hd, rfl⟩ := h'
  rw [ResidueTwo.cls_eq_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := scochain.surjective b
    exact ⟨b, scochain.injective ((scochain_scob b).symm.trans (hb.trans (map_sub _ _ _).symm))⟩
  · rintro ⟨b, hb⟩
    exact ⟨scochain b, (scochain_scob b).trans (by rw [hb, map_sub])⟩

theorem zero : SRepresents (0 : C(ObSimplex (k + 1), X) → R) 0 :=
  ⟨by rw [map_zero, map_zero], ResidueTwo.cls_eq_zero _ (map_zero _)⟩

/-- A cocycle represents zero if and only if it is a coboundary. -/
theorem eq_zero_iff {c : C(ObSimplex (k + 2), X) → R} {x : CohomologyGroup R (TopCat.of X) (k + 1)}
    (h : SRepresents c x) : x = 0 ↔ ∃ b : C(ObSimplex (k + 1), X) → R, scob b = c := by
  rw [h.eq_iff zero, sub_zero]

/-- Pullbacks of classes. -/
theorem map {c : C(ObSimplex (k + 1), Z) → R} {x : CohomologyGroup R (TopCat.of Z) k}
    (h : SRepresents c x) (f : C(X, Z)) :
    SRepresents (spull f c) (cohomologyMap (TopCat.ofHom f) k x) := by
  obtain ⟨hc, rfl⟩ := h
  exact ⟨by rw [scochain_scob, scob_spull, scob_eq_zero ⟨hc, rfl⟩]; exact map_zero _,
    (ResidueTwo.cls_congr (scochain_spull f c).symm _ _).trans (ResidueTwo.map_cls _ _ _).symm⟩

/-- Products of classes. -/
theorem cup {p q n : ℕ} (h : p + q = n) {c : C(ObSimplex (p + 1), X) → R}
    {d : C(ObSimplex (q + 1), X) → R} {x : CohomologyGroup R (TopCat.of X) p}
    {y : CohomologyGroup R (TopCat.of X) q} (hc : SRepresents c x) (hd : SRepresents d y) :
    SRepresents (scup h c d) (cohomologyCup h x y) := by
  obtain ⟨hc, rfl⟩ := hc
  obtain ⟨hd, rfl⟩ := hd
  exact ⟨by rw [← scochain_scup]; exact ResidueTwo.d_cupC_eq_zero h hc hd,
    (ResidueTwo.cls_congr (scochain_scup h c d).symm _ _).trans (ResidueTwo.cup_cls h _ _ _ _).symm⟩

end SRepresents

end Classes

end TopComb.NerveMaps
