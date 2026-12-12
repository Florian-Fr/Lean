module

public import Youden.GaleGeometry
public import Youden.CoverAffine
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Radon partitions and strict linear separations of a Gale dual

A point in the intersection of two convex hulls gives a dependence with weakly
prescribed signs. The support of a nonzero dependence of a configuration in
general position spans its homogenized space. This permits a perturbation of
the dependence assigning the prescribed strict signs to the zero coordinates.
-/

noncomputable section
namespace Youden

open Finset Module Submodule Set
open scoped RealInnerProductSpace

variable {n d q : ℕ}

private theorem sum_affineEvaluation_eq_zero_iff (x : Fin n → Pt d) (w : Fin n → ℝ) :
    (∑ i, w i • Cover.affineEvaluation (x i)) = 0 ↔ IsAffRel x w := by
  constructor
  · intro hw
    have he (u : Dual ℝ (Pt d)) (b : ℝ) : ∑ i, w i * (u (x i) + b) = 0 := by
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Cover.affineEvaluation_apply,
        smul_eq_mul, LinearMap.zero_apply] using
        congrArg (fun f : Dual ℝ (Dual ℝ (Pt d) × ℝ) => f (u,b)) hw
    refine ⟨by simpa using he 0 1, (Module.eval_apply_eq_zero_iff ℝ _).mp ?_⟩
    ext u
    simpa only [Module.Dual.eval_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, add_zero] using he u 0
  · rintro ⟨hs, hv⟩
    apply LinearMap.ext
    rintro ⟨u,b⟩
    have hv' := congrArg u hv
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hv'
    simp [LinearMap.sum_apply, mul_add, sum_add_distrib, ← sum_mul, hs, hv']

/-- A nonzero linear dependence in general position has spanning support. -/
private theorem relation_support_spans {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : Fin n → V)
    (gp : ∀ {m : ℕ} (e : Fin m ↪ Fin n), m ≤ finrank ℝ V → LinearIndependent ℝ (v ∘ e))
    (w : Fin n → ℝ) (hne : w ≠ 0) (hw : (∑ i, w i • v i) = 0) :
    span ℝ (Set.range (fun i : {i // w i ≠ 0} => v i.val)) = ⊤ := by
  classical
  let s := univ.filter fun i => w i ≠ 0
  have smem : ∀ i, i ∈ s ↔ w i ≠ 0 := by simp [s]
  have li (t : Finset (Fin n)) (ht : t.card ≤ finrank ℝ V) :
      LinearIndependent ℝ (fun i : t => v i.val) :=
    (linearIndependent_equiv t.equivFin.symm).mp
      (gp (t.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)) ht)
  have hcard : finrank ℝ V ≤ s.card := by
    by_contra! hs
    have hsub : (∑ i ∈ s, w i • v i) = 0 :=
      (sum_subset (subset_univ s) (fun i _ hi => by simp [not_ne_iff.mp (mt (smem i).mpr hi)])).trans hw
    have hzero := Fintype.linearIndependent_iff.mp (li s hs.le) (fun i => w i.val)
      ((sum_coe_sort s (fun i => w i • v i)).trans hsub)
    apply hne
    funext i
    by_contra hi
    exact hi (hzero ⟨i, (smem i).mpr hi⟩)
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hcard
  have ht := (li t htc.le).span_eq_top_of_card_eq_finrank' (by simpa using htc)
  apply top_unique
  rw [← ht]
  apply span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.val, (smem i.val).mp (hts i.property)⟩, rfl⟩

/-- Coordinates outside a spanning set can be prescribed freely in a linear relation. -/
private theorem complete_to_relation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Fin n → V) {P : Fin n → Prop}
    (hspan : span ℝ (Set.range (fun i : Subtype P => v i.val)) = ⊤) (a : Fin n → ℝ) :
    ∃ u : Fin n → ℝ, (∑ i, u i • v i) = 0 ∧ ∀ i, ¬ P i → u i = a i := by
  classical
  let s := univ.filter P
  have mems : ∀ i, i ∈ s ↔ P i := by simp [s]
  have htop : -(∑ i, a i • v i) ∈ span ℝ (Set.range (fun i : Subtype P => v i.val)) := by
    rw [hspan]
    trivial
  obtain ⟨b, hb⟩ := (mem_span_range_iff_exists_fun ℝ).mp htop
  let r (i : Fin n) := if hi : P i then b ⟨i, hi⟩ else 0
  have hsum : (∑ i, r i • v i) = -(∑ i, a i • v i) := by
    calc
      _ = ∑ i ∈ s, r i • v i :=
        (sum_subset (subset_univ s) (fun i _ hi => by simp [r, mt (mems i).mpr hi])).symm
      _ = ∑ i : Subtype P, r i.val • v i.val := sum_subtype s mems _
      _ = ∑ j : Subtype P, b j • v j.val := sum_congr rfl fun j _ => by simp [r, j.property]
      _ = _ := hb
  exact ⟨fun i => a i+r i, by simp [add_smul, sum_add_distrib, hsum], fun i hi => by simp [r, hi]⟩

/-- Prescribe any desired signs at the zero coordinates while preserving all
existing nonzero signs of a dependence with spanning support. -/
private theorem strictify_relation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Fin n → V) (w : Fin n → ℝ) (A : Finset (Fin n))
    (hw : (∑ i, w i • v i) = 0)
    (hspan : span ℝ (Set.range (fun i : {i // w i ≠ 0} => v i.val)) = ⊤)
    (hp : ∀ i ∈ A, 0 ≤ w i) (hm : ∀ i ∉ A, w i ≤ 0) :
    ∃ l : Fin n → ℝ, (∑ i, l i • v i) = 0 ∧
      (∀ i ∈ A, 0 < l i) ∧ (∀ i ∉ A, l i < 0) := by
  classical
  let a (i : Fin n) : ℝ := if i ∈ A then 1 else -1
  obtain ⟨u, hu, hu₀⟩ := complete_to_relation v hspan a
  let C : ℝ := 1 + ∑ j, |u j / w j|
  have hC (i : Fin n) : 0 < C + u i / w i := by
    have bound := single_le_sum (s := univ) (f := fun j => |u j / w j|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    dsimp [C]
    linarith [neg_abs_le (u i / w i)]
  have heq (i : Fin n) (hi : w i ≠ 0) : C*w i + u i = (C + u i / w i) * w i := by
    rw [add_mul C (u i / w i), div_mul_cancel₀ _ hi]
  refine ⟨fun i => C*w i+u i, ?_, ?_, ?_⟩
  · simp [add_smul, sum_add_distrib, mul_smul, ← smul_sum, hw, hu]
  · intro i hi
    by_cases hw0 : w i = 0
    · simp [a, hi, hw0, hu₀ i (not_ne_iff.mpr hw0)]
    · change 0 < C*w i+u i
      rw [heq i hw0]
      exact mul_pos (hC _) ((hp i hi).lt_of_ne' hw0)
  · intro i hi
    by_cases hw0 : w i = 0
    · simp [a, hi, hw0, hu₀ i (not_ne_iff.mpr hw0)]
    · change C*w i+u i < 0
      rw [heq i hw0]
      exact mul_neg_of_pos_of_neg (hC _) ((hm i hi).lt_of_ne hw0)

/-- For nonempty configurations in affine general position the sides of every
Radon partition have a dependence with the prescribed strict signs. -/
theorem Cover.AffineGeneralPosition.radon_iff_strict_relation {x : Fin n → Pt d}
    (hx : Cover.AffineGeneralPosition x) (hn : 0 < n) (A : Finset (Fin n)) :
    IsRadonPartition x A ↔ ∃ l, IsAffRel x l ∧ (∀ i ∈ A, 0 < l i) ∧ ∀ i ∉ A, l i < 0 := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, hne, hp, hm⟩ := h.exists_signed_relation
    let v (i : Fin n) := Cover.affineEvaluation (x i)
    have hw' := (sum_affineEvaluation_eq_zero_iff x w).mpr hw
    have hs := relation_support_spans v (fun e he =>
      hx.homogenize e (by simpa only [Subspace.dual_finrank_eq] using he)) w hne hw'
    obtain ⟨l, hl, hA, hAc⟩ := strictify_relation v w A hw' hs hp hm
    exact ⟨l, (sum_affineEvaluation_eq_zero_iff x l).mp hl, hA, hAc⟩
  · rintro ⟨l, hl, hp, hm⟩
    have hnz (i : Fin n) : l i ≠ 0 := by
      by_cases hi : i ∈ A
      · exact (hp i hi).ne'
      · exact (hm i hi).ne
    have hne : l ≠ 0 := fun h => hnz ⟨0,hn⟩ (congrFun h ⟨0,hn⟩)
    have hA : A = univ.filter fun i => 0 < l i := by
      ext i
      simp only [mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp i, fun hi => by_contra fun h => (hm i h).not_gt hi⟩
    rw [hA]
    exact hl.radon_positive hne

/-- Every affine relation is the vector of evaluations of a linear separator
on the Gale points, in the original labeling. -/
theorem IsGaleDual.affRel_iff_exists_inner {x : Fin n → Pt d} {y : Fin n → Pt q}
    (h : IsGaleDual x y) (l : Fin n → ℝ) :
    IsAffRel x l ↔ ∃ u : Pt q, ∀ i, inner ℝ (y i) u = l i := by
  let v : Pt n := WithLp.toLp 2 l
  have coord (a : Fin q → ℝ) (i : Fin n) :
      (∑ j, a j • coordinateRows y j) i = inner ℝ (y i) (WithLp.toLp 2 a) := by
    change EuclideanSpace.proj i (∑ j, a j • coordinateRows y j) = _
    rw [map_sum]
    simp [PiLp.inner_apply]
  constructor
  · intro hr
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp ((h.2 v).mpr hr)
    exact ⟨WithLp.toLp 2 a, fun i =>
      (coord a i).symm.trans (congrArg (fun p : Pt n => p i) ha)⟩
  · rintro ⟨u, hu⟩
    apply (h.2 v).mp
    apply (mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨u.ofLp, ?_⟩
    ext i
    exact (coord u.ofLp i).trans (hu i)

/-- **Gale separation correspondence.** A labeled set is a side of a Radon
partition exactly when the corresponding Gale points admit that strict linear
separation. The empty and full sides are included in the equivalence. -/
theorem IsGaleDual.radon_iff_strictSeparation {x : Fin n → Pt d} {y : Fin n → Pt q}
    (h : IsGaleDual x y) (hx : Cover.AffineGeneralPosition x) (hn : 0 < n)
    (A : Finset (Fin n)) : IsRadonPartition x A ↔
      Cover.StrictSeparation (fun i => (innerSL ℝ (y i)).toLinearMap) A := by
  rw [hx.radon_iff_strict_relation hn A]
  constructor
  · rintro ⟨l, hl, hp, hm⟩
    obtain ⟨u, hu⟩ := (h.affRel_iff_exists_inner l).mp hl
    refine ⟨u, fun i hi => ?_, fun i hi => ?_⟩
    · change 0 < inner ℝ (y i) u
      rw [hu]; exact hp i hi
    · change inner ℝ (y i) u < 0
      rw [hu]; exact hm i hi
  · rintro ⟨u, hp, hm⟩
    let l (i : Fin n) := inner ℝ (y i) u
    exact ⟨l, (h.affRel_iff_exists_inner l).mpr ⟨u, fun _ => rfl⟩, hp, hm⟩

/-- Under the complementary dimension equation, a Gale dual of an affine
general-position family is in linear general position. The complementary
coordinates always contain a full affine basis, so the values on any selected
`q` or fewer labels can be interpolated by a homogeneous linear functional. -/
theorem IsGaleDual.generalPosition {x : Fin n → Pt d} {y : Fin n → Pt q}
    (h : IsGaleDual x y) (hx : Cover.AffineGeneralPosition x) (hdim : n = d+q+1) :
    Cover.GeneralPosition (fun i => (innerSL ℝ (y i)).toLinearMap) := by
  classical
  intro m e hm
  have hmq : m ≤ q := by simpa using hm
  let v (i : Fin n) := Cover.affineEvaluation (x i)
  let s := (Finset.univ.map e)ᶜ
  have hcard : d+1 ≤ s.card := by
    simp only [s, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hcard
  have hdimV : finrank ℝ (Dual ℝ (Pt d) × ℝ) = d+1 := by
    simp [Module.finrank_prod, Subspace.dual_finrank_eq]
  have htli : LinearIndependent ℝ (fun i : t => v i.val) :=
    (linearIndependent_equiv t.equivFin.symm).mp
      (hx.homogenize (t.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
        (by rw [hdimV, htc]))
  have hspan := htli.span_eq_top_of_card_eq_finrank'
    (by rw [Subspace.dual_finrank_eq, hdimV, Fintype.card_coe, htc])
  have hdis (i : Fin m) : e i ∉ t := fun hi => (mem_compl.mp (hts hi)) (by simp)
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  let b (i : Fin n) : ℝ := if i = e j then 1 else 0
  obtain ⟨w, hw, hw'⟩ := complete_to_relation v (P := fun i => i ∈ t) hspan b
  obtain ⟨u, hu⟩ := (h.affRel_iff_exists_inner w).mp ((sum_affineEvaluation_eq_zero_iff x w).mp hw)
  have rhoi (i : Fin m) : inner ℝ (y (e i)) u = if i=j then 1 else 0 := by
    simpa [b] using (hu (e i)).trans (hw' (e i) (hdis i))
  have h_eval := congrArg (fun F : Dual ℝ (Pt q) => F u) ha
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h_eval
  change (∑ i, a i * inner ℝ (y (e i)) u) = 0 at h_eval
  simpa [rhoi] using h_eval

end Youden
