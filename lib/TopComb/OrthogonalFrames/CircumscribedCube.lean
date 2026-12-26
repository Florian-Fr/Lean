module

public import TopComb.OrthogonalFrames.Spheres
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Circumscribed cubes

Let `V` be an inner product space of dimension `n`.

* `TopComb.OrthogonalFrames.cube b l w`: the cube of side `w` with edges parallel to the
  orthonormal basis `b` and lower coordinates `l`.
* `TopComb.OrthogonalFrames.exists_circumscribed_cube`: every nonempty compact set `K ⊆ V` lies in
  a cube each of whose `2 n` facets contains a point of `K`. The side is positive unless `K` is a
  single point.
* `TopComb.OrthogonalFrames.inter_nonempty_of_maximal_face`: if the facets of a cube of positive
  side contain points of `K`, then every maximal proper exposed face of the cube meets `K`.

The width of `K` in the direction `u` is a continuous function on the unit sphere, and by the
theorem of Kakutani, Yamabe and Yujobô it is constant on some orthonormal basis.
-/

noncomputable section

open Set Topology Metric Module
open scoped RealInnerProductSpace

namespace TopComb.OrthogonalFrames

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cube of side `w` with edges parallel to the orthonormal basis `b`, consisting of the points
whose `i`-th coordinate lies in `[lᵢ, lᵢ + w]`. -/
def cube {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (l : ι → ℝ) (w : ℝ) : Set V :=
  {x | ∀ i, l i ≤ ⟪b i, x⟫ ∧ ⟪b i, x⟫ ≤ l i + w}

/-- **Circumscribed cubes.** Every nonempty compact subset `K` of an inner product space of finite
dimension lies in a cube each of whose facets contains a point of `K`. -/
theorem exists_circumscribed_cube [FiniteDimensional ℝ V] {K : Set V} (hK : IsCompact K)
    (hne : K.Nonempty) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) (l : Fin (finrank ℝ V) → ℝ) (w : ℝ),
      0 ≤ w ∧ (K.Nontrivial → 0 < w) ∧ K ⊆ cube b l w ∧
        ∀ i, (∃ x ∈ K, ⟪b i, x⟫ = l i) ∧ ∃ x ∈ K, ⟪b i, x⟫ = l i + w := by
  have hc : Continuous fun p : V × V => ⟪p.1, p.2⟫ := by fun_prop
  let m (u : V) : ℝ := sInf ((fun x => ⟪u, x⟫) '' K)
  let M (u : V) : ℝ := sSup ((fun x => ⟪u, x⟫) '' K)
  have hm (u : V) : ∃ x ∈ K, ⟪u, x⟫ = m u := by
    obtain ⟨x, hx, h⟩ := hK.exists_sInf_image_eq hne (f := fun x => ⟪u, x⟫) (by fun_prop)
    exact ⟨x, hx, h.symm⟩
  have hM (u : V) : ∃ x ∈ K, ⟪u, x⟫ = M u := by
    obtain ⟨x, hx, h⟩ := hK.exists_sSup_image_eq hne (f := fun x => ⟪u, x⟫) (by fun_prop)
    exact ⟨x, hx, h.symm⟩
  have hb (u : V) : IsCompact ((fun x => ⟪u, x⟫) '' K) := hK.image (by fun_prop)
  have hle (u x : V) (hx : x ∈ K) : m u ≤ ⟪u, x⟫ ∧ ⟪u, x⟫ ≤ M u :=
    ⟨csInf_le (hb u).bddBelow (mem_image_of_mem _ hx),
      le_csSup (hb u).bddAbove (mem_image_of_mem _ hx)⟩
  obtain ⟨b, h⟩ := exists_orthonormalBasis_eq (V := V) (f := fun u => M u - m u)
    ((hK.continuous_sSup hc).sub (hK.continuous_sInf hc)).continuousOn
  obtain ⟨w, hw0, hw⟩ : ∃ w, 0 ≤ w ∧ ∀ i, M (b i) - m (b i) = w := by
    rcases isEmpty_or_nonempty (Fin (finrank ℝ V)) with h0 | ⟨⟨i⟩⟩
    · exact ⟨0, le_rfl, fun i => h0.elim i⟩
    · obtain ⟨x, hx⟩ := hne
      have := hle (b i) x hx
      exact ⟨M (b i) - m (b i), by linarith, fun j => h j i⟩
  have hw' (i) : M (b i) = m (b i) + w := by linarith [hw i]
  refine ⟨b, fun i => m (b i), w, hw0, ?_, fun x hx i => ?_, fun i => ⟨hm _, ?_⟩⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine hw0.lt_of_ne fun h0 => hxy ?_
    refine b.repr.injective (PiLp.ext fun i => ?_)
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have h1 := hle (b i) x hx
    have h2 := hle (b i) y hy
    rw [hw', ← h0, add_zero] at h1 h2
    linarith
  · rw [← hw']; exact hle (b i) x hx
  · rw [← hw']; exact hM (b i)

/-- If moving in the direction `u` up to the value `M` stays in `C`, then a maximal proper face of
`C` on which a functional with a positive value at `u` is maximal is the face `⟪u, x⟫ = M`. -/
private theorem face_aux {C K F : Set V} {u : V} {M : ℝ} (φ : StrongDual ℝ V) (hu : 0 < φ u)
    (hle : ∀ x ∈ C, ⟪u, x⟫ ≤ M) (hadd : ∀ x ∈ C, x + (M - ⟪u, x⟫) • u ∈ C)
    (hK : ∃ p ∈ K, p ∈ C ∧ ⟪u, p⟫ = M) (hC : ∃ p ∈ C, ⟪u, p⟫ ≠ M)
    (hF : Maximal (fun F => IsExposed ℝ C F ∧ F.Nonempty ∧ F ≠ C) F)
    (hφ : F = {x ∈ C | ∀ y ∈ C, φ y ≤ φ x}) : (F ∩ K).Nonempty := by
  obtain ⟨p, hpK, hpC, hp⟩ := hK
  obtain ⟨p', hp'C, hp'⟩ := hC
  have h1 : F ⊆ {x ∈ C | ⟪u, x⟫ = M} := by
    intro x hx
    rw [hφ] at hx
    refine ⟨hx.1, (hle x hx.1).antisymm ?_⟩
    have h2 := hx.2 _ (hadd x hx.1)
    rw [map_add, map_smul, smul_eq_mul] at h2
    by_contra! h3
    nlinarith [mul_pos (sub_pos.2 h3) hu]
  have h2 : IsExposed ℝ C {x ∈ C | ⟪u, x⟫ = M} := fun _ => ⟨innerSL ℝ u, by
    ext x
    refine and_congr_right fun hx => ⟨fun h y hy => ?_, fun h => ?_⟩
    · exact (hle y hy).trans h.ge
    · exact (hle x hx).antisymm (hp.ge.trans (h p hpC))⟩
  exact ⟨p, hF.2 ⟨h2, ⟨p, hpC, hp⟩, fun h => hp' (h.ge hp'C).2⟩ h1 ⟨hpC, hp⟩, hpK⟩

/-- If a cube of positive side contains `K` and the facets given by the coordinates contain points
of `K`, then every maximal proper face of the cube meets `K`. Here a face is a nonempty exposed
face. -/
theorem inter_nonempty_of_maximal_face {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ V}
    {l : ι → ℝ} {w : ℝ} (hw : 0 < w) {K : Set V} (hK : K ⊆ cube b l w)
    (h : ∀ i, (∃ x ∈ K, ⟪b i, x⟫ = l i) ∧ ∃ x ∈ K, ⟪b i, x⟫ = l i + w) {F : Set V}
    (hF : Maximal (fun F => IsExposed ℝ (cube b l w) F ∧ F.Nonempty ∧ F ≠ cube b l w) F) :
    (F ∩ K).Nonempty := by
  classical
  obtain ⟨φ, hφ⟩ := hF.1.1 hF.1.2.1
  obtain ⟨i, hi⟩ : ∃ i, φ (b i) ≠ 0 := by
    by_contra! h0
    have h1 : φ = 0 := ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => by
      rw [b.coe_toBasis]; exact h0 i)
    refine hF.1.2.2 (hφ.trans ?_)
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun y _ => by rw [h1]; exact le_rfl⟩⟩
  have hin (i j : ι) : ⟪b i, b j⟫ = if i = j then (1 : ℝ) else 0 := b.inner_eq_ite i j
  obtain ⟨⟨p, hp, hpl⟩, ⟨p', hp', hpl'⟩⟩ := h i
  rcases lt_or_gt_of_ne hi with hi | hi
  · refine face_aux (u := -b i) (M := -l i) φ (by rw [map_neg]; linarith) ?_ ?_
      ⟨p, hp, hK hp, by rw [inner_neg_left, hpl]⟩
      ⟨p', hK hp', by rw [inner_neg_left, hpl']; intro h; linarith⟩ hF hφ
    · intro x hx
      rw [inner_neg_left]
      linarith [(hx i).1]
    · intro x hx j
      rw [inner_neg_left, inner_add_right, inner_smul_right, inner_neg_right, hin]
      have := hx j
      split_ifs with hij
      · subst hij; constructor <;> linarith
      · constructor <;> linarith
  · refine face_aux (u := b i) (M := l i + w) φ hi (fun x hx => (hx i).2) ?_
      ⟨p', hp', hK hp', hpl'⟩ ⟨p, hK hp, by rw [hpl]; intro h; linarith⟩ hF hφ
    intro x hx j
    rw [inner_add_right, inner_smul_right, hin]
    have := hx j
    split_ifs with hij
    · subst hij; constructor <;> linarith
    · constructor <;> linarith

end TopComb.OrthogonalFrames
