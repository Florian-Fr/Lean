module

public import TopComb.ColoredTverberg.Rainbow
public import TopComb.Prescribable.Exact
public import TopComb.Tverberg.Constraints.Unavoidable

@[expose] public section

/-!
# Pulling back a rainbow coincidence after adding vertices

Extra vertices are covered by sets of cardinality less than the number of parts. Equalizing
their coordinate masses forces every coincidence point onto the old face. A continuous
extension of the original map is evaluated on the old coordinates, so no division by an
old-face mass is needed.
-/

noncomputable section

open Finset

namespace TopComb.ColoredTverberg

theorem rainbow_partition_of_extension {r d N M t : ℕ} {ι κ : Type*}
    (hr : 0 < r) (col : Fin (N + 1) → ι) (col' : Fin (M + 1) → κ)
    (e : Fin (N + 1) ↪ Fin (M + 1))
    (hcol : ∀ v w, col v = col w → col' (e v) = col' (e w))
    (S : Fin t → Finset (Fin (M + 1))) (hS : ∀ a, (S a).card < r)
    (hcover : ∀ w, w ∉ Set.range e → ∃ a, w ∈ S a)
    (hlarge : ∀ g : (Fin (M + 1) → ℝ) → Fin (d + t) → ℝ,
      ContinuousOn g (Cx.rainbow col').space →
      ∃ σ : Fin r → Finset (Fin (M + 1)),
        (∀ i, σ i ∈ (Cx.rainbow col').faces) ∧
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet g σ)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  classical
  obtain ⟨F, hF, hFf⟩ := exists_continuous_extension (Cx.isClosed_space _) hf
  let q : (Fin (M + 1) → ℝ) → Fin (d + t) → ℝ :=
    fun x => Fin.append (F (fun v => x (e v))) (fun a => ∑ v ∈ S a, x v)
  have hpull : Continuous (fun x : Fin (M + 1) → ℝ => fun v => x (e v)) :=
    continuous_pi fun v => continuous_apply (e v)
  have hq : Continuous q := continuous_pi fun j => by
    induction j using Fin.addCases with
    | left j =>
      simp only [q, Fin.append_left]
      exact (continuous_apply j).comp (hF.comp hpull)
    | right j =>
      simp only [q, Fin.append_right]
      exact continuous_finsetSum _ (fun v _ => continuous_apply v)
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := hlarge q hq.continuousOn
  obtain ⟨x, hx, heq⟩ := hmeet.exists_points
  have htv : IsTvPartition q σ :=
    ⟨fun i => (Cx.mem_rainbow_faces.mp (hσ i)).1, hdisj, hmeet⟩
  have hmass (i : Fin r) (a : Fin t) : ∑ v ∈ S a, x i v = 0 := by
    obtain ⟨j, hj⟩ := tvUnavoidable_cxAtMost (S a) 0 (by simpa using hS a) q σ htv
    have hcard : (σ j ∩ S a).card = 0 := Nat.eq_zero_of_le_zero hj.2
    have hz (v) (hv : v ∈ S a) : x j v = 0 := by
      by_contra hv0
      have hvσ := (hx j).2 (mem_supp.mpr hv0)
      exact notMem_empty v ((card_eq_zero.mp hcard) ▸ mem_inter.mpr ⟨hvσ, hv⟩)
    have hsum : ∑ v ∈ S a, x j v = 0 := sum_eq_zero hz
    have h := congrFun (heq i j) (Fin.natAdd d a)
    simpa only [q, Fin.append_right, hsum] using h
  have hzero (i : Fin r) (w : Fin (M + 1)) (hw : w ∉ Set.range e) : x i w = 0 := by
    obtain ⟨a, ha⟩ := hcover w hw
    exact (sum_eq_zero_iff_of_nonneg (fun v _ => (hx i).1.1 v)).mp (hmass i a) w ha
  let z : Fin r → Fin (N + 1) → ℝ := fun i v => x i (e v)
  have hpush (i : Fin r) : pushVert e (z i) = x i := by
    funext w
    by_cases hw : ∃ v, e v = w
    · obtain ⟨v, rfl⟩ := hw
      exact pushVert_apply e (z i) v
    · rw [pushVert_apply_of_forall_ne e (by simpa only [not_exists] using hw)]
      exact (hzero i w hw).symm
  have hz (i : Fin r) : z i ∈ Simplex N := by
    refine ⟨fun v => (hx i).1.1 (e v), ?_⟩
    rw [← sum_pushVert e (z i), hpush i]
    exact (hx i).1.2
  have hs (i : Fin r) {v : Fin (N + 1)} (hv : v ∈ supp (z i)) : e v ∈ σ i :=
    (hx i).2 (mem_supp.mpr (by simpa only [z] using mem_supp.mp hv))
  have hrain (i : Fin r) : supp (z i) ∈ (Cx.rainbow col).faces := by
    refine ⟨supp_nonempty_of_mem_Simplex (hz i), ?_⟩
    intro v hv w hw hvw
    exact e.injective ((Cx.mem_rainbow_faces.mp (hσ i)).2 (hs i hv) (hs i hw)
      (hcol v w hvw))
  refine ⟨fun i => supp (z i), hrain, ?_, ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun v hvi hvj =>
      disjoint_left.mp (hdisj i j hij) (hs i hvi) (hs j hvj)
  · apply ImagesMeet.of_points hr (fun i => mem_face_supp (hz i))
    intro i j
    have hFi := hFf ((Cx.rainbow col).face_subset_space (hrain i) (mem_face_supp (hz i)))
    have hFj := hFf ((Cx.rainbow col).face_subset_space (hrain j) (mem_face_supp (hz j)))
    rw [← hFi, ← hFj]
    funext a
    simpa only [q, Fin.append_left, z] using congrFun (heq i j) (Fin.castAdd t a)

end TopComb.ColoredTverberg
