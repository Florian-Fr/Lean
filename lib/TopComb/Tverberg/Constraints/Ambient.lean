module

public import TopComb.Tverberg.NumberBasic
public import TopComb.Tverberg.Constraints.Unavoidable
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Tverberg points and unavoidable subcomplexes

The constraint method for arbitrary ambient complexes, used in Lemma 4.4 and Theorem 4.5 of
arXiv:1607.01003. Each unavoidable subcomplex contributes one continuous coordinate that vanishes
exactly on its realization. Equal constraint values on disjoint faces therefore all vanish.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {r N d k : ℕ}

/-- The intersection property of the ambient complex in Theorem 4.5 of arXiv:1607.01003:
every continuous map to `ℝ^D` has `r` disjoint faces whose images meet. -/
def TverbergCx (r D : ℕ) (L : Cx N) : Prop :=
  ∀ F : (Fin (N + 1) → ℝ) → Fin D → ℝ, ContinuousOn F L.space →
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ L.faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet F σ

/-- For a full simplex, the ambient-complex property in Theorem 4.5 of arXiv:1607.01003 is
the Tverberg property at its simplex dimension. -/
theorem tverbergCx_full_iff : TverbergCx r d (Cx.full N) ↔ TverbergAt r d N := by
  unfold TverbergCx TverbergAt
  rw [Cx.full_space]
  rfl

/-- Every `r`-tuple of disjoint faces of `L` contains a face of `K`, as used in the constraint
argument for Theorem 4.5 of arXiv:1607.01003. -/
def CxUnavoidable (r : ℕ) (L K : Cx N) : Prop :=
  ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ L.faces) →
    (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i, σ i ∈ K.faces

/-- Combinatorial unavoidability in the full simplex implies unavoidability for every
map, relating the constraint formulations of arXiv:1607.01003 and arXiv:1401.0690. -/
theorem CxUnavoidable.tvUnavoidable {K : Cx N}
    (hK : CxUnavoidable r (Cx.full N) K)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : TvUnavoidable r f K :=
  fun σ hσ => hK σ hσ.1 hσ.2.1

/-- The intersection of an ambient complex with finitely many complexes. -/
def Cx.interAll (L : Cx N) (K : Fin k → Cx N) : Cx N where
  faces := {σ | σ ∈ L.faces ∧ ∀ i, σ ∈ (K i).faces}
  nonempty_of_mem σ h := L.nonempty_of_mem σ h.1
  down_closed σ h τ hτσ hτ :=
    ⟨L.down_closed σ h.1 τ hτσ hτ, fun i => (K i).down_closed σ (h.2 i) τ hτσ hτ⟩

@[simp] theorem Cx.mem_interAll {L : Cx N} {K : Fin k → Cx N}
    {σ : Finset (Fin (N + 1))} :
    σ ∈ (L.interAll K).faces ↔ σ ∈ L.faces ∧ ∀ i, σ ∈ (K i).faces := Iff.rfl

@[simp] theorem Cx.mem_interAll_space {L : Cx N} {K : Fin k → Cx N}
    {x : Fin (N + 1) → ℝ} :
    x ∈ (L.interAll K).space ↔ x ∈ L.space ∧ ∀ i, x ∈ (K i).space := by
  constructor
  · rintro ⟨hpos, hsum, hL, hK⟩
    exact ⟨⟨hpos, hsum, hL⟩, fun i => ⟨hpos, hsum, hK i⟩⟩
  · rintro ⟨hx, hK⟩
    exact ⟨hx.1, hx.2.1, hx.2.2, fun i => (hK i).2.2⟩

/-- A continuous constraint for a finite complex, used in the proof of Lemma 4.4 of
arXiv:1607.01003. For the empty realization the constant function `1` has the required zero set. -/
theorem Cx.exists_zero_constraint (K : Cx N) :
    ∃ ρ : (Fin (N + 1) → ℝ) → ℝ, Continuous ρ ∧ ∀ x, ρ x = 0 ↔ x ∈ K.space := by
  rcases K.space.eq_empty_or_nonempty with hK | hK
  · exact ⟨fun _ => 1, continuous_const, by simp [hK]⟩
  · exact ⟨fun x => Metric.infDist x K.space, Metric.continuous_infDist_pt _,
      fun _ => (K.isClosed_space.mem_iff_infDist_zero hK).symm⟩

/-- The constraint-map construction used in Lemma 4.4 of arXiv:1607.01003: equal constraint
values on pairwise disjoint supports in the ambient complex force membership in every
unavoidable subcomplex. -/
theorem exists_unavoidableConstraint (L : Cx N) (K : Fin k → Cx N)
    (hK : ∀ t, CxUnavoidable r L (K t)) :
    ∃ C : (Fin (N + 1) → ℝ) → Fin k → ℝ, Continuous C ∧
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ L.space) →
        (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) →
        (∀ i j, C (x i) = C (x j)) → ∀ i, x i ∈ (L.interAll K).space := by
  classical
  choose ρ hρ hzero using fun t => (K t).exists_zero_constraint
  let C : (Fin (N + 1) → ℝ) → Fin k → ℝ := fun x t => ρ t x
  refine ⟨C, continuous_pi hρ, ?_⟩
  intro x hx hdisj heq i
  apply Cx.mem_interAll_space.mpr
  refine ⟨hx i, fun t => ?_⟩
  obtain ⟨j, hj⟩ := hK t (fun i => supp (x i)) (fun i => (hx i).2.2) hdisj
  have hxj : x j ∈ (K t).space := ⟨(hx j).1, (hx j).2.1, hj⟩
  apply (hzero t (x i)).mp
  exact (congrFun (heq i j) t).trans ((hzero t (x j)).mpr hxj)

/-- The constraint method underlying Theorem 4.5 of arXiv:1607.01003, with `k` unavoidable
subcomplexes of an arbitrary ambient complex. -/
theorem exists_tverberg_of_unavoidable {L : Cx N} (hL : TverbergCx r (d + k) L)
    (K : Fin k → Cx N) (hK : ∀ i, CxUnavoidable r L (K i))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (L.interAll K).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ (L.interAll K).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  classical
  obtain ⟨g, hg, hagree⟩ := exists_continuous_extension (L.interAll K).isClosed_space hf
  obtain ⟨C, hC, hforce⟩ := exists_unavoidableConstraint L K hK
  let F : (Fin (N + 1) → ℝ) → Fin (d + k) → ℝ := fun x => Fin.append (g x) (C x)
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [F, Fin.append_left, Function.comp_def] using (continuous_apply j).comp hg
    · simpa only [F, Fin.append_right, Function.comp_def] using (continuous_apply j).comp hC
  obtain ⟨σ, hσ, hdisj, z, hz⟩ := hL F hF.continuousOn
  choose x hx heq using hz
  have hxL (i : Fin r) : x i ∈ L.space := L.face_subset_space (hσ i) (hx i)
  have hdisj' (i j : Fin r) (hij : i ≠ j) : Disjoint (supp (x i)) (supp (x j)) :=
    (hdisj i j hij).mono (hx i).2 (hx j).2
  have hCeq (i j : Fin r) : C (x i) = C (x j) := by
    ext t
    simpa only [F, Fin.append_right] using
      congrFun ((heq i).trans (heq j).symm) (Fin.natAdd d t)
  have hxK := hforce x hxL hdisj' hCeq
  refine ⟨fun i => supp (x i), fun i => (hxK i).2.2, hdisj',
    fun j => z (Fin.castAdd k j), fun i => ⟨x i, mem_face_supp (hx i).1, ?_⟩⟩
  rw [← hagree (hxK i)]
  funext j
  simpa only [F, Fin.append_left] using congrFun (heq i) (Fin.castAdd k j)

end TopComb
