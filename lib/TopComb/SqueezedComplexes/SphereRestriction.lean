module

public import TopComb.SqueezedComplexes.InitialSets

/-!
# The restriction faces of squeezed spheres

Let `D` be an initial set of tuples and let `tot` be a total order of `D` that extends the order of
the entries. The facets of the boundary of the complex of `D` are ordered by `ridgeLT tot`.

* `TopComb.Squeezed.sphereFace`: the restriction face of a ridge. For `facet a ∖ {a i + 1}` it
  consists of the elements `a p + 1` with `p > i`. For `facet a ∖ {a i}` it consists of the elements
  `a p + 1` with `p ≤ i`, of `a p` with `p > i`, and of `a p + 1` for the pairs `p > i` that are
  adjacent to the pair `i`.
* `TopComb.Squeezed.IsInitialSet.exists_ridgeLT_of_mem_sphereFace`: if an element of the
  restriction face is removed, the remaining set is contained in an earlier ridge.

The second condition and the shelling are in `TopComb.SqueezedComplexes.SphereShelling`.

## References

* C. W. Lee, *Kalai's squeezed spheres are shellable*, Discrete Comput. Geom. 24 (2000), 391–396.
* L. E. Grisales Gómez, *Shellability of relative squeezed balls and spheres*, arXiv:2607.20717,
  Theorem 3.5.
-/

@[expose] public section

open Finset

namespace TopComb.Squeezed

variable {t : ℕ}

/-- The pair `p` belongs to the run of consecutive integers of `facet a` that starts with `a i`. -/
def InRun (a : Fin t → ℕ) (i p : Fin t) : Prop := i ≤ p ∧ a p = a i + 2 * (p - i : ℕ)

instance (a : Fin t → ℕ) (i p : Fin t) : Decidable (InRun a i p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The restriction face of a facet of a squeezed sphere.** -/
def sphereFace (x : (Fin t → ℕ) × Fin t × Bool) : Finset ℕ :=
  if x.2.2 then (univ.filter fun p => x.2.1 < p).image fun p => x.1 p + 1
  else ((univ.filter fun p => p ≤ x.2.1 ∨ InRun x.1 x.2.1 p).image fun p => x.1 p + 1) ∪
    (univ.filter fun p => x.2.1 < p).image x.1

variable {a b : Fin t → ℕ} {i p : Fin t} {v : ℕ}

theorem mem_sphereFace_true : v ∈ sphereFace (a, i, true) ↔ ∃ p, i < p ∧ a p + 1 = v := by
  simp [sphereFace]

theorem mem_sphereFace_false : v ∈ sphereFace (a, i, false) ↔
    (∃ p, (p ≤ i ∨ InRun a i p) ∧ a p + 1 = v) ∨ ∃ p, i < p ∧ a p = v := by
  simp [sphereFace]

theorem sphereFace_subset_ridge (ha : IsSpaced a) (x : Fin t × Bool) :
    sphereFace (a, x) ⊆ ridge (a, x) := by
  obtain ⟨i, s⟩ := x
  intro v hv
  refine mem_erase.2 ?_
  cases s
  · rcases mem_sphereFace_false.1 hv with ⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩
    · refine ⟨fun h => ?_, right_mem_facet a p⟩
      have := ha.vertex_injective (a₁ := (p, true)) (a₂ := (i, false)) h
      simp at this
    · exact ⟨(ha.strictMono hp).ne', left_mem_facet a p⟩
  · obtain ⟨p, hp, rfl⟩ := mem_sphereFace_true.1 hv
    exact ⟨fun h => (ha.strictMono hp).ne' (Nat.succ_injective h), right_mem_facet a p⟩

/-- A tuple that is larger from the index `i` on, and strictly larger at `i`, is larger in the
reverse lexicographic order. -/
theorem revLex_of_le_of_lt (h : ∀ p, i ≤ p → a p ≤ b p) (hi : a i < b i) : RevLex a b := by
  refine (revLex_total fun e => hi.ne (congrFun e i)).resolve_right fun ⟨p, h1, h2⟩ => ?_
  rcases lt_or_ge p i with h3 | h3
  · exact hi.ne' (h2 i h3)
  · exact (h p h3).not_gt h1

/-- Pushing two different pairs in different directions can be done in any order. -/
theorem pushLeft_pushRight_comm (a : Fin t → ℕ) (h : p < i) :
    pushLeft (pushRight a i) p = pushRight (pushLeft a p) i := by
  funext q
  rcases lt_or_ge q i with hq | hq
  · rw [pushRight_of_lt _ hq, pushLeft, pushLeft, pushRight_of_lt a hq, pushRight_of_lt a h]
  · rw [pushLeft_of_lt _ (h.trans_le hq), pushRight, pushRight, pushLeft_of_lt a h,
      pushLeft_of_lt a (h.trans_le hq)]

/-- Pushing a pair above `i` does not decrease the result of pushing the pair `i`. -/
theorem pushRight_le_pushRight_pushRight (a : Fin t → ℕ) (h : i < p) :
    pushRight a i ≤ pushRight (pushRight a p) i := fun q => by
  change pushRight a i q ≤ pushRight (pushRight a p) i q
  have h1 : pushRight a p i = a i := pushRight_of_lt a h
  have h2 : a q ≤ pushRight a p q := le_pushRight a p q
  by_cases hq : i ≤ q ∧ a q = a i + 2 * (q - i : ℕ)
  · rw [show pushRight a i q = a q + 1 from ite_eq_left hq]
    rcases h2.eq_or_lt with h3 | h3
    · rw [show pushRight (pushRight a p) i q = pushRight a p q + 1 from
        ite_eq_left ⟨hq.1, by rw [h1, ← h3]; exact hq.2⟩, h3]
    · exact h3.trans_le (le_pushRight (pushRight a p) i q)
  · rw [show pushRight a i q = a q from ite_eq_right hq]
    exact h2.trans (le_pushRight (pushRight a p) i q)

variable {D : Finset (Fin t → ℕ)} {tot : (Fin t → ℕ) → (Fin t → ℕ) → Prop}

/-- In the run of `a i`, an element `a p + 1` can be exchanged within a ridge of the other kind. -/
theorem IsInitialSet.exists_left_ridge_of_inRun (hD : IsInitialSet D) (ha : a ∈ D)
    (hp : InRun a i p) : ∃ b j, (b, j, true) ∈ boundaryRidges D ∧
      (ridge (a, i, false)).erase (a p + 1) ⊆ ridge (b, j, true) := by
  cases t with
  | zero => exact i.elim0
  | succ t =>
    have hadm := hD.isAdmissible a ha
    have hs := hadm.isSpaced
    have hip := Fin.le_def.1 hp.1
    have hrun : ∀ q, i ≤ q → q ≤ p → a q = a i + 2 * (q - i : ℕ) := fun q h1 h2 => by
      have := hs.add_le h1
      have := hs.add_le h2
      have := Fin.le_def.1 h1
      have := Fin.le_def.1 h2
      have := hp.2
      omega
    -- the pairs that remain when `a i` and `a p + 1` are removed
    let c : Fin t → ℕ := fun q =>
      if (q : ℕ) < i then a q.castSucc else if (q : ℕ) < p then a q.castSucc + 1 else a q.succ
    have hc1 : ∀ q : Fin t, (q : ℕ) < i → c q = a q.castSucc := fun q hq => ite_eq_left hq
    have hc2 : ∀ q : Fin t, (i : ℕ) ≤ q → (q : ℕ) < p → c q = a q.castSucc + 1 := fun q h1 h2 => by
      simp only [c, ite_eq_right h1.not_gt, ite_eq_left h2]
    have hc3 : ∀ q : Fin t, (p : ℕ) ≤ q → c q = a q.succ := fun q h1 => by
      simp only [c, ite_eq_right (hip.trans h1).not_gt, ite_eq_right h1.not_gt]
    have hstep : ∀ q : Fin t, a q.castSucc + 1 < a q.succ := fun q => hs _ _ q.castSucc_lt_succ
    have hcadm : IsAdmissible c := by
      refine ⟨fun q r hqr => ?_, fun q => ?_⟩
      · have h1 := Fin.lt_def.1 hqr
        have h2 := hs q.castSucc r.castSucc (Fin.castSucc_lt_castSucc_iff.2 hqr)
        have h3 := hs q.succ r.succ (Fin.succ_lt_succ_iff.2 hqr)
        have h4 := hs.add_le (Fin.castSucc_le_castSucc_iff.2 hqr.le)
        have h5 := hstep r
        have h6 := hs.add_le (i := q.castSucc) (j := r.succ)
          (Fin.le_def.2 (by rw [Fin.val_castSucc, Fin.val_succ]; omega))
        rw [Fin.val_castSucc, Fin.val_succ] at h6
        simp only [c]
        split_ifs <;> omega
      · have h1 := hadm.one_le q.castSucc
        have h2 := hadm.one_le q.succ
        simp only [c]
        split_ifs <;> omega
    obtain ⟨b, j, hb, hle⟩ := hD.exists_left_ridge ha hcadm fun q => by
      have := hstep q
      simp only [c]
      split_ifs <;> omega
    refine ⟨b, j, hb, Subset.trans (fun v hv => ?_) hle⟩
    obtain ⟨hv1, hv⟩ := mem_erase.1 hv
    obtain ⟨hv2, hv⟩ := mem_erase.1 hv
    obtain ⟨q, hq⟩ := mem_facet.1 hv
    rw [vertex_false] at hv2
    simp only at hq
    rw [mem_facet]
    have hq' := q.2
    have hp' := p.2
    rcases lt_or_ge (q : ℕ) i with h1 | h1
    · refine ⟨⟨q, by omega⟩, ?_⟩
      rw [hc1 _ h1]
      exact hq
    · rcases lt_trichotomy (q : ℕ) p with h2 | h2 | h2
      · rcases hq with rfl | rfl
        · -- a left element of the run
          have h3 : (i : ℕ) ≠ q := fun e => hv2 (by rw [Fin.ext e])
          refine ⟨⟨q - 1, by omega⟩, .inr ?_⟩
          rw [hc2 _ (by simp only; omega) (by simp only; omega)]
          have h4 := hrun q (Fin.le_def.2 h1) (Fin.le_def.2 h2.le)
          have h5 := hrun ⟨q - 1, by omega⟩ (Fin.le_def.2 (by simp only; omega))
            (Fin.le_def.2 (by simp only; omega))
          change a q = a ⟨q - 1, _⟩ + 1 + 1
          simp only at h5
          omega
        · refine ⟨⟨q, by omega⟩, .inl ?_⟩
          rw [hc2 _ h1 h2]
          rfl
      · obtain rfl : q = p := Fin.ext h2
        rcases hq with rfl | rfl
        · have h3 : (i : ℕ) ≠ q := fun e => hv2 (by rw [Fin.ext e])
          refine ⟨⟨q - 1, by omega⟩, .inr ?_⟩
          rw [hc2 _ (by simp only; omega) (by simp only; omega)]
          have h4 := hp.2
          have h5 := hrun ⟨q - 1, by omega⟩ (Fin.le_def.2 (by simp only; omega))
            (Fin.le_def.2 (by simp only; omega))
          change a q = a ⟨q - 1, _⟩ + 1 + 1
          simp only at h5
          omega
        · exact absurd rfl hv1
      · refine ⟨⟨q - 1, by omega⟩, ?_⟩
        rw [hc3 _ (by simp only; omega)]
        rwa [show (⟨q - 1, by omega⟩ : Fin t).succ = q from Fin.ext (by
          rw [Fin.val_succ]
          simp only
          omega)]

/-- **The first condition for a restriction face.** If an element of `sphereFace x` is removed from
the ridge `x`, the remaining set is contained in an earlier ridge. -/
theorem IsInitialSet.exists_ridgeLT_of_mem_sphereFace (hD : IsInitialSet D)
    (htot : IsLinearExtension D tot) {x : (Fin t → ℕ) × Fin t × Bool} (hx : x ∈ boundaryRidges D)
    (hv : v ∈ sphereFace x) :
    ∃ y ∈ boundaryRidges D, ridgeLT tot y x ∧ (ridge x).erase v ⊆ ridge y := by
  obtain ⟨a, i, s⟩ := x
  have ha : a ∈ D := (mem_boundaryRidges.1 hx).1
  have hadm := hD.isAdmissible a ha
  have hs := hadm.isSpaced
  cases s with
  | true =>
    obtain ⟨p, hp, rfl⟩ := mem_sphereFace_true.1 hv
    have hi := (hD.mem_boundaryRidges_true.1 hx).2
    by_cases hp1 : a p = 2 * p + 1
    · refine ⟨(a, p, true), hD.mem_boundaryRidges_true.2 ⟨ha, hp1⟩,
        (ridgeLT_true_true rfl rfl).2 (.inr ⟨rfl, hp⟩), ?_⟩
      exact erase_subset_erase _ (erase_subset _ _)
    · have hL := (hD.pushLeft_mem_iff ha p).2 hp1
      have hi' : pushLeft a p i = a i := le_antisymm (pushLeft_le a p i) (by
        have := (hD.isAdmissible _ hL).two_mul_lt i
        omega)
      refine ⟨(pushLeft a p, i, true), hD.mem_boundaryRidges_true.2 ⟨hL, hi'.trans hi⟩,
        (ridgeLT_true_true rfl rfl).2 (.inl (htot.of_lt _ hL _ ha
          (lt_of_le_of_ne (pushLeft_le a p) (pushLeft_ne (hadm.one_le p))))), ?_⟩
      rw [ridge, ridge, erase_right_comm]
      simp only [vertex_true, hi']
      exact erase_subset_erase _ (erase_subset_facet_pushLeft hs hadm.one_le p)
  | false =>
    have hR := (mem_boundaryRidges_false.1 hx).2
    have hRadm := hadm.pushRight i
    rcases mem_sphereFace_false.1 hv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · by_cases hrun : InRun a i p
      · obtain ⟨b, j, hb, hle⟩ := hD.exists_left_ridge_of_inRun ha hrun
        exact ⟨_, hb, ridgeLT_true_false rfl rfl, hle⟩
      have hpi : p < i := (hp.resolve_right hrun).lt_of_ne fun e => hrun (by
        subst e
        exact ⟨le_rfl, by simp⟩)
      by_cases hp1 : a p = 2 * p + 1
      · refine ⟨(a, p, true), hD.mem_boundaryRidges_true.2 ⟨ha, hp1⟩,
          ridgeLT_true_false rfl rfl, ?_⟩
        exact erase_subset_erase _ (erase_subset _ _)
      have hL := (hD.pushLeft_mem_iff ha p).2 hp1
      have hi' : pushLeft a p i = a i := pushLeft_of_lt a hpi
      by_cases hLR : pushRight (pushLeft a p) i ∈ D
      · -- the ridge of the larger facet
        have hp2 : pushRight a i p = a p := pushRight_of_lt a hpi
        obtain ⟨q, hqp, hq1, hq2⟩ := exists_pushRight_pushLeft hRadm.isSpaced hRadm.one_le p
        rw [pushLeft_pushRight_comm a hpi] at hq1 hq2
        have hlt : ∀ r, i ≤ r → a r ≤ pushRight (pushLeft a p) i r := fun r hr => by
          rw [← pushLeft_of_lt a (hpi.trans_le hr)]
          exact le_pushRight _ i r
        have hlt' : a i < pushRight (pushLeft a p) i i := by
          rw [pushRight_self, hi']
          omega
        refine ⟨(pushRight (pushLeft a p) i, q, false), mem_boundaryRidges_false.2
          ⟨hLR, by rwa [hq1]⟩, (ridgeLT_false_false rfl rfl).2 (.inr (.inr (.inr
            ⟨fun h => hlt'.ne' (h i le_rfl), fun h => hlt'.ne' (h i (hqp.trans hpi.le)),
              revLex_of_le_of_lt hlt hlt'⟩))), ?_⟩
        rw [ridge, ridge]
        simp only [vertex_false]
        rw [hq2, hp2]
        exact erase_subset_erase _ (erase_subset_facet_pushRight hs i)
      · refine ⟨(pushLeft a p, i, false), mem_boundaryRidges_false.2 ⟨hL, hLR⟩,
          (ridgeLT_false_false rfl rfl).2 (.inl ⟨rfl, fun r hr =>
            pushLeft_of_lt a (hpi.trans_le hr), revLex_of_lt (lt_of_le_of_ne (pushLeft_le a p)
              (pushLeft_ne (hadm.one_le p)))⟩), ?_⟩
        rw [ridge, ridge, erase_right_comm]
        simp only [vertex_false, hi']
        exact erase_subset_erase _ (erase_subset_facet_pushLeft hs hadm.one_le p)
    · by_cases hP : pushRight a p ∈ D
      · have hi' : pushRight a p i = a i := pushRight_of_lt a hp
        have hne : ¬ AgreeFrom i (pushRight a p) a := fun h => by
          have := h p hp.le
          rw [pushRight_self] at this
          omega
        refine ⟨(pushRight a p, i, false), mem_boundaryRidges_false.2 ⟨hP, fun h =>
          hR (hD.mem_of_le _ h _ hRadm (pushRight_le_pushRight_pushRight a hp))⟩,
          (ridgeLT_false_false rfl rfl).2 (.inr (.inr (.inr ⟨hne, hne,
            revLex_of_lt (lt_of_le_of_ne (le_pushRight a p) (pushRight_ne a p).symm)⟩))), ?_⟩
        rw [ridge, ridge, erase_right_comm]
        simp only [vertex_false, hi']
        exact erase_subset_erase _ (erase_subset_facet_pushRight hs p)
      · refine ⟨(a, p, false), mem_boundaryRidges_false.2 ⟨ha, hP⟩,
          (ridgeLT_false_false rfl rfl).2 (.inr (.inl ⟨hp, fun _ _ => rfl⟩)), ?_⟩
        exact erase_subset_erase _ (erase_subset _ _)

end TopComb.Squeezed
