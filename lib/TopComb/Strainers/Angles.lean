module

public import TopComb.Strainers.Basic

/-!
# Strainers and angles between shortest paths

A point `p` of an Alexandrov space is `(m, ε)`-strained if and only if there are `m` pairs of
shortest paths from `p` whose angles satisfy the inequalities in the definition of a strainer
(`isStrained_iff_exists_upperAngle`). For a strainer the angles between shortest paths to its points
are at least the comparison angles (`IsStrainer.lt_upperAngle`); conversely, if the angles satisfy
the inequalities, then the points of the shortest paths at a small distance `t` from `p` form a
strainer (`eventually_isStrainer_of_lt_upperAngle`). So the notion of a strained point depends only
on the space of directions. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Proposition 10.8.12 (2), (3).)
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Strainers

variable {X ι : Type*} [MetricSpace X] {κ ε : ℝ} [H : IsAlexandrov κ X] {p : X}

include H in
/-- The comparison angle at `p` is at most the angle between shortest paths from `p`. -/
theorem pointAngle_le_upperAngle {a b : X} {α β : ℝ → X} (hα : IsShortestOn α (Icc 0 (dist p a)))
    (hβ : IsShortestOn β (Icc 0 (dist p b))) (hα0 : α 0 = p) (hβ0 : β 0 = p)
    (hαa : α (dist p a) = a) (hβb : β (dist p b) = b) :
    pointAngle κ p a b ≤ upperAngle α β := by
  have h := H.compAngle_le_upperAngle dist_nonneg dist_nonneg hα hβ (hα0.trans hβ0.symm)
  rwa [hαa, hβb] at h

/-- **The angles of a strainer**: the angles between shortest paths from `p` to the points of a
strainer satisfy the inequalities of the comparison angles. (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 10.8.12 (2).) -/
theorem IsStrainer.lt_upperAngle {a b : ι → X} (h : IsStrainer κ ε p a b) {α β : ι → ℝ → X}
    (hα : ∀ i, IsShortestOn (α i) (Icc 0 (dist p (a i))))
    (hβ : ∀ i, IsShortestOn (β i) (Icc 0 (dist p (b i)))) (hα0 : ∀ i, α i 0 = p)
    (hβ0 : ∀ i, β i 0 = p) (hαa : ∀ i, α i (dist p (a i)) = a i)
    (hβb : ∀ i, β i (dist p (b i)) = b i) :
    (∀ i, π - ε < upperAngle (α i) (β i)) ∧ ∀ i j, i ≠ j →
      π / 2 - 10 * ε < upperAngle (α i) (α j) ∧ π / 2 - 10 * ε < upperAngle (α i) (β j) ∧
        π / 2 - 10 * ε < upperAngle (β i) (β j) := by
  rw [isStrainer_iff] at h
  refine ⟨fun i => (h.1 i).trans_le ?_, fun i j hij => ⟨(h.2 i j hij).1.trans_le ?_,
    (h.2 i j hij).2.1.trans_le ?_, (h.2 i j hij).2.2.trans_le ?_⟩⟩
  · exact pointAngle_le_upperAngle (hα i) (hβ i) (hα0 i) (hβ0 i) (hαa i) (hβb i)
  · exact pointAngle_le_upperAngle (hα i) (hα j) (hα0 i) (hα0 j) (hαa i) (hαa j)
  · exact pointAngle_le_upperAngle (hα i) (hβ j) (hα0 i) (hβ0 j) (hαa i) (hβb j)
  · exact pointAngle_le_upperAngle (hβ i) (hβ j) (hβ0 i) (hβ0 j) (hβb i) (hβb j)

include H in
/-- The comparison angles for the points at distance `t` on two shortest paths converge to the angle
of the paths. -/
theorem tendsto_pointAngle {α β : ℝ → X} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hα : IsShortestOn α (Icc 0 A)) (hβ : IsShortestOn β (Icc 0 B)) (hα0 : α 0 = p)
    (hβ0 : β 0 = p) :
    Tendsto (fun t => pointAngle κ p (α t) (β t)) (𝓝[>] 0) (𝓝 (upperAngle α β)) := by
  have h0 := hα0.trans hβ0.symm
  obtain ⟨θ, hθ⟩ := CurvatureGE.exists_hasAngle (κ := κ) hA hB hα hβ h0
  have h1 := (tendsto_compAngleAt_iff κ hA hB hα hβ h0).2 hθ
  rw [hθ.upperAngle_eq]
  have h2 := h1.comp (tendsto_id.prodMk tendsto_id : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] 0) _)
  exact h2.congr fun t => by simp [compAngleAt, hα0, hβ0]

/-- **Strainers from angles**: if the angles between shortest paths from `p` satisfy the
inequalities in the definition of a strainer, then the points at distance `t` on these paths form a
strainer for all small `t > 0`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Proposition 10.8.12 (3).) -/
theorem eventually_isStrainer_of_lt_upperAngle [Finite ι] {α β : ι → ℝ → X} {A B : ι → ℝ}
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) (hα : ∀ i, IsShortestOn (α i) (Icc 0 (A i)))
    (hβ : ∀ i, IsShortestOn (β i) (Icc 0 (B i))) (hα0 : ∀ i, α i 0 = p) (hβ0 : ∀ i, β i 0 = p)
    (hopp : ∀ i, π - ε < upperAngle (α i) (β i))
    (hc : ∀ i j, i ≠ j → π / 2 - 10 * ε < upperAngle (α i) (α j) ∧
      π / 2 - 10 * ε < upperAngle (α i) (β j) ∧ π / 2 - 10 * ε < upperAngle (β i) (β j)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsStrainer κ ε p (fun i => α i t) (fun i => β i t) := by
  simp_rw [isStrainer_iff, eventually_and, eventually_all]
  refine ⟨fun i => ?_, fun i j hij => .and ?_ (.and ?_ ?_)⟩
  · exact (tendsto_pointAngle (hA i) (hB i) (hα i) (hβ i) (hα0 i) (hβ0 i)).eventually_const_lt
      (hopp i)
  · exact (tendsto_pointAngle (hA i) (hA j) (hα i) (hα j) (hα0 i) (hα0 j)).eventually_const_lt
      (hc i j hij).1
  · exact (tendsto_pointAngle (hA i) (hB j) (hα i) (hβ j) (hα0 i) (hβ0 j)).eventually_const_lt
      (hc i j hij).2.1
  · exact (tendsto_pointAngle (hB i) (hB j) (hβ i) (hβ j) (hβ0 i) (hβ0 j)).eventually_const_lt
      (hc i j hij).2.2

include H in
/-- **Strained points in terms of angles**: for `ε ≤ π` the point `p` is `(m, ε)`-strained if and
only if there are `m` pairs of shortest paths of positive length from `p` whose angles satisfy the
inequalities in the definition of a strainer. -/
theorem isStrained_iff_exists_upperAngle {m : ℕ} (hε : ε ≤ π) :
    IsStrained κ m ε p ↔ ∃ (α β : Fin m → ℝ → X) (r : ℝ), 0 < r ∧
      (∀ i, IsShortestOn (α i) (Icc 0 r)) ∧ (∀ i, IsShortestOn (β i) (Icc 0 r)) ∧
      (∀ i, α i 0 = p) ∧ (∀ i, β i 0 = p) ∧ (∀ i, π - ε < upperAngle (α i) (β i)) ∧
      ∀ i j, i ≠ j → π / 2 - 10 * ε < upperAngle (α i) (α j) ∧
        π / 2 - 10 * ε < upperAngle (α i) (β j) ∧ π / 2 - 10 * ε < upperAngle (β i) (β j) := by
  constructor
  · rintro ⟨a, b, h⟩
    have := H.isGeodesicSpace
    have hp := h.pos_and_lt hε
    obtain ⟨r, hr1, hr2, hr⟩ : ∃ r, (∀ i, r < dist p (a i)) ∧ (∀ i, r < dist p (b i)) ∧ 0 < r := by
      have h1 := eventually_all.2 fun i => Ioo_mem_nhdsGT (hp i).1.1
      have h2 := eventually_all.2 fun i => Ioo_mem_nhdsGT (hp i).2.1
      obtain ⟨r, h1, h2, h3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
      exact ⟨r, fun i => (h1 i).2, fun i => (h2 i).2, h3⟩
    choose γ hγ using fun i => IsGeodesicSpace.exists_isGeodesicSegment p (a i)
    choose η hη using fun i => IsGeodesicSpace.exists_isGeodesicSegment p (b i)
    choose α hα hα0 hαa _ using fun i => exists_isShortestOn (hγ i)
    choose β hβ hβ0 hβb _ using fun i => exists_isShortestOn (hη i)
    obtain ⟨h1, h2⟩ := h.lt_upperAngle hα hβ hα0 hβ0 hαa hβb
    exact ⟨α, β, r, hr, fun i => (hα i).mono (Icc_subset_Icc_right (hr1 i).le),
      fun i => (hβ i).mono (Icc_subset_Icc_right (hr2 i).le), hα0, hβ0, h1, h2⟩
  · rintro ⟨α, β, r, hr, hα, hβ, hα0, hβ0, h1, h2⟩
    obtain ⟨t, ht⟩ := (eventually_isStrainer_of_lt_upperAngle (κ := κ) (fun _ => hr) (fun _ => hr)
      hα hβ hα0 hβ0 h1 h2).exists
    exact ⟨_, _, ht⟩

end TopComb.Strainers
