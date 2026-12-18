module

public import GeodesicComplexity.OctaConvex

@[expose] public section

/-! # Continuous families of shortest broken lines

A sequence of face segments of minimal total length on the regular octahedron gives a
geodesic when parametrized at constant speed. For Section 3.3 of arXiv:2508.19362 the
vertices vary continuously with the endpoints. The resulting paths are continuous in
the uniform metric even when some of the segments have length zero.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

open Set Filter Topology unitInterval

section Concatenation

variable {X T : Type*} [MetricSpace X] [TopologicalSpace T]

private def len (g : GX X) : ℝ := dist (g.1 0) (g.1 1)

private lemma len_nonneg (g : GX X) : 0 ≤ len g := dist_nonneg

private lemma len_dist (g : GX X) (s t : I) :
    dist (g.1 s) (g.1 t) = len g * |(s : ℝ) - t| := by
  obtain ⟨c, hc⟩ := g.2
  have he : len g = c := by simp [len, hc]
  rw [he, hc]

private lemma len_continuous {g : T → GX X} (hg : Continuous g) :
    Continuous (fun t => len (g t)) :=
  ((continuous_eval_const 0).comp (continuous_subtype_val.comp hg)).dist
    ((continuous_eval_const 1).comp (continuous_subtype_val.comp hg))

private def timeAt (g : GX X) (r : ℝ) : I := projIcc 0 1 zero_le_one (r / len g)

private def runAt (g : GX X) (r : ℝ) : X := g.1 (timeAt g r)

private lemma runAt_zero (g : GX X) : runAt g 0 = g.1 0 := by
  unfold runAt timeAt
  rw [zero_div, projIcc_left]
  rfl

private lemma runAt_len (g : GX X) : runAt g (len g) = g.1 1 := by
  by_cases h : len g = 0
  · rw [h, runAt_zero]
    exact dist_eq_zero.mp h
  unfold runAt timeAt
  rw [div_self h, projIcc_right]
  rfl

private lemma timeAt_mul {g : GX X} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (len g)) :
    len g * (timeAt g r : ℝ) = r := by
  rcases (len_nonneg g).eq_or_lt with h | h
  · have he := le_antisymm (hr.2.trans_eq h.symm) hr.1
    rw [← h, zero_mul, he]
  have hv : r / len g ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 h.le, (div_le_one h).mpr hr.2⟩
  unfold timeAt
  rw [projIcc_of_mem zero_le_one hv]
  exact mul_div_cancel₀ _ h.ne'

private lemma runAt_dist (g : GX X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ len g) :
    dist (runAt g s) (runAt g t) = t - s := by
  rw [runAt, runAt, len_dist, ← abs_of_nonneg (len_nonneg g), ← abs_mul, mul_sub,
    timeAt_mul ⟨hs, hst.trans ht⟩, timeAt_mul ⟨hs.trans hst, ht⟩,
    abs_of_nonpos (sub_nonpos.mpr hst)]
  ring

-- Uniform convergence to a constant path controls any choice of evaluation times.
private lemma continuous_runAt {g : T → GX X} {r : T → ℝ}
    (hg : Continuous g) (hr : Continuous r) : Continuous (fun t => runAt (g t) (r t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hg' := continuous_subtype_val.comp hg
  by_cases h : len (g t) = 0
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hb := tendsto_iff_dist_tendsto_zero.mp (hg'.tendsto t)
    refine tendsto_const_nhds.squeeze hb (fun _ => dist_nonneg) ?_
    intro s
    have he : (g t).1 (timeAt (g s) (r s)) = runAt (g t) (r t) := by
      apply dist_eq_zero.mp
      rw [runAt, len_dist, h, zero_mul]
    change dist ((g s).1 (timeAt (g s) (r s))) (runAt (g t) (r t)) ≤
      dist (g s).1 (g t).1
    rw [← he]
    exact ContinuousMap.dist_apply_le_dist _
  exact hg'.continuousAt.eval (continuous_projIcc.continuousAt.comp
    (hr.continuousAt.div (len_continuous hg).continuousAt h))

private def concatenate (f g : GX X) (r : ℝ) : X :=
  if r ≤ len f then runAt f r else runAt g (r - len f)

private lemma continuous_concatenate {f g : T → GX X} {r : T → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hr : Continuous r) (h : ∀ t, (f t).1 1 = (g t).1 0) :
    Continuous (fun t => concatenate (f t) (g t) (r t)) := by
  refine (continuous_runAt hf hr).if_le
    (continuous_runAt hg (hr.sub (len_continuous hf))) hr (len_continuous hf) ?_
  intro t ht
  rw [ht, sub_self, runAt_len, runAt_zero, h]

private lemma concatenate_left {f g : GX X} {r : ℝ} (hr : r ≤ len f) :
    concatenate f g r = runAt f r := ite_eq_left hr

private lemma concatenate_right {f g : GX X} (h : f.1 1 = g.1 0) {r : ℝ} (hr : len f ≤ r) :
    concatenate f g r = runAt g (r - len f) := by
  rcases hr.eq_or_lt with he | he
  · rw [← he, concatenate_left le_rfl, runAt_len, sub_self, runAt_zero, h]
  exact ite_eq_right (not_le.mpr he)

private lemma concatenate_start (f g : GX X) : concatenate f g 0 = f.1 0 := by
  rw [concatenate_left (len_nonneg f), runAt_zero]

private lemma concatenate_end {f g : GX X} (h : f.1 1 = g.1 0) :
    concatenate f g (len f + len g) = g.1 1 := by
  rw [concatenate_right h (le_add_of_nonneg_right (len_nonneg g)), add_sub_cancel_left, runAt_len]

private lemma concatenate_le {f g : GX X} (h : f.1 1 = g.1 0) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ len f + len g) :
    dist (concatenate f g s) (concatenate f g t) ≤ t - s := by
  rcases le_total t (len f) with ht' | ht'
  · rw [concatenate_left ht', concatenate_left (hst.trans ht'), runAt_dist _ hs hst ht']
  rw [concatenate_right h ht']
  rcases le_total (len f) s with hs' | hs'
  · rw [concatenate_right h hs', runAt_dist _ (sub_nonneg.mpr hs') (sub_le_sub_right hst _)
      (by linarith)]
    linarith
  rw [concatenate_left hs']
  refine (dist_triangle _ (f.1 1) _).trans ?_
  have h₁ := runAt_dist f hs hs' le_rfl
  have h₂ := runAt_dist g le_rfl (sub_nonneg.mpr ht') (by linarith)
  rw [runAt_len] at h₁
  rw [runAt_zero, ← h] at h₂
  linarith

private lemma concatenate_dist {f g : GX X} (h : f.1 1 = g.1 0)
    (hmin : len f + len g ≤ dist (f.1 0) (g.1 1)) (s t : I) :
    dist (concatenate f g ((len f + len g) * (s : ℝ)))
      (concatenate f g ((len f + len g) * (t : ℝ))) =
      (len f + len g) * |(s : ℝ) - t| := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  let D := len f + len g
  have hd : 0 ≤ D := add_nonneg (len_nonneg f) (len_nonneg g)
  have hs : 0 ≤ D * (s : ℝ) := mul_nonneg hd s.2.1
  have ht : D * (t : ℝ) ≤ D := mul_le_of_le_one_right hd t.2.2
  have hst' := mul_le_mul_of_nonneg_left hst hd
  have h₁ := concatenate_le h le_rfl hs (hst'.trans ht)
  have h₂ := concatenate_le h (hs.trans hst') ht le_rfl
  have h₃ := concatenate_le h hs hst' ht
  have h₄ := dist_triangle4 (concatenate f g 0) (concatenate f g (D * (s : ℝ)))
    (concatenate f g (D * (t : ℝ))) (concatenate f g (len f + len g))
  rw [concatenate_start] at h₁ h₄
  change dist _ (concatenate _ _ (len f + len g)) ≤ _ at h₂
  rw [concatenate_end h] at h₂
  rw [concatenate_end h] at h₄
  rw [abs_of_nonpos (sub_nonpos.mpr hst)]
  unfold D at *
  linarith

private theorem exists_concatenation {x u y : T → X} {f g : T → GX X}
    (hf : Continuous f) (hfπ : ∀ t, π (f t) = (x t, u t))
    (hg : Continuous g) (hgπ : ∀ t, π (g t) = (u t, y t))
    (hmin : ∀ t, dist (x t) (u t) + dist (u t) (y t) ≤ dist (x t) (y t)) :
    ∃ q : T → GX X, Continuous q ∧ ∀ t, π (q t) = (x t, y t) := by
  have h₀ (t : T) : (f t).1 0 = x t := congrArg Prod.fst (hfπ t)
  have h₁ (t : T) : (g t).1 1 = y t := congrArg Prod.snd (hgπ t)
  have hu (t : T) : (f t).1 1 = u t := congrArg Prod.snd (hfπ t)
  have hv (t : T) : (g t).1 0 = u t := congrArg Prod.fst (hgπ t)
  have h (t : T) : (f t).1 1 = (g t).1 0 := (hu t).trans (hv t).symm
  let D := fun t => len (f t) + len (g t)
  have hc : Continuous D := (len_continuous hf).add (len_continuous hg)
  let path : C(T × I, X) := ⟨fun z => concatenate (f z.1) (g z.1) (D z.1 * (z.2 : ℝ)),
    continuous_concatenate (hf.comp continuous_fst) (hg.comp continuous_fst)
      ((hc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
      (fun z => h z.1)⟩
  have hgeo (t : T) : IsGeodesic (path.curry t) := by
    refine ⟨D t, concatenate_dist (h t) ?_⟩
    simp only [len, h₀, h₁, hu, hv]
    exact hmin t
  refine ⟨fun t => ⟨path.curry t, hgeo t⟩, path.curry.continuous.subtype_mk _, fun t => ?_⟩
  change (concatenate (f t) (g t) (D t * 0), concatenate (f t) (g t) (D t * 1)) = _
  rw [mul_zero, concatenate_start, h₀, mul_one, concatenate_end (h t), h₁]

end Concatenation

/-- A continuous family of broken lines on the octahedron of Section 3.3 of
arXiv:2508.19362. Consecutive vertices lie on a common face, which may vary with the
parameter. The last argument records the sum of the segment lengths. -/
inductive Chain {T : Type*} [TopologicalSpace T] (y : T → Surface) :
    (T → Surface) → (T → ℝ) → Prop
  | nil (hy : Continuous y) : Chain y y (fun _ => 0)
  | cons {x u : T → Surface} {d : T → ℝ} (cx : Continuous x)
      (hs : ∀ t i, 0 ≤ pos (x t) i * pos (u t) i) (h : Chain y u d) :
      Chain y x (fun t => dist (x t) (u t) + d t)

namespace Chain

variable {T : Type*} [TopologicalSpace T] {x y : T → Surface} {d : T → ℝ}

lemma continuous_start (h : Chain y x d) : Continuous x := by
  cases h with
  | nil hy => exact hy
  | cons cx _ _ => exact cx

lemma dist_le (h : Chain y x d) (t : T) : dist (x t) (y t) ≤ d t := by
  induction h with
  | nil => simp
  | @cons x u d _ _ _ ih =>
    exact (dist_triangle _ (u t) _).trans (add_le_add le_rfl ih)

/-- A continuous family of shortest broken lines determines a continuous family of
constant-speed geodesics on the octahedron (Section 3.3 of arXiv:2508.19362). -/
theorem paths (h : Chain y x d) (hmin : ∀ t, d t ≤ dist (x t) (y t)) :
    ∃ f : T → GX Surface, Continuous f ∧ ∀ t, π (f t) = (x t, y t) := by
  induction h with
  | nil hy =>
    exact exists_family_geodesics hy hy (fun _ _ => mul_self_nonneg _)
  | @cons x u d cx hs h ih =>
    have hu (t : T) := (hmin t).trans (dist_triangle (x t) (u t) (y t))
    obtain ⟨g, hg, hgπ⟩ := ih (fun t => le_of_add_le_add_left (hu t))
    obtain ⟨f, hf, hfπ⟩ := exists_family_geodesics cx h.continuous_start hs
    exact exists_concatenation hf hfπ hg hgπ
      (fun t => le_trans (add_le_add le_rfl (h.dist_le t)) (hmin t))

end Chain
end GeodesicComplexity.Octahedron
