module

public import TopComb.GromovHausdorff.Hausdorff

/-!
# Distortion bounds from correspondences

For the distance estimates of Adams, Majhi, Manin, Virk and Zava,
arXiv:2411.09182, the sample is allowed to be nonclosed. All distances
between spaces and sets use the extended metrics.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric ENNReal

variable {X : Type*} [MetricSpace X] {S : Set X} {r δ : ℝ}

/-- Hausdorff distance to the whole space. -/
noncomputable def gap (S : Set X) : ℝ≥0∞ := hausdorffEDist univ S

/-- Directed distance from the boundary to the sample. -/
noncomputable def boundaryGap (L S : Set X) : ℝ≥0∞ := ⨆ x ∈ L, infEDist x S

theorem gh_le_gap (S : Set X) : correspondenceEGHDist X S ≤ gap S := by
  simpa [gap] using correspondenceEGHDist_le_hausdorffEDist_range
    (isometry_id (α := X)) (isometry_subtype_coe (s := S))

theorem gap_le (h : ∀ x, ∃ y ∈ S, dist x y ≤ r) : gap S ≤ ENNReal.ofReal r := by
  refine hausdorffEDist_le_of_mem_edist (fun x _ => ?_)
    (fun x _ => ⟨x,mem_univ _,by simp⟩)
  obtain ⟨y,hy,hd⟩ := h x
  exact ⟨y,hy,by rw [edist_dist]; exact ofReal_le_ofReal hd⟩

theorem hole (h : ENNReal.ofReal r < gap S) :
    ∃ x, ∀ y ∈ S, r < dist x y := by
  by_contra! hn
  exact h.not_ge (gap_le hn)

/-- Small distortion without a continuity requirement. -/
def Approx (f : X → X) (δ : ℝ) : Prop :=
  ∀ x y, |dist x y - dist (f x) (f y)| ≤ δ

/-- A correspondence with a sample of the ambient space. -/
structure Match (S : Set X) (δ : ℝ) where
  /-- Related pairs. -/
  rel : X → X → Prop
  /-- Every ambient point has a partner. -/
  left : ∀ x, ∃ y, rel x y
  /-- Every sample point has a partner. -/
  right : ∀ y ∈ S, ∃ x, rel x y
  /-- The second projection lies in the sample. -/
  mem : ∀ {x y}, rel x y → y ∈ S
  /-- The distortion bound. -/
  bound : ∀ {x y z w}, rel x y → rel z w → |dist x z - dist y w| ≤ δ

theorem Match.select (R : Match S δ) :
    ∃ f : X → X, (∀ x, f x ∈ S) ∧ Approx f δ := by
  choose f hf using R.left
  exact ⟨f,fun x => R.mem (hf x),fun x y => R.bound (hf x) (hf y)⟩

theorem between {a b : ℝ≥0∞} (h : a < b) :
    ∃ r : ℝ, 0 < r ∧ a < ENNReal.ofReal r ∧ ENNReal.ofReal r < b := by
  obtain ⟨r,h₁,h₂⟩ := lt_iff_exists_nnreal_btwn.mp h
  exact ⟨r,ofReal_pos.mp (by rw [ofReal_coe_nnreal]; exact bot_le.trans_lt h₁),
    by rwa [ofReal_coe_nnreal],by rwa [ofReal_coe_nnreal]⟩

theorem match_of_lt (h : correspondenceEGHDist X S < ENNReal.ofReal r) :
    ∃ δ, 0 ≤ δ ∧ δ < 2*r ∧ Nonempty (Match S δ) := by
  rw [correspondenceEGHDist_def, ENNReal.div_lt_iff (by simp) (by simp), mul_comm,
    ← ENNReal.ofReal_ofNat, ← ofReal_mul zero_le_two, iInf_lt_iff] at h
  obtain ⟨R,hR⟩ := h
  obtain ⟨hr,hd⟩ := iInf_lt_iff.mp hR
  have ht := ne_top_of_lt hd
  rw [← ofReal_distortion ht, ofReal_lt_ofReal_iff_of_nonneg (distortion_nonneg _)] at hd
  refine ⟨_,distortion_nonneg R,hd,⟨⟨fun x y => ∃ hy : y ∈ S, (x,(⟨y,hy⟩ : S)) ∈ R,
    fun x => ?_,fun y hy => ?_,fun h => h.choose,?_⟩⟩⟩
  · obtain ⟨y,h⟩ := hr.1 x
    exact ⟨y.val,y.property,h⟩
  · obtain ⟨x,h⟩ := hr.2 ⟨y,hy⟩
    exact ⟨x,hy,h⟩
  · rintro x y z w ⟨hy,h₁⟩ ⟨hw,h₂⟩
    exact abs_dist_sub_le_distortion ht h₁ h₂

theorem Match.upper (R : Match S (2*r)) : correspondenceEGHDist X S ≤ ENNReal.ofReal r := by
  let P : Set (X × S) := {z | R.rel z.1 z.2.val}
  have hp : IsCorrespondence P := by
    refine ⟨fun x => ?_,fun y => R.right y y.property⟩
    obtain ⟨y,h⟩ := R.left x
    exact ⟨⟨y,R.mem h⟩,h⟩
  have h : ENNReal.ofReal r = ENNReal.ofReal (2*r) / 2 := by
    rw [ofReal_mul zero_le_two, ofReal_ofNat, mul_comm,
      ENNReal.mul_div_cancel_right two_ne_zero ofNat_ne_top]
  rw [correspondenceEGHDist_def,h]
  gcongr
  refine (iInf₂_le P hp).trans (edistortion_le_iff.mpr fun u hu v hv => ?_)
  rw [edist_dist,Real.dist_eq]
  exact ofReal_le_ofReal (R.bound hu hv)

end TopComb.GraphDistortion
