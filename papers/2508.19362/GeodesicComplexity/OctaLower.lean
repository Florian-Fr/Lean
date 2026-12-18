module

public import GeodesicComplexity.OctaOpposite
public import GeodesicComplexity.OctaReflection
public import GeodesicComplexity.OctaRealize
public import GeodesicComplexity.OctaTimes
public import GeodesicComplexity.OctaChart
public import GeodesicComplexity.OctaPullback

@[expose] public section

/-! # Five domains are necessary on the regular octahedron

For Theorem 1.1 of arXiv:2508.19362, compare the orders of the three edge contacts
near opposite face centres. Each order gives a straight unfolded segment. Every shortest
path chooses a minimizing order, and that order persists under small perturbations of
the path. The four independent squared-distance differences force five planner domains.
-/

noncomputable section

namespace GeodesicComplexity
namespace Octahedron

open Filter Topology Set unitInterval

/-- Every one of the six developments gives an upper bound on intrinsic distance. -/
theorem dist_le_image (x y : Surface) (hx : ∀ i, 0 ≤ pos x i) (hy : ∀ i, pos y i ≤ 0)
    (p : Equiv.Perm (Fin 3)) : dist x y ≤ dist (fold x) (imagePoint p (fold y)) := by
  obtain ⟨u, v, w, hu, hv, hw, hu', hv', hw', hu0, hv0, hw0, he⟩ :=
    realize p (fold x) (fold y) (fold_nonneg x) (fold_nonneg y)
      ((sum_fold x).trans (sum_fold y).symm)
  exact (dist_le_broken x y hx hy p u v w (hu.trans (sum_fold x)) (hv.trans (sum_fold x))
    (hw.trans (sum_fold x)) hu' hv' hw' hu0 hv0 hw0).trans_eq he

private lemma fold_bounds (γ : GX Surface) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    let D := dist (γ.1 0) (γ.1 1)
    dist (fold (γ.1 0)) (fold (γ.1 a)) ≤ (a : ℝ) * D ∧
    dist (fold (γ.1 a)) (fold (γ.1 b)) ≤ ((b : ℝ) - a) * D ∧
    dist (fold (γ.1 b)) (fold (γ.1 c)) ≤ ((c : ℝ) - b) * D ∧
    dist (fold (γ.1 c)) (fold (γ.1 1)) ≤ (1 - (c : ℝ)) * D := by
  obtain ⟨d, hd⟩ := γ.2
  have hf (s t : I) (h : s ≤ t) :
      dist (fold (γ.1 s)) (fold (γ.1 t)) ≤ ((t : ℝ) - s) * d := by
    refine (dist_fold_le _ _).trans_eq ?_
    rw [hd, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ t from h))]
    ring
  have he : dist (γ.1 0) (γ.1 1) = d := by simp [hd]
  dsimp only
  rw [he]
  exact ⟨by simpa using hf 0 a (by simp), hf a b hab, hf b c hbc, hf c 1 c.2.2⟩

/-- Any order of contact along a shortest path attains the unfolded minimum if the
endpoints lie on opposite faces. -/
theorem image_le_dist_of_contact (γ : GX Surface) {p : Equiv.Perm (Fin 3)}
    (h : Contact coord γ.1 p) :
    dist (fold (γ.1 0)) (imagePoint p (fold (γ.1 1))) ≤ dist (γ.1 0) (γ.1 1) := by
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := fold_bounds γ hab hbc
  refine (reflection_le (sum_fold _) (sum_fold _) (sum_fold _) (sum_fold _) (sum_fold _)
    (fold_zero ha) (fold_zero hb) (fold_zero hc)).trans ?_
  linarith

private def NearPair (z : Vec × Vec) : Prop :=
  (∀ i, 0 < z.1 i) ∧ (∀ i, 0 < z.2 i) ∧
  ∀ γ : GX Surface, fold (γ.1 0) = z.1 → fold (γ.1 1) = z.2 →
    (∀ i, 0 ≤ pos (γ.1 0) i) → (∀ i, pos (γ.1 1) i ≤ 0) → Timed coord γ.1

private lemma near_centres : ∀ᶠ z in 𝓝 (centre, centre), NearPair z := by
  have hpos : ∀ᶠ x in 𝓝 centre, ∀ i, 0 < x i := by
    refine eventually_all.mpr fun i => ?_
    have h : 0 < centre i := div_pos (Real.sqrt_pos_of_pos (by norm_num)) (by norm_num)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.eventually
      (lt_mem_nhds h)
  filter_upwards [continuous_fst.continuousAt.eventually hpos,
    continuous_snd.continuousAt.eventually hpos, eventually_all.mpr eventually_windows]
    with z h1 h2 hw
  refine ⟨h1, h2, ?_⟩
  intro γ h0 h1 hx hy p a b c hab hbc ha hb hc
  obtain ⟨hA, hB, hC, hD⟩ := fold_bounds γ hab hbc
  obtain ⟨ea, eb, ec⟩ := reflection_eq (sum_fold _) (sum_fold _) (sum_fold _) (sum_fold _)
    (sum_fold _) (fold_zero ha) (fold_zero hb) (fold_zero hc)
    (dist_le_image _ _ hx hy p) hA hB hC hD
  rw [h0, h1] at ea eb ec
  exact hw p a b c _ _ _ (fold_zero ha) (fold_zero hb) (fold_zero hc) ea eb ec

/-- A pair on the surface in the positive and negative faces. -/
private def pairOf (z : Vec × Vec) (h : NearPair z)
    (hs : ∑ j, z.1 j = Real.sqrt 6) (ht : ∑ j, z.2 j = Real.sqrt 6) : Surface × Surface :=
  (liftFace (fun _ => False) z.1 (fun j => (h.1 j).le) hs,
   liftFace (fun _ => True) z.2 (fun j => (h.2.1 j).le) ht)

private lemma pairOf_pos (z : Vec × Vec) (h : NearPair z)
    (hs : ∑ j, z.1 j = Real.sqrt 6) (ht : ∑ j, z.2 j = Real.sqrt 6) :
    pos (pairOf z h hs ht).1 = z.1 ∧ pos (pairOf z h hs ht).2 = -z.2 := by
  constructor <;> ext i <;> simp [pairOf, pos_liftFace]

end Octahedron

open Octahedron Filter Topology Set

/-- Section 3.3.2 of arXiv:2508.19362. Any geodesic motion planner on the regular
octahedron requires at least five domains, even without local compactness. -/
theorem octahedron_planner_card {m : ℕ} (E : Fin m → Set (Surface × Surface))
    (hE : IsPartition E) (σ : ∀ j, GMPR Surface (E j)) : 5 ≤ m := by
  classical
  obtain ⟨U, f, hU, h0, hf, hf0, hchart⟩ := exists_cost_chart
  have near : ∀ᶠ x in 𝓝 (0 : Fin 6 → ℝ), NearPair (f x) := by
    have hc := (hf.continuousAt (hU.mem_nhds h0)).tendsto
    rw [hf0] at hc
    exact hc.eventually near_centres
  obtain ⟨V, hsub, hV, hv⟩ := mem_nhds_iff.mp ((hU.eventually_mem h0).and near)
  let g (t : V) := pairOf (f t) (hsub t.2).2 (hchart t (hsub t.2).1).1
    (hchart t (hsub t.2).1).2.1
  have eg (t : V) : pos (g t).1 = (f t).1 ∧ pos (g t).2 = -(f t).2 :=
    pairOf_pos _ _ _ _
  have cf : Continuous (fun x : V => f x) :=
    hf.comp_continuous continuous_subtype_val (fun t => (hsub t.2).1)
  have cg : Continuous g := by
    have hleft : Continuous (fun t : V => (g t).1) := by
      apply continuous_of_pos
      exact cf.fst.congr (fun t => (eg t).1.symm)
    have hright : Continuous (fun t : V => (g t).2) := by
      apply continuous_of_pos
      exact cf.snd.neg.congr (fun t => (eg t).2.symm)
    exact hleft.prodMk hright
  let ends (x : Fin 6 → ℝ) := if h : x ∈ V then g ⟨x, h⟩ else g ⟨0, hv⟩
  have he (t : V) : ends t = g t := dite_eq_left t.property
  have ce : ContinuousOn ends V := continuousOn_iff_continuous_domRestrict.mpr
    (show Continuous (fun t : V => ends t) by simpa only [he] using cg)
  refine five_le_of_timed_contacts V hV hv ends ce coord continuous_coord orders ?_ E hE σ
  intro x hx γ hγ
  let t : V := ⟨x, hx⟩
  have hends : π γ = g t := hγ.trans (he t)
  have ha : pos (γ.1 0) = (f x).1 := (congrArg pos (congrArg Prod.fst hends)).trans (eg t).1
  have hb : pos (γ.1 1) = -(f x).2 := (congrArg pos (congrArg Prod.snd hends)).trans (eg t).2
  have hp : NearPair (f x) := (hsub hx).2
  have hpos (i : Fin 3) : 0 < pos (γ.1 0) i := by rw [ha]; exact hp.1 i
  have hneg (i : Fin 3) : pos (γ.1 1) i < 0 := by
    rw [hb, PiLp.neg_apply]; exact neg_neg_of_pos (hp.2.1 i)
  have hfa : fold (γ.1 0) = (f x).1 := by
    ext i
    rw [fold_apply, abs_of_pos (hpos i), ha]
  have hfb : fold (γ.1 1) = (f x).2 := by
    ext i
    rw [fold_apply, abs_of_neg (hneg i), hb, PiLp.neg_apply, neg_neg]
  refine ⟨hp.2.2 γ hfa hfb (fun i => (hpos i).le) (fun i => (hneg i).le),
    exists_contact continuous_coord γ.1 hpos hneg, ?_⟩
  intro hbal i hi k
  have hle := (image_le_dist_of_contact γ hi).trans
    (dist_le_image _ _ (fun j => (hpos j).le) (fun j => (hneg j).le) (orders k))
  rw [hfa, hfb] at hle
  have hd := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
  linarith only [hd, (hchart x (hsub hx).1).2.2 hbal i k]

/-- The lower bound in Theorem 1.1 of arXiv:2508.19362. -/
theorem octahedron_GC_lower : (4 : ℕ∞) ≤ GC Surface := by
  refine le_iInf₂ fun n ⟨E, hE, _, hσ⟩ => ?_
  have h := octahedron_planner_card E hE fun j => (hσ j).some
  exact_mod_cast (show 4 ≤ n by omega)

end GeodesicComplexity
