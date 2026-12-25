module

public import TopComb.Index.OrbitDegree.Transport
public import TopComb.Index.EquivHopf.OrderedProduct
public import TopComb.Index.EquivHopf.ProductIndex
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The local degree of a product with a map which has a single zero

Let `F` be a continuous map between Euclidean spaces of the same dimension with a compact set of
zeros. It can be deformed, with a compact set of zeros all the time, into a map with finitely many
zeros. Together with the product formula for local indices this computes the local degree of
`F × c`, where `c` is a map with the single zero `0`: up to a factor which depends on `c` and the
orientations only, it is the local degree of `F`. This is the contribution of an orbit in the proof
of Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(pp. 62–66), where `c` is the cone over a map of normal spheres.

* `TopComb.OrbitDegree.exists_homotopy_finite_fibre`: maps with finitely many zeros;
* `TopComb.OrbitDegree.exists_localDegree_prodMap`: the factor of `c`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TauCeti Module Metric MeasureTheory TauCeti.HomologicalOrientation
open scoped unitInterval ContDiff

namespace TopComb.OrbitDegree

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Maps with finitely many zeros.** A continuous map between normed spaces of the same finite
dimension whose zeros form a compact set is homotopic to a map with finitely many zeros, and all
zeros during the homotopy lie in a compact set. -/
theorem exists_homotopy_finite_fibre (hd : finrank ℝ E = finrank ℝ W) (F : C(E, W))
    (hc : IsCompact (F ⁻¹' {0})) :
    ∃ (F' : C(E, W)) (H : F.Homotopy F') (K : Set E), IsCompact K ∧
      (∀ t x, H (t, x) = 0 → x ∈ K) ∧ (F' ⁻¹' {0}).Finite := by
  let e : W ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hd.symm
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  -- a lower bound for the norm on a shell
  let S : Set E := closedBall 0 (R + 1) \ ball 0 R
  have hS : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨η, hη, hηS⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ S, η ≤ ‖F x‖ := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hm⟩ := hS.exists_isMinOn h F.continuous.norm.continuousOn
      exact ⟨‖F x‖, norm_pos_iff.mpr fun h0 => hx.2 (hR h0), fun y hy => hm hy⟩
  obtain ⟨g, hg, hgF, -⟩ := F.continuous.exists_contDiff_approx 1 (ε := fun _ => η / 3)
    continuous_const (fun _ => by positivity)
  -- a small regular value
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hge : ContDiff ℝ 1 (e ∘ g) := e.contDiff.comp hg
  let C : Set E := {x | (fderiv ℝ (e ∘ g) x).det = 0}
  have hC : μ ((e ∘ g) '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x _ => (hge.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      fun x hx => hx
  obtain ⟨w, hw, hwη⟩ : ∃ w : W, e w ∉ (e ∘ g) '' C ∧ ‖w‖ < η / 3 := by
    have ho : IsOpen (e.symm ⁻¹' ball (0 : W) (η / 3)) := isOpen_ball.preimage e.symm.continuous
    have hpos : 0 < μ (e.symm ⁻¹' ball (0 : W) (η / 3)) :=
      ho.measure_pos μ ⟨0, by simpa using hη⟩
    obtain ⟨z, hz, hz'⟩ := nonempty_of_measure_ne_zero
      (μ := μ) (s := (e.symm ⁻¹' ball (0 : W) (η / 3)) \ ((e ∘ g) '' C))
      (by rw [measure_sdiff_null hC]; exact hpos.ne')
    exact ⟨e.symm z, by simpa using hz', by simpa using hz⟩
  -- the cutoff
  let l (x : E) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))
  have hl : Continuous l := by fun_prop
  have hl0 (x) : 0 ≤ l x := le_max_left _ _
  have hl1 (x) : l x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  let F' : C(E, W) := ⟨fun x => F x + l x • (g x - w - F x), by
    have := hg.continuous
    fun_prop⟩
  let H : F.Homotopy F' :=
    { toFun := fun p => F p.2 + ((p.1 : ℝ) * l p.2) • (g p.2 - w - F p.2)
      continuous_toFun := by
        have := hg.continuous
        fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp [F'] }
  have hdiff (x : E) : ‖g x - w - F x‖ < 2 * (η / 3) := by
    calc ‖g x - w - F x‖ = ‖(g x - F x) - w‖ := by congr 1; abel
      _ ≤ ‖g x - F x‖ + ‖w‖ := norm_sub_le _ _
      _ < 2 * (η / 3) := by
        have := hgF x
        rw [dist_eq_norm] at this
        linarith
  have hH (t : I) (x : E) (h : H (t, x) = 0) : x ∈ ball (0 : E) R := by
    by_contra hx
    by_cases hx' : x ∈ closedBall (0 : E) (R + 1)
    · have h₁ := hηS x ⟨hx', hx⟩
      have h₂ : F x = -(((t : ℝ) * l x) • (g x - w - F x)) := eq_neg_of_add_eq_zero_left h
      rw [h₂, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg t.2.1 (hl0 x))] at h₁
      have h₃ : (t : ℝ) * l x ≤ 1 := by nlinarith [t.2.2, t.2.1, hl0 x, hl1 x]
      nlinarith [hdiff x, norm_nonneg (g x - w - F x), mul_nonneg t.2.1 (hl0 x)]
    · have hlx : l x = 0 := by
        rw [mem_closedBall_zero_iff, not_le] at hx'
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      have h₂ : F x = 0 := by
        have : F x + ((t : ℝ) * l x) • (g x - w - F x) = 0 := h
        simpa [hlx] using this
      exact hx (hR h₂)
  refine ⟨F', H, closedBall 0 R, isCompact_closedBall _ _,
    fun t x h => ball_subset_closedBall (hH t x h), ?_⟩
  have hF' (x : E) (h : F' x = 0) : x ∈ ball (0 : E) R := hH 1 x ((H.map_one_left x).trans h)
  have hK : IsCompact (F' ⁻¹' {0}) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset
      (isClosed_singleton.preimage F'.continuous) fun x hx => ball_subset_closedBall (hF' x hx)
  refine hK.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_)
  have hnear (z : E) (hz : z ∈ ball (0 : E) R) : F' z = g z - w := by
    have hlz : l z = 1 := by
      rw [mem_ball_zero_iff] at hz
      simp only [l]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    change F z + l z • (g z - w - F z) = _
    rw [hlz, one_smul]
    abel
  have hxb := hF' x hx
  have hgx : g x = w := sub_eq_zero.mp ((hnear x hxb).symm.trans hx)
  have hdet : (fderiv ℝ (e ∘ g) x).det ≠ 0 := fun h => hw ⟨x, h, congrArg e hgx⟩
  let D := (fderiv ℝ (e ∘ g) x).toContinuousLinearEquivOfDetNeZero hdet
  have hD : HasFDerivAt (e ∘ g) (D : E →L[ℝ] E) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hge.differentiable one_ne_zero x).hasFDerivAt
  have hev := hD.eventually_ne (c := e w) ⟨_, D.antilipschitzWith⟩
  obtain ⟨U, hU, ho, hxU⟩ := _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨U ∩ ball 0 R, ho.inter isOpen_ball, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨⟨hzU, hzb⟩, hz⟩
    by_contra hne
    exact hU z hzU hne (congrArg e (sub_eq_zero.mp ((hnear z hzb).symm.trans hz)))
  · rintro z rfl
    exact ⟨⟨hxU, hxb⟩, hx⟩

variable {E' W' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {p n : ℕ}

section Product

attribute [local instance] EquivHopf.prodModel

private theorem exists_cupOriented {q : ℕ} (s : HomologicalOrientation E E p)
    (t : HomologicalOrientation E' E' q) (hs : finrank ℝ E = p) (ht : finrank ℝ E' = q)
    (hp : 0 < p) (hq : 0 < q) (h : p + q = n) :
    ∃ w : HomologicalOrientation (E × E') (E × E') n,
      ∀ x y, EquivHopf.CupOriented h (s x) (t y) (w (x, y)) := by
  subst hs ht
  exact EquivHopf.exists_cupOriented_linear hp hq s t h

private theorem exists_localDegree_prodMap_of_pos (c : C(E', W')) (hc : ∀ x, c x = 0 ↔ x = 0)
    (s : HomologicalOrientation E E p) (u : HomologicalOrientation W W p)
    (hE : finrank ℝ E = p) (hW : finrank ℝ W = p) (hp : 0 < p) (hE' : finrank ℝ E' = finrank ℝ W')
    (hq : 0 < finrank ℝ E') (hn : finrank ℝ (E × E') = n) (hn' : finrank ℝ (W × W') = n) :
    ∃ (w : HomologicalOrientation (E × E') (E × E') n)
      (z : HomologicalOrientation (W × W') (W × W') n) (κ : ℤ), ∀ F : C(E, W),
      IsCompact (F ⁻¹' {0}) →
        w.localDegree z hn (F.prodMap c) 0 = κ * s.localDegree u hE F 0 := by
  classical
  obtain ⟨t⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E') (E := E')
    (d := finrank ℝ E') rfl
  obtain ⟨v⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := W') (E := W')
    (d := finrank ℝ E') hE'.symm
  have hpq : p + finrank ℝ E' = n := by rw [← hn, finrank_prod, hE]
  obtain ⟨w, hw⟩ := exists_cupOriented s t hE rfl hp hq hpq
  obtain ⟨z, hz⟩ := exists_cupOriented u v hW hE'.symm hp hq hpq
  refine ⟨w, z, t.localIndex v c 0, fun F hF => ?_⟩
  obtain ⟨F', H, K, hK, hHK, hfin⟩ := exists_homotopy_finite_fibre (hE.trans hW.symm) F hF
  -- pass to finitely many zeros
  have h₂ : s.localDegree u hE F 0 = s.localDegree u hE F' 0 :=
    s.localDegree_eq_of_homotopy_of_isCompact u hE hW H
      ((isCompact_univ.prod hK).of_isClosed_subset (isClosed_singleton.preimage H.continuous)
        fun a ha => ⟨mem_univ _, hHK a.1 a.2 ha⟩)
  let H' : (F.prodMap c).Homotopy (F'.prodMap c) :=
    { toFun := fun a => (H (a.1, a.2.1), c a.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun a => Prod.ext (H.map_zero_left _) rfl
      map_one_left := fun a => Prod.ext (H.map_one_left _) rfl }
  have h₃ : w.localDegree z hn (F.prodMap c) 0 = w.localDegree z hn (F'.prodMap c) 0 :=
    w.localDegree_eq_of_homotopy_of_isCompact z hn hn' H'
      ((isCompact_univ.prod (hK.prod (isCompact_singleton (x := (0 : E'))))).of_isClosed_subset
        (isClosed_singleton.preimage H'.continuous) fun a ha =>
          ⟨mem_univ _, hHK a.1 a.2.1 (congrArg Prod.fst ha), (hc _).mp (congrArg Prod.snd ha)⟩)
  have hset : (F'.prodMap c) ⁻¹' {0} = (fun x => (x, (0 : E'))) '' (F' ⁻¹' {0}) := by
    ext ⟨x, y⟩
    constructor
    · intro hx
      exact ⟨x, congrArg Prod.fst hx, Prod.ext rfl ((hc _).mp (congrArg Prod.snd hx)).symm⟩
    · rintro ⟨x', hx', he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact Prod.ext hx' ((hc _).mpr rfl)
  have hfin' : ((F'.prodMap c) ⁻¹' {0}).Finite := hset ▸ hfin.image _
  rw [h₂, h₃, w.localDegree_eq_sum_localIndex z hn hn' _ hfin',
    s.localDegree_eq_sum_localIndex u hE hW _ hfin]
  have hs : hfin'.toFinset = hfin.toFinset.image fun x => (x, (0 : E')) := by
    ext a
    simp only [Finite.mem_toFinset, hset, Finset.mem_image, mem_image]
  rw [hs, Finset.sum_image fun a _ b _ h => congrArg Prod.fst h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h₄ := EquivHopf.localIndex_prodMap s t u v w z hE rfl hW hE'.symm hpq F' c x 0
    (hw _ _) (hz _ _)
  rw [h₄]
  ring

end Product

/-- **The local degree of a product.** Let `c` be a map between vector spaces of the same dimension
with `0` as its only zero. There is an integer `κ`, which depends on `c` and on the orientations,
such that for all maps `F` between vector spaces of the same positive dimension with a compact set
of zeros the local degree of `F × c` is `κ` times that of `F`. -/
theorem exists_localDegree_prodMap (c : C(E', W')) (hc : ∀ x, c x = 0 ↔ x = 0)
    (s : HomologicalOrientation E E p) (u : HomologicalOrientation W W p)
    (o : HomologicalOrientation (E × E') (E × E') n)
    (o' : HomologicalOrientation (W × W') (W × W') n)
    (hE : finrank ℝ E = p) (hW : finrank ℝ W = p) (hp : 0 < p) (hE' : finrank ℝ E' = finrank ℝ W')
    (hn : finrank ℝ (E × E') = n) :
    ∃ κ : ℤ, ∀ F : C(E, W), IsCompact (F ⁻¹' {0}) →
      o.localDegree o' hn (F.prodMap c) 0 = κ * s.localDegree u hE F 0 := by
  classical
  have hn' : finrank ℝ (W × W') = n := by rw [← hn, finrank_prod, finrank_prod, hE, hW, hE']
  rcases Nat.eq_zero_or_pos (finrank ℝ E') with hq | hq
  · -- the second factors are trivial
    obtain rfl : p = n := by rw [← hn, finrank_prod, hE, hq, add_zero]
    have : Subsingleton E' := finrank_zero_iff.mp hq
    have : Subsingleton W' := finrank_zero_iff.mp (hE'.symm.trans hq)
    let j : E ≃ₜ E × E' :=
      { toFun := fun x => (x, 0)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let L : W × W' ≃ₜ W :=
      { toFun := Prod.fst
        invFun := fun x => (x, 0)
        left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    obtain ⟨ε, hε, h⟩ := exists_sign_localDegree s o o' u hn hE hn' hW
      (j := (j : C(E, E × E'))) j.isOpenEmbedding L
    refine ⟨ε, fun F _ => ?_⟩
    have h₁ := h (F.prodMap c) 0 fun x _ => j.surjective x
    have h₂ : ((L : C(W × W', W)).comp (F.prodMap c)).comp (j : C(E, E × E')) = F :=
      ContinuousMap.ext fun _ => rfl
    rw [h₂, show L 0 = 0 from rfl] at h₁
    rw [h₁, ← mul_assoc]
    rcases hε with rfl | rfl <;> ring
  · obtain ⟨w, z, κ, hκ⟩ := exists_localDegree_prodMap_of_pos c hc s u hE hW hp hE' hq hn hn'
    obtain ⟨ε, -, h⟩ := @exists_sign_localDegree
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EquivHopf.prodModel
      _ _ _ _ _ _ _ EquivHopf.prodModel _ _ _ _ _
      o w z o' hn hn hn' hn' (ContinuousMap.id (E × E')) IsOpenEmbedding.id (Homeomorph.refl _)
    refine ⟨ε * κ, fun F hF => ?_⟩
    refine (h (F.prodMap c) 0 fun x _ => ⟨x, rfl⟩).trans ?_
    exact (congrArg (ε * ·) (hκ F hF)).trans (mul_assoc _ _ _).symm

end TopComb.OrbitDegree
