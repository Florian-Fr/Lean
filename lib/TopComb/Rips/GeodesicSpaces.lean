module

public import TopComb.Nerve.RelationFibers
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve

/-!
# Hausmann's theorem for geodesic spaces

J.-C. Hausmann, *On the Vietoris–Rips complexes and a cohomology theory for metric spaces*, Ann. of
Math. Stud. 138 (1995), 175–188, defines a number `r(M)` for a metric space `M` by properties of the
shortest geodesics of length less than `r(M)`, and shows in Theorem 3.5 that the Vietoris–Rips
complex of `M` at a scale below `r(M)` is homotopy equivalent to `M`. This file states the
properties as `TopComb.Rips.HasShortGeodesics` and proves the theorem,
`TopComb.Rips.nonempty_homotopyEquiv_vietorisRipsComplex_of_hasShortGeodesics`, for the weak
realization of the complex and an arbitrary, not necessarily compact, metric space. In the paper the
theorem also includes the scale `r(M)` itself and names a homotopy equivalence; these two points are
not covered here.

The proof differs from Hausmann's. Choose a small number `ρ`. The open balls of radius `ρ` form a
good cover of `M`, so that `M` is homotopy equivalent to its Čech complex at the scale `ρ`. A
simplex of the Vietoris–Rips complex at the scale `r` and a simplex of this Čech complex are related
if every vertex of one has distance less than `r` from every vertex of the other. The simplices that
are related to a given one form a contractible complex, since the space of the points at distance
less than `r` from the given vertices is star-shaped, and distances do not increase along the
contraction. So `TopComb.Nerve.nonempty_homotopyEquiv_realization_of_relation` applies.
-/

@[expose] public section

open Set Metric Topology AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContinuousMap unitInterval

namespace TopComb.Rips

attribute [local instance] Classical.decEq

variable {X : Type*} [MetricSpace X]

/-- The map `γ` is a shortest geodesic from `x` to `y`, parametrized by arc length on the interval
from `0` to `dist x y`. -/
structure IsShortestGeodesic (x y : X) (γ : ℝ → X) : Prop where
  apply_zero : γ 0 = x
  apply_dist : γ (dist x y) = y
  dist_eq : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

variable (X) in
/-- The conditions of Hausmann on the geodesics of length less than `r`; his number `r(M)` is the
supremum of the numbers `r` with these properties. Points at distance less than `r` are joined by a
shortest geodesic; balls are convex with respect to geodesics of length less than `r`; and two
geodesics from the same point approach each other when they are contracted to this point.

Hausmann requires in addition that points at distance less than `2 * r` are joined by a unique
shortest geodesic. This is not used here. -/
structure HasShortGeodesics (r : ℝ) : Prop where
  exists_geodesic : ∀ x y : X, dist x y < r → ∃ γ, IsShortestGeodesic x y γ
  dist_le_max : ∀ u x y : X, dist x y < r → dist u x < r → dist u y < r → ∀ γ,
    IsShortestGeodesic x y γ → ∀ t ∈ Icc 0 (dist x y), dist u (γ t) ≤ max (dist u x) (dist u y)
  dist_contract_le : ∀ o x y : X, dist o x < r → dist o y < r → ∀ γ γ', IsShortestGeodesic o x γ →
    IsShortestGeodesic o y γ' → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ (t * dist o x)) (γ' (t * dist o y)) ≤ dist x y

namespace HasShortGeodesics

variable {R : ℝ} (h : HasShortGeodesics X R)

open scoped Classical in
/-- The point that divides a chosen shortest geodesic from `o` to `x` in the ratio `t`. -/
noncomputable def point (o x : X) (t : ℝ) : X :=
  if hx : dist o x < R then (h.exists_geodesic o x hx).choose (t * dist o x) else x

variable {h} {o x y : X}

theorem point_eq (hx : dist o x < R) :
    ∃ γ, IsShortestGeodesic o x γ ∧ ∀ t, h.point o x t = γ (t * dist o x) :=
  ⟨_, (h.exists_geodesic o x hx).choose_spec, fun _ ↦ by rw [point, dite_eq_left hx]⟩

theorem mul_dist_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (o x : X) :
    t * dist o x ∈ Icc 0 (dist o x) :=
  ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩

theorem point_zero (hx : dist o x < R) : h.point o x 0 = o := by
  obtain ⟨γ, hγ, heq⟩ := point_eq (h := h) hx
  rw [heq, zero_mul, hγ.apply_zero]

theorem point_one (hx : dist o x < R) : h.point o x 1 = x := by
  obtain ⟨γ, hγ, heq⟩ := point_eq (h := h) hx
  rw [heq, one_mul, hγ.apply_dist]

theorem dist_point_point (hx : dist o x < R) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (h.point o x s) (h.point o x t) = |s - t| * dist o x := by
  obtain ⟨γ, hγ, heq⟩ := point_eq (h := h) hx
  rw [heq, heq, hγ.dist_eq _ (mul_dist_mem hs o x) _ (mul_dist_mem ht o x), ← sub_mul, abs_mul,
    abs_of_nonneg (dist_nonneg (x := o) (y := x))]

theorem dist_left_point (hx : dist o x < R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist o (h.point o x t) = t * dist o x := by
  have h1 := dist_point_point (h := h) hx (left_mem_Icc.2 zero_le_one) ht
  rwa [point_zero hx, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1

/-- An initial piece of a shortest geodesic is a shortest geodesic. -/
theorem _root_.TopComb.Rips.IsShortestGeodesic.initial {γ : ℝ → X} (hγ : IsShortestGeodesic o x γ)
    {s : ℝ} (hs : s ∈ Icc 0 (dist o x)) :
    dist o (γ s) = s ∧ IsShortestGeodesic o (γ s) γ := by
  have h1 : dist o (γ s) = s := by
    rw [← hγ.apply_zero, hγ.dist_eq _ (left_mem_Icc.2 dist_nonneg) _ hs, zero_sub, abs_neg,
      abs_of_nonneg hs.1]
  refine ⟨h1, hγ.apply_zero, by rw [h1], fun a ha b hb ↦ ?_⟩
  rw [h1] at ha hb
  exact hγ.dist_eq _ ⟨ha.1, ha.2.trans hs.2⟩ _ ⟨hb.1, hb.2.trans hs.2⟩

/-- The distance of the points on two geodesics from `o` does not decrease in the ratio. -/
theorem dist_point_le (hx : dist o x < R) (hy : dist o y < R) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : dist (h.point o x s) (h.point o y s) ≤ dist (h.point o x t) (h.point o y t) := by
  rcases (hs.trans hst).eq_or_lt with h0 | h0
  · obtain rfl : s = t := le_antisymm hst (h0 ▸ hs)
    exact le_rfl
  obtain ⟨γ, hγ, heq⟩ := point_eq (h := h) hx
  obtain ⟨γ', hγ', heq'⟩ := point_eq (h := h) hy
  have hmem (z : X) : t * dist o z ∈ Icc 0 (dist o z) := mul_dist_mem ⟨h0.le, ht⟩ o z
  obtain ⟨h1, h2⟩ := hγ.initial (hmem x)
  obtain ⟨h1', h2'⟩ := hγ'.initial (hmem y)
  have h3 := h.dist_contract_le o _ _ (h1.trans_lt ((hmem x).2.trans_lt hx))
    (h1'.trans_lt ((hmem y).2.trans_lt hy)) γ γ' h2 h2' (s / t)
    ⟨div_nonneg hs h0.le, (div_le_one h0).2 hst⟩
  rw [h1, h1', ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ h0.ne'] at h3
  rwa [heq, heq', heq, heq']

theorem dist_point_le_dist (hx : dist o x < R) (hy : dist o y < R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist (h.point o x t) (h.point o y t) ≤ dist x y := by
  have h1 := dist_point_le (h := h) hx hy ht.1 ht.2 le_rfl
  rwa [point_one hx, point_one hy] at h1

/-- Balls of radius at most `R` are convex. -/
theorem dist_point_lt {u : X} {ρ : ℝ} (hρ : ρ ≤ R) (hx : dist o x < R) (ho : dist u o < ρ)
    (hux : dist u x < ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist u (h.point o x t) < ρ := by
  obtain ⟨γ, hγ, heq⟩ := point_eq (h := h) hx
  rw [heq]
  exact (h.dist_le_max u o x hx (ho.trans_le hρ) (hux.trans_le hρ) γ hγ _
    (mul_dist_mem ht o x)).trans_lt (max_lt ho hux)

variable (h) in
/-- A set in the ball of radius `R` around `o` that contains with a point the geodesic from `o` to
this point has a crushing to `o`. -/
theorem exists_isCrushing {S : Set X} (ho : o ∈ S) (hS : ∀ x ∈ S, dist o x < R)
    (hstar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, h.point o x t ∈ S) :
    ∃ H : C(S × I, S), IsCrushing H ⟨o, ho⟩ := by
  refine ⟨⟨fun q ↦ ⟨h.point o q.1.1 q.2.1, hstar _ q.1.2 _ q.2.2⟩, ?_⟩, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q ↦ ?_) _
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (g := fun a : S × I ↦ dist a.1.1 q.1.1 + |a.2.1 - q.2.1| * dist o q.1.1) (fun a ↦ ?_) ?_)
    · refine (dist_triangle _ (h.point o q.1.1 a.2.1) _).trans (add_le_add ?_ ?_)
      · exact dist_point_le_dist (hS _ a.1.2) (hS _ q.1.2) a.2.2
      · exact (dist_point_point (hS _ q.1.2) a.2.2 q.2.2).le
    · have h1 : Continuous fun a : S × I ↦
          dist a.1.1 q.1.1 + |a.2.1 - q.2.1| * dist o q.1.1 := by fun_prop
      have h2 := h1.tendsto q
      simpa using h2
  · exact fun x ↦ Subtype.ext (point_one (h := h) (hS _ x.2))
  · exact fun x ↦ Subtype.ext (point_zero (h := h) (hS _ x.2))
  · exact fun x y s t hst ↦ dist_point_le (h := h) (hS _ x.2) (hS _ y.2) s.2.1 hst t.2.2

end HasShortGeodesics

theorem IsCrushing.contractibleSpace {Y : Type*} [PseudoMetricSpace Y] {H : C(Y × I, Y)} {o : Y}
    (hH : IsCrushing H o) : ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨o, ContinuousMap.Homotopic.symm ⟨⟨⟨fun q ↦ H (q.2, q.1), by fun_prop⟩, fun x ↦ ?_,
    fun x ↦ ?_⟩⟩⟩
  · exact hH.apply_zero x
  · exact hH.apply_one x

/-! ### The Čech complex at a small scale -/

section BallNerve

variable {ι : Type*} (f : ι → X) {ρ : ℝ} (hρ : 0 < ρ)

/-- The Čech complex of the balls of radius `ρ` around the points of a family. -/
private noncomputable def ballNerve : AbstractSimplicialComplex ι :=
  nerve (fun i ↦ ball (f i) ρ) fun _ ↦ nonempty_ball.2 hρ

variable {f hρ} in
private theorem mem_ballNerve {τ : Finset ι} :
    τ ∈ ballNerve f hρ ↔ τ.Nonempty ∧ ∃ z, ∀ i ∈ τ, dist z (f i) < ρ := by
  refine AbstractSimplicialComplex.mem_nerve_iff.trans (and_congr_right fun _ ↦ ?_)
  simp only [Set.Nonempty, mem_iInter, mem_ball]

/-- In a space with the properties `HasShortGeodesics X R`, the nerve of the balls of radius `ρ`,
where `2 * ρ ≤ R`, around the points of a family is homotopy equivalent to their union. -/
private theorem nonempty_homotopyEquiv_ballNerve {R : ℝ} (h : HasShortGeodesics X R)
    (hρR : 2 * ρ ≤ R) :
    Nonempty ({z : X | ∃ i, dist z (f i) < ρ} ≃ₕ (ballNerve f hρ).Realization) := by
  let N := {z : X | ∃ i, dist z (f i) < ρ}
  let U (i : ι) : Set N := {z | dist z.1 (f i) < ρ}
  have hne (i : ι) : (U i).Nonempty :=
    ⟨⟨f i, i, by rwa [dist_self]⟩, show dist (f i) (f i) < ρ by rwa [dist_self]⟩
  have hopen (i : ι) : IsOpen (U i) := isOpen_lt (by fun_prop) continuous_const
  have hcover : ⋃ i, U i = univ := eq_univ_of_forall fun z ↦ mem_iUnion.2 z.2
  obtain ⟨e⟩ := nerveHomotopyEquiv_of_pseudoMetric U hopen hne hcover fun τ hτ hτne ↦ by
    obtain ⟨z₀, hz₀⟩ := hτne
    let T := {z : X | ∀ i ∈ τ, dist z (f i) < ρ}
    obtain ⟨i₀, hi₀⟩ := hτ
    have hz₀T : z₀.1 ∈ T := fun i hi ↦ mem_iInter₂.1 hz₀ i hi
    have hT (z : X) (hz : z ∈ T) : dist z₀.1 z < R :=
      lt_of_lt_of_le ((dist_triangle_right _ _ (f i₀)).trans_lt
        (add_lt_add (hz₀T i₀ hi₀) (hz i₀ hi₀))) (by linarith)
    obtain ⟨H, hH⟩ := h.exists_isCrushing hz₀T hT fun z hz t ht i hi ↦ by
      rw [dist_comm]
      refine HasShortGeodesics.dist_point_lt (by linarith) (hT z hz) ?_ ?_ ht
      · rw [dist_comm]
        exact hz₀T i hi
      · rw [dist_comm]
        exact hz i hi
    have := hH.contractibleSpace
    let j : ↥(⋂ i ∈ τ, U i) ≃ₜ T :=
      { toFun := fun z ↦ ⟨z.1.1, fun i hi ↦ mem_iInter₂.1 z.2 i hi⟩
        invFun := fun z ↦ ⟨⟨z.1, i₀, z.2 i₀ hi₀⟩, mem_iInter₂.2 fun i hi ↦ z.2 i hi⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact j.contractibleSpace
  have heq : nerve U hne = ballNerve f hρ := by
    refine SetLike.ext fun τ ↦ ?_
    rw [mem_ballNerve, AbstractSimplicialComplex.mem_nerve_iff]
    simp only [Set.Nonempty, mem_iInter]
    refine and_congr_right fun ⟨i, hi⟩ ↦ ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, hz⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    exact ⟨⟨z, i, hz i hi⟩, hz⟩
  rw [heq] at e
  exact ⟨e⟩

end BallNerve

/-- **Hausmann's theorem for geodesic spaces.** Let the geodesics of length less than `R` in the
metric space `X` have the properties `TopComb.Rips.HasShortGeodesics`. Then for `0 < r < R` the
realization of the Vietoris–Rips complex of `X` at the scale `r`, whose simplices are the finite
sets of diameter less than `r`, is homotopy equivalent to `X`. J.-C. Hausmann, Ann. of Math. Stud.
138 (1995), Theorem 3.5. -/
theorem nonempty_homotopyEquiv_vietorisRipsComplex_of_hasShortGeodesics {R r : ℝ}
    (h : HasShortGeodesics X R) (hr : 0 < r) (hrR : r < R) :
    Nonempty ((vietorisRipsComplex X r hr).Realization ≃ₕ X) := by
  obtain ⟨ρ, hρ, hρr, hρR⟩ : ∃ ρ > 0, 2 * ρ ≤ r ∧ r + ρ ≤ R := by
    refine ⟨min (r / 2) (R - r), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · linarith [min_le_left (r / 2) (R - r)]
    · linarith [min_le_right (r / 2) (R - r)]
  -- The Čech complex of `X` at the scale `ρ`.
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_ballNerve (fun x : X ↦ x) hρ h (by linarith)
  have huniv : {z : X | ∃ y, dist z y < ρ} = univ :=
    eq_univ_of_forall fun z ↦ ⟨z, by rwa [dist_self]⟩
  rw [huniv] at e₁
  suffices h₂ : Nonempty ((vietorisRipsComplex X r hr).Realization ≃ₕ
      (ballNerve (fun x : X ↦ x) hρ).Realization) from
    h₂.map fun e₂ ↦ e₂.trans (e₁.symm.trans (Homeomorph.Set.univ X).toHomotopyEquiv)
  refine Nerve.nonempty_homotopyEquiv_realization_of_relation (fun x y ↦ dist x y < r)
    (fun ξ ↦ ?_) fun τ ↦ ?_
  · -- The simplices of the Čech complex that are related to the simplex `ξ`.
    obtain ⟨⟨o, ho⟩, hξ⟩ := ξ.2
    let S := {y : X | ∀ x ∈ ξ.1, dist x y < r}
    let N := {z : X | ∃ y : S, dist z y.1 < ρ}
    have hoN : o ∈ N := ⟨⟨o, fun x hx ↦ hξ x hx o ho⟩, by rwa [dist_self]⟩
    have hN (z : X) (hz : z ∈ N) : dist o z < R := by
      obtain ⟨y, hzy⟩ := hz
      refine lt_of_lt_of_le ((dist_triangle _ y.1 _).trans_lt (add_lt_add (y.2 o ho) ?_)) hρR
      rwa [dist_comm]
    obtain ⟨H, hH⟩ := h.exists_isCrushing hoN hN fun z hz t ht ↦ by
      obtain ⟨y, hzy⟩ := hz
      have hoy : dist o y.1 < R := (y.2 o ho).trans hrR
      refine ⟨⟨h.point o y.1 t, fun x hx ↦ ?_⟩,
        (HasShortGeodesics.dist_point_le_dist (hN z ⟨y, hzy⟩) hoy ht).trans_lt hzy⟩
      exact HasShortGeodesics.dist_point_lt hrR.le hoy (hξ x hx o ho) (y.2 x hx) ht
    have := hH.contractibleSpace
    obtain ⟨e⟩ := nonempty_homotopyEquiv_ballNerve (fun y : S ↦ y.1) hρ h (by linarith)
    have : ContractibleSpace (ballNerve (fun y : S ↦ y.1) hρ).Realization :=
      e.symm.contractibleSpace
    refine Nerve.contractibleSpace_faces_subset (S := S) (L := ballNerve (fun y : S ↦ y.1) hρ)
      (fun τ ↦ ?_) fun τ ↦ ⟨fun hτ b hb a ha ↦ hτ a ha b hb, fun hτ a ha b hb ↦ hτ b hb a ha⟩
    rw [mem_ballNerve, mem_ballNerve, Finset.map_nonempty]
    simp
  · -- The simplices of the Vietoris–Rips complex that are related to the simplex `τ`.
    obtain ⟨⟨o, ho⟩, z, hz⟩ := mem_ballNerve.1 τ.2
    let S := {x : X | ∀ y ∈ τ.1, dist x y < r}
    have hoS : o ∈ S := fun y hy ↦ lt_of_lt_of_le ((dist_triangle_left _ _ z).trans_lt
      (add_lt_add (hz o ho) (hz y hy))) (by linarith)
    have hS (x : X) (hx : x ∈ S) : dist o x < R := by
      rw [dist_comm]
      exact (hx o ho).trans hrR
    obtain ⟨H, hH⟩ := h.exists_isCrushing hoS hS fun x hx t ht y hy ↦ by
      rw [dist_comm]
      refine HasShortGeodesics.dist_point_lt hrR.le (hS x hx) ?_ ?_ ht
      · rw [dist_comm]
        exact hoS y hy
      · rw [dist_comm]
        exact hx y hy
    have := contractibleSpace_vietorisRipsComplex_of_isCrushing hH r hr
    refine Nerve.contractibleSpace_faces_subset (S := S) (L := vietorisRipsComplex S r hr)
      (fun υ ↦ ?_) fun _ ↦ Iff.rfl
    rw [mem_vietorisRipsComplex_iff, mem_vietorisRipsComplex_iff, Finset.map_nonempty]
    simp [Subtype.dist_eq]

end TopComb.Rips
