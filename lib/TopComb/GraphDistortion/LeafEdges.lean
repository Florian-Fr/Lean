module

public import TopComb.GraphDistortion.Ends

/-!
# Shortest terminal edge and separation of the distance set

The initial segment from a leaf is read metrically, up to the first branch,
other leaf or point of the core. This also handles an interval as a single edge.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

variable {X : Type*} [MetricSpace X] {L K : Set X} {t : ℝ}

/-- A length up to which every leaf edge can be traversed without branching.
The radial identity says that any path realizing distance from the leaf
to a farther point passes through each intermediate radial point. -/
structure Terminal (L K : Set X) (t : ℝ) : Prop where
  endpt : ∀ a ∈ L, ∃ p, dist a p = t
  radial : ∀ a ∈ L, ∀ x y, dist a x ≤ t → dist a x ≤ dist a y →
    dist a y = dist a x + dist x y
  other : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → t ≤ dist a b
  core : ∀ a ∈ L, ∀ b ∈ K, t ≤ dist a b

/-- Minimum leaf-edge length, as the greatest common lower bound given
by the terminal intervals. -/
noncomputable def leafLength (L K : Set X) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : Terminal L K t, ENNReal.ofReal t

/-- Nonzero distance set. -/
def distanceSet (L : Set X) :=
  {u : ℝ | ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ dist x y = u}

/-- Minimum spacing of distinct nonzero distances, infinite for size at most one. -/
noncomputable def separation (L : Set X) : ℝ≥0∞ :=
  ⨅ u ∈ distanceSet L, ⨅ v ∈ distanceSet L, ⨅ _ : u ≠ v, ENNReal.ofReal |u-v|

theorem separation_le {a b c d : X} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hd : d ∈ L) (hab : a ≠ b) (hcd : c ≠ d) (h : dist a b ≠ dist c d) :
    separation L ≤ ENNReal.ofReal |dist a b - dist c d| := by
  unfold separation
  exact iInf_le_of_le (dist a b) (iInf_le_of_le ⟨a,ha,b,hb,hab,rfl⟩
    (iInf_le_of_le (dist c d) (iInf_le_of_le ⟨c,hc,d,hd,hcd,rfl⟩ (iInf_le _ h))))

/-- Removing the terminal half-open interval leaves a connected set. -/
theorem Terminal.connected [IsGeodesicSpace X] (h : Terminal L K t) {a} (ha : a ∈ L) :
    IsPreconnected {y | t ≤ dist a y} := by
  obtain ⟨p,hp⟩ := h.endpt a ha
  let S := {y | t ≤ dist a y}
  have eq (x) (hx : x ∈ S) : connectedComponentIn S p = connectedComponentIn S x := by
    obtain ⟨T,ht⟩ := exists_isSegment p x
    refine comp_eq ht.isPreconnected ?_ ht.left_mem ht.right_mem
    intro y hy
    change t ≤ dist a y
    have hv := h.radial a ha p x hp.le (hp.le.trans hx)
    linarith [ht.dist_add_dist hy,dist_triangle a y x,dist_nonneg (x := p) (y := y)]
  exact pre_of_eq fun x hx y hy => (eq x hx).symm.trans (eq y hy)

theorem Terminal.finite [CompactSpace X] (h : Terminal L K t) (ht : 0 < t) :
    L.Finite := by
  classical
  obtain ⟨B,hB,hb⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := X)).totallyBounded (t/2) (by positivity)
  choose g hg hg' using fun x : X => mem_iUnion₂.mp (hb (mem_univ x))
  refine hB.of_injOn (f := g) (fun x _ => hg x) ?_
  intro x hx y hy he
  by_contra hn
  have hd := mem_ball.mp (hg' x)
  rw [he] at hd
  linarith [mem_ball.mp (hg' y),h.other x hx y hy hn,dist_triangle x (g y) y,dist_comm (g y) y]

private theorem fixed_distances [Finite L] (g : L → L) (hg : Function.Injective g)
    (h : ∀ a b, dist a b ≤ dist (g a) (g b)) (a b : L) :
    dist a b = dist (g a) (g b) := by
  classical
  let := Fintype.ofFinite L
  let e := Equiv.ofBijective g ⟨hg,Finite.injective_iff_surjective.mp hg⟩
  let F := fun x : L × L => dist x.1 x.2
  have eq := (e.prodCongr e).sum_comp F
  refine (h a b).antisymm (le_of_not_gt fun hn => eq.not_gt ?_)
  exact Finset.sum_lt_sum (fun i _ => h i.1 i.2)
    ⟨(a,b),Finset.mem_univ _,hn⟩

/-- A permutation that does not significantly decrease pairwise distances
is an isometry at scales smaller than the spacing of the distance set. -/
theorem permutation [Finite L] {δ : ℝ} (g : L → L) (hg : Function.Injective g)
    (hs : ENNReal.ofReal δ < separation L)
    (h : ∀ a b, dist a b ≤ dist (g a) (g b) + δ) (a b : L) :
    dist a b = dist (g a) (g b) := by
  refine fixed_distances g hg (fun x y => ?_) a b
  by_contra! hn
  have hxy : x ≠ y := fun e => by rw [e,dist_self,dist_self] at hn; exact lt_irrefl _ hn
  have hi := hs.trans_le (separation_le x.property y.property (g x).property (g y).property
    (fun e => hxy (Subtype.ext e)) (fun e => hxy (hg (Subtype.ext e))) hn.ne')
  change ENNReal.ofReal δ < ENNReal.ofReal |dist x y - dist (g x) (g y)| at hi
  rw [abs_of_pos (sub_pos.mpr hn)] at hi
  exact hi.not_ge (ENNReal.ofReal_le_ofReal (by linarith [h x y]))

end TopComb.GraphDistortion
