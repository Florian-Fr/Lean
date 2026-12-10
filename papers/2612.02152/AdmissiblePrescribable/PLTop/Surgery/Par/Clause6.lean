module

public import AdmissiblePrescribable.PLTop.Surgery.Par.Steer

@[expose] public section

/-!
# Clause 6 of C1♭, under hypothesis (a)

The new sheet `F'` is `F` off the box `Ψ(box)` and the box map `Qb` on it. Clause 6,
`F'(b_F) ∩ Q ⊆ {X, Y}`, is assembled from three facts:
* **near `X` (and `Y`)**, hypothesis (a) puts `Q` in the affine `G`-sheet `X + L_X`. Near `X` that
  affine sheet lies in `G(b_G)`. Where the box map meets `G(b_G)`, it is a point of `F(b_F)` or a
  crossing point (`meet_iff`, `Par/S5Avoid.lean`), and near `X` a crossing point is a U-turn point
  `X + s • g + ε₁ • B m`, which the steering lemma keeps off `Q ∩ G(b_G)` (`not_mem_of_turn`);
* **away from `X` and `Y`**, the box map stays within `κ` of a compact set `K` with
  `K ∩ Q ⊆ {X, Y}` (the cone, `F(b_F)`, the `G`-ribbon), and `κ` below the margin of
  `exists_thin` keeps it off `Q`;
* **off the box**, `F' = F`.

`clause6_of` is stated for abstract data. The instantiation supplies it from `Setup` with:
* `SBox.glue_of_mem` and `glue_of_not_mem`;
* the description of `F' ∩ G(b_G)` on the box (`hmeet`, from `meet_iff`);
* the chart near `X` (`hturnX`, via `not_mem_of_turn` and `DimLE.eventually_steer`);
* the thinness bound (`hthin`, via `exists_thin`).
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable

namespace C6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **Thinness margin.** A compact `K` meeting the closed set `Q` at most in `{X, Y}` has a margin
`δ > 0`: a point within `δ` of `K`, at distance `≥ r` from `X` and `Y`, is not in `Q`. -/
theorem exists_thin {K Q : Set E} (hK : IsCompact K) (hQ : IsClosed Q) {X Y : E}
    (hKQ : K ∩ Q ⊆ {X, Y}) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ w y, y ∈ K → dist w y < δ → r ≤ dist w X → r ≤ dist w Y → w ∉ Q := by
  set K' := K ∩ {y | r / 2 ≤ dist y X ∧ r / 2 ≤ dist y Y}
  have hK' : IsCompact K' := hK.inter_right
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hdisj : Disjoint K' Q := by
    rw [Set.disjoint_left]
    rintro y ⟨hyK, hyX, hyY⟩ hyQ
    rcases hKQ ⟨hyK, hyQ⟩ with rfl | rfl
    · rw [dist_self] at hyX; linarith
    · rw [dist_self] at hyY; linarith
  obtain ⟨δ', hδ', hδ'd⟩ := hdisj.exists_thickenings hK' hQ
  refine ⟨min δ' (r / 2), lt_min hδ' (half_pos hr), fun w y hy hwy hwX hwY hwQ => ?_⟩
  have hwy' : dist w y < r / 2 := hwy.trans_le (min_le_right _ _)
  have hyX : r / 2 ≤ dist y X := by
    have := dist_triangle w y X
    rw [dist_comm] at hwy'
    linarith [dist_comm w y]
  have hyY : r / 2 ≤ dist y Y := by
    have := dist_triangle w y Y
    linarith [dist_comm w y]
  refine Set.disjoint_left.1 hδ'd ?_ (self_subset_thickening hδ' Q hwQ)
  exact mem_thickening_iff.2 ⟨y, ⟨hy, hyX, hyY⟩, hwy.trans_le (min_le_left _ _)⟩

/-- **The U-turn near `X` misses `Q`.** If a point `w ∈ G(b_G)` near `X` has the U-turn form
`X + (s • g + c • B m)` with `s, c > 0` and `m` within `η` of `m₀`, and `(m₀, η, r)` come from the
steering lemma for `S = Q ∩ G(b_G)`, then `w ∉ Q`. -/
theorem not_mem_of_turn {k : ℕ} {Q GbG : Set E} {X g w : E} {B : (Fin k → ℝ) →ₗ[ℝ] E}
    {m₀ : Fin k → ℝ} {η r : ℝ}
    (hsteer : ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m m₀ < η →
      ‖s • g + c • B m‖ < r → X + (s • g + c • B m) ∉ Q ∩ GbG)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {m : Fin k → ℝ} (hm : dist m m₀ < η)
    (hw : w = X + (s • g + c • B m)) (hwr : dist w X < r) (hwG : w ∈ GbG) : w ∉ Q := by
  intro hwQ
  refine hsteer s hs c hc m hm ?_ (hw ▸ ⟨hwQ, hwG⟩)
  rw [hw, dist_eq_norm, add_sub_cancel_left] at hwr
  exact hwr

/-- **Clause 6, abstract assembly** (hypothesis (a)).

Data: the sheets `F`, `F'` on `b_F`, the box `box` with chart `Ψ` and box map `Qb`, the set
`GbG = G(b_G)`, the polyhedron `Q`, and the crossing set `cross ⊆ box`.
* `hout`, `hin`: `F' = F` off `Ψ(box)`, `F' ∘ Ψ = Qb` on the box.
* `hQX`, `hGX` (and at `Y`): hypothesis (a), and the affine `G`-sheet near `X` lies in `G(b_G)`.
* `hmeet` (from `meet_iff`): a box point on `G(b_G)` is on `F(b_F)` or is a crossing point.
* `hturnX` (steering, `not_mem_of_turn`): a crossing point within `rX` of `X` on `G(b_G)` is
  not in `Q`.
* `hthin` (`exists_thin`): a box point at distance `≥ rX` from `X` and `≥ rY` from `Y` is not
  in `Q`. -/
theorem clause6_of {p : ℕ} {Xb : Type*} {box cross : Set Xb} {Qb : Xb → E}
    {F F' : (Fin p → ℝ) → E} {bF : Set (Fin p → ℝ)} {Ψ : Xb → Fin p → ℝ} {GbG Q : Set E}
    {X Y : E} {LX LY : Submodule ℝ E} {rX rY : ℝ}
    (hout : ∀ u ∈ bF, u ∉ Ψ '' box → F' u = F u)
    (hin : ∀ x ∈ box, F' (Ψ x) = Qb x)
    (hFQ : F '' bF ∩ Q ⊆ {X, Y})
    (hQX : ∀ z ∈ Q, dist z X < rX → z - X ∈ LX)
    (hQY : ∀ z ∈ Q, dist z Y < rY → z - Y ∈ LY)
    (hGX : ∀ z, dist z X < rX → z - X ∈ LX → z ∈ GbG)
    (hGY : ∀ z, dist z Y < rY → z - Y ∈ LY → z ∈ GbG)
    (hmeet : ∀ x ∈ box, Qb x ∈ GbG → Qb x ∈ F '' bF ∨ x ∈ cross)
    (hturnX : ∀ x ∈ cross, dist (Qb x) X < rX → Qb x ∈ GbG → Qb x ∉ Q)
    (hturnY : ∀ x ∈ cross, dist (Qb x) Y < rY → Qb x ∈ GbG → Qb x ∉ Q)
    (hthin : ∀ x ∈ box, rX ≤ dist (Qb x) X → rY ≤ dist (Qb x) Y → Qb x ∉ Q) :
    F' '' bF ∩ Q ⊆ {X, Y} := by
  rintro w ⟨⟨u, hu, rfl⟩, hwQ⟩
  by_cases hbox : u ∈ Ψ '' box
  · obtain ⟨x, hx, rfl⟩ := hbox
    rw [hin x hx] at hwQ ⊢
    have hnear : ∀ (Z : E) (L : Submodule ℝ E) (rZ : ℝ),
        (∀ z ∈ Q, dist z Z < rZ → z - Z ∈ L) → (∀ z, dist z Z < rZ → z - Z ∈ L → z ∈ GbG) →
        (∀ x ∈ cross, dist (Qb x) Z < rZ → Qb x ∈ GbG → Qb x ∉ Q) →
        dist (Qb x) Z < rZ → Qb x ∈ ({X, Y} : Set E) := by
      intro Z L rZ hQZ hGZ hturnZ hd
      have hG : Qb x ∈ GbG := hGZ _ hd (hQZ _ hwQ hd)
      rcases hmeet x hx hG with hF | hc
      · exact hFQ ⟨hF, hwQ⟩
      · exact absurd hwQ (hturnZ x hc hd hG)
    by_cases hdX : dist (Qb x) X < rX
    · exact hnear X LX rX hQX hGX hturnX hdX
    by_cases hdY : dist (Qb x) Y < rY
    · exact hnear Y LY rY hQY hGY hturnY hdY
    exact absurd hwQ (hthin x hx (not_lt.1 hdX) (not_lt.1 hdY))
  · rw [hout u hu hbox] at hwQ ⊢
    exact hFQ ⟨⟨u, hu, rfl⟩, hwQ⟩

end C6

end AdmissiblePrescribable
