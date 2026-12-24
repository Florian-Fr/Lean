module

public import TopComb.EquivariantHomotopy.TorusRepInfinite.LiftingSpaces
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinCells
public import TopComb.GCW.Whitehead

/-!
# The lifting property of complexes and of joins with a circle

Let `T` be a compact abelian group. A `T`-complex has the lifting property of
`TopComb.EquivariantHomotopy.TorusRepInfinite.LiftingSpaces`
(`TopComb.TorusRep.hasLifting_of_complex`), and the join of a space with the lifting property and
the unit circle of a character onto the circle has it (`TopComb.TorusRep.HasLifting.join`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

universe u

variable {T : Type u} [CommGroup T] [TopologicalSpace T]

/-- An acyclic map has the disk lifting property on the fixed sets. -/
theorem IsAcyclicMap.hasDiskLifting {E Q : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [MulAction T E] [MulAction T Q] {q : C(E, Q)} (hq : ∀ (g : T) y, q (g • y) = g • q y)
    (h : IsAcyclicMap (T := T) q) {H : Subgroup T} (hH : IsClosed (H : Set T)) (n : ℕ) :
    HasDiskLifting (fixedSetMap q hq H) n := by
  classical
  intro a b hab
  obtain ⟨e₀, -, -⟩ := h.surjective H hH _ (b (CubeDisk.center n)).2
  let f : Triv (CubeDisk n) → E := fun x => if hx : x ∈ CubeDisk.boundary n then a ⟨x, hx⟩ else e₀
  have hf (x) (hx : x ∈ CubeDisk.boundary n) : f x = a ⟨x, hx⟩ := dite_eq_left hx
  obtain ⟨F, hF, hFf, hFv⟩ := h.lifts H hH n
    ⟨fun x => b x, continuous_subtype_val.comp b.continuous⟩ f
    (fun g hg x => ((b x).2 ⟨g, hg⟩).symm) (by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact (continuous_subtype_val.comp a.continuous).congr fun x => (hf x.1 x.2).symm)
    (fun g hg x hx => by
      rw [hf x hx]
      exact (hf x hx).trans ((a ⟨x, hx⟩).2 ⟨g, hg⟩).symm)
    fun x hx => (congrArg q (hf x hx)).trans (congrArg Subtype.val (hab ⟨x, hx⟩)).symm
  refine ⟨⟨fun x => ⟨F x, fun g => (hF g g.2 x).symm⟩, F.continuous.subtype_mk _⟩,
    fun x => Subtype.ext ((hFf x.1 x.2).trans (hf x.1 x.2)), b.comp ContinuousMap.snd,
    fun _ => rfl, fun x => Subtype.ext (hFv x).symm, fun _ _ => rfl⟩

/-- **Complexes have the lifting property.** -/
theorem hasLifting_of_complex [T2Space T] {X : Type u} [TopologicalSpace X] [MulAction T X]
    [ContinuousSMul T X] (K : GCWComplex T (univ : Set X)) : HasLifting T X := by
  intro E Q _ _ _ _ _ _ q hq v
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨⟨⟨fun x => (hX.false x).elim, continuous_iff_continuousAt.mpr fun x =>
      (hX.false x).elim⟩, fun _ x => (hX.false x).elim⟩, ⟨⟨fun p => (hX.false p.2).elim,
      continuous_iff_continuousAt.mpr fun p => (hX.false p.2).elim⟩,
      fun _ _ x => (hX.false x).elim, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩⟩
  obtain ⟨e₀, -, -⟩ := hq.surjective ⊥ (by
    rw [Subgroup.coe_bot]; exact isClosed_singleton) (v.1 x₀) (by
      rintro ⟨g, hg⟩
      obtain rfl : g = 1 := hg
      exact one_smul _ _)
  obtain ⟨H, L, hH, hHG, hHh, hL, hLG, -, -, hfL⟩ := K.exists_extend_lift q.1 q.2
    (S := fun _ ↦ univ) (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ mem_univ _) (fun n j ↦ by
      rw [fixedRestrict_univ]
      exact (hq.hasDiskLifting q.2 ((K.cells n).isClosed_isotropy j) n).homeomorph_comp _ _)
    (fun p => v.1 p.2) (v.1.continuous.comp continuous_snd).continuousOn
    (fun g _ x _ => v.2 g x) (fun _ => e₀) (continuousOn_const) (fun _ _ h => h.elim)
    (fun _ _ ↦ mem_univ _) (fun _ h => h.elim)
  refine ⟨⟨⟨L, continuousOn_univ.mp hL⟩, fun g x => hLG g x trivial⟩,
    ⟨H, continuousOn_univ.mp (by simpa using hH)⟩, fun g t x => hHG g t x trivial,
    fun x => hHh (0, x) (.inl ⟨rfl, trivial⟩), fun x => (hfL x trivial).symm⟩

section Join

variable {χ : Fin 1 → T →ₜ* Circle} {E Q : Type u} [TopologicalSpace E] [TopologicalSpace Q]
  [MulAction T E] [MulAction T Q] [ContinuousSMul T E] [CompactSpace T]

omit [CompactSpace T] in
/-- The unit circle of a character onto the circle is one orbit. -/
theorem exists_smul_circle_eq (hχ : Function.Surjective (χ 0)) (z z' : PolySphere χ) :
    ∃ g : T, g • z = z' := by
  have hext (z z' : PolySphere χ) (h : (z.1 0 : Disc) = z'.1 0) : z = z' :=
    Subtype.ext (funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact h)
  have key (z : PolySphere χ) : ∃ c : Circle, (z.1 0 : Disc) = rot c (ray 1) := by
    obtain ⟨c, r, hz⟩ := exists_polar (z.1 0)
    obtain ⟨i, hi⟩ := z.2
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change ‖(show Disc from z.1 0).1‖ = 1 at hi
    rw [hz, norm_rot] at hi
    exact ⟨c, by rw [hz, norm_ray_eq_one_iff.mp hi]⟩
  obtain ⟨c, hc⟩ := key z
  obtain ⟨c', hc'⟩ := key z'
  obtain ⟨g, hg⟩ := hχ (c' * c⁻¹)
  refine ⟨g, hext _ _ ?_⟩
  change rot (χ 0 g) (z.1 0) = z'.1 0
  rw [hc, hc', hg, ← rot_mul, inv_mul_cancel_right]

omit [CompactSpace T] in
/-- The isotropy group of a point of the unit circle of a character is its kernel. -/
theorem smul_eq_iff_mem_ker (g : T) (z : PolySphere χ) : g • z = z ↔ χ 0 g = 1 := by
  constructor
  · intro h
    obtain ⟨c, r, hz⟩ := exists_polar (z.1 0)
    have hr : r ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := z.2
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change ‖(show Disc from z.1 0).1‖ = 1 at hi
      rw [hz, norm_rot, norm_ray] at hi
      exact zero_ne_one hi
    have h1 : rot (χ 0 g) (z.1 0) = z.1 0 := congrArg (fun z : PolySphere χ => (z.1 0 : Disc)) h
    rw [hz, ← rot_mul] at h1
    exact mul_eq_right.mp ((rot_ray_inj h1).2 hr)
  · intro h
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change rot (χ 0 g) (z.1 0) = z.1 0
    rw [h]
    exact rot_one _

/-- A point fixed by the kernel of a character onto the circle gives a `T`-map of the unit
circle. -/
theorem exists_circle_map (hχ : Function.Surjective (χ 0)) (z₀ : PolySphere χ) {Y : Type*}
    [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y] (y : Y)
    (hy : ∀ g, χ 0 g = 1 → g • y = y) : ∃ s : GMap T (PolySphere χ) Y, s.1 z₀ = y := by
  obtain ⟨s, hs, hs'⟩ := exists_spread (G := T) (C := Unit) (Z := PolySphere χ)
    (ContinuousMap.const _ z₀) (fun z => (exists_smul_circle_eq hχ z₀ z).imp fun g hg => ⟨(), hg⟩)
    (ContinuousMap.const _ y) (by
      intro g g' _ _ h
      change g • z₀ = g' • z₀ at h
      have h3 := hy (g'⁻¹ * g) ((smul_eq_iff_mem_ker _ z₀).mp (by
        rw [mul_smul, h, inv_smul_smul]))
      change g • y = g' • y
      rwa [mul_smul, inv_smul_eq_iff] at h3)
  exact ⟨⟨s, hs⟩, hs' ()⟩

/-- Maps from the unit circle of a character onto the circle lift. -/
theorem exists_lift_sphere (hχ : Function.Surjective (χ 0)) (q : GMap T E Q)
    (h : IsAcyclicMap (T := T) q.1) (v : GMap T (PolySphere χ) Q) :
    ∃ s : GMap T (PolySphere χ) E, q.comp s = v := by
  let z₀ : PolySphere χ := ⟨fun _ => ray 1, 0, norm_ray 1⟩
  obtain ⟨x, hx, hqx⟩ := h.surjective (χ 0).toMonoidHom.ker
    (isClosed_singleton.preimage (χ 0).continuous) (v.1 z₀) (by
      rintro ⟨g, hg⟩
      change g • v.1 z₀ = v.1 z₀
      rw [← v.2, (smul_eq_iff_mem_ker g z₀).mpr hg])
  obtain ⟨s, hs⟩ := exists_circle_map hχ z₀ x fun g hg => hx ⟨g, hg⟩
  refine ⟨s, Subtype.ext (ContinuousMap.ext fun z => ?_)⟩
  obtain ⟨g, rfl⟩ := exists_smul_circle_eq hχ z₀ z
  change q.1 (s.1 (g • z₀)) = v.1 (g • z₀)
  rw [s.2, q.2, v.2, hs, hqx]

variable {W : Type u} [TopologicalSpace W]

omit [CompactSpace T] in
/-- The coordinate in the polydisc of the image of a point. -/
theorem ball_joinMap (p : Poly χ × W) : ball (joinMap χ W p) = p.1 := by
  by_cases h : (joinMap χ W p).wt < 1
  · rw [ball_of_lt _ h]
    change scale (σ (σ (mag p.1))) (dir p.1 (PairJoin.symm_lt_one h)).1 = p.1
    rw [unitInterval.symm_symm, scale_dir]
  · rw [ball_of_not_lt _ h]
    have h1 : ¬ 0 < mag p.1 := fun h' => h (by
      change σ (mag p.1) < 1
      rw [← unitInterval.symm_zero]
      exact unitInterval.symm_lt_symm.mpr h')
    have h2 : mag p.1 = 0 := le_antisymm (not_lt.mp h1) unitInterval.nonneg'
    have h3 : vec p.1 = 0 := norm_eq_zero.mp (congrArg Subtype.val h2)
    exact (vec_injective h3).symm

/-- The circle at the end of the join. -/
def circleIncl (χ : Fin 1 → T →ₜ* Circle) (W : Type u) [TopologicalSpace W] [MulAction T W] :
    GMap T (PolySphere χ) (PairJoin W (PolySphere χ)) :=
  ⟨⟨fun w => ⟨0, fun h => (lt_irrefl _ h).elim, fun _ => w⟩,
    PairJoin.continuous_of continuous_const
      (continuous_iff_continuousAt.mpr fun p => (lt_irrefl _ p.2).elim) continuous_subtype_val⟩,
    fun _ _ => PairJoin.ext rfl (fun h => (lt_irrefl _ h).elim) fun _ _ => rfl⟩

omit [CompactSpace T] in
/-- On the unit circle, the map `P × W → W * S` is the inclusion of the circle. -/
theorem joinMap_circle [MulAction T W] (w : PolySphere χ) (x : W) :
    joinMap χ W (w.1, x) = (circleIncl χ W).1 w := by
  have h0 : σ (mag w.1) = 0 := by rw [mag_sphere, unitInterval.symm_one]
  refine PairJoin.ext h0 (fun _ h => (lt_irrefl _ h).elim) fun h _ => ?_
  have h1 := scale_dir w.1 (PairJoin.symm_lt_one h)
  have h2 : ∀ r : I, r = 1 → ∀ z : Poly χ, scale r z = z := by
    rintro _ rfl z
    exact scale_one z
  exact Subtype.ext ((h2 _ (mag_sphere w) _).symm.trans h1)

/-- **The lifting property of a join.** The join of a space with the lifting property and the unit
circle of a character onto the circle has the lifting property. -/
theorem HasLifting.join [ContinuousInv T] [MulAction T W] (hW : HasLifting T W)
    (hχ : Function.Surjective (χ 0)) : HasLifting T (PairJoin W (PolySphere χ)) := by
  classical
  intro E Q _ _ _ _ _ _ q hq v
  obtain ⟨s, hs⟩ := exists_lift_sphere hχ q hq (v.comp (circleIncl χ W))
  have hs' (w : PolySphere χ) : q.1 (s.1 w) = v.1 ((circleIncl χ W).1 w) :=
    congrArg (fun f => f.1 w) hs
  let v' : GMap T W (DiscMaps (q.comp s)) :=
    ⟨⟨fun x => ⟨⟨fun z => v.1 (joinMap χ W (z, x)), by fun_prop⟩, fun w => by
      change v.1 (joinMap χ W (w.1, x)) = q.1 (s.1 w)
      rw [hs', joinMap_circle]⟩, Continuous.subtype_mk
        (ContinuousMap.continuous_of_continuous_uncurry _ (by
          change Continuous fun p : W × Poly χ => v.1 (joinMap χ W (p.2, p.1))
          fun_prop)) _⟩, fun g x => Subtype.ext (ContinuousMap.ext fun z => by
        change v.1 (joinMap χ W (z, g • x)) = g • v.1 (joinMap χ W (g⁻¹ • z, x))
        rw [← v.2, ← joinMap_smul]
        exact congrArg (fun z => v.1 (joinMap χ W (z, g • x))) (smul_inv_smul g z).symm)⟩
  obtain ⟨F, K, hKG, hK₀, hK₁⟩ := hW _ _ (DiscMaps.post q s) (DiscMaps.isAcyclic_post q hq s) v'
  let H₁ : C(I × (Poly χ × W), E) := ⟨fun p => (F.1 p.2.2).1 p.2.1,
    (continuous_subtype_val.comp (F.1.continuous.comp (continuous_snd.comp continuous_snd))).eval
      (continuous_fst.comp continuous_snd)⟩
  let H₂ : C(I × (Poly χ × W), Q) := ⟨fun p => (K (p.1, p.2.2)).1 p.2.1,
    (continuous_subtype_val.comp (K.continuous.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd)))).eval (continuous_fst.comp continuous_snd)⟩
  have conj {Y : Type u} [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]
      (s : GMap T (PolySphere χ) Y) (g : T) (φ : DiscMaps s) (z : Poly χ) :
      (g • φ).1 (g • z) = g • φ.1 z := by
    rw [DiscMaps.smul_apply, inv_smul_smul]
  obtain ⟨Φ, hΦG, -, hΦ⟩ := exists_join_family H₁ (s.1.comp ContinuousMap.snd)
    (fun _ w x => (F.1 x).2 w) (fun g _ p => by
      change (F.1 (g • p.2)).1 (g • p.1) = g • (F.1 p.2).1 p.1
      rw [F.2, conj]) fun g _ w => s.2 g w
  obtain ⟨Ψ, hΨG, -, hΨ⟩ := exists_join_family H₂ ((q.comp s).1.comp ContinuousMap.snd)
    (fun t w x => (K (t, x)).2 w) (fun g t p => by
      change (K (t, g • p.2)).1 (g • p.1) = g • (K (t, p.2)).1 p.1
      rw [hKG, conj]) fun g _ w => (q.comp s).2 g w
  -- the lift as a function on the join
  let F' : PairJoin W (PolySphere χ) → E := fun p =>
    if h : 0 < p.wt then (F.1 (p.fst h)).1 (ball p) else
      s.1 (p.snd (lt_of_le_of_lt (not_lt.mp h) zero_lt_one))
  have hF' (p : Poly χ × W) : (F.1 p.2).1 p.1 = F' (joinMap χ W p) := by
    by_cases h : 0 < (joinMap χ W p).wt
    · refine Eq.trans ?_ (dite_eq_left h).symm
      rw [ball_joinMap]
      rfl
    · refine Eq.trans ?_ (dite_eq_right h).symm
      have h1 : mag p.1 = 1 := by
        have h2 : σ (mag p.1) = 0 := le_antisymm (not_lt.mp h) unitInterval.nonneg'
        rw [← unitInterval.symm_symm (mag p.1), h2, unitInterval.symm_zero]
      have h3 : joinMap χ W p = (circleIncl χ W).1 ⟨p.1, mag_eq_one_iff.mp h1⟩ :=
        joinMap_circle ⟨p.1, mag_eq_one_iff.mp h1⟩ p.2
      refine ((F.1 p.2).2 ⟨p.1, mag_eq_one_iff.mp h1⟩).trans (congrArg s.1 ?_)
      exact (PairJoin.snd_congr h3 (lt_of_le_of_lt (not_lt.mp h) zero_lt_one) zero_lt_one).symm
  have hF'' (w : PolySphere χ) : s.1 w = F' ((circleIncl χ W).1 w) :=
    (dite_eq_right (lt_irrefl (0 : I)) : F' ((circleIncl χ W).1 w) = s.1 w).symm
  have h₁ (t : I) (p) : Φ (t, p) = F' (clampOne p) := hΦ t F' hF' hF'' p
  have h₂ (p) : Ψ (1, p) = q.1 (F' (clampOne p)) := hΨ 1 (fun p => q.1 (F' p)) (fun p => by
    change (K (1, p.2)).1 p.1 = q.1 (F' (joinMap χ W p))
    rw [hK₁, ← hF']
    rfl) (fun w => congrArg q.1 (hF'' w)) p
  have h₃ (p) : Ψ (0, p) = v.1 (clampOne p) := hΨ 0 v.1 (fun p => by
    change (K (0, p.2)).1 p.1 = _
    rw [hK₀]
    rfl) hs' p
  refine ⟨⟨Φ.comp ⟨fun p => (0, p), by fun_prop⟩, fun g p => hΦG g 0 p⟩, ?_⟩
  refine ((clamp_isGHomotopic W (PolySphere χ)).comp_left v).trans ⟨Ψ, hΨG, h₃, fun p => ?_⟩
  exact (h₂ p).trans (congrArg q.1 (h₁ 0 p).symm)

end Join

end TopComb.TorusRep
