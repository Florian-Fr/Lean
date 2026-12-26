module

public import TopComb.Connectivity.SpaceJoin
public import TopComb.Dimension.Sphere
public import TopComb.FixedPointTheorems.CyclicActions

/-!
# Balls with a common boundary

`TopComb.BorsukUlamForms.GluedBalls ι E` is the space that is obtained from copies of the closed
unit ball of a normed space `E`, one for each element of `ι`, by the identification of their
boundaries. For `ι = ℤ/p` and `E = ℝᴺ` with `N = n(p - 1)` this is the space `X_{n,p}` of
I. Bárány, S. B. Shlosman and A. Szűcs. A map `ν` of the unit sphere to itself extends to
`GluedBalls (ℤ/p) E`: the point with the direction `y` and the norm `r` in the ball with the number
`q` goes to the point with the direction `ν(y)` and the norm `r` in the ball with the number
`q + 1`.

* `GluedBalls.joinHomeomorph`: the space is the join of `ι` and the unit sphere of `E`.
* `GluedBalls.isConnBelow`: for `N = dim E` it is `(N - 1)`-connected.
* `GluedBalls.shift`: the extension of `ν`; it is continuous (`continuous_shift`), it satisfies
  `(shift ν)^p = id` if `ν^p = id` (`shift_iterate_eq_id`), and its fixed points are those of `ν`
  (`shift_ne_self`).
* `GluedBalls.exists_forall_iterate_shift_eq`: **the theorem of Bárány, Shlosman and Szűcs**: for a
  prime number `p` every map from the space with `N = n(p - 1)` to `ℝⁿ` is constant on some orbit
  of `shift ν`.
* `exists_sphere_map_of_prime`: maps `ν` of the sphere of dimension `n(p - 1) - 1` without fixed
  points and with `ν^p = id` exist.
* `GluedBalls.sphereHomeomorph`: two balls of dimension `n` with a common boundary form a sphere of
  dimension `n`, and for `ν(y) = -y` the map `shift ν` is the antipodal map.

## References

* I. Bárány, S. B. Shlosman, A. Szűcs, *On a topological generalization of a theorem of Tverberg*,
  J. London Math. Soc. (2) 23 (1981), 158–164.
* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Theorem 13.8.
-/

@[expose] public section

noncomputable section

open Metric Module Set Function TopologicalSpace unitInterval

namespace TopComb.BorsukUlamForms

section Space

variable (ι : Type*) (E : Type*) [NormedAddCommGroup E]

/-- Points of the boundary spheres of two balls are identified if they are equal. -/
def gluedBallsSetoid : Setoid (ι × closedBall (0 : E) 1) where
  r a b := a.2 = b.2 ∧ (a.1 = b.1 ∨ ‖(a.2 : E)‖ = 1)
  iseqv := by
    refine ⟨fun a => ⟨rfl, Or.inl rfl⟩, fun {a b} h => ⟨h.1.symm, ?_⟩, fun {a b c} h h' => ?_⟩
    · exact h.2.imp Eq.symm fun h' => h.1 ▸ h'
    · refine ⟨h.1.trans h'.1, ?_⟩
      rcases h.2 with h1 | h1
      · rcases h'.2 with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h.1 ▸ h2)
      · exact Or.inr h1

/-- **Balls with a common boundary**: copies of the closed unit ball of `E`, one for each element
of `ι`, with identified boundaries. -/
def GluedBalls : Type _ := Quotient (gluedBallsSetoid ι E)

end Space

namespace GluedBalls

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E]

/-- The point `x` of the ball with the number `q`. -/
def mk (q : ι) (x : closedBall (0 : E) 1) : GluedBalls ι E := Quotient.mk _ (q, x)

theorem mk_eq_mk {q q' : ι} {x x' : closedBall (0 : E) 1} :
    mk q x = mk q' x' ↔ x = x' ∧ (q = q' ∨ ‖(x : E)‖ = 1) := Quotient.eq (r := gluedBallsSetoid ι E)

theorem exists_mk (z : GluedBalls ι E) : ∃ q x, mk q x = z :=
  let ⟨a, ha⟩ := Quotient.exists_rep z
  ⟨a.1, a.2, ha⟩

variable [TopologicalSpace ι]

instance : TopologicalSpace (GluedBalls ι E) :=
  inferInstanceAs (TopologicalSpace (Quotient (gluedBallsSetoid ι E)))

theorem continuous_mk : Continuous fun a : ι × closedBall (0 : E) 1 => mk a.1 a.2 :=
  continuous_quotient_mk'

theorem isQuotientMap_mk :
    Topology.IsQuotientMap fun a : ι × closedBall (0 : E) 1 => mk a.1 a.2 :=
  isQuotientMap_quotient_mk'

/-- The spaces are Hausdorff for a discrete set of balls: the point `x` of the ball with the
number `q` is determined by `x` and `(1 - ‖x‖) e_q`. -/
instance [DiscreteTopology ι] : T2Space (GluedBalls ι E) := by
  classical
  let f : GluedBalls ι E → E × (ι → ℝ) := Quotient.lift
    (fun a : ι × closedBall (0 : E) 1 => ((a.2 : E), Pi.single a.1 (1 - ‖(a.2 : E)‖))) (by
      rintro ⟨q, x⟩ ⟨q', x'⟩ ⟨h, h'⟩
      obtain rfl : x = x' := h
      rcases h' with h' | h'
      · obtain rfl : q = q' := h'
        rfl
      · replace h' : ‖(x : E)‖ = 1 := h'
        simp [h'])
  have hf : Continuous f := by
    refine Continuous.quotient_lift ?_ _
    refine (continuous_subtype_val.comp continuous_snd).prodMk ?_
    refine continuous_prod_of_discrete_left.2 fun q => ?_
    exact (continuous_single q).comp (continuous_const.sub continuous_subtype_val.norm)
  refine .of_injective_continuous (f := f) (fun z z' h => ?_) hf
  obtain ⟨q, x, rfl⟩ := exists_mk z
  obtain ⟨q', x', rfl⟩ := exists_mk z'
  have h1 : (x : E) = x' := congrArg Prod.fst h
  have h2 : (Pi.single q (1 - ‖(x : E)‖) : ι → ℝ) = Pi.single q' (1 - ‖(x' : E)‖) :=
    congrArg Prod.snd h
  refine mk_eq_mk.2 ⟨Subtype.ext h1, or_iff_not_imp_left.2 fun hq => ?_⟩
  have h3 := congrFun h2 q
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hq] at h3
  linarith

/-! ### The join with the sphere -/

variable [NormedSpace ℝ E]

/-- The point `t y` of the ball, for a point `y` of the sphere and `0 ≤ t ≤ 1`. -/
def scale (t : I) (y : sphere (0 : E) 1) : closedBall (0 : E) 1 :=
  ⟨(t : ℝ) • (y : E), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one,
      Real.norm_of_nonneg t.2.1]
    exact t.2.2⟩

@[simp] theorem coe_scale (t : I) (y : sphere (0 : E) 1) : (scale t y : E) = (t : ℝ) • (y : E) :=
  rfl

theorem norm_scale (t : I) (y : sphere (0 : E) 1) : ‖(scale t y : E)‖ = t := by
  rw [coe_scale, norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, Real.norm_of_nonneg t.2.1]

/-- Every point of the ball is `t y` with `t = ‖x‖`, if the sphere is not empty. -/
theorem exists_scale [Nontrivial E] (x : closedBall (0 : E) 1) : ∃ t y, scale t y = x := by
  have hx := mem_closedBall_zero_iff.1 x.2
  by_cases h : (x : E) = 0
  · obtain ⟨y⟩ : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    exact ⟨0, y, Subtype.ext (by simp [h])⟩
  · refine ⟨⟨‖(x : E)‖, norm_nonneg _, hx⟩, ⟨‖(x : E)‖⁻¹ • (x : E), ?_⟩, Subtype.ext ?_⟩
    · simp [norm_smul, h]
    · simp [smul_smul, h]

omit [TopologicalSpace ι] in
theorem mk_scale_eq_mk_scale {q q' : ι} {t t' : I} {y y' : sphere (0 : E) 1} :
    mk q (scale t y) = mk q' (scale t' y') ↔
      t = t' ∧ ((t : ℝ) = 0 ∨ y = y') ∧ (q = q' ∨ (t : ℝ) = 1) := by
  rw [mk_eq_mk, norm_scale]
  constructor
  · rintro ⟨h, hq⟩
    have ht : t = t' := Subtype.ext (by rw [← norm_scale t y, ← norm_scale t' y', h])
    subst ht
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => ?_, hq⟩
    exact Subtype.ext (smul_right_injective E h0 (congrArg Subtype.val h))
  · rintro ⟨rfl, h, hq⟩
    refine ⟨Subtype.ext ?_, hq⟩
    rcases h with h | rfl
    · simp [h]
    · rfl

/-- The map from the join to the space of balls: the point `(q, y, t)` goes to the point
`(1 - t) y` of the ball with the number `q`. -/
def ofJoin : QuotientJoin ι (sphere (0 : E) 1) → GluedBalls ι E :=
  Quotient.lift (fun p : ι × sphere (0 : E) 1 × I => mk p.1 (scale (σ p.2.2) p.2.1)) (by
    rintro ⟨q, y, t⟩ ⟨q', y', t'⟩ (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [h]
    · change t = 0 at h1
      change t' = 0 at h2
      change y = y' at h3
      exact mk_scale_eq_mk_scale.2 (by simp [h1, h2, h3])
    · change t = 1 at h1
      change t' = 1 at h2
      change q = q' at h3
      exact mk_scale_eq_mk_scale.2 (by simp [h1, h2, h3]))

@[simp] theorem ofJoin_mk (q : ι) (y : sphere (0 : E) 1) (t : I) :
    ofJoin (QuotientJoin.mk (q, y, t)) = mk q (scale (σ t) y) := rfl

theorem continuous_ofJoin : Continuous (ofJoin (ι := ι) (E := E)) := by
  refine Continuous.quotient_lift (continuous_mk.comp (continuous_fst.prodMk ?_)) _
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp (continuous_symm.comp continuous_snd.snd)).smul
    (continuous_subtype_val.comp continuous_snd.fst)

theorem bijective_ofJoin [Nontrivial E] : Bijective (ofJoin (ι := ι) (E := E)) := by
  refine ⟨fun z z' h => ?_, fun z => ?_⟩
  · obtain ⟨⟨q, y, t⟩, rfl⟩ := QuotientJoin.exists_mk z
    obtain ⟨⟨q', y', t'⟩, rfl⟩ := QuotientJoin.exists_mk z'
    obtain ⟨h1, h2, h3⟩ := mk_scale_eq_mk_scale.1 h
    obtain rfl : t = t' := symm_bijective.injective h1
    refine Quotient.sound (?_ : _ ∨ _)
    rw [coe_symm_eq, sub_eq_zero] at h2
    rw [coe_symm_eq, sub_eq_self] at h3
    rcases h2 with h2 | rfl
    · have h2 : t = 1 := Subtype.ext h2.symm
      rcases h3 with rfl | h3
      · exact Or.inr (Or.inr ⟨h2, h2, rfl⟩)
      · exact absurd (h3.symm.trans (congrArg Subtype.val h2)) zero_ne_one
    · rcases h3 with rfl | h3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨Subtype.ext h3, Subtype.ext h3, rfl⟩)
  · obtain ⟨q, x, rfl⟩ := exists_mk z
    obtain ⟨t, y, rfl⟩ := exists_scale x
    exact ⟨QuotientJoin.mk (q, y, σ t), by rw [ofJoin_mk, symm_symm]⟩

variable (ι E) in
/-- **Balls with a common boundary form a join**: the ball with the number `q` is the cone with the
apex `q` over the sphere. The point `(q, y, t)` of the join goes to the point `(1 - t) y` of the
ball with the number `q`. -/
def joinHomeomorph [Finite ι] [DiscreteTopology ι] [Nontrivial E] [FiniteDimensional ℝ E] :
    QuotientJoin ι (sphere (0 : E) 1) ≃ₜ GluedBalls ι E :=
  have : ProperSpace E := FiniteDimensional.proper_real E
  continuous_ofJoin.homeoOfEquivCompactToT2 (f := .ofBijective ofJoin bijective_ofJoin)

@[simp] theorem joinHomeomorph_mk [Finite ι] [DiscreteTopology ι] [Nontrivial E]
    [FiniteDimensional ℝ E] (q : ι) (y : sphere (0 : E) 1) (t : I) :
    joinHomeomorph ι E (QuotientJoin.mk (q, y, t)) = mk q (scale (σ t) y) := rfl

/-- **Connectivity**: finitely many balls of dimension `N` with a common boundary form an
`(N - 1)`-connected space. -/
theorem isConnBelow {ι E : Type} [TopologicalSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] [DiscreteTopology ι] [Nonempty ι] [FiniteDimensional ℝ E] :
    IsConnBelow (finrank ℝ E) (GluedBalls ι E) := by
  rcases subsingleton_or_nontrivial E with h | h
  · rw [finrank_zero_of_subsingleton]
    obtain ⟨q⟩ := ‹Nonempty ι›
    exact (isConnBelow_zero _).2 ⟨mk q ⟨0, by simp⟩⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := ℝ) (M := E)).ne'
    rw [hm]
    have h1 := isConnBelow_quotientJoin ((isConnBelow_zero ι).2 ‹_›)
      (isConnBelow_sphere_of_finrank (V := E) (n := m) (by omega))
    rw [zero_add] at h1
    exact (IsConnBelow.homeomorph_iff (joinHomeomorph ι E) _).1 h1

/-! ### Extension of maps of the sphere -/

section Cone

variable (ν : sphere (0 : E) 1 → sphere (0 : E) 1)

open Classical in
/-- The extension of a map `ν` of the unit sphere to the unit ball by `t y ↦ t ν(y)`. -/
def coneMap (x : closedBall (0 : E) 1) : closedBall (0 : E) 1 :=
  if h : (x : E) = 0 then x else
    scale ⟨‖(x : E)‖, norm_nonneg _, mem_closedBall_zero_iff.1 x.2⟩
      (ν ⟨‖(x : E)‖⁻¹ • (x : E), by simp [norm_smul, h]⟩)

@[simp] theorem coneMap_scale (t : I) (y : sphere (0 : E) 1) :
    coneMap ν (scale t y) = scale t (ν y) := by
  by_cases ht : (t : ℝ) = 0
  · rw [coneMap, dite_eq_left (by simp [ht])]
    exact Subtype.ext (by simp [ht])
  · have h1 : ((scale t y : closedBall (0 : E) 1) : E) ≠ 0 := fun h => ht (by
      rw [← norm_scale t y, h, norm_zero])
    rw [coneMap, dite_eq_right h1]
    congr 1
    · exact Subtype.ext (norm_scale t y)
    · refine congrArg ν (Subtype.ext ?_)
      change ‖(scale t y : E)‖⁻¹ • (scale t y : E) = y
      rw [norm_scale, coe_scale, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem norm_coneMap (x : closedBall (0 : E) 1) : ‖(coneMap ν x : E)‖ = ‖(x : E)‖ := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact congrArg _ (Subsingleton.elim _ _)
  · obtain ⟨t, y, rfl⟩ := exists_scale x
    rw [coneMap_scale, norm_scale, norm_scale]

theorem coneMap_iterate (k : ℕ) (x : closedBall (0 : E) 1) :
    (coneMap ν)^[k] x = coneMap (ν^[k]) x := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact Subsingleton.elim _ _
  · obtain ⟨t, y, rfl⟩ := exists_scale x
    rw [coneMap_scale]
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, coneMap_scale, iterate_succ_apply']

theorem coneMap_id (x : closedBall (0 : E) 1) : coneMap id x = x := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact Subsingleton.elim _ _
  · obtain ⟨t, y, rfl⟩ := exists_scale x
    rw [coneMap_scale, id]

variable {ν}

theorem continuous_coneMap [FiniteDimensional ℝ E] (hν : Continuous ν) :
    Continuous (coneMap ν) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  rcases subsingleton_or_nontrivial E with h | h
  · exact continuous_of_const fun _ _ => Subsingleton.elim _ _
  have hs (g : sphere (0 : E) 1 → sphere (0 : E) 1) (hg : Continuous g) :
      Continuous fun a : I × sphere (0 : E) 1 => scale a.1 (g a.2) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (hg.comp continuous_snd))) _
  have hq : Topology.IsQuotientMap fun a : I × sphere (0 : E) 1 => scale a.1 a.2 :=
    (hs id continuous_id).isClosedMap.isQuotientMap (hs id continuous_id) fun x =>
      let ⟨t, y, h⟩ := exists_scale x
      ⟨(t, y), h⟩
  refine hq.continuous_iff.2 ?_
  simpa only [comp_def, coneMap_scale] using hs ν hν

end Cone

/-! ### The cyclic shift -/

section Shift

variable {p : ℕ} (ν : sphere (0 : E) 1 → sphere (0 : E) 1)

/-- **The extension of a map `ν` of the sphere to balls with a common boundary**: the point `t y` of
the ball with the number `q` goes to the point `t ν(y)` of the ball with the number `q + 1`. -/
def shift : GluedBalls (ZMod p) E → GluedBalls (ZMod p) E :=
  Quotient.lift (fun a : ZMod p × closedBall (0 : E) 1 => mk (a.1 + 1) (coneMap ν a.2)) (by
    rintro ⟨q, x⟩ ⟨q', x'⟩ ⟨h, h'⟩
    obtain rfl : x = x' := h
    refine mk_eq_mk.2 ⟨rfl, h'.imp (congrArg (· + 1)) fun h' => ?_⟩
    rwa [norm_coneMap])

@[simp] theorem shift_mk (q : ZMod p) (x : closedBall (0 : E) 1) :
    shift ν (mk q x) = mk (q + 1) (coneMap ν x) := rfl

theorem shift_mk_scale (q : ZMod p) (t : I) (y : sphere (0 : E) 1) :
    shift ν (mk q (scale t y)) = mk (q + 1) (scale t (ν y)) := by
  rw [shift_mk, coneMap_scale]

theorem shift_iterate_mk (k : ℕ) (q : ZMod p) (x : closedBall (0 : E) 1) :
    (shift ν)^[k] (mk q x) = mk (q + k) (coneMap (ν^[k]) x) := by
  rw [← coneMap_iterate]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, shift_mk, iterate_succ_apply']
    push_cast
    rw [add_assoc]

variable {ν}

theorem continuous_shift [FiniteDimensional ℝ E] (hν : Continuous ν) :
    Continuous (shift (p := p) ν) :=
  Continuous.quotient_lift (continuous_mk.comp
    ((continuous_fst.add continuous_const).prodMk
      ((continuous_coneMap hν).comp continuous_snd))) _

/-- If `ν^p = id`, then the extension has the same property. -/
theorem shift_iterate_eq_id (h : ν^[p] = id) : (shift (p := p) ν)^[p] = id := by
  funext z
  obtain ⟨q, x, rfl⟩ := exists_mk z
  rw [shift_iterate_mk, h, coneMap_id, ZMod.natCast_self, add_zero, id]

/-- If `ν` has no fixed points, then the extension has no fixed points. -/
theorem shift_ne_self (hp : p ≠ 1) (h : ∀ y, ν y ≠ y) (z : GluedBalls (ZMod p) E) :
    shift ν z ≠ z := by
  obtain ⟨q, x, rfl⟩ := exists_mk z
  intro hz
  obtain ⟨h1, h2⟩ := mk_eq_mk.1 hz
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 hp
  replace h2 := h2.resolve_left (by simp)
  rw [norm_coneMap] at h2
  have h3 : scale 1 ⟨(x : E), mem_sphere_zero_iff_norm.2 h2⟩ = x := Subtype.ext (by simp)
  rw [← h3, coneMap_scale] at h1
  exact h _ (Subtype.ext (by simpa using congrArg Subtype.val h1))

end Shift

/-- **The theorem of I. Bárány, S. B. Shlosman and A. Szűcs** (Björner, *Topological methods*,
Theorem 13.8). Let `p` be a prime number, `N = n(p - 1)`, and let `ν` be a map of the sphere
`Sᴺ⁻¹` to itself with `ν^p = id`. Every map from the space of `p` balls of dimension `N` with a
common boundary to `ℝⁿ` is constant on some orbit of the extension of `ν`. -/
theorem exists_forall_iterate_shift_eq {p n : ℕ} [Fact p.Prime]
    {ν : sphere (0 : EuclideanSpace ℝ (Fin (n * (p - 1)))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n * (p - 1)))) 1} (hν : Continuous ν) (hp : ν^[p] = id)
    (f : C(GluedBalls (ZMod p) (EuclideanSpace ℝ (Fin (n * (p - 1)))), EuclideanSpace ℝ (Fin n))) :
    ∃ x, ∀ i, f ((shift ν)^[i] x) = f x := by
  refine exists_forall_iterate_eq_of_isConnBelow ?_ (continuous_shift hν) (shift_iterate_eq_id hp) f
  simpa using isConnBelow (ι := ZMod p) (E := EuclideanSpace ℝ (Fin (n * (p - 1))))

end GluedBalls

/-- **Free actions of `ℤ/p` on spheres**: for a prime number `p` there is a map `ν` of the sphere of
dimension `n(p - 1) - 1` to itself with `ν^p = id` and without fixed points. -/
theorem exists_sphere_map_of_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ ν : sphere (0 : EuclideanSpace ℝ (Fin (n * (p - 1)))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n * (p - 1)))) 1,
      Continuous ν ∧ ν^[p] = id ∧ ∀ y, ν y ≠ y := by
  rcases hp.eq_two_or_odd' with rfl | ⟨m, rfl⟩
  · refine ⟨fun y => -y, continuous_neg, ?_, fun y hy => ?_⟩
    · funext y
      simp
    · have h1 := mem_sphere_zero_iff_norm.1 y.2
      have h2 : -(y : EuclideanSpace ℝ (Fin (n * (2 - 1)))) = y := congrArg Subtype.val hy
      have h3 : (2 : ℝ) • (y : EuclideanSpace ℝ (Fin (n * (2 - 1)))) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h2]
        exact neg_add_cancel _
      rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero, norm_zero] at h1
      exact zero_ne_one h1
  · set p := 2 * m + 1 with hpm
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
    have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
    let F := EuclideanSpace ℂ (Fin (n * m))
    let g : sphere (0 : F) 1 → sphere (0 : F) 1 := fun z =>
      ⟨ζ • (z : F), by simp [norm_smul, hζ1]⟩
    have hg : Continuous g :=
      Continuous.subtype_mk (continuous_subtype_val.const_smul ζ) _
    have hgk (k : ℕ) (z : sphere (0 : F) 1) : (g^[k] z : F) = ζ ^ k • (z : F) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply']
        change ζ • (g^[k] z : F) = _
        rw [ih, smul_smul, pow_succ']
    have hgp : g^[p] = id := funext fun z => Subtype.ext (by rw [hgk, hζ.pow_eq_one, one_smul, id])
    have hgf (z : sphere (0 : F) 1) : g z ≠ z := by
      intro h
      have h1 : ζ • (z : F) = z := congrArg Subtype.val h
      have h2 : (ζ - 1) • (z : F) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
      have h3 := mem_sphere_zero_iff_norm.1 z.2
      rw [(smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hζ.ne_one hp.one_lt)), norm_zero] at h3
      exact zero_ne_one h3
    have hF : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
    let e := TauCeti.sphereHomeomorphOfFinrankEq (E := F)
      (F := EuclideanSpace ℝ (Fin (n * (p - 1)))) (by
        rw [finrank_real_of_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hpm]
        simp only [Nat.add_sub_cancel]
        ring)
    refine ⟨e ∘ g ∘ e.symm, e.continuous.comp (hg.comp e.symm.continuous), ?_, fun y h => ?_⟩
    · have h1 : Semiconj e g (e ∘ g ∘ e.symm) := fun z => by simp
      funext y
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [← (h1.iterate_right p).eq, hgp, id, id]
    · exact hgf (e.symm y) (e.injective (by simpa using h))

/-! ### Two balls -/

namespace GluedBalls

variable {n : ℕ}

/-- The sign of the last coordinate on the two hemispheres. -/
def hemisphereSign (q : ZMod 2) : ℝ := if q = 0 then 1 else -1

theorem hemisphereSign_zero : hemisphereSign 0 = 1 := ite_eq_left rfl

theorem hemisphereSign_one : hemisphereSign 1 = -1 := ite_eq_right (by decide)

theorem eq_zero_or_eq_one : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide

theorem hemisphereSign_add_one (q : ZMod 2) : hemisphereSign (q + 1) = -hemisphereSign q := by
  rcases eq_zero_or_eq_one q with rfl | rfl
  · rw [zero_add, hemisphereSign_zero, hemisphereSign_one]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, hemisphereSign_zero, hemisphereSign_one, neg_neg]

theorem hemisphereSign_sq (q : ZMod 2) : hemisphereSign q ^ 2 = 1 := by
  rw [hemisphereSign]
  split_ifs <;> norm_num

theorem hemisphereSign_injective : Injective hemisphereSign := by
  intro q q' h
  rcases eq_zero_or_eq_one q with rfl | rfl <;> rcases eq_zero_or_eq_one q' with rfl | rfl <;>
    simp only [hemisphereSign_zero, hemisphereSign_one] at h ⊢ <;> norm_num at h

/-- The point over `x` in the upper or lower hemisphere. -/
def hemispherePoint (q : ZMod 2) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x.1.ofLp
    (hemisphereSign q * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2))), by
    have h1 : 0 ≤ 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      have := mem_closedBall_zero_iff.1 x.2
      nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_pow, hemisphereSign_sq, Real.sq_sqrt h1]
    rw [← EuclideanSpace.real_norm_sq_eq]
    ring⟩

theorem hemispherePoint_castSucc (q : ZMod 2) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (i : Fin n) : (hemispherePoint q x).1 i.castSucc = x.1 i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

theorem hemispherePoint_last (q : ZMod 2) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (hemispherePoint q x).1 (Fin.last n) =
      hemisphereSign q * √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

theorem hemispherePoint_eq_iff {q q' : ZMod 2}
    {x x' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} :
    hemispherePoint q x = hemispherePoint q' x' ↔ mk q x = mk q' x' := by
  rw [mk_eq_mk]
  constructor
  · intro h
    have hx : x = x' := Subtype.ext (PiLp.ext fun i => by
      rw [← hemispherePoint_castSucc q x i, h, hemispherePoint_castSucc])
    subst hx
    refine ⟨rfl, or_iff_not_imp_right.2 fun hx => hemisphereSign_injective ?_⟩
    have h1 := congrArg (fun z => z.1 (Fin.last n)) h
    simp only [hemispherePoint_last] at h1
    refine mul_right_cancel₀ (Real.sqrt_pos.2 ?_).ne' h1
    have h2 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx
    nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
  · rintro ⟨rfl, rfl | h⟩
    · rfl
    · refine Subtype.ext (PiLp.ext fun i => Fin.lastCases ?_ (fun i => ?_) i)
      · rw [hemispherePoint_last, hemispherePoint_last, h]
        simp
      · rw [hemispherePoint_castSucc, hemispherePoint_castSucc]

theorem exists_hemispherePoint (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ q x, hemispherePoint q x = z := by
  have hz := EuclideanSpace.real_norm_sq_eq z.1
  rw [mem_sphere_zero_iff_norm.1 z.2, one_pow, Fin.sum_univ_castSucc] at hz
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => z.1 i.castSucc
  have hx : ‖x‖ ^ 2 = 1 - z.1 (Fin.last n) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    linarith
  have hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, hx]
    nlinarith [sq_nonneg (z.1 (Fin.last n))]
  refine ⟨if 0 ≤ z.1 (Fin.last n) then 0 else 1, ⟨x, hx1⟩,
    Subtype.ext (PiLp.ext fun i => Fin.lastCases ?_ (fun i => ?_) i)⟩
  · rw [hemispherePoint_last, hx, sub_sub_cancel, Real.sqrt_sq_eq_abs]
    split_ifs with h
    · simp [hemisphereSign_zero, abs_of_nonneg h]
    · simp [hemisphereSign_one, abs_of_neg (not_le.1 h)]
  · rw [hemispherePoint_castSucc]

theorem continuous_hemispherePoint :
    Continuous fun a : ZMod 2 × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      hemispherePoint a.1 a.2 := by
  refine continuous_prod_of_discrete_left.2 fun q => Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Fin.lastCases ?_ (fun i => ?_) i)
  · simp only [Fin.snoc_last]
    exact continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_subtype_val.norm.pow 2)))
  · simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- **Two balls of dimension `n` with a common boundary form the sphere `Sⁿ`**: the two balls are
the hemispheres. -/
def sphereHomeomorph : GluedBalls (ZMod 2) (EuclideanSpace ℝ (Fin n)) ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  have : CompactSpace (GluedBalls (ZMod 2) (EuclideanSpace ℝ (Fin n))) :=
    inferInstanceAs (CompactSpace (Quotient (gluedBallsSetoid _ _)))
  (Continuous.quotient_lift continuous_hemispherePoint fun _ _ h =>
      hemispherePoint_eq_iff.2 (Quotient.sound h)).homeoOfEquivCompactToT2
    (f := .ofBijective (Quotient.lift (fun a => hemispherePoint a.1 a.2) fun _ _ h =>
      hemispherePoint_eq_iff.2 (Quotient.sound h)) ⟨fun z z' h => by
        obtain ⟨q, x, rfl⟩ := exists_mk z
        obtain ⟨q', x', rfl⟩ := exists_mk z'
        exact hemispherePoint_eq_iff.1 h, fun z =>
        let ⟨q, x, h⟩ := exists_hemispherePoint z
        ⟨mk q x, h⟩⟩)

@[simp] theorem sphereHomeomorph_mk (q : ZMod 2)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereHomeomorph (mk q x) = hemispherePoint q x := rfl

/-- For the antipodal map of the common boundary the extension is the antipodal map. -/
theorem sphereHomeomorph_shift (z : GluedBalls (ZMod 2) (EuclideanSpace ℝ (Fin n))) :
    sphereHomeomorph (shift (fun y => -y) z) = -sphereHomeomorph z := by
  obtain ⟨q, x, rfl⟩ := exists_mk z
  have hx : (coneMap (fun y => -y) x : EuclideanSpace ℝ (Fin n)) = -x := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with h | h
    · exact Subsingleton.elim _ _
    · obtain ⟨t, y, rfl⟩ := exists_scale x
      rw [coneMap_scale, coe_scale, coe_scale]
      exact smul_neg _ _
  rw [shift_mk, sphereHomeomorph_mk, sphereHomeomorph_mk]
  refine Subtype.ext (PiLp.ext fun i => Fin.lastCases ?_ (fun i => ?_) i)
  · change _ = -(hemispherePoint q x).1 (Fin.last n)
    rw [hemispherePoint_last, hemispherePoint_last, norm_coneMap, hemisphereSign_add_one, neg_mul]
  · change _ = -(hemispherePoint q x).1 i.castSucc
    rw [hemispherePoint_castSucc, hemispherePoint_castSucc, hx]
    rfl

end GluedBalls

end TopComb.BorsukUlamForms
