module

public import TopComb.Index.QuotientJoinIndex
public import TopComb.Spaces.QuotientJoinTopology
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence

/-!
# The join in the quotient topology

tom Dieck, *Transformation Groups*, II §10, p. 169, defines the join of `X` and `Y` as a quotient
of `X × [0, 1] × Y` (`TopComb.QuotientJoin`). For nonempty factors the identity from this
quotient to the join in coordinates `TopComb.PairJoin` is an equivariant homotopy equivalence,
without conditions on the spaces, and a homeomorphism for compact Hausdorff spaces. If a factor is
empty, then `X × [0, 1] × Y` is empty, whereas `PairJoin` is the other factor.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb

variable {G X Y : Type*}

/-! ### A deformation of the join parameter -/

/-- The homotopy of the unit interval from the identity to the map which is constant near both
ends. -/
def squash : C(I × I, I) where
  toFun p := ⟨(1 - (p.1 : ℝ)) * p.2 + p.1 * (projIcc (0 : ℝ) 1 zero_le_one (3 * p.2 - 1) : I), by
    have h₁ := p.1.2
    have h₂ := p.2.2
    have h₃ := (projIcc (0 : ℝ) 1 zero_le_one (3 * p.2 - 1)).2
    constructor
    · have := mul_nonneg h₁.1 h₃.1
      have := mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left h₃.2 h₁.1,
        mul_le_mul_of_nonneg_left h₂.2 (sub_nonneg.mpr h₁.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun p : I × I => projIcc (0 : ℝ) 1 zero_le_one (3 * (p.2 : ℝ) - 1) :=
      continuous_projIcc.comp (by fun_prop)
    fun_prop

theorem squash_zero (t : I) : squash (0, t) = t := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * t + 0 * _ = t
  ring

theorem coe_squash_one (t : I) :
    (squash (1, t) : ℝ) = (projIcc (0 : ℝ) 1 zero_le_one (3 * t - 1) : I) := by
  change (1 - (1 : ℝ)) * t + 1 * _ = _
  ring

theorem squash_left (r : I) : squash (r, 0) = 0 := by
  apply Subtype.ext
  change (1 - (r : ℝ)) * 0 + r * (projIcc (0 : ℝ) 1 zero_le_one (3 * 0 - 1) : I) = 0
  rw [projIcc_of_le_left _ (by norm_num)]
  simp

theorem squash_right (r : I) : squash (r, 1) = 1 := by
  apply Subtype.ext
  change (1 - (r : ℝ)) * 1 + r * (projIcc (0 : ℝ) 1 zero_le_one (3 * 1 - 1) : I) = 1
  rw [projIcc_of_right_le _ (by norm_num)]
  simp

theorem squash_one_low {t : I} (h : (t : ℝ) < 1 / 3) : squash (1, t) = 0 := by
  apply Subtype.ext
  rw [coe_squash_one, projIcc_of_le_left _ (by linarith)]
  rfl

theorem squash_one_high {t : I} (h : 2 / 3 < (t : ℝ)) : squash (1, t) = 1 := by
  apply Subtype.ext
  rw [coe_squash_one, projIcc_of_right_le _ (by linarith)]
  rfl

theorem squash_pos {r t : I} (h : 0 < squash (r, t)) : 0 < t := by
  refine unitInterval.pos_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, squash_left] at h
  exact lt_irrefl _ h

theorem squash_lt_one {r t : I} (h : squash (r, t) < 1) : t < 1 := by
  refine lt_of_le_of_ne unitInterval.le_one' fun h1 => ?_
  rw [h1, squash_right] at h
  exact lt_irrefl _ h

namespace PairJoin

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The deformation of the join along `squash`. -/
def squashHomotopy : C(I × PairJoin X Y, PairJoin X Y) where
  toFun p := ⟨squash (p.1, p.2.wt), fun h => p.2.fst (squash_pos h),
    fun h => p.2.snd (squash_lt_one h)⟩
  continuous_toFun := by
    have hw : Continuous fun p : I × PairJoin X Y => squash (p.1, p.2.wt) := by fun_prop
    exact continuous_of hw
      (fst_comp (_root_.continuous_snd.comp continuous_subtype_val) fun p => squash_pos p.2)
      (snd_comp (_root_.continuous_snd.comp continuous_subtype_val) fun p => squash_lt_one p.2)

theorem squashHomotopy_zero (p : PairJoin X Y) : squashHomotopy (0, p) = p :=
  ext (squash_zero _) (fun _ _ => rfl) fun _ _ => rfl

end PairJoin

namespace QuotientJoin

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The identity from the quotient topology to the topology of the coordinates. -/
def toPairJoin : C(QuotientJoin X Y, PairJoin X Y) :=
  lift ⟨fun p => PairJoin.mk' p.1 p.2.1 p.2.2, PairJoin.continuous_mk'⟩ fun p p' h => by
    obtain ⟨h1, h2, h3⟩ := eq_of_mk_eq h
    exact PairJoin.ext h1 (fun h _ => h2 (unitInterval.pos_iff_ne_zero.mp h))
      fun h _ => h3 h.ne

theorem toPairJoin_mk (p : X × Y × I) : toPairJoin (mk p) = PairJoin.mk' p.1 p.2.1 p.2.2 := rfl

theorem toPairJoin_injective : Function.Injective (toPairJoin : QuotientJoin X Y → _) := by
  intro z z' h
  obtain ⟨p, rfl⟩ := exists_mk z
  obtain ⟨p', rfl⟩ := exists_mk z'
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := p'
  have key : ∀ q q' : PairJoin X Y, q = q' → q.wt = q'.wt ∧
      (∀ h h', q.fst h = q'.fst h') ∧ ∀ h h', q.snd h = q'.snd h' := by
    rintro q _ rfl
    exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3⟩ := key _ _ h
  replace h1 : t = t' := h1
  subst h1
  refine mk_eq_mk_iff.mpr ?_
  by_cases h0 : 0 < t
  · have hx : x = x' := h2 h0 h0
    by_cases h1 : t < 1
    · have hy : y = y' := h3 h1 h1
      exact .inl (by rw [hx, hy])
    · have : t = 1 := le_antisymm unitInterval.le_one' (not_lt.mp h1)
      exact .inr (.inr ⟨this, this, hx⟩)
  · have h0 : t = 0 := le_antisymm (not_lt.mp h0) unitInterval.nonneg'
    have h1 : t < 1 := h0 ▸ zero_lt_one
    exact .inr (.inl ⟨h0, h0, h3 h1 h1⟩)

variable [Nonempty X] [Nonempty Y]

open scoped Classical in
/-- The representative of a point of the join, with arbitrary values for the missing
coordinates. -/
def rep (p : PairJoin X Y) : X × Y × I :=
  (if h : 0 < p.wt then p.fst h else Classical.arbitrary X,
    if h : p.wt < 1 then p.snd h else Classical.arbitrary Y, p.wt)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem rep_fst (p : PairJoin X Y) (h : 0 < p.wt) : (rep p).1 = p.fst h := dite_eq_left h

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem rep_snd (p : PairJoin X Y) (h : p.wt < 1) : (rep p).2.1 = p.snd h := dite_eq_left h

theorem toPairJoin_rep (p : PairJoin X Y) : toPairJoin (mk (rep p)) = p :=
  PairJoin.ext rfl (fun _ h => rep_fst p h) fun _ h => rep_snd p h

theorem toPairJoin_surjective : Function.Surjective (toPairJoin : QuotientJoin X Y → _) :=
  fun p => ⟨_, toPairJoin_rep p⟩

/-- For compact Hausdorff spaces the two topologies on the join agree. -/
def homeomorphPairJoin [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    QuotientJoin X Y ≃ₜ PairJoin X Y :=
  toPairJoin.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨toPairJoin_injective, toPairJoin_surjective⟩)

/-- The inverse up to homotopy of the identity from the quotient topology to coordinates. -/
def ofPairJoinFun (p : PairJoin X Y) : QuotientJoin X Y :=
  mk ((rep p).1, (rep p).2.1, squash (1, p.wt))

theorem continuous_ofPairJoinFun : Continuous (ofPairJoinFun : PairJoin X Y → _) := by
  have hw : Continuous fun p : PairJoin X Y => (p.wt : ℝ) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have key {U : Set (PairJoin X Y)} (hU : IsOpen U) (hp : p ∈ U)
      (h : Continuous fun q : U => (ofPairJoinFun q.1 : QuotientJoin X Y)) :
      ContinuousAt (ofPairJoinFun : PairJoin X Y → _) p :=
    (continuousOn_iff_continuous_domRestrict.mpr h).continuousAt (hU.mem_nhds hp)
  by_cases h1 : (p.wt : ℝ) < 1 / 3
  · refine key (isOpen_lt hw continuous_const) h1 ?_
    have hc : Continuous fun q : {q : PairJoin X Y // (q.wt : ℝ) < 1 / 3} =>
        (mk (Classical.arbitrary X, q.1.snd (show (q.1.wt : ℝ) < 1 by linarith [q.2]), 0) :
          QuotientJoin X Y) :=
      continuous_mk.comp (continuous_const.prodMk
        ((PairJoin.snd_comp continuous_subtype_val _).prodMk continuous_const))
    refine hc.congr fun q => ?_
    rw [ofPairJoinFun, squash_one_low q.2, rep_snd]
    exact mk_zero _ _ _
  · by_cases h2 : 2 / 3 < (p.wt : ℝ)
    · refine key (isOpen_lt continuous_const hw) h2 ?_
      have hc : Continuous fun q : {q : PairJoin X Y // 2 / 3 < (q.wt : ℝ)} =>
          (mk (q.1.fst (show (0 : ℝ) < q.1.wt by linarith [q.2]), Classical.arbitrary Y, 1) :
            QuotientJoin X Y) :=
        continuous_mk.comp ((PairJoin.fst_comp continuous_subtype_val _).prodMk
          (continuous_const.prodMk continuous_const))
      refine hc.congr fun q => ?_
      rw [ofPairJoinFun, squash_one_high q.2, rep_fst]
      exact mk_one _ _ _
    · refine key (U := {q | 0 < q.wt} ∩ {q | q.wt < 1})
        ((isOpen_lt continuous_const PairJoin.continuous_wt).inter
          (isOpen_lt PairJoin.continuous_wt continuous_const))
        ⟨show (0 : ℝ) < p.wt by linarith, show (p.wt : ℝ) < 1 by linarith⟩ ?_
      have hc : Continuous fun q : ({q : PairJoin X Y | 0 < q.wt} ∩ {q | q.wt < 1} : Set _) =>
          (mk (q.1.fst q.2.1, q.1.snd q.2.2, squash (1, q.1.wt)) : QuotientJoin X Y) :=
        continuous_mk.comp ((PairJoin.fst_comp continuous_subtype_val _).prodMk
          ((PairJoin.snd_comp continuous_subtype_val _).prodMk (by fun_prop)))
      refine hc.congr fun q => ?_
      rw [ofPairJoinFun, rep_fst _ q.2.1, rep_snd _ q.2.2]

theorem toPairJoin_ofPairJoinFun (p : PairJoin X Y) :
    toPairJoin (ofPairJoinFun p) = PairJoin.squashHomotopy (1, p) :=
  PairJoin.ext rfl (fun h _ => rep_fst p (squash_pos h)) fun h _ => rep_snd p (squash_lt_one h)

variable (G X Y) in
/-- The join in the quotient topology of p. 169 has the G-homotopy type of the join in
coordinates. -/
theorem gHomotopyEquivalent [Group G] [MulAction G X] [MulAction G Y] :
    GHomotopyEquivalent G (QuotientJoin X Y) (PairJoin X Y) := by
  have ht : ∀ (g : G) (z : QuotientJoin X Y), toPairJoin (g • z) = g • toPairJoin z := by
    intro g z
    obtain ⟨p, rfl⟩ := exists_mk z
    rfl
  let f : GMap G (QuotientJoin X Y) (PairJoin X Y) := ⟨toPairJoin, ht⟩
  let k : GMap G (PairJoin X Y) (QuotientJoin X Y) :=
    ⟨⟨ofPairJoinFun, continuous_ofPairJoinFun⟩, fun g p => toPairJoin_injective <| by
      change toPairJoin (ofPairJoinFun _) = toPairJoin (g • ofPairJoinFun p)
      rw [ht, toPairJoin_ofPairJoinFun, toPairJoin_ofPairJoinFun]
      rfl⟩
  refine ⟨f, k, ?_, ?_⟩
  · apply IsGHomotopic.symm
    let H : I × QuotientJoin X Y → QuotientJoin X Y := fun p =>
      Quotient.map' (s₁ := joinSetoid X Y) (s₂ := joinSetoid X Y)
        (fun q => (q.1, q.2.1, squash (p.1, q.2.2))) (fun q q' h => by
          rcases h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact .inl rfl
          · exact .inr (.inl ⟨by rw [h1, squash_left], by rw [h2, squash_left], h3⟩)
          · exact .inr (.inr ⟨by rw [h1, squash_right], by rw [h2, squash_right], h3⟩)) p.2
    have hH : ∀ r q, H (r, mk q) = mk (q.1, q.2.1, squash (r, q.2.2)) := fun _ _ => rfl
    have hc : Continuous H := by
      have : Continuous fun p : QuotientJoin X Y × I => H (p.2, p.1) := by
        apply continuous_of_continuous_mk_prod
        simp only [hH]
        fun_prop
      exact this.comp continuous_swap
    refine ⟨⟨H, hc⟩, fun g t z => ?_, fun z => ?_, fun z => ?_⟩
    · obtain ⟨q, rfl⟩ := exists_mk z
      rfl
    · obtain ⟨q, rfl⟩ := exists_mk z
      change H (0, mk q) = mk q
      rw [hH, squash_zero]
    · obtain ⟨q, rfl⟩ := exists_mk z
      apply toPairJoin_injective
      change toPairJoin (H (1, mk q)) = toPairJoin (ofPairJoinFun (toPairJoin (mk q)))
      rw [toPairJoin_ofPairJoinFun]
      rfl
  · apply IsGHomotopic.symm
    exact ⟨PairJoin.squashHomotopy, fun _ _ _ => rfl, PairJoin.squashHomotopy_zero,
      fun p => (toPairJoin_ofPairJoinFun p).symm⟩

end QuotientJoin

end TopComb
