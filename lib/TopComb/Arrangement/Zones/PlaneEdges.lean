module

public import TopComb.Arrangement.Zones.Basic

/-!
# The zone of a line in the plane

Let `n` lines and a line `g` in the plane be in general position together. The cells that meet `g`
have at most `5 n` edges altogether, where an edge of two of these cells is counted once. Every line
`h` of the arrangement contains at most one edge that meets `g`. An edge on `h` that does not meet
`g` has an end `u` that is closer to the point `a` in which `h` meets `g`. Let `e` be the other
line through `u`. The edge is charged to the line `e`, together with the side of `e` on which the
edge lies and the side of `g` on which `u` lies. No other edge is charged in the same way: if there
were two, with ends `u` and `u'` on `e` such that `u` is closer to `g`, then the line `h` through
`u` and the line `e` would separate the second edge from `g`.

## Main results

* `AffineArrangement.IsGeneralPosition.ncard_edges_facesOfCellsMeeting_le`: at most `5 n` edges.

## References

* B. Chazelle, L. J. Guibas, D. T. Lee, *The power of geometric duality*, BIT 25 (1985), 76–90.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 6.4.1, the case `d = 2`.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement.IsGeneralPosition

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : Option ι → V →ᵃ[K] K}

/-- In the plane, a point is determined by the values of two forms in general position. -/
private theorem eq_of_apply_eq (hd : finrank K V = 2) (hF : IsGeneralPosition F) {a b : Option ι}
    (hab : a ≠ b) {x y : V} (h : F a x = F a y) (h' : F b x = F b y) : x = y := by
  classical
  have hc : ({a, b} : Finset (Option ι)).card = 2 := Finset.card_pair hab
  obtain ⟨⟨z, hz⟩, h1⟩ := (hF {a, b}).1 (by omega)
  have h2 : x - y ∈ (flat F ⊤ {a, b}).direction := (mem_direction_flat hz).2 ⟨by simp, by
    simp [linear_sub, h, h']⟩
  rw [Submodule.finrank_eq_zero.1 (show finrank K (flat F ⊤ {a, b}).direction = 0 by omega),
    Submodule.mem_bot, sub_eq_zero] at h2
  exact h2

omit [FiniteDimensional K V] in
/-- In the plane, three lines in general position have no common point. -/
private theorem ne_zero_of_eq_zero (hd : finrank K V = 2) (hF : IsGeneralPosition F)
    {a b c : Option ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : V} (ha : F a x = 0)
    (hb : F b x = 0) : F c x ≠ 0 := by
  classical
  intro hc
  have h := hF.card_le (t := {a, b, c}) (x := x) (mem_flat.2 ⟨AffineSubspace.mem_top K V x, by
    simp [ha, hb, hc]⟩)
  rw [hd, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h
  omega

variable [LinearOrder K] {σ σ' : ι → SignType} {e : ι} {ε δ : SignType}

/-- The edge `σ` lies on the line `h`, does not meet the line `F none = 0`, and has an end `u` on
the line `e` that separates it from the point `a` of `h` on the line `F none = 0`. The edge lies on
the side `ε` of `e`, and `u` lies on the side `δ` of the line `F none = 0`. -/
private structure EdgeEnd (F : Option ι → V →ᵃ[K] K) (σ : ι → SignType) (e : ι) (ε δ : SignType)
    (h : ι) (a u : V) : Prop where
  ne : e ≠ h
  zero : σ h = 0
  side : σ e = ε
  apply_none_a : F none a = 0
  apply_h_a : F (some h) a = 0
  apply_h_u : F (some h) u = 0
  apply_e_u : F (some e) u = 0
  sign_a : SignType.sign (F (some e) a) = -ε
  sign_u : SignType.sign (F none u) = δ
  sign_eq : ∀ k, k ≠ e → k ≠ h → SignType.sign (F (some k) u) = σ k

variable [IsStrictOrderedRing K]

/-- An edge that is charged to `e` cannot see the line `F none = 0` if another edge is charged to
`e` in the same way at a point that is closer to this line. -/
private theorem not_sees (hd : finrank K V = 2) (hF : IsGeneralPosition F) (hε : ε ≠ 0)
    {h h' : ι} {a a' u u' : V} (H : EdgeEnd F σ e ε δ h a u) (H' : EdgeEnd F σ' e ε δ h' a' u')
    (hσ' : ∀ i, σ' i = 0 → i = h') (hu : |F none u| < |F none u'|) {y : V} (hy : F none y = 0)
    (hs : ∀ i, σ' i ≠ 0 → SignType.sign (F (some i) y) = σ' i) : False := by
  have hne : h ≠ h' := by
    rintro rfl
    have h1 : u = u' := eq_of_apply_eq hd hF (a := some e) (b := some h) (by simpa using H.ne)
      (H.apply_e_u.trans H'.apply_e_u.symm) (H.apply_h_u.trans H'.apply_h_u.symm)
    rw [h1] at hu
    exact lt_irrefl _ hu
  have h0 : σ' h ≠ 0 := fun h1 => hne (hσ' h h1)
  have h1 := H'.sign_eq h H.ne.symm hne
  have h2 := hs h h0
  have h3 : SignType.sign (F (some e) y) = ε := by
    rw [hs e (by rwa [H'.side]), H'.side]
  -- the point of the line `e` on the line `F none = 0`, in two ways
  have h4 : 0 < F (some e) a / (F (some e) a - F (some e) y) := by
    have h5 := H.sign_a
    rcases SignType.trichotomy ε with rfl | rfl | rfl
    · rw [sign_eq_neg_one_iff] at h3
      rw [neg_neg, sign_eq_one_iff] at h5
      exact div_pos h5 (by linarith)
    · exact absurd rfl hε
    · rw [sign_eq_one_iff] at h3
      rw [sign_eq_neg_one_iff] at h5
      exact div_pos_of_neg_of_neg h5 (by linarith)
  have h5 : F none u / (F none u - F none u') < 0 := by
    have h6 := H.sign_u.trans H'.sign_u.symm
    rcases lt_trichotomy (F none u) 0 with h7 | h7 | h7
    · rw [sign_neg h7, eq_comm, sign_eq_neg_one_iff] at h6
      rw [abs_of_neg h7, abs_of_neg h6] at hu
      exact div_neg_of_neg_of_pos h7 (by linarith)
    · rw [h7, sign_zero, eq_comm, sign_eq_zero_iff] at h6
      rw [h7, h6] at hu
      exact absurd hu (lt_irrefl _)
    · rw [sign_pos h7, eq_comm, sign_eq_one_iff] at h6
      rw [abs_of_pos h7, abs_of_pos h6] at hu
      exact div_neg_of_pos_of_neg h7 (by linarith)
  set t := F (some e) a / (F (some e) a - F (some e) y) with ht
  set s := F none u / (F none u - F none u') with hs'
  have h6 : F (some e) a - F (some e) y ≠ 0 := fun h => by simp [ht, h] at h4
  have h7 : F none u - F none u' ≠ 0 := fun h => by simp [hs', h] at h5
  have h8 : a + t • (y - a) = u + s • (u' - u) := by
    refine eq_of_apply_eq hd hF (a := none) (b := some e) (by simp) ?_ ?_
    · rw [map_add_smul, map_add_smul, linear_sub, linear_sub, hy, H.apply_none_a, hs']
      field_simp
      ring
    · rw [map_add_smul, map_add_smul, linear_sub, linear_sub, H.apply_e_u, H'.apply_e_u, ht]
      field_simp
      ring
  have h9 := congrArg (F (some h)) h8
  rw [map_add_smul, map_add_smul, linear_sub, linear_sub, H.apply_h_a, H.apply_h_u, sub_zero,
    sub_zero, zero_add, zero_add] at h9
  have h10 := h1.trans h2.symm
  rcases lt_trichotomy (F (some h) y) 0 with h11 | h11 | h11
  · rw [sign_neg h11, sign_eq_neg_one_iff] at h10
    linarith [mul_neg_of_pos_of_neg h4 h11, mul_pos_of_neg_of_neg h5 h10]
  · rw [h11, sign_zero] at h2
    exact h0 h2.symm
  · rw [sign_pos h11, sign_eq_one_iff] at h10
    linarith [mul_pos h4 h11, mul_neg_of_neg_of_pos h5 h10]

/-- Two edges that are charged in the same way are equal. -/
private theorem eq_of_edgeEnd (hd : finrank K V = 2) (hF : IsGeneralPosition F) (hε : ε ≠ 0)
    {h h' : ι} {a a' u u' : V} (H : EdgeEnd F σ e ε δ h a u) (H' : EdgeEnd F σ' e ε δ h' a' u')
    (hσ : ∀ i, σ i = 0 → i = h) (hσ' : ∀ i, σ' i = 0 → i = h')
    {y y' : V} (hy : F none y = 0) (hs : ∀ i, σ i ≠ 0 → SignType.sign (F (some i) y) = σ i)
    (hy' : F none y' = 0) (hs' : ∀ i, σ' i ≠ 0 → SignType.sign (F (some i) y') = σ' i) :
    σ = σ' := by
  rcases lt_trichotomy |F none u| |F none u'| with hu | hu | hu
  · exact (not_sees hd hF hε H H' hσ' hu hy' hs').elim
  · have h1 : F none u = F none u' := by
      have h6 := H.sign_u.trans H'.sign_u.symm
      rcases abs_eq_abs.1 hu with h1 | h1
      · exact h1
      · rw [h1, Left.sign_neg] at h6
        have h7 : F none u' = 0 := by
          rw [← sign_eq_zero_iff]
          revert h6
          generalize SignType.sign (F none u') = s
          revert s
          decide
        rw [h1, h7, neg_zero]
    obtain rfl : u = u' := eq_of_apply_eq hd hF (a := none) (b := some e) (by simp) h1
      (H.apply_e_u.trans H'.apply_e_u.symm)
    obtain rfl : h = h' := by
      by_contra hne
      exact ne_zero_of_eq_zero hd hF (a := some e) (b := some h) (c := some h')
        (by simpa using H.ne) (by simpa using H'.ne) (by simpa using hne) H.apply_e_u H.apply_h_u
          H'.apply_h_u
    funext k
    by_cases hk : k = e
    · rw [hk, H.side, H'.side]
    · by_cases hk' : k = h
      · rw [hk', H.zero, H'.zero]
      · rw [← H.sign_eq k hk hk', H'.sign_eq k hk hk']
  · exact (not_sees hd hF hε H' H hσ hu hy hs).elim

/-- An edge either meets the line `F none = 0`, or it is separated from this line by one of the
other lines. -/
private theorem exists_edgeEnd [Finite ι] (hd : finrank K V = 2) (hF : IsGeneralPosition F) {h : ι}
    (hσ : ∀ i, σ i = 0 ↔ i = h) {x : V} (hx : ∀ i, SignType.sign (F (some i) x) = σ i) :
    (∃ p, F none p = 0 ∧ ∀ i, SignType.sign (F (some i) p) = σ i) ∨
      ∃ e ε δ a u, ε ≠ 0 ∧ δ ≠ 0 ∧ EdgeEnd F σ e ε δ h a u := by
  classical
  have := Fintype.ofFinite ι
  have hxh : F (some h) x = 0 := by rw [← sign_eq_zero_iff, hx, hσ]
  obtain ⟨a, ha⟩ := ((hF {none, some h}).1 (by rw [Finset.card_pair (by simp), hd])).1
  have ha0 : F none a = 0 := (mem_flat.1 ha).2 none (by simp)
  have hah : F (some h) a = 0 := (mem_flat.1 ha).2 (some h) (by simp)
  by_cases hB : ∀ i, SignType.sign (F (some i) a) = σ i
  · exact Or.inl ⟨a, ha0, hB⟩
  right
  have h1 : ∀ k, k ≠ h → F (some k) a ≠ 0 := fun k hk =>
    ne_zero_of_eq_zero hd hF (a := none) (b := some h) (by simp) (by simp)
      (by simpa using hk.symm) ha0 hah
  have h2 : ∀ k, k ≠ h → F (some k) x ≠ 0 := fun k hk h0 => hk ((hσ k).1 (by
    rw [← hx, h0, sign_zero]))
  -- the lines that separate `x` from `a`
  have h3 : ∀ k, SignType.sign (F (some k) a) ≠ σ k → k ≠ h ∧
      F (some k) x / (F (some k) x - F (some k) a) ∈ Set.Ioo (0 : K) 1 := fun k hk => by
    have hkh : k ≠ h := by
      rintro rfl
      rw [hah, sign_zero, (hσ k).2 rfl] at hk
      exact hk rfl
    refine ⟨hkh, ?_⟩
    rw [← hx] at hk
    rcases lt_or_gt_of_ne (h1 k hkh) with h4 | h4 <;> rcases lt_or_gt_of_ne (h2 k hkh) with h5 | h5
    · exact absurd (by rw [sign_neg h4, sign_neg h5]) hk
    · have h6 : 0 < F (some k) x - F (some k) a := by linarith
      exact ⟨div_pos h5 h6, (div_lt_one h6).2 (by linarith)⟩
    · have h6 : F (some k) x - F (some k) a < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h5 h6, (div_lt_one_of_neg h6).2 (by linarith)⟩
    · exact absurd (by rw [sign_pos h4, sign_pos h5]) hk
  push Not at hB
  obtain ⟨k₀, hk₀⟩ := hB
  obtain ⟨e, he, hmin⟩ := (Finset.univ.filter fun k => SignType.sign (F (some k) a) ≠ σ k)
    |>.exists_min_image (fun k => F (some k) x / (F (some k) x - F (some k) a))
      ⟨k₀, by simpa using hk₀⟩
  have he : SignType.sign (F (some e) a) ≠ σ e := by simpa using he
  obtain ⟨heh, h4, h5⟩ := h3 e he
  set s := F (some e) x / (F (some e) x - F (some e) a) with hs
  have hu : ∀ o, F o (x + s • (a - x)) = F o x + s * (F o a - F o x) := fun o => by
    rw [map_add_smul, linear_sub]
  have h6 : F (some e) x - F (some e) a ≠ 0 := fun h => by simp [hs, h] at h4
  have hue : F (some e) (x + s • (a - x)) = 0 := by
    rw [hu, hs]
    field_simp
    ring
  have huh : F (some h) (x + s • (a - x)) = 0 := by rw [hu, hxh, hah, sub_zero, mul_zero, add_zero]
  have hx0 : F none x ≠ 0 := fun h0 => he (by
    rw [← hx, eq_of_apply_eq hd hF (a := none) (b := some h) (by simp) (h0.trans ha0.symm)
      (hxh.trans hah.symm)])
  have hσe : σ e ≠ 0 := fun h0 => heh ((hσ e).1 h0)
  refine ⟨e, σ e, SignType.sign (F none (x + s • (a - x))), a, x + s • (a - x), hσe, ?_, heh,
    (hσ h).2 rfl, rfl, ha0, hah, huh, hue, ?_, rfl, fun k hke hkh => ?_⟩
  · rw [sign_ne_zero, hu, ha0, show F none x + s * (0 - F none x) = (1 - s) * F none x by ring]
    exact mul_ne_zero (by linarith) hx0
  · have h7 : SignType.sign (F (some e) a) ≠ 0 := sign_ne_zero.2 (h1 e heh)
    revert he h7 hσe
    generalize SignType.sign (F (some e) a) = p
    generalize σ e = q
    revert p q
    decide
  · have h7 : F (some k) (x + s • (a - x)) ≠ 0 := ne_zero_of_eq_zero hd hF (a := some e)
      (b := some h) (by simpa using heh) (by simpa using hke.symm) (by simpa using hkh.symm)
        hue huh
    rw [hu] at h7 ⊢
    by_cases hk : SignType.sign (F (some k) a) = σ k
    · rw [sign_add_mul_sub ((hx k).trans hk.symm) h4.le h5.le, hx]
    · have h8 := hmin k (by simpa using hk)
      have h9 := (h3 k hk).2.1
      have h10 : F (some k) x - F (some k) a ≠ 0 := fun h => by simp [h] at h9
      have h11 : F (some k) x + s * (F (some k) a - F (some k) x) = F (some k) x *
          (1 - s / (F (some k) x / (F (some k) x - F (some k) a))) := by
        have := h2 k hkh
        field_simp
        ring
      have h12 : 0 ≤ 1 - s / (F (some k) x / (F (some k) x - F (some k) a)) :=
        sub_nonneg.2 ((div_le_one h9).2 h8)
      rw [h11] at h7 ⊢
      rw [sign_mul, sign_pos (lt_of_le_of_ne h12 (right_ne_zero_of_mul h7).symm), mul_one, hx]

/-- **The zone theorem in the plane**: let `n` lines `F (some i) = 0` and the line `F none = 0` be
in general position. Then the cells that meet the line `F none = 0` have at most `5 n` edges
altogether. -/
theorem ncard_edges_facesOfCellsMeeting_le [Fintype ι] (hd : finrank K V = 2)
    (hF : IsGeneralPosition F) :
    {σ ∈ facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) |
      faceDim (fun i => F (some i)) σ = 1}.ncard ≤ 5 * Fintype.card ι := by
  classical
  let D : (ι → SignType) → ι × SignType × SignType → Prop := fun σ q => ∃ h,
    (∀ i, σ i = 0 ↔ i = h) ∧ ((q = (h, 0, 0) ∧ ∃ p, F none p = 0 ∧
      ∀ i, SignType.sign (F (some i) p) = σ i) ∨
        (q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧ ∃ a u, EdgeEnd F σ q.1 q.2.1 q.2.2 h a u))
  have key : ∀ σ ∈ {σ ∈ facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) |
      faceDim (fun i => F (some i)) σ = 1}, ∃ q, D σ q := by
    rintro σ ⟨⟨⟨x, hx⟩, -⟩, h1⟩
    have h2 := hF.comp_some.faceDim_add_card ⟨x, hx⟩
    rw [h1, hd] at h2
    obtain ⟨h, h3⟩ := Finset.card_eq_one.1 (show
      (Finset.univ.filter fun i => σ i = 0).card = 1 by omega)
    have h4 : ∀ i, σ i = 0 ↔ i = h := fun i => by
      simpa using Finset.ext_iff.1 h3 i
    rcases exists_edgeEnd hd hF h4 (x := x) (fun i => congrFun hx i) with h5 | h5
    · exact ⟨(h, 0, 0), h, h4, Or.inl ⟨rfl, h5⟩⟩
    · obtain ⟨e, ε, δ, a, u, hε, hδ, h5⟩ := h5
      exact ⟨(e, ε, δ), h, h4, Or.inr ⟨hε, hδ, a, u, h5⟩⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : {σ ∈ facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) |
        faceDim (fun i => F (some i)) σ = 1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun σ hσ => ?_
      obtain ⟨q, -⟩ := key σ hσ
      exact hι.false q.1
    rw [h1, Set.ncard_empty]
    exact Nat.zero_le _
  choose! q hq using key
  have h1 : ((Finset.univ : Finset ι) ×ˢ
      ({(0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (SignType × SignType))).card =
        5 * Fintype.card ι := by
    rw [Finset.card_product, Finset.card_univ, mul_comm]
    rfl
  rw [← h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn q (fun σ hσ => ?_) (fun σ hσ σ' hσ' he => ?_)
    (Finset.finite_toSet _)
  · obtain ⟨h, -, h2 | ⟨h2, h3, -⟩⟩ := hq σ hσ
    · simp [h2.1]
    · rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨Finset.mem_univ _, ?_⟩
      generalize (q σ).2 = r at *
      revert r
      decide
  · obtain ⟨h, h2, h3⟩ := hq σ hσ
    obtain ⟨h', h2', h3'⟩ := hq σ' hσ'
    rw [← he] at h3'
    rcases h3 with ⟨h3, p, hp, hpσ⟩ | ⟨h3, -, a, u, h4⟩ <;>
      rcases h3' with ⟨h3', p', hp', hpσ'⟩ | ⟨h3', -, a', u', h4'⟩
    · have h5 : h = h' := congrArg Prod.fst (h3.symm.trans h3')
      subst h5
      have h6 : p = p' := eq_of_apply_eq hd hF (a := none) (b := some h) (by simp)
        (hp.trans hp'.symm) (by
          rw [sign_eq_zero_iff.1 ((hpσ h).trans ((h2 h).2 rfl)),
            sign_eq_zero_iff.1 ((hpσ' h).trans ((h2' h).2 rfl))])
      funext i
      rw [← hpσ, ← hpσ', h6]
    · exact absurd (by rw [h3]) h3'
    · exact absurd (by rw [h3']) h3
    · obtain ⟨-, y, hy, hys⟩ := hF.mem_facesOfCellsMeeting_iff.1 hσ.1
      obtain ⟨-, y', hy', hys'⟩ := hF.mem_facesOfCellsMeeting_iff.1 hσ'.1
      exact eq_of_edgeEnd hd hF h3 h4 h4' (fun i => (h2 i).1) (fun i => (h2' i).1) hy hys hy' hys'

end TopComb.AffineArrangement.IsGeneralPosition
