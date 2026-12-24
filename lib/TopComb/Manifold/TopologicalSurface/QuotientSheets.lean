module

public import TopComb.Manifold.TopologicalSurface.DiskParam
public import TopComb.Cech.DoubleCoverTrivial

/-!
# Double covers of a quotient of a connected space

Let `Q` be the quotient of a connected metric space `D` by a relation `R`, and let `w` be a function
on `D` with values in `ℤ₂`, not necessarily continuous. If `w p + w p'` is locally constant along
the pairs of glued points `(p, p')`, then `w` describes a double cover of `Q`, and if all double
covers of `Q` are trivial, then `w` has the same value at glued points
(`TopComb.Surface.eq_of_trivialDoubleCoversOn_quot`).
-/

@[expose] public section

open Set Topology Function Filter

noncomputable section

namespace TopComb.Surface

variable {D : Type*} [MetricSpace D] {R : D → D → Prop} {w : D → ZMod 2}

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem zmod_two_eq_of_add {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, h]

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_finite {ι : Type*} {F : Set ι} (hF : F.Finite) {f : ι → ℝ}
    (h : ∀ q ∈ F, 0 < f q) : ∃ ε > 0, ∀ q ∈ F, ε ≤ f q := by
  obtain ⟨ε, h1, h2⟩ := (((Filter.eventually_all_finite hF).2 fun q hq =>
    Ioo_mem_nhdsGT (h q hq)).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, fun q hq => (h1 q hq).2.le⟩

/-- The local sheets of the double cover described by `w`: near a point `x` of the quotient there is
a function that is `w p + w q` at the image of a point `p` close to a point `q` over `x`. -/
theorem exists_quotSheet (hs : ∀ p p', R p p' → R p' p)
    (hfin : ∀ a, {b | Relation.EqvGen R a b}.Finite)
    (hloc : ∀ q, ∃ ε > 0, ∀ p, dist p q < ε → ∀ p', R p p' →
      ∃ q', R q q' ∧ dist p' q' ≤ dist p q ∧ w p + w p' = w q + w q') (a : D) :
    ∃ ε > 0, ∃ s : Quot R → ZMod 2,
      (∀ q, Relation.EqvGen R a q → ∀ p, dist p q < ε → s (Quot.mk R p) = w p + w q) ∧
      ∀ η > 0, ∀ᶠ y in 𝓝 (Quot.mk R a), ∀ p, Quot.mk R p = y →
        ∃ q, Relation.EqvGen R a q ∧ dist p q < η := by
  classical
  set F : Set D := {b | Relation.EqvGen R a b} with hF
  have hFf : F.Finite := hfin a
  choose ε hε hε' using hloc
  obtain ⟨ε₁, hε₁, h1⟩ : ∃ ε₁ > 0, ∀ q ∈ F, ε₁ ≤ ε q :=
    exists_pos_le_of_finite hFf fun q _ => hε q
  obtain ⟨ε₂, hε₂, h2⟩ : ∃ ε₂ > 0, ∀ q ∈ F, ∀ q' ∈ F, q ≠ q' → 2 * ε₂ ≤ dist q q' := by
    obtain ⟨r, hr, h⟩ := exists_pos_le_of_finite
      ((hFf.prod hFf).subset (inter_subset_left (t := {p | p.1 ≠ p.2})))
      (f := fun p => dist p.1 p.2) fun p hp => dist_pos.2 hp.2
    exact ⟨r / 2, by positivity, fun q hq q' hq' hne => by
      have := h (q, q') ⟨⟨hq, hq'⟩, hne⟩
      simp only at this
      linarith⟩
  set e := min ε₁ ε₂ with he
  have he0 : 0 < e := lt_min hε₁ hε₂
  -- points close to `F` are glued to points close to `F`
  have hstep : ∀ q ∈ F, ∀ p, dist p q < e → ∀ p', R p p' →
      ∃ q' ∈ F, dist p' q' ≤ dist p q ∧ w p + w p' = w q + w q' := by
    intro q hq p hp p' hpp
    obtain ⟨q', h3, h4, h5⟩ := hε' q p (hp.trans_le ((min_le_left _ _).trans (h1 q hq))) p' hpp
    exact ⟨q', .trans _ _ _ hq (.rel _ _ h3), h4, h5⟩
  have huniq : ∀ q ∈ F, ∀ q' ∈ F, ∀ p, dist p q < e → dist p q' < e → q = q' := by
    intro q hq q' hq' p hp hp'
    by_contra hne
    have := h2 q hq q' hq' hne
    have h3 := dist_triangle_left q q' p
    have h4 := min_le_right ε₁ ε₂
    linarith
  let u : D → ZMod 2 := fun p => if h : ∃ q ∈ F, dist p q < e then w p + w h.choose else 0
  have hu : ∀ q ∈ F, ∀ p, dist p q < e → u p = w p + w q := by
    intro q hq p hp
    have h : ∃ q ∈ F, dist p q < e := ⟨q, hq, hp⟩
    simp only [u, dite_eq_left h]
    rw [huniq _ h.choose_spec.1 q hq p h.choose_spec.2 hp]
  have hinv : ∀ p p', R p p' → u p = u p' := by
    intro p p' hpp
    by_cases h : ∃ q ∈ F, dist p q < e
    · obtain ⟨q, hq, hp⟩ := h
      obtain ⟨q', hq', h4, h5⟩ := hstep q hq p hp p' hpp
      rw [hu q hq p hp, hu q' hq' p' (h4.trans_lt hp)]
      apply zmod_two_eq_of_add
      linear_combination h5 + zmod_two_add_self (w q) + zmod_two_add_self (w q')
    · have h' : ¬ ∃ q ∈ F, dist p' q < e := by
        rintro ⟨q, hq, hp⟩
        obtain ⟨q', hq', h4, -⟩ := hstep q hq p' hp p (hs _ _ hpp)
        exact h ⟨q', hq', h4.trans_lt hp⟩
      simp only [u, dite_eq_right h, dite_eq_right h']
  refine ⟨e, he0, Quot.lift u hinv, fun q hq p hp => hu q hq p hp, fun η hη => ?_⟩
  let V : Set D := ⋃ q ∈ F, Metric.ball q (min η e)
  have hVo : IsOpen V := isOpen_biUnion fun q _ => Metric.isOpen_ball
  have hVs : ∀ p p', R p p' → p ∈ V → p' ∈ V := by
    intro p p' hpp hp
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hp
    have hpq' : dist p q < min η e := hpq
    obtain ⟨q', hq', h4, -⟩ := hstep q hq p (hpq'.trans_le (min_le_right _ _)) p' hpp
    exact mem_iUnion₂.2 ⟨q', hq', Metric.mem_ball.2 (h4.trans_lt hpq')⟩
  have hpre : Quot.mk R ⁻¹' (Quot.mk R '' V) = V := by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro p ⟨p₀, hp₀, h⟩
    have h' := Quot.eqvGen_exact h
    have key : p₀ ∈ V ↔ p ∈ V := by
      clear hp₀ h
      induction h' with
      | rel x y h => exact ⟨hVs _ _ h, hVs _ _ (hs _ _ h)⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact key.1 hp₀
  have hO : IsOpen (Quot.mk R '' V) := isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.1
    (hpre.symm ▸ hVo)
  filter_upwards [hO.mem_nhds ⟨a, mem_iUnion₂.2 ⟨a, .refl _,
    Metric.mem_ball_self (lt_min hη he0)⟩, rfl⟩] with y hy
  intro p hp
  have hpV : p ∈ V := hpre ▸ (show Quot.mk R p ∈ Quot.mk R '' V from hp ▸ hy)
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hpV
  exact ⟨q, hq, (Metric.mem_ball.1 hpq).trans_le (min_le_left _ _)⟩

/-- **Functions on the pieces of a quotient without double covers.** Let `R` be a symmetric relation
with finite classes on a connected metric space `D`, and `w : D → ℤ₂` such that points `p` close to
`q` are glued by `R` only to points `p'` at most as close to points `q'` glued to `q`, with
`w p + w p' = w q + w q'`. If the quotient by `R` has only trivial double covers, then
`w p = w p'` for all glued points. -/
theorem eq_of_trivialDoubleCoversOn_quot [PreconnectedSpace D] (hs : ∀ p p', R p p' → R p' p)
    (hfin : ∀ a, {b | Relation.EqvGen R a b}.Finite)
    (hloc : ∀ q, ∃ ε > 0, ∀ p, dist p q < ε → ∀ p', R p p' →
      ∃ q', R q q' ∧ dist p' q' ≤ dist p q ∧ w p + w p' = w q + w q')
    (hT : Cech.TrivialDoubleCoversOn (univ : Set (Quot R))) {p p' : D} (hpp : R p p') :
    w p = w p' := by
  classical
  choose r hr using (Quot.mk_surjective (r := R))
  choose e he s h1 h2 using fun a => exists_quotSheet hs hfin hloc a
  have h1' : ∀ x q, Quot.mk R q = x → ∀ p, dist p q < e (r x) → s (r x) (Quot.mk R p) =
      w p + w q := fun x q hq p hp => h1 (r x) q (Quot.eqvGen_exact ((hr x).trans hq.symm)) p hp
  have h2' : ∀ x, ∀ η > 0, ∀ᶠ y in 𝓝 x, ∀ p, Quot.mk R p = y →
      ∃ q, Quot.mk R q = x ∧ dist p q < η := fun x η hη => by
    have := h2 (r x) η hη
    rw [hr] at this
    filter_upwards [this] with y hy p hp
    obtain ⟨q, hq, h⟩ := hy p hp
    exact ⟨q, (Quot.eqvGen_sound hq).symm.trans (hr x), h⟩
  obtain ⟨m, hm⟩ := hT (fun x y => s (r x) y) (by
    intro x _
    filter_upwards [h2' x _ (he (r x))] with y hy
    choose! g hg hgd using hy
    have hF : {q | Quot.mk R q = y}.Finite := (hfin (r y)).subset fun q hq =>
      Quot.eqvGen_exact ((hr y).trans (Eq.symm hq))
    obtain ⟨μ, hμ, hμ'⟩ := exists_pos_le_of_finite hF (f := fun q => e (r x) - dist q (g q))
      fun q hq => sub_pos.2 (hgd q hq)
    filter_upwards [h2' y _ (lt_min hμ (he (r y)))] with z hz
    obtain ⟨q, hq, hd⟩ := hz (r z) (hr z)
    have h3 : dist (r z) (g q) < e (r x) := by
      have h4 := hμ' q hq
      have h5 := dist_triangle (r z) q (g q)
      have h6 := hd.trans_le (min_le_left _ _)
      linarith
    have k1 := h1' x (g q) (hg q hq) (r z) h3
    have k2 := h1' y q hq (r z) (hd.trans_le (min_le_right _ _))
    have k3 := h1' x (g q) (hg q hq) q (hgd q hq)
    have k4 := h1' y q hq q (by rw [dist_self]; exact he _)
    rw [hr] at k1 k2
    rw [hq] at k3 k4
    rw [k1, k2, k3, k4]
    ring)
  have hc : ∀ q : D, ∀ᶠ p in 𝓝 q, w p + m (Quot.mk R p) = w q + m (Quot.mk R q) := by
    intro q
    have h3 := hm (Quot.mk R q) (mem_univ _)
    filter_upwards [continuous_quot_mk.continuousAt.eventually h3,
      Metric.ball_mem_nhds q (he (r (Quot.mk R q)))] with p hp hpq
    rw [h1' _ q rfl p hpq, h1' _ q rfl q (by rw [dist_self]; exact he _)] at hp
    linear_combination hp
  have := Cech.eq_of_eventually_eq (isPreconnected_univ (α := D))
    (f := fun p => w p + m (Quot.mk R p))
    (fun q _ => eventually_nhdsWithin_of_eventually_nhds (hc q))
    (mem_univ p') (mem_univ p)
  simp only [Quot.sound hpp] at this
  exact add_right_cancel this

end TopComb.Surface
