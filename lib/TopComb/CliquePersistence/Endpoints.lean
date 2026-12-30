module

public import TopComb.CliquePersistence.Measurable

/-!
# Birth and death times for persistent classes

The finitely many arrival times suffice for selecting the first source with a nonzero
map to a fixed target and the first target where that source has zero image.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open SetChain SimpleGraph Finset unitInterval

variable {n : ℕ}

/-- The graph immediately before time `p`, excluding all edges arriving at `p`. -/
def before (ω : Clock n) (p : I) : SimpleGraph (Fin n) :=
  fromEdgeSet {e | ω e < p}

theorem before_le_at (ω : Clock n) (p : I) : before ω p ≤ graphAt ω p :=
  fun x y h => ⟨show ω s(x,y) ≤ p from le_of_lt h.1, h.2⟩

theorem at_le_before (ω : Clock n) {p q : I} (h : p < q) : graphAt ω p ≤ before ω q :=
  fun _ _ he => ⟨lt_of_le_of_lt he.1 h, he.2⟩

private def times (ω : Clock n) : Finset I := insert 0 (univ.image ω)

private theorem mem_times (ω : Clock n) (e : Sym2 (Fin n)) : ω e ∈ times ω :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))

/-- Just before any positive time the graph agrees with an earlier time slice. -/
theorem exists_same_before (ω : Clock n) {d : I} (hd : 0 < (d : ℝ)) :
    ∃ q : I, q < d ∧ graphAt ω q = before ω d := by
  let T := (times ω).filter (· < d)
  have hT : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, hd⟩⟩
  have hq := (mem_filter.mp (T.max'_mem hT)).2
  refine ⟨T.max' hT, hq, le_antisymm (at_le_before ω hq) ?_⟩
  intro u v h
  exact ⟨le_max' T _ (mem_filter.mpr ⟨mem_times ω s(u,v), h.1⟩), h.2⟩

private theorem first_time (ω : Clock n) (P : SimpleGraph (Fin n) → Prop)
    {p : I} (h : P (graphAt ω p)) :
    ∃ b, P (graphAt ω b) ∧ ∀ t, P (graphAt ω t) → b ≤ t := by
  classical
  let B := (times ω).filter fun r => P (graphAt ω r)
  have hB (t : I) (ht : P (graphAt ω t)) : ∃ r ∈ B, r ≤ t := by
    let T := (times ω).filter (· ≤ t)
    have hT : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, t.2.1⟩⟩
    obtain ⟨hm, hle⟩ := mem_filter.mp (T.max'_mem hT)
    have he : graphAt ω (T.max' hT) = graphAt ω t := by
      refine le_antisymm (graphAt_mono ω hle) ?_
      intro u v hu
      exact ⟨le_max' T _ (mem_filter.mpr ⟨mem_times ω s(u,v), hu.1⟩), hu.2⟩
    exact ⟨T.max' hT, mem_filter.mpr ⟨hm, he.symm ▸ ht⟩, hle⟩
  obtain ⟨r, hr, _⟩ := hB p h
  have hne : B.Nonempty := ⟨r, hr⟩
  refine ⟨B.min' hne, (mem_filter.mp (B.min'_mem hne)).2, fun t ht => ?_⟩
  obtain ⟨s, hs, hst⟩ := hB t ht
  exact (min'_le B s hs).trans hst

private theorem vanish_one (K : Type) [Field K] (ω : Clock n) (k : ℕ) :
    HZero K (cliqueFaces (graphAt ω 1) univ) k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine acyc_of_card_lt K fun s _ => ?_
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    omega
  · refine acyc_of_cone K (v := ⟨0, hn⟩) (fun s _ => ?_) _
    exact ⟨subset_univ _, fun x _ y _ h => ⟨(ω s(x,y)).2.2, h⟩⟩

/-- The inclusion criterion of Section 4 of arXiv:2209.05713. Every persistent interval
extends to birth and death times with vanishing maps across either endpoint. -/
theorem exists_endpoints {k n : ℕ} {K : Type} [Field K] (hk : 1 ≤ k)
    {ω : Clock n} (h0 : graphAt ω 0 = ⊥) {p q : I} (hpq : p ≤ q)
    (hz : Persists K k (graphAt ω p) (graphAt ω q)) :
    ∃ b d : I, 0 < (b : ℝ) ∧ b ≤ p ∧ q < d ∧
      Persists K k (graphAt ω b) (before ω d) ∧
      ¬ Persists K k (before ω b) (before ω d) ∧
      ¬ Persists K k (graphAt ω b) (graphAt ω d) := by
  obtain ⟨b, hb, hfirst⟩ := first_time ω (fun G => Persists K k G (graphAt ω q)) hz
  have hbp := hfirst p hz
  have hb0 : 0 < (b : ℝ) := by
    by_contra! h
    have he : b = 0 := Subtype.ext (le_antisymm h b.2.1)
    apply hb.not_hZero le_rfl (graphAt_mono ω (hbp.trans hpq))
    rw [he, h0]
    refine acyc_of_card_lt K fun s hs => ?_
    exact Nat.lt_succ_of_le ((card_le_one_iff_subsingleton.mpr hs.2.subsingleton).trans hk)
  have h1 : ¬ Persists K k (graphAt ω b) (graphAt ω 1) :=
    fun h => h.not_hZero (graphAt_mono ω b.2.2) le_rfl (vanish_one K ω k)
  obtain ⟨d, hd, hlast⟩ := first_time ω (fun G => ¬ Persists K k (graphAt ω b) G) h1
  have hqd : q < d := lt_of_not_ge fun h => hd (hb.restrict le_rfl (graphAt_mono ω h))
  refine ⟨b, d, hb0, hbp, hqd, ?_, ?_, hd⟩
  · obtain ⟨r, hr, he⟩ := exists_same_before ω (q.2.1.trans_lt hqd)
    rw [← he]
    exact by_contra fun h => hr.not_ge (hlast r h)
  · obtain ⟨r, hr, he⟩ := exists_same_before ω hb0
    rw [← he]
    exact fun h => hr.not_ge (hfirst r (h.restrict le_rfl (at_le_before ω hqd)))

end TopComb.CliquePersistence
