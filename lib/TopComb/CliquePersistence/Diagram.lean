module

public import TopComb.CliquePersistence.Endpoints

/-!
# The maximum over persistence diagram points

For the finite filtration determined by the arrival times, the support of the diagram
is the set of jumps of the death kernel filtered by birth time. The ratio of the two
endpoints need not be attained by a nonzero inclusion, because the class has died at
the second endpoint. The maximum over diagram points nevertheless equals the supremum
over nonzero inclusions.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open MeasureTheory SetChain SimpleGraph unitInterval

variable {K : Type} [Field K] {n k : ℕ}

section

variable {A B C D : SimpleGraph (Fin n)}

/-- Positive multiplicity at a birth and a death. The graphs are those just before
birth, at birth, just before death and at death, respectively. A class from the birth
stage dies at the last step, and just before death has no representative from the
stage preceding birth. -/
def Jump (K : Type) [Field K] (k : ℕ) (h : A ≤ B) (i : B ≤ C) (j : C ≤ D) : Prop :=
  ∃ x, inclusion K k i x ∉ LinearMap.range (inclusion K k (h.trans i)) ∧
    inclusion K k (i.trans j) x = 0

theorem Jump.persists {h : A ≤ B} {i : B ≤ C} {j : C ≤ D} (hx : Jump K k h i j) :
    Persists K k B C := by
  obtain ⟨x, hx, _⟩ := hx
  refine (persists_iff_inclusion_ne_zero i).mpr fun e => hx ?_
  rw [e]
  exact Submodule.zero_mem _

theorem jump_of_extremal (h : A ≤ B) (i : B ≤ C) (j : C ≤ D)
    (hz : Persists K k B C) (ha : ¬ Persists K k A C) (hd : ¬ Persists K k B D) :
    Jump K k h i j := by
  have hi := (persists_iff_inclusion_ne_zero i).mp hz
  have h₁ : inclusion K k (h.trans i) = 0 :=
    not_ne_iff.mp fun e => ha ((persists_iff_inclusion_ne_zero _).mpr e)
  have h₂ : inclusion K k (i.trans j) = 0 :=
    not_ne_iff.mp fun e => hd ((persists_iff_inclusion_ne_zero _).mpr e)
  obtain ⟨x, hx⟩ : ∃ x, inclusion K k i x ≠ 0 := by
    by_contra! hzero
    exact hi (LinearMap.ext hzero)
  refine ⟨x, ?_, by rw [h₂]; rfl⟩
  rintro ⟨y, hy⟩
  rw [h₁] at hy
  exact hx hy.symm

end

section

variable {ω : Clock n}

private theorem ratio_bound {b d : I} (hb : 0 < (b : ℝ)) (hbd : b < d)
    (h : ∀ t : I, b ≤ t → t < d → Persists K k (graphAt ω b) (graphAt ω t))
    (hu : BddAbove (ratios K k ω)) :
    (d : ℝ) / b ≤ maximalPersistence K k ω := by
  by_contra! hx
  have hlt := (lt_div_iff₀ hb).mp hx
  obtain ⟨r, hr, hd⟩ := exists_between (max_lt (show (b : ℝ) < d from hbd) hlt)
  have hbr := lt_of_le_of_lt (le_max_left _ _) hr
  let t : I := ⟨r, hb.le.trans hbr.le, hd.le.trans d.property.2⟩
  have he := le_maximalPersistence hb (show b ≤ t from hbr.le) (h t hbr.le hd) hu
  exact ((div_le_iff₀ hb).mp he).not_gt (lt_of_le_of_lt (le_max_right _ _) hr)

theorem Jump.change {A B C D : SimpleGraph (Fin n)}
    {h : A ≤ B} {i : B ≤ C} {j : C ≤ D} (hx : Jump K k h i j) :
    A ≠ B ∧ C ≠ D := by
  obtain ⟨x, hx, hz⟩ := hx
  constructor
  · rintro rfl
    exact hx ⟨x, rfl⟩
  · rintro rfl
    exact hx ⟨0, (map_zero _).trans hz.symm⟩


/-- Support of the degree-`k` persistence diagram at positive birth times. -/
def diagram (K : Type) [Field K] (k : ℕ) (ω : Clock n) : Set (I × I) :=
  {z | 0 < (z.1 : ℝ) ∧ ∃ h : z.1 < z.2,
    Jump K k (before_le_at ω z.1) (at_le_before ω h) (before_le_at ω z.2)}

theorem finite_diagram (K : Type) [Field K] (k : ℕ) (ω : Clock n) : (diagram K k ω).Finite := by
  have hh (p : I) (hp : before ω p ≠ graphAt ω p) : p ∈ Set.range ω := by
    by_contra he
    apply hp
    refine le_antisymm (before_le_at _ _) fun u v huv => ?_
    exact ⟨lt_of_le_of_ne huv.1 (fun h => he ⟨s(u,v), h⟩), huv.2⟩
  refine ((Set.finite_range ω).prod (Set.finite_range ω)).subset ?_
  rintro ⟨b,d⟩ ⟨_, _, hj⟩
  exact ⟨hh _ hj.change.1, hh _ hj.change.2⟩

/-- Ratios at the diagram points, adjoining zero for the empty diagram. -/
def endpointRatios (K : Type) [Field K] (k : ℕ) (ω : Clock n) : Set ℝ :=
  insert 0 ((fun z : I × I => (z.2 : ℝ) / z.1) '' diagram K k ω)

theorem ratio_lt_endpoint (hk : 1 ≤ k) (h0 : graphAt ω 0 = ⊥) {r : ℝ}
    (hr : r ∈ ratios K k ω) : ∃ y ∈ endpointRatios K k ω, r < y := by
  obtain ⟨p, q, hp, hpq, hz, rfl⟩ := hr
  obtain ⟨b, d, hb, hbp, hqd, hz', ha, hd⟩ := exists_endpoints hk h0 hpq hz
  have hbd := lt_of_le_of_lt (hbp.trans hpq) hqd
  refine ⟨(d : ℝ) / b, Set.mem_insert_of_mem _ ⟨(b,d), ⟨hb, hbd, ?_⟩, rfl⟩, ?_⟩
  · exact jump_of_extremal _ _ _ hz' ha hd
  · exact lt_of_lt_of_le (div_lt_div_of_pos_right (show (q : ℝ) < d from hqd) hp)
      (div_le_div_of_nonneg_left d.property.1 hb hbp)

/-- The maximum ratio over diagram points equals the supremum over nonzero
inclusion maps, with zero assigned to an empty diagram. Simultaneous arrivals are allowed. -/
theorem isGreatest_endpointRatios (K : Type) [Field K] (hk : 1 ≤ k)
    (h0 : graphAt ω 0 = ⊥) :
    IsGreatest (endpointRatios K k ω) (maximalPersistence K k ω) := by
  have hfin : (endpointRatios K k ω).Finite := ((finite_diagram K k ω).image _).insert _
  have h0' : 0 ∈ endpointRatios K k ω := Set.mem_insert _ _
  have hm := Set.Nonempty.isGreatest_csSup ⟨_, h0'⟩ hfin
  have hu : ∀ r ∈ ratios K k ω, r ≤ sSup (endpointRatios K k ω) := by
    intro r hr
    obtain ⟨y, hy, hlt⟩ := ratio_lt_endpoint hk h0 hr
    exact hlt.le.trans (hm.2 hy)
  have hl : 0 ≤ maximalPersistence K k ω := by
    rcases (ratios K k ω).eq_empty_or_nonempty with he | ⟨r, hr⟩
    · rw [maximalPersistence, he, Real.sSup_empty]
    · have hle := le_csSup (show BddAbove (ratios K k ω) from ⟨_, hu⟩) hr
      obtain ⟨p, q, hp, _, _, rfl⟩ := hr
      exact (div_nonneg q.property.1 hp.le).trans hle
  suffices he : maximalPersistence K k ω = sSup (endpointRatios K k ω) by rwa [he]
  refine le_antisymm (maximalPersistence_le (hm.2 h0') hu) ?_
  have hx := hm.1
  change _ ∈ insert (0 : ℝ) _ at hx
  rcases hx with h | ⟨⟨b, d⟩, ⟨hb, hbd, hj⟩, he⟩
  · rwa [h]
  · rw [← he]
    exact ratio_bound hb hbd
      (fun t _ ht => hj.persists.restrict le_rfl (at_le_before ω ht)) ⟨_, hu⟩

/-- The diagram maximum and the nonzero-inclusion definition agree almost surely. -/
theorem ae_isGreatest_endpointRatios (K : Type) [Field K] (n : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂law n, IsGreatest (endpointRatios K k ω) (maximalPersistence K k ω) := by
  have h : ∀ᵐ G ∂(law n).map (fun ω => graphAt ω 0), G = ⊥ := by
    rw [map_graphAt, binomialRandom_zero]
    simp
  filter_upwards [ae_of_ae_map (measurable_graphAt _).aemeasurable h] with ω hω
  exact isGreatest_endpointRatios K hk hω

end
end TopComb.CliquePersistence
