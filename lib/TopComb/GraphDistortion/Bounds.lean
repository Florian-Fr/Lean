module

public import TopComb.GraphDistortion.LeafMap

/-! # Equality and fractional bounds in finite metric graphs -/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

variable {X E : Type*} [MetricSpace X] [IsGeodesicSpace X] [CompactSpace X]
    [Nonempty X] {S L K : Set X} {c : ℝ≥0∞}

private theorem fractional
    (hk : ∀ (f : X → X) (δ r : ℝ), Approx f δ → δ < 2*r → 0 < r → ENNReal.ofReal r < c →
      ∀ x ∈ noncut X, x ∉ L → x ∈ tube (f '' K) r) :
    min (min (min (gap S / 2) (leafLength L K / 4)) (separation L / 2)) c ≤
      correspondenceEGHDist X S := by
  by_contra! h
  obtain ⟨r,hr,h₁,h₂⟩ := between h
  simp only [lt_min_iff] at h₂
  have hu := ENNReal.mul_lt_of_lt_div h₂.1.1.2
  have hs := ENNReal.mul_lt_of_lt_div h₂.1.2
  have hd := ENNReal.mul_lt_of_lt_div h₂.1.1.1
  rw [mul_comm,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4),
    leafLength,lt_iSup_iff] at hu
  obtain ⟨t,ht⟩ := hu
  obtain ⟨hT,ht'⟩ := lt_iSup_iff.mp ht
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at ht'
  rw [mul_comm,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul zero_le_two] at hs hd
  obtain ⟨δ,_,hδ,⟨R⟩⟩ := match_of_lt h₁
  obtain ⟨f,hf,hf'⟩ := R.select
  have hh := hf'.fractional hδ hr hT ht' hs (hk f δ r hf' hδ hr h₂.2)
  refine hd.not_ge (gap_le fun x => ?_)
  obtain ⟨_,⟨y,_,rfl⟩,hy⟩ : x ∈ tube (f '' univ) (2*r) := by rw [hh]; trivial
  exact ⟨_,hf y,hy.le⟩

/-- Theorem 7.3. In a tree the non-cut locus is the set of leaves. -/
theorem tree_fractional (S : Set X) :
    min (min (gap S / 2) (leafLength (noncut X) ∅ / 4)) (separation (noncut X) / 2) ≤
      correspondenceEGHDist X S := by
  simpa using fractional (L := noncut X) (K := ∅) (S := S) (c := ⊤)
    (fun _ _ _ _ _ _ _ _ hx hn => (hn hx).elim)

variable [Fintype E] {G : Core X E}

/-- Theorem 6.11, including the case of empty boundary. -/
theorem graph_equality (hg : G.Graph)
    (hl : (leaves X).Nonempty → boundaryGap (leaves X) S < gap S)
    (hd : correspondenceEGHDist X S < G.shortest / 24) :
    correspondenceEGHDist X S = gap S := by
  refine (gh_le_gap S).antisymm (le_of_not_gt fun hn => ?_)
  have hb : boundaryGap (leaves X) S < gap S := by
    by_cases he : (leaves X).Nonempty
    · exact hl he
    rw [not_nonempty_iff_eq_empty.mp he,boundaryGap]
    simpa using (bot_le.trans_lt hn : (0:ℝ≥0∞) < gap S)
  -- A cut point outside the tube would force some leaf outside along the missing side.
  have half : ∀ r : ℝ, 0 < r → correspondenceEGHDist X S < ENNReal.ofReal r →
      ENNReal.ofReal r < G.shortest / 24 → ∀ x ∈ noncut X, x ∉ leaves X → x ∈ tube S r := by
    intro r hr hgh he x hx hn'
    obtain ⟨δ,_,hδ,⟨R⟩⟩ := match_of_lt hgh
    obtain ⟨f,hf,hf'⟩ := R.select
    obtain ⟨_,⟨y,_,rfl⟩,hy⟩ := hf'.core hδ hr G hg.spans he x hx (fun h => hn' (hg.ends h))
    exact ⟨_,hf y,hy⟩
  obtain ⟨u,hu,hgu,hu'⟩ := between (lt_min hn hd)
  obtain ⟨r,hr,hh,hr'⟩ := between (max_lt (lt_min_iff.mp hu').1 hb)
  obtain ⟨hru,hbr⟩ := max_lt_iff.mp hh
  obtain ⟨δ,_,hδ,⟨R⟩⟩ := match_of_lt (hgu.trans hru)
  obtain ⟨x,hx⟩ := R.left (Classical.arbitrary X)
  refine hr'.not_ge (tube_gap (fills (R.connected hδ) ⟨x,into_tube hr (R.mem hx)⟩ ?_))
  intro z hz
  by_cases hm : z ∈ leaves X
  · exact covered_leaves hbr hm
  obtain ⟨y,hy,he⟩ := half u hu hgu (lt_min_iff.mp hu').2 z hz hm
  exact ⟨y,hy,he.trans ((ENNReal.ofReal_lt_ofReal_iff hr).mp hru)⟩

/-- Theorem 7.5. No hypothesis on the sampling of the leaves. -/
theorem graph_fractional (hg : G.Graph) (S : Set X) :
    min (min (min (gap S / 2) (leafLength (leaves X) G.base / 4))
      (separation (leaves X) / 2)) (G.shortest / 24) ≤ correspondenceEGHDist X S :=
  fractional fun _ _ _ hf hδ hr hd x hx hn =>
    hf.core hδ hr G hg.spans hd x hx (fun h => hn (hg.ends h))

end TopComb.GraphDistortion
