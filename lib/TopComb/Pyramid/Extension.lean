module

public import TopComb.Pyramid.Adapted

/-!
# Compatible relative lifts along a chain

Choose lifts backwards along the relative half of the path. Any error
at the next stage comes from the fixed ambient group, so it can be
subtracted before applying the persistence map.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {f : X → ℝ} {s : ℕ → ℝ} {i j a b l r n : ℕ}
open TopComb.BandPairs

variable {hs : Monotone s} (G : Grid k β f hs n) {p : ℕ}

namespace Grid

/-- Compatibility along the relative sequence, indexed in reverse order. -/
def Follows (F : Relative k β f hs n i) (E : Relative k β f hs n j) (h : i ≤ j) :=
  ∀ p, Carries (E p) (F p) (grow k p f (hs (Nat.zero_le i)) (hs h) (s n))

theorem lift_target {hi : i ≤ n} {F : Relative k β f hs n i} (hF : G.Adapted hi F)
    (h : i ≤ j) (hj : j ≤ n) (p : ℕ) (z : I) (hz : (β z).lost p n j) :
    connect k p f (hs (Nat.zero_le i)) (s n) ((F (p+1)).vec z) =
      inc k p f (hs h) (le_refl (s n)) ((G.upper hj p).vec z) := by
  have hv : Carries (G.upper hj p) (G.upper hi p)
      (inc k p f (hs h) (le_refl (s n))) := G.maps hj h le_rfl le_rfl p
  rw [hF.lift,hv z hz.1]
  by_cases hu : (β z).atBand p i n
  · exact ite_eq_left (show (β z).lost p n i from ⟨hu,hz.2⟩)
  rw [ite_eq_right (fun hl : (β z).lost p n i => hu hl.1),(G.upper hi p).off hu]

theorem extend {hi : i ≤ n} {F : Relative k β f hs n i} (hF : G.Adapted hi F)
    (h : i ≤ j) (hj : j ≤ n) :
    ∃ E : Relative k β f hs n j, G.Adapted hj E ∧ Follows F E h := by
  let P (p : ℕ) (z : I) (x : Rel k (p+1) f (hs (Nat.zero_le j)) (s n)) :=
    grow k (p+1) f (hs (Nat.zero_le i)) (hs h) (s n) x = (F (p+1)).vec z
  have hp (p z) (hz : (β z).lost p n j) : ∃ x,
      connect k p f (hs (Nat.zero_le j)) (s n) x = (G.upper hj p).vec z ∧ P p z x := by
    let ha := hs (Nat.zero_le i)
    exact adjust (exact_rel k p f (ha.trans (hs h)) (s n)) (exact_rel k p f ha (s n))
      (grow_fromFull k (p+1) f ha (hs h) (s n)) (connect_grow k p f ha (hs h) (s n))
      (G.kernel_label hj p z hz) (G.lift_target hF h hj p z hz)

  obtain ⟨E,hE,hP⟩ := G.build hj P hp
  refine ⟨E,hE,?_⟩
  intro p z hz
  by_cases hu : (β z).atBand p 0 n
  · rw [← hE.proj p z hu,← hF.proj p z hu]
    exact LinearMap.congr_fun (grow_fromFull k p f (hs (Nat.zero_le i)) (hs h) (s n)) _
  cases p with
  | zero => exact (hu hz.1).elim
  | succ p => exact hP p z (hz.resolve_left fun h => hu h.1)

/-- A compatible family of bases, with one arrow between successive cuts. -/
structure Chain where
  /-- Relative groups at the sampled cuts. -/
  stage : ∀ i, i ≤ n → Relative k β f hs n i
  adapted : ∀ i hi, G.Adapted hi (stage i hi)
  step : ∀ i (h : i+1 ≤ n), Follows (stage i (by omega)) (stage (i+1) h) (Nat.le_succ i)

end Grid

end TopComb.Pyramid
