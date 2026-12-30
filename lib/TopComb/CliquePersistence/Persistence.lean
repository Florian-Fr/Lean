module

public import TopComb.CliquePersistence.Process
public import TopComb.Simplicial.Homology.FlagVanishing
public import TopComb.Simplicial.OrientedChains

/-!
# Multiplicative persistence in a clique complex filtration

The inclusion criterion of Section 4 of arXiv:2209.05713 is expressed both on chains and as
nonvanishing of the induced map on simplicial homology. A vanishing group anywhere between
two times rules out persistence across the corresponding interval.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open SetChain Finset unitInterval

variable (K : Type) [Field K] (k : ℕ) {n : ℕ}

/-- A cycle in the first complex which does not bound in the second. -/
def Persists (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ z, supp K (cliqueFaces G univ) (k + 1) z ∧ bd K z = 0 ∧
    ¬ ∃ y, supp K (cliqueFaces H univ) (k + 2) y ∧ bd K y = z

variable {K k} {G H L : SimpleGraph (Fin n)}

private theorem supp_mono {j : ℕ} {z : Finset (Fin n) →₀ K} (h : G ≤ H)
    (hz : supp K (cliqueFaces G univ) j z) : supp K (cliqueFaces H univ) j z := by
  refine (supp_iff K).mpr fun s hs => ?_
  obtain ⟨⟨hsub, hc⟩, hcard⟩ := (supp_iff K).mp hz s hs
  exact ⟨⟨hsub, fun _ ha _ hb hne => h (hc ha hb hne)⟩, hcard⟩

/-- The map induced by the inclusion of two clique complexes. -/
def inclusion (K : Type) [Field K] (k : ℕ) (h : G ≤ H) :
    RedHom K (cliqueFaces G univ) k →ₗ[K] RedHom K (cliqueFaces H univ) k :=
  RedHom.map Function.injective_id (fun s hs => by
    rw [image_id]
    exact ⟨hs.1, fun _ ha _ hb hne => h (hs.2 ha hb hne)⟩) k

/-- The nonzero inclusion map criterion of Section 4 of arXiv:2209.05713.
In positive degrees reduced simplicial homology agrees with ordinary homology. -/
theorem persists_iff_inclusion_ne_zero (h : G ≤ H) :
    Persists K k G H ↔ inclusion K k h ≠ 0 := by
  have he (z : cycles K (cliqueFaces G univ) k) :
      inclusion K k h (homClass K _ k z) = 0 ↔
      ∃ y, supp K (cliqueFaces H univ) (k + 2) y ∧ bd K y = z.val := by
    rw [inclusion, RedHom.map_homClass, homClass_eq_zero_iff]
    change chainMap K id z.val ∈ boundaries K (cliqueFaces H univ) k ↔ _
    rw [chainMap_id]
    rfl
  constructor
  · rintro ⟨z, hz, hb, hn⟩ h0
    exact hn ((he ⟨z, hz, hb⟩).mp (by rw [h0]; rfl))
  · intro hn
    by_contra hp
    apply hn
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := homClass_surjective k x
    apply (he z).mpr
    by_contra hy
    exact hp ⟨z, z.property.1, z.property.2, hy⟩

theorem Persists.not_hZero (hz : Persists K k G H) (h₁ : G ≤ L) (h₂ : L ≤ H) :
    ¬ HZero K (cliqueFaces L univ) k := by
  rintro h0
  obtain ⟨z, hs, hb, hn⟩ := hz
  obtain ⟨y, hy, hby⟩ := h0 z (supp_mono h₁ hs) hb
  exact hn ⟨y, supp_mono h₂ hy, hby⟩

theorem Persists.restrict {G' H' : SimpleGraph (Fin n)} (hz : Persists K k G H)
    (h₁ : G ≤ G') (h₂ : H' ≤ H) : Persists K k G' H' := by
  obtain ⟨z, hs, hb, hn⟩ := hz
  refine ⟨z, supp_mono h₁ hs, hb, ?_⟩
  rintro ⟨y, hy, hby⟩
  exact hn ⟨y, supp_mono h₂ hy, hby⟩

/-- Attained ratios of times for which the map on homology is nonzero. -/
def ratios (K : Type) [Field K] (k : ℕ) (ω : Clock n) : Set ℝ :=
  {r | ∃ p q : I, 0 < (p : ℝ) ∧ p ≤ q ∧
    Persists K k (graphAt ω p) (graphAt ω q) ∧ (q : ℝ) / p = r}

/-- Maximal multiplicative persistence, Section 4 of arXiv:2209.05713.
The supremum allows a class to die exactly at its death time. The empty supremum is zero. -/
def maximalPersistence (K : Type) [Field K] (k : ℕ) (ω : Clock n) : ℝ :=
  sSup (ratios K k ω)

/-- Persistence across two times gives a lower bound whenever the ratios are bounded. -/
theorem le_maximalPersistence {ω : Clock n} {p q : I} (hp : 0 < (p : ℝ)) (hpq : p ≤ q)
    (hz : Persists K k (graphAt ω p) (graphAt ω q)) (hb : BddAbove (ratios K k ω)) :
    (q : ℝ) / p ≤ maximalPersistence K k ω :=
  le_csSup hb ⟨p, q, hp, hpq, hz, rfl⟩

theorem maximalPersistence_le {ω : Clock n} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ r ∈ ratios K k ω, r ≤ b) : maximalPersistence K k ω ≤ b := by
  unfold maximalPersistence
  rcases (ratios K k ω).eq_empty_or_nonempty with he | hne
  · rwa [he, Real.sSup_empty]
  · exact csSup_le hne h

end TopComb.CliquePersistence
