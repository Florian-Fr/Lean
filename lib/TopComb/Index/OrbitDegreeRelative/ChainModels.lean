module

public import TopComb.Index.OrbitDegreeCorollaries.ChainCoefficients

/-!
# Normal models for a chain with conditions on one chart

Let `H 0 ⊇ … ⊇ H n` be normal subgroups of a subgroup `L` of a finite group, and let `T` be the
representation of a linear chart for `L`.

* `TopComb.OrbitDegree.LinearTube.exists_normalModel_chain_of_vectors`: normal models for the groups
  `H j` in this chart with multiplicative coefficients, if the dimensions of the fixed spaces of the
  isotropy groups of the vectors of the chart satisfy the conditions of
  `TopComb.OrbitDegree.LinearTube.IsTube.exists_normalModel_chain`.

The conditions concern the vectors of the chart, and not all points of the manifold. This form is
used for the relative version of Corollary 3.10 of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (1996, pp. 53 and 54).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegree

variable {G : Type*} [Group G] [Finite G] {M T V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- **Normal models for a chain of subgroups**, with conditions on one chart. Let `H 0 ⊇ … ⊇ H n` be
normal subgroups of `L`, let the dimension of the fixed space of each `H j` in the chart for `L` be
one less than that in `V`, and let `dim T^J + 1 ≤ dim V^J` for the isotropy groups `J` in `L` of the
vectors of the chart, and `dim V^{JK} ≤ dim T^{JK} + 1` for each `K = H j` which is not contained in
`J`. There are normal models `D j` for the groups `H j` in the chart, such that
`α(H (j+1), H (j+1)) α(H j, P) = α(H (j+1), P) α(H j, H (j+1))` for the subgroups `P` of
`H (j+1)`. -/
theorem LinearTube.exists_normalModel_chain_of_vectors (τ : LinearTube M T L a) {n : ℕ}
    (H : Fin (n + 1) → Subgroup G) (hH : Antitone H) (hL : ∀ j, H j ≤ L)
    (hn : ∀ j, ((H j).subgroupOf L).Normal)
    (hdim : ∀ j, finrank ℝ (τ.restrict (hL j)).fix + 1 = finrank ℝ (fixedVec ρ (H j)))
    (h : ∀ (t : T) (J : Subgroup G), (∀ g, g ∈ J ↔ ∃ hg : g ∈ L, τ.rep ⟨g, hg⟩ t = t) →
      finrank ℝ (τ.fixAt J 1) + 1 ≤ finrank ℝ (fixedVec ρ J) ∧ ∀ j, ¬ H j ≤ J →
        finrank ℝ (fixedVec ρ (J ⊔ H j)) ≤ finrank ℝ (τ.fixAt (J ⊔ H j) 1) + 1) :
    ∃ D : ∀ j, NormalModel (τ.restrict (hL j)) ρ, ∀ (j : Fin n) {P : Subgroup G}
      (r : FixedRow ρ M P) (r' : FixedRow ρ M (H j.succ))
      (h₁ : ∀ g ∈ H j.succ, (1 : G)⁻¹ * g * 1 ∈ H j.succ)
      (h₂ : ∀ g ∈ H j.succ, (1 : G)⁻¹ * g * 1 ∈ H j.castSucc)
      (h₃ : ∀ g ∈ P, (1 : G)⁻¹ * g * 1 ∈ H j.succ)
      (h₄ : ∀ g ∈ P, (1 : G)⁻¹ * g * 1 ∈ H j.castSucc),
      r'.coeff (D j.succ) h₁ * r.coeff (D j.castSucc) h₄ =
        r.coeff (D j.succ) h₃ * r'.coeff (D j.castSucc) h₂ := by
  -- the inequality of the dimensions
  have hstep (j : Fin (n + 1)) (t : T) (J : Subgroup L) (hJ : ∀ l, l ∈ J ↔ τ.rep l t = t)
      (hKJ : ¬ (H j).subgroupOf L ≤ J) :
      finrank ℝ (fixedVec τ.rep J) +
          finrank ℝ (fixedVec (ρ.comp L.subtype) (J ⊔ (H j).subgroupOf L)) ≤
        finrank ℝ (fixedVec (ρ.comp L.subtype) J) +
          finrank ℝ (fixedVec τ.rep (J ⊔ (H j).subgroupOf L)) := by
    have hJL : J.map L.subtype ≤ L := Subgroup.map_subtype_le J
    have hJJ : (J.map L.subtype).subgroupOf L = J :=
      Subgroup.comap_map_eq_self_of_injective L.subtype_injective J
    have hT (N : Subgroup G) : fixedVec τ.rep (N.subgroupOf L) = τ.fixAt N 1 := by
      ext v
      refine forall_congr' fun l => ?_
      have : l ∈ N.subgroupOf L ↔ (1 : G) * l * 1⁻¹ ∈ N := by simp [Subgroup.mem_subgroupOf]
      exact imp_congr this Iff.rfl
    have hV {N : Subgroup G} (hN : N ≤ L) :
        fixedVec (ρ.comp L.subtype) (N.subgroupOf L) = fixedVec ρ N := Submodule.ext fun v =>
      ⟨fun h g hg => h ⟨g, hN hg⟩ hg, fun h l hl => h l hl⟩
    obtain ⟨h₁, h₂⟩ := h t (J.map L.subtype) fun g => by
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨l.2, (hJ l).mp hl⟩
      · rintro ⟨hg, h₁⟩
        exact ⟨⟨g, hg⟩, (hJ _).mpr h₁, rfl⟩
    have h₃ := h₂ j fun h₁ => hKJ fun l hl => by
      obtain ⟨l', hl', h₂⟩ := h₁ hl
      exact Subtype.ext h₂ ▸ hl'
    have hsup : J ⊔ (H j).subgroupOf L = (J.map L.subtype ⊔ H j).subgroupOf L := by
      rw [Subgroup.subgroupOf_sup hJL (hL j), hJJ]
    have h₄ : fixedVec τ.rep J = τ.fixAt (J.map L.subtype) 1 := by rw [← hT, hJJ]
    have h₅ : fixedVec (ρ.comp L.subtype) J = fixedVec ρ (J.map L.subtype) := by
      rw [← hV hJL, hJJ]
    rw [hsup, hT, hV (sup_le hJL (hL j)), h₄, h₅]
    omega
  -- the chain in the opposite order
  let κ (i : ℕ) : Fin (n + 1) := ⟨n - i, by omega⟩
  let P (i : ℕ) : Subgroup L := (H (κ i)).subgroupOf L
  have hP : Monotone P := fun i k hik => Subgroup.comap_mono (hH (by
    change n - k ≤ n - i
    omega))
  obtain ⟨c, hc, hc'⟩ := LinearTube.exists_isNormalMap_seq (τ := τ) (ρ := ρ) P (fun i => hn (κ i))
    hP fun i t J hJ hKJ => hstep (κ i) t J hJ hKJ
  have hκ (j : Fin (n + 1)) : κ (n - j) = j := Fin.ext (by
    change n - (n - (j : ℕ)) = j
    omega)
  have hcj (j : Fin (n + 1)) : τ.IsNormalMap ρ ((H j).subgroupOf L) (c (n - j)) := by
    have := hc (n - j)
    change τ.IsNormalMap ρ ((H (κ (n - j))).subgroupOf L) _ at this
    rwa [hκ] at this
  refine ⟨fun j => (hcj j).model (hL j) (hdim j), fun j S r r' h₁ h₂ h₃ h₄ => ?_⟩
  refine r.coeff_mul_coeff_eq (τ := τ.restrict (hL j.castSucc)) (hH (Fin.castSucc_lt_succ).le) r'
    ((hcj j.castSucc).model (hL _) (hdim _)) ((hcj j.succ).model (hL _) (hdim _)) (fun t => ?_)
    h₁ h₂ h₃ h₄
  have h₅ : n - (j.castSucc : ℕ) = n - (j.succ : ℕ) + 1 := by
    have := j.2
    change n - (j : ℕ) = n - ((j : ℕ) + 1) + 1
    omega
  have h₆ := hc' (n - (j.succ : ℕ)) t
  rw [← h₅] at h₆
  refine h₆.trans ?_
  have h₇ : fixedVec τ.rep (P (n - (j.succ : ℕ))) = (τ.restrict (hL j.succ)).fix := by
    change fixedVec τ.rep ((H (κ (n - (j.succ : ℕ)))).subgroupOf L) = _
    rw [hκ]
    exact Submodule.ext fun v => ⟨fun h k _ => h (Subgroup.inclusion (hL j.succ) k) k.2,
      fun h l hl => h ⟨l, hl⟩ (Subgroup.mem_top _)⟩
  rw [h₇]
  rfl

end TopComb.OrbitDegree
