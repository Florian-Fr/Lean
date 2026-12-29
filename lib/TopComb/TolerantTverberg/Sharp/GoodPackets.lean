module

public import TopComb.TolerantTverberg.Sharp.PacketScales
public import TopComb.VCDimension.CleanTraces

/-!
# Packets on which most color fibers are constant

A probability distribution `μ` on a finite set of words `g i` with marked sets `T i` and a set `U`
of sites are given, together with a word `b` from which the words deviate rarely on average. If the
expected number of clean profiles of `l` sampled words is at most
`C₂ (l ^ (d - 1) + l ^ d ξ ^ lam)` for the sites with exceptional and deviation probabilities at
most `ξ` in total, then almost all sites of `U` can be grouped into disjoint packets of `J` sites
such that most color fibers `{v | g i v = a}` contain or miss each packet.

* `exists_separated_subset`, `exists_subset_card_eq_of_separated`: maximal separated sets; if they
  are small, then a ball contains many points;
* `half_card_separated_sites_le`: a separated set of sites is small; sites are the rows and words
  are the tests of Lemma 5.1 of the source;
* `exists_packet`: one packet among the remaining sites;
* `exists_disjoint_packets`: the greedy choice;
* `exists_packets`: all packets, with a bound for the sum of the probabilities that the fiber is
  not constant on a packet.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.2.
-/

@[expose] public section

open Finset TopComb.VCDimension

namespace TopComb.TolerantTverberg

/-! ### Balls and the greedy choice -/

/-- A maximal `δ`-separated subset `S` of `Y`: every point of `Y` has distance less than `δ` from a
point of `S`. -/
theorem exists_separated_subset {V : Type*} [DecidableEq V] (Y : Finset V) {δ : ℝ}
    (ρ : V → V → ℝ) (hρ0 : ∀ v, ρ v v < δ) (hρ : ∀ u v, ρ u v = ρ v u) :
    ∃ S ⊆ Y, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ ρ u v) ∧ ∀ v ∈ Y, ∃ c ∈ S, ρ c v < δ := by
  classical
  let 𝒮 : Finset (Finset V) := {S ∈ Y.powerset | ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ ρ u v}
  obtain ⟨S, hS, hmax⟩ := 𝒮.exists_max_image card ⟨∅, by simp [𝒮]⟩
  obtain ⟨hSY, hSsep⟩ := mem_filter.1 hS
  have hSY := mem_powerset.1 hSY
  refine ⟨S, hSY, hSsep, fun v hv => ?_⟩
  by_cases hvS : v ∈ S
  · exact ⟨v, hvS, hρ0 v⟩
  by_contra hno
  have hno' : ∀ c ∈ S, δ ≤ ρ c v := fun c hc => by
    by_contra h
    exact hno ⟨c, hc, not_le.1 h⟩
  have h2 := hmax (insert v S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hv hSY), ?_⟩)
  · rw [card_insert_of_notMem hvS] at h2
    omega
  · intro u hu w hw huw
    rcases mem_insert.1 hu with hu' | hu'
    · rcases mem_insert.1 hw with hw' | hw'
      · exact absurd (hu'.trans hw'.symm) huw
      · rw [hu', hρ]
        exact hno' w hw'
    · rcases mem_insert.1 hw with hw' | hw'
      · rw [hw']
        exact hno' u hu'
      · exact hSsep u hu' w hw' huw

/-- If every `δ`-separated subset of `Y` has fewer than `#Y / J` points, then some ball of radius
`δ` contains `J` points of `Y`. -/
theorem exists_subset_card_eq_of_separated {V : Type*} [DecidableEq V] {Y : Finset V} {J : ℕ}
    {δ : ℝ} (ρ : V → V → ℝ) (hρ0 : ∀ v, ρ v v < δ) (hρ : ∀ u v, ρ u v = ρ v u)
    (hsep : ∀ S ⊆ Y, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ ρ u v) → #S * J < #Y) :
    ∃ c, ∃ p ⊆ Y, #p = J ∧ ∀ v ∈ p, ρ c v < δ := by
  classical
  obtain ⟨S, hSY, hSsep, hcov⟩ := exists_separated_subset Y ρ hρ0 hρ
  by_contra hcon
  have h1 : ∀ c ∈ S, #{v ∈ Y | ρ c v < δ} ≤ J := fun c _ => by
    by_contra h
    obtain ⟨p, hp, hpJ⟩ := exists_subset_card_eq (not_le.1 h).le
    exact hcon ⟨c, p, hp.trans (filter_subset _ _), hpJ, fun v hv => (mem_filter.1 (hp hv)).2⟩
  refine absurd (hsep S hSY hSsep) (not_lt.2 (le_trans (card_le_card fun v hv => ?_)
    (card_biUnion_le_card_mul S (fun c => {v ∈ Y | ρ c v < δ}) J h1)))
  obtain ⟨c, hc, hcv⟩ := hcov v hv
  exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hv, hcv⟩⟩

/-- **The greedy choice.** If every set `X ⊆ U` of at least `J` points contains a packet of `J`
points with cost at most `β #X`, then there are disjoint packets that cover all but fewer than `J`
points of `U`, with total cost at most `∑_{w = 1}^{#U} β w`. -/
theorem exists_disjoint_packets {V : Type*} [DecidableEq V] {J : ℕ} (hJ : 1 ≤ J) {β : ℕ → ℝ}
    (hβ : ∀ w, 0 ≤ β w) (cost : Finset V → ℝ) (U : Finset V)
    (h : ∀ X ⊆ U, J ≤ #X → ∃ p ⊆ X, #p = J ∧ cost p ≤ β #X) :
    ∃ 𝒬 : Finset (Finset V), (∀ p ∈ 𝒬, p ⊆ U ∧ #p = J) ∧
      (∀ p ∈ 𝒬, ∀ p' ∈ 𝒬, p ≠ p' → Disjoint p p') ∧ #(U \ 𝒬.biUnion id) < J ∧
      ∑ p ∈ 𝒬, cost p ≤ ∑ w ∈ Icc 1 #U, β w := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases Nat.lt_or_ge #U J with hU | hU
    · exact ⟨∅, by simp, by simp, by simpa using hU, by simpa using sum_nonneg fun w _ => hβ w⟩
    obtain ⟨p, hpU, hpJ, hpc⟩ := h U Subset.rfl hU
    have hpne : p.Nonempty := card_pos.1 (by omega)
    obtain ⟨𝒬, h1, h2, h3, h4⟩ := ih (U \ p) (sdiff_ssubset hpU hpne)
      fun X hX => h X (hX.trans sdiff_subset)
    have hdisj : ∀ p' ∈ 𝒬, Disjoint p p' := fun p' hp' =>
      disjoint_of_subset_right (h1 p' hp').1 disjoint_sdiff
    have hp𝒬 : p ∉ 𝒬 := fun hp => by
      have := disjoint_self.1 (hdisj p hp)
      simp [this] at hpne
    refine ⟨insert p 𝒬, fun p' hp' => ?_, fun q hq q' hq' hqq => ?_, ?_, ?_⟩
    · rcases mem_insert.1 hp' with rfl | hp'
      · exact ⟨hpU, hpJ⟩
      · exact ⟨(h1 p' hp').1.trans sdiff_subset, (h1 p' hp').2⟩
    · rcases mem_insert.1 hq with h | h
      · rcases mem_insert.1 hq' with h' | h'
        · exact absurd (h.trans h'.symm) hqq
        · exact h ▸ hdisj q' h'
      · rcases mem_insert.1 hq' with h' | h'
        · exact h' ▸ (hdisj q h).symm
        · exact h2 q h q' h' hqq
    · rw [_root_.sdiff_sdiff_left] at h3
      rw [biUnion_insert]
      exact h3
    · rw [sum_insert hp𝒬]
      have h5 : #(U \ p) < #U := card_lt_card (sdiff_ssubset hpU hpne)
      calc cost p + ∑ p ∈ 𝒬, cost p ≤ β #U + ∑ w ∈ Icc 1 #(U \ p), β w := add_le_add hpc h4
        _ = ∑ w ∈ insert #U (Icc 1 #(U \ p)), β w := by
          rw [sum_insert]
          simp only [mem_Icc, not_and, not_le]
          exact fun _ => h5
        _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hβ w
          rcases mem_insert.1 hw with rfl | hw
          · exact mem_Icc.2 ⟨by omega, le_rfl⟩
          · exact mem_Icc.2 ⟨(mem_Icc.1 hw).1, (mem_Icc.1 hw).2.trans h5.le⟩

/-! ### Separated sites -/

section Sites

variable {V R : Type} [Fintype R] {r d : ℕ}

/-- The fiber of the color `a` of the word `g` contains or misses the set `p`. -/
def ConstOn (g : V → Fin r) (a : Fin r) (p : Finset V) : Prop :=
  ∀ u ∈ p, ∀ v ∈ p, (g u = a ↔ g v = a)

/-- The probability that the fiber of the color `a` contains exactly one of two sites. -/
noncomputable def fiberDist (μ : R → ℝ) (g : R → V → Fin r) (a : Fin r) (u v : V) : ℝ :=
  ∑ i with decide (g i u = a) ≠ decide (g i v = a), μ i

open Classical in
/-- The probability that the fiber is not constant on a set of `J` sites near a site `c`. -/
theorem sum_not_const_le {μ : R → ℝ} {g : R → V → Fin r} {a : Fin r} (hμ : ∀ i, 0 ≤ μ i)
    {p : Finset V} {δ : ℝ} (c : V) (hp : ∀ v ∈ p, fiberDist μ g a c v ≤ δ) :
    ∑ i with ¬ ConstOn (g i) a p, μ i ≤ #p * δ := by
  classical
  calc ∑ i with ¬ ConstOn (g i) a p, μ i
      ≤ ∑ i, ∑ v ∈ p, if decide (g i c = a) ≠ decide (g i v = a) then μ i else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun i _ => ?_
        have h0 : ∀ v ∈ p, 0 ≤ if decide (g i c = a) ≠ decide (g i v = a) then μ i else 0 :=
          fun v _ => by split_ifs <;> [exact hμ i; exact le_rfl]
        split_ifs with hi
        · exact sum_nonneg h0
        · by_contra h
          refine hi fun u hu v hv => ?_
          have h1 : ∀ v ∈ p, (g i c = a ↔ g i v = a) := fun v hv => by
            by_contra h2
            refine h (le_trans (le_of_eq ?_) (single_le_sum h0 hv))
            exact (ite_eq_left fun h3 => h2 (decide_eq_decide.1 h3)).symm
          exact (h1 u hu).symm.trans (h1 v hv)
    _ = ∑ v ∈ p, fiberDist μ g a c v := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => (sum_filter _ _).symm
    _ ≤ #p * δ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hp

variable [Fintype V] [DecidableEq V] {μ : R → ℝ} {g : R → V → Fin r} {T : R → Finset V}
  {b : V → Fin r} {a : Fin r} {C₂ lam c₁ D₀ rad : ℝ} {J v₁ : ℕ}

open Classical in
/-- **A separated set of sites is small.** If the sites of `Y` have exceptional probability at most
`δ / (60 (v₁ + 1))` and total probability at most `ξ` of being exceptional or of a deviation from
`b`, then half the number of sites of a `δ`-separated subset is bounded by the expected number of
profiles. -/
theorem half_card_separated_sites_le (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hvc : ∀ S : Finset V, PartialVC (fun (v : S) i => decide (g i v = a))
      (fun v i => (v : V) ∈ T i) v₁)
    (hprof : ∀ ξ : ℝ, 0 ≤ ξ → ∀ l : ℕ, 1 ≤ l → ∑ ω : Fin l → R, (∏ j, μ (ω j)) *
      #(({v | ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ ξ ∧ ∀ j, v ∉ T (ω j)} :
        Finset V).image fun v j => g (ω j) v) ≤ C₂ * (l ^ (d - 1) + l ^ d * ξ ^ lam))
    {δ ξ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 ≤ ξ) {S : Finset V}
    (hS : ∀ v ∈ S, ∑ i with v ∈ T i, μ i ≤ δ / (60 * (v₁ + 1)) ∧
      ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ ξ)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ fiberDist μ g a u v) :
    (#S : ℝ) / 2 ≤ C₂ * ((⌈16 * (v₁ + 1) / δ⌉₊ : ℝ) ^ (d - 1) +
      (⌈16 * (v₁ + 1) / δ⌉₊ : ℝ) ^ d * ξ ^ lam) := by
  have h1 := half_card_le_sum_card_cleanTraces (hvc S) hμ hμ1 hδ hδ1
    (fun u v huv => hsep u u.2 v v.2 fun h => huv (Subtype.ext h)) (by
      refine (sum_le_sum (g := fun _ => δ / (60 * (v₁ + 1))) fun v _ => ?_).trans_eq
        (by rw [sum_const, nsmul_eq_mul, card_univ, mul_comm])
      convert (hS v v.2).1)
  rw [Fintype.card_coe] at h1
  refine h1.trans (le_trans (sum_le_sum fun ω _ => ?_)
    (hprof ξ hξ ⌈16 * (v₁ + 1) / δ⌉₊ (Nat.ceil_pos.2 (by positivity))))
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hμ _)
  norm_cast
  refine (card_le_card (t := (({v | ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ ξ ∧
    ∀ j, v ∉ T (ω j)} : Finset V).image fun v j => g (ω j) v).image
      fun h j => decide (h j = a)) fun t ht => ?_).trans card_image_le
  obtain ⟨v, hv, rfl⟩ := mem_cleanTraces.1 ht
  exact mem_image.2 ⟨_, mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, (hS v v.2).2, hv⟩, rfl⟩, rfl⟩

open Classical in
/-- **One packet.** Among the sites of `X ⊆ U`, `#X ≥ J`, there are `J` sites such that the fiber of
the color `a` is not constant on them with probability at most `J` times the scale
`D₀ (t ⌊#X / 4⌋ + rad ^ (lam / d) #X ^ (-(1 + lam) / d))`. -/
theorem exists_packet (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hvc : ∀ S : Finset V, PartialVC (fun (v : S) i => decide (g i v = a))
      (fun v i => (v : V) ∈ T i) v₁)
    (hprof : ∀ ξ : ℝ, 0 ≤ ξ → ∀ l : ℕ, 1 ≤ l → ∑ ω : Fin l → R, (∏ j, μ (ω j)) *
      #(({v | ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ ξ ∧ ∀ j, v ∉ T (ω j)} :
        Finset V).image fun v j => g (ω j) v) ≤ C₂ * (l ^ (d - 1) + l ^ d * ξ ^ lam))
    (hd : 2 ≤ d) (hlam : 0 < lam) (hlam1 : lam < 1) (hlam2 : lam ≤ 1 / (d - 1)) (hC₂ : 0 < C₂)
    (hJ : 1 ≤ J) (hD₀ : 60 * (v₁ + 1) ≤ D₀)
    (hD : 4 * J * C₂ * ((17 * (v₁ + 1)) ^ (d - 1) + 8 * (17 * (v₁ + 1)) ^ d) < D₀)
    (hrad : 1 ≤ rad) {U X : Finset V} (hX : X ⊆ U) (hJX : J ≤ #X) {t : ℕ → ℝ}
    (ht0 : ∀ k, 0 ≤ t k) (ht : ∀ k, #{v ∈ U | t k < ∑ i with v ∈ T i, μ i} ≤ k)
    (hsum : ∑ v ∈ U, (∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i) ≤ 2 * rad) :
    ∃ p ⊆ X, #p = J ∧ ∑ i with ¬ ConstOn (g i) a p, μ i ≤
      J * (D₀ * (t (#X / 4) + rad ^ (lam / d) * (#X : ℝ) ^ (-((1 + lam) / d)))) := by
  classical
  have hrad0 : 0 < rad := one_pos.trans_le hrad
  have hX1 : (1 : ℝ) ≤ #X := by exact_mod_cast hJ.trans hJX
  have hX0 : (0 : ℝ) < #X := one_pos.trans_le hX1
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hv0 : (0 : ℝ) ≤ v₁ := Nat.cast_nonneg _
  have hD1 : 1 ≤ D₀ := by linarith
  have hD0 : 0 < D₀ := one_pos.trans_le hD1
  set Q : ℝ := rad ^ (lam / d) * (#X : ℝ) ^ (-((1 + lam) / d)) with hQ
  have hQ0 : 0 < Q := by positivity
  set δ : ℝ := D₀ * (t (#X / 4) + Q) with hδ
  have hδ0 : 0 < δ := mul_pos hD0 (add_pos_of_nonneg_of_pos (ht0 _) hQ0)
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · obtain ⟨p, hp, hpJ⟩ := exists_subset_card_eq hJX
    refine ⟨p, hp, hpJ, ?_⟩
    calc _ ≤ ∑ i, μ i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hμ i
      _ = 1 * 1 := by rw [hμ1, one_mul]
      _ ≤ J * δ := mul_le_mul hJ1 hδ1 zero_le_one (by positivity)
  set Y : Finset V := {v ∈ X | ∑ i with v ∈ T i, μ i ≤ t (#X / 4) ∧
    ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ 8 * rad / #X} with hY
  have hYX : #X ≤ 2 * #Y := card_le_two_mul_card_good hX
    (fun v => sum_nonneg fun i _ => hμ i) (fun v => sum_nonneg fun i _ => hμ i) ht hrad0 hsum
  obtain ⟨c, p, hpY, hpJ, hp⟩ := exists_subset_card_eq_of_separated (Y := Y) (J := J) (δ := δ)
    (fiberDist μ g a) (fun v => by simpa [fiberDist] using hδ0)
    (fun u v => sum_congr (filter_congr fun i _ => ne_comm) fun _ _ => rfl) fun S hSY hS => by
      have h1 := half_card_separated_sites_le (b := b) hμ hμ1 hvc hprof hδ0 hδ1.le
        (ξ := 8 * rad / #X) (by positivity) (S := S) (fun v hv => by
          obtain ⟨-, h2, h3⟩ := mem_filter.1 (hSY hv)
          refine ⟨h2.trans ?_, h3⟩
          rw [le_div_iff₀ (by positivity)]
          calc t (#X / 4) * (60 * (v₁ + 1)) ≤ t (#X / 4) * D₀ :=
                mul_le_mul_of_nonneg_left hD₀ (ht0 _)
            _ ≤ δ := by
                rw [hδ, mul_comm]
                exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ0.le) hD0.le) hS
      have h2 : (⌈16 * (v₁ + 1) / δ⌉₊ : ℝ) ≤ 17 * (v₁ + 1) / δ := by
        have h3 := (Nat.ceil_lt_add_one (a := 16 * (v₁ + 1) / δ) (by positivity)).le
        have h4 : 1 ≤ (v₁ + 1) / δ := (one_le_div hδ0).2 (by linarith)
        calc _ ≤ 16 * (v₁ + 1) / δ + (v₁ + 1) / δ := by linarith
          _ = _ := by ring
      have h3 := profile_count_lt hd hlam hlam1 hlam2 hC₂ (c₁ := 17 * (v₁ + 1)) (by positivity)
        (one_pos.trans_le hJ1) hD1 hD hrad hX1
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ht0 _)) hD0.le) (Nat.cast_nonneg _) h2
      have h4 : (#S : ℝ) * (2 * J) < 2 * #Y := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (h3.trans_le (by exact_mod_cast hYX))
        linarith
      have h5 : #S * (2 * J) < 2 * #Y := by exact_mod_cast h4
      nlinarith
  refine ⟨p, hpY.trans (filter_subset _ _), hpJ, ?_⟩
  exact (sum_not_const_le hμ c fun v hv => (hp v hv).le).trans_eq (by rw [hpJ])

open Classical in
/-- **Packets** (Section 5.2 of arXiv:2612.30206). There are disjoint packets of `J` sites that
cover all but fewer than `J` sites of `U`, and the sum over the packets of the probabilities that
the fiber of the color `a` is not constant is at most
`J D₀ (4 ∑ e + rad ^ (lam / d) #U ^ (1 - κ) / (1 - κ))`, where `κ = (1 + lam) / d` and `e v` is the
exceptional probability of `v`. -/
theorem exists_packets (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hvc : ∀ S : Finset V, PartialVC (fun (v : S) i => decide (g i v = a))
      (fun v i => (v : V) ∈ T i) v₁)
    (hprof : ∀ ξ : ℝ, 0 ≤ ξ → ∀ l : ℕ, 1 ≤ l → ∑ ω : Fin l → R, (∏ j, μ (ω j)) *
      #(({v | ∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i ≤ ξ ∧ ∀ j, v ∉ T (ω j)} :
        Finset V).image fun v j => g (ω j) v) ≤ C₂ * (l ^ (d - 1) + l ^ d * ξ ^ lam))
    (hd : 2 ≤ d) (hlam : 0 < lam) (hlam1 : lam < 1) (hlam2 : lam ≤ 1 / (d - 1)) (hC₂ : 0 < C₂)
    (hJ : 1 ≤ J) (hD₀ : 60 * (v₁ + 1) ≤ D₀)
    (hD : 4 * J * C₂ * ((17 * (v₁ + 1)) ^ (d - 1) + 8 * (17 * (v₁ + 1)) ^ d) < D₀)
    (hrad : 1 ≤ rad) (U : Finset V)
    (hsum : ∑ v ∈ U, (∑ i with v ∈ T i, μ i + ∑ i with g i v ≠ b v, μ i) ≤ 2 * rad) :
    ∃ 𝒬 : Finset (Finset V), (∀ p ∈ 𝒬, p ⊆ U ∧ #p = J) ∧
      (∀ p ∈ 𝒬, ∀ p' ∈ 𝒬, p ≠ p' → Disjoint p p') ∧ #(U \ 𝒬.biUnion id) < J ∧
      ∑ p ∈ 𝒬, ∑ i with ¬ ConstOn (g i) a p, μ i ≤
        J * (D₀ * (4 * ∑ v ∈ U, ∑ i with v ∈ T i, μ i +
          rad ^ (lam / d) * ((#U : ℝ) ^ (1 - (1 + lam) / d) / (1 - (1 + lam) / d)))) := by
  have hrad0 : 0 < rad := one_pos.trans_le hrad
  have hD0 : 0 < D₀ := lt_of_lt_of_le (by positivity) hD₀
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : (1 + lam) / d < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨t, ht0, ht, hts⟩ := exists_decreasing_bound U (fun v => ∑ i with v ∈ T i, μ i)
    fun v => sum_nonneg fun i _ => hμ i
  obtain ⟨𝒬, h1, h2, h3, h4⟩ := exists_disjoint_packets hJ
    (β := fun w => J * (D₀ * (t (w / 4) + rad ^ (lam / d) * (w : ℝ) ^ (-((1 + lam) / d)))))
    (fun w => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hD0.le
      (add_nonneg (ht0 _) (by positivity)))) _ U
    fun X hX hJX => exists_packet hμ hμ1 hvc hprof hd hlam hlam1 hlam2 hC₂ hJ hD₀ hD hrad hX hJX
      ht0 ht hsum
  refine ⟨𝒬, h1, h2, h3, h4.trans ?_⟩
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
  have h5 := sum_rpow_neg_le (κ := (1 + lam) / d) (by positivity) hκ #U
  gcongr

end Sites

end TopComb.TolerantTverberg
