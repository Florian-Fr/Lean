module

public import TopComb.Expansion.KuhnGrid
public import TopComb.Expansion.ChainSubdivision
public import TopComb.PLApprox.Approx
public import TopComb.PLTop.PolyBasic
public import TopComb.Prescribable.Complex

/-!
# Gromov's topological overlap theorem for maps to `ℝ^d`

Let `K` be a finite simplicial complex with a norm on its cochains over `ℤ/2`, normalized so that
all vertices together have norm `1`. If `K` satisfies cofilling inequalities and has large
cosystoles in degrees below `d`, and is locally sparse, then for every continuous map
`f : |K| → ℝ^d` there is a point that lies in the images of a family of `d`-faces of norm bounded
below. This is the theorem of M. Gromov, *Singularities, expanders and topology of maps, Part 2*
(2010), in the form of Theorem 8 of D. Dotterrer, T. Kaufman, U. Wagner, *On expansion and
topological overlap* (arXiv:1506.04558), for the target `ℝ^d`.

* `IsLocallySparse N S m ε`: the faces of `S` with at most `m` vertices that meet a given nonempty
  face have norm at most `ε`, in each dimension;
* `exists_point_norm_gt`: the theorem with an explicit constant: any `μ` with
  `max(1, 3^d L)^d (μ + d² ε) < min(η, 1)` is a lower bound;
* `topological_overlap`: the form with quantifiers as in the paper: for given `d`, `L`, `η` there
  are `ε₀, μ > 0`.

**Proof.** After a small perturbation, any `d + 1` pairwise disjoint faces of dimension less than
`d` have images without a common point (general position, `plApprox_isGP`), and hence at most `d`
pairwise disjoint such faces have images close to a given point; by local sparsity all such faces
form a small set. A fine subdivision and rounding to the vertices of a fine grid give a chain map
from `K` to the Freudenthal–Kuhn triangulation of `ℝ^d` that is close to `f`, and
`exists_pullCochain_ge` gives a simplex of the grid that is hit by many `d`-faces. The mesh tends to
`0`, and a compactness argument finishes the proof.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {N d : ℕ}

/-- The faces of a complex together with the empty face. For precomplexes this is
`TopComb.augFaces`. -/
def faceSet (K : Cx N) : Set (Finset (Fin (N + 1))) := {s | s = ∅ ∨ s ∈ K.faces}

theorem mem_faceSet_of_nonempty {K : Cx N} {s : Finset (Fin (N + 1))} (hs : s.Nonempty) :
    s ∈ faceSet K ↔ s ∈ K.faces := by
  simp [faceSet, hs.ne_empty]

theorem faceSet_down (K : Cx N) : ∀ s ∈ faceSet K, ∀ t ⊆ s, t ∈ faceSet K := by
  intro s hs t hts
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact Or.inl rfl
  · exact Or.inr (K.down_closed s ((mem_faceSet_of_nonempty (ht.mono hts)).1 hs) t hts ht)

/-- **Local sparsity**: in each dimension less than `m`, the faces of `S` that meet a given nonempty
face of `S` have norm at most `ε`. -/
def IsLocallySparse {α : Type*} [Fintype α] (ν : FaceNorm α) (S : Set (Finset α)) (m : ℕ) (ε : ℝ) :
    Prop :=
  open scoped Classical in ∀ τ ∈ S, τ.Nonempty → ∀ n, 1 ≤ n → n ≤ m →
    ν ((SetChain.facesFin S n).filter fun σ => ¬ Disjoint σ τ) ≤ ε

/-! ### Rounding to the grid -/

/-- For every point `z` there is a shift `t ∈ [0, 1]` such that the rounded point `⌊z + t⌋` does not
change when `z` moves by less than `1 / (2 (d + 1))` in each coordinate. -/
theorem exists_stable_shift (z : Fin d → ℝ) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    ∀ z' : Fin d → ℝ, (∀ i, |z' i - z i| < 1 / (2 * (d + 1))) → ∀ i, ⌊z' i + t⌋ = ⌊z i + t⌋ := by
  set κ : ℝ := 1 / (2 * (d + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hd : (2 * (d + 1) : ℝ) * κ = 1 := by rw [hκ]; field_simp
  -- one of the `d + 1` shifts `(2 k + 1) κ` keeps all coordinates at distance `≥ κ` from `ℤ`
  have key : ∃ k : Fin (d + 1), ∀ i, ∀ m : ℤ, κ ≤ |z i + (2 * k + 1) * κ - m| := by
    by_contra! hcon
    choose i m him using hcon
    obtain ⟨k, l, hkl, hikl⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
    wlog hlt : k < l generalizing k l
    · exact this l k hkl.symm hikl.symm (lt_of_le_of_ne (not_lt.1 hlt) hkl.symm)
    have h1 := him k
    have h2 := him l
    rw [← hikl] at h2
    rw [abs_lt] at h1 h2
    have hlt' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hlt
    have hl : (l : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h3 : (0 : ℝ) < m l - m k := by nlinarith
    have h4 : ((m l : ℝ) - m k) < 1 := by nlinarith
    have h5 : (0 : ℤ) < m l - m k := by exact_mod_cast h3
    have h6 : m l - m k < (1 : ℤ) := by exact_mod_cast h4
    omega
  obtain ⟨k, hk⟩ := key
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 k.2
  refine ⟨(2 * k + 1) * κ, by positivity, by nlinarith, fun z' hz' i => ?_⟩
  set y := z i + (2 * k + 1) * κ with hy
  have h1 := hk i ⌊y⌋
  have h2 := hk i (⌊y⌋ + 1)
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rw [abs_of_nonneg (by linarith)] at h1
  push_cast at h2
  rw [abs_of_neg (by linarith)] at h2
  have h5 := abs_lt.1 (hz' i)
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-! ### Faces that come close to a point in general position -/

/-- For a continuous map in general position there is `r > 0` such that no `d + 1` pairwise disjoint
faces of dimension less than `d` contain points whose images have mutual distances at most `r`. -/
theorem exists_pos_of_generalPosition {K : Cx N} {g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hg : ContinuousOn g K.space)
    (hgp : ∀ σ : Fin (d + 1) → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces ∧ #(σ i) ≤ d) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → interPts g σ = ∅) :
    ∃ r > 0, ∀ σ : Fin (d + 1) → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.faces ∧ #(σ i) ≤ d) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∀ x : Fin (d + 1) → Fin (N + 1) → ℝ,
        (∀ i, x i ∈ face (σ i)) → ¬ ∀ i j, dist (g (x i)) (g (x j)) ≤ r := by
  have key : ∀ σ : Fin (d + 1) → Finset (Fin (N + 1)), ∃ r > 0,
      (∀ i, σ i ∈ K.faces ∧ #(σ i) ≤ d) → (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) →
        ∀ x : Fin (d + 1) → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (σ i)) →
          ¬ ∀ i j, dist (g (x i)) (g (x j)) ≤ r := by
    intro σ
    by_cases hσ : (∀ i, σ i ∈ K.faces ∧ #(σ i) ≤ d) ∧ ∀ i j, i ≠ j → Disjoint (σ i) (σ j)
    swap
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hσ⟩
    obtain ⟨h1, h2⟩ := hσ
    have hP : IsCompact (Set.pi Set.univ fun i => face (σ i)) :=
      isCompact_univ_pi fun i => isCompact_face (σ i)
    have hPne : (Set.pi Set.univ fun i => face (σ i)).Nonempty :=
      Set.univ_pi_nonempty_iff.2 fun i => face_nonempty (K.nonempty_of_mem _ (h1 i).1)
    have hcont : ContinuousOn (fun x : Fin (d + 1) → Fin (N + 1) → ℝ =>
        ∑ i, ∑ j, dist (g (x i)) (g (x j))) (Set.pi Set.univ fun i => face (σ i)) := by
      have hgi : ∀ i, ContinuousOn (fun x : Fin (d + 1) → Fin (N + 1) → ℝ => g (x i))
          (Set.pi Set.univ fun i => face (σ i)) := fun i =>
        hg.comp (continuous_apply i).continuousOn fun x hx =>
          K.face_subset_space (h1 i).1 (hx i (Set.mem_univ i))
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        continuous_dist.comp_continuousOn ((hgi i).prodMk (hgi j))
    obtain ⟨x₀, hx₀, hmin⟩ := hP.exists_isMinOn hPne hcont
    set m := ∑ i, ∑ j, dist (g (x₀ i)) (g (x₀ j)) with hm
    have hm0 : 0 < m := by
      refine lt_of_le_of_ne (by positivity) fun h0 => ?_
      have hall : ∀ i j, dist (g (x₀ i)) (g (x₀ j)) = 0 := fun i j => by
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h0.symm i
          (Finset.mem_univ i)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => dist_nonneg).1 h3 j (Finset.mem_univ j)
      have hmem : x₀ ∈ interPts g σ :=
        ⟨fun i => hx₀ i (Set.mem_univ i), fun i j => dist_eq_zero.1 (hall i j)⟩
      rw [hgp σ h1 h2] at hmem
      exact hmem
    have hD : (0 : ℝ) < (d + 1) * (d + 1) + 1 := by positivity
    refine ⟨m / ((d + 1) * (d + 1) + 1), by positivity, fun _ _ x hx hle => ?_⟩
    have h3 : m ≤ ∑ i, ∑ j, dist (g (x i)) (g (x j)) := hmin fun i _ => hx i
    have h4 : ∑ i, ∑ j, dist (g (x i)) (g (x j)) ≤
        ∑ _i : Fin (d + 1), ∑ _j : Fin (d + 1), m / ((d + 1) * (d + 1) + 1) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    have h5 : m = m / ((d + 1) * (d + 1) + 1) * ((d + 1) * (d + 1) + 1) := by field_simp
    have h6 : 0 < m / ((d + 1) * (d + 1) + 1) := by positivity
    nlinarith
  choose r hr0 hr using key
  obtain ⟨σ₀, hσ₀⟩ := Finite.exists_min r
  exact ⟨r σ₀, hr0 σ₀, fun σ h1 h2 x hx hle =>
    hr σ h1 h2 x hx fun i j => (hle i j).trans (hσ₀ σ)⟩

open scoped Classical in
/-- A family of nonempty faces without `m + 1` pairwise disjoint members is covered by the faces
that meet one of `m` faces of the family. -/
theorem norm_le_of_not_disjoint {α : Type*} [Fintype α] {ν : FaceNorm α} {S : Set (Finset α)}
    {m n k : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hS : IsLocallySparse ν S m ε) (hn : 1 ≤ n) (hnm : n ≤ m)
    {A : Finset (Finset α)} (hA : A ⊆ SetChain.facesFin S n)
    (hdis : ∀ σ : Fin (k + 1) → Finset α, (∀ i, σ i ∈ A) → ¬ ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ν A ≤ k * ε := by
  -- a maximal subfamily of pairwise disjoint faces
  obtain ⟨P, hP, hmax⟩ := (A.powerset.filter fun P : Finset (Finset α) =>
    (P : Set (Finset α)).PairwiseDisjoint id).exists_max_image (fun P => #P)
      ⟨∅, by simp⟩
  obtain ⟨hPA, hPd⟩ := Finset.mem_filter.1 hP
  rw [Finset.mem_powerset] at hPA
  have hPk : #P ≤ k := by
    by_contra! hlt
    obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq (Nat.succ_le_iff.2 hlt)
    let e : Fin (k + 1) ≃ Q := (Finset.equivFinOfCardEq hQ).symm
    refine hdis (fun i => (e i).1) (fun i => hPA (hQP (e i).2)) fun i j hij => ?_
    exact hPd (hQP (e i).2) (hQP (e j).2) fun h => hij (e.injective (Subtype.ext h))
  have hne : ∀ σ ∈ A, σ.Nonempty := fun σ hσ => Finset.card_pos.1 (by
    rw [(SetChain.mem_facesFin.1 (hA hσ)).2]; exact hn)
  have hcov : A ⊆ P.biUnion fun τ => (SetChain.facesFin S n).filter fun σ => ¬ Disjoint σ τ := by
    intro σ hσ
    rw [Finset.mem_biUnion]
    by_contra! hcon
    have h1 : ∀ τ ∈ P, Disjoint σ τ := fun τ hτ => by
      by_contra h
      exact hcon τ hτ (Finset.mem_filter.2 ⟨hA hσ, h⟩)
    have hσP : σ ∉ P := fun h => (hne σ hσ).ne_empty (by simpa using h1 σ h)
    have h2 := hmax (insert σ P) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset hσ hPA), by
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hPd, fun τ hτ _ => h1 τ hτ⟩⟩)
    rw [Finset.card_insert_of_notMem hσP] at h2
    omega
  calc ν A ≤ ∑ τ ∈ P, ν ((SetChain.facesFin S n).filter fun σ => ¬ Disjoint σ τ) :=
        (ν.mono hcov).trans (ν.biUnion_le _ _)
    _ ≤ ∑ _τ ∈ P, ε := Finset.sum_le_sum fun τ hτ => by
        have := hS τ (SetChain.mem_facesFin.1 (hA (hPA hτ))).1 (hne τ (hPA hτ)) n hn hnm
        convert this
    _ = #P * ε := by simp
    _ ≤ k * ε := by gcongr

/-! ### A grid simplex that is hit by many faces -/

/-- The approximate form of the theorem: up to `ρ`, some point lies in the images of a family of
`d`-faces of norm greater than `μ`. -/
theorem exists_point_near_images (hd : 0 < d) (K : Cx N) {ν : FaceNorm (Fin (N + 1))}
    {L η ε μ : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hν : ν.norm (faceSet K) 1 1 = 1)
    (hcof : ∀ n, 1 ≤ n → n ≤ d → IsCofilling ν (faceSet K) n L)
    (hsys : ∀ n, 1 ≤ n → n ≤ d → IsCosystolic ν (faceSet K) n η)
    (hsparse : IsLocallySparse ν (faceSet K) d ε)
    (hconst : max 1 (3 ^ d * L) ^ d * (μ + d * (d * ε)) < min η 1)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F ⊆ SetChain.facesFin (faceSet K) (d + 1), μ < ν F ∧
      ∃ p : Fin d → ℝ, ∀ σ ∈ F, ∃ x ∈ face σ, dist (f x) p ≤ ρ := by
  classical
  -- a map in general position close to `f`
  obtain ⟨g, hgp, hgf⟩ := plApprox_isGP (d + 1) d (fun _ => d - 1) (by omega) (fun _ => by omega)
    N K f hf (ρ / 2) (by positivity)
  have hg : ContinuousOn g K.space := hgp.continuousOn
  obtain ⟨r, hr0, hr⟩ := exists_pos_of_generalPosition hg fun σ h1 h2 => by
    refine hgp.interPts_eq_empty ⟨fun i => (h1 i).1, h2, Equiv.refl _, fun i => ?_⟩ ?_
    · have := (h1 i).2
      dsimp only
      omega
    · have h3 : prodDim σ ≤ ∑ _i : Fin (d + 1), (d - 1) := Finset.sum_le_sum fun i _ => by
        have := (h1 i).2
        simp only [dims]
        omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h3 ⊢
      nlinarith
  -- the scale of the grid
  obtain ⟨R, hR0, hRr, hRρ⟩ : ∃ R : ℝ, 0 < R ∧ 2 / R ≤ r ∧ 1 / R ≤ ρ / 2 := by
    refine ⟨max (2 / r) (2 / ρ), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hr0]; exact le_max_left _ _
    · rw [div_le_iff₀ (by positivity)]
      have : 2 / ρ ≤ max (2 / r) (2 / ρ) := le_max_right _ _
      rw [div_le_iff₀ hρ] at this
      linarith
  -- rounding is constant on sets of points of small diameter
  choose sh hsh0 hsh1 hsh using exists_stable_shift (d := d)
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ x ∈ K.space, ∀ y ∈ K.space, dist x y ≤ δ →
      ∀ i, |R * g x i - R * g y i| < 1 / (2 * (d + 1)) := by
    have huc := K.isCompact_space.uniformContinuousOn_of_continuous hg
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / (2 * (d + 1)) / R)
      (by positivity)
    refine ⟨δ / 2, by positivity, fun x hx y hy hxy i => ?_⟩
    have h1 := h x hx y hy (by linarith)
    have h2 := (dist_le_pi_dist (g x) (g y) i).trans_lt h1
    rw [Real.dist_eq, lt_div_iff₀ hR0] at h2
    rwa [← mul_sub, abs_mul, abs_of_pos hR0, mul_comm]
  let G : (Fin (N + 1) → ℝ) → Fin d → ℤ := fun x i =>
    ⌊R * g x i + sh fun i => R * g x i⌋
  have hG : ∀ x i, |(G x i : ℝ) / R - g x i| ≤ 1 / R := fun x i => by
    have h1 := Int.floor_le (R * g x i + sh fun i => R * g x i)
    have h2 := Int.lt_floor_add_one (R * g x i + sh fun i => R * g x i)
    have h3 := hsh0 fun i => R * g x i
    have h4 := hsh1 fun i => R * g x i
    have h5 : (G x i : ℝ) / R - g x i = (G x i - R * g x i) / R := by field_simp
    rw [h5, abs_div, abs_of_pos hR0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hR0.le <;> simp only [G] <;> linarith
  obtain ⟨c, hc, hc0, hcs⟩ := exists_fine_chainMap
    (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) hδ0 G
  -- the simplices of the grid that occur
  have hcs' : ∀ s ∈ K.faces, ∀ t, c s t ≠ 0 → t ∈ kuhnGrid d ∧
      ∀ v ∈ t, ∃ x ∈ face s, G x = v := by
    intro s hs t ht
    obtain ⟨htc, u, hu, hud, htu⟩ := hcs s t ht
    rw [← face_eq_convexHull] at hu
    have hsp : ∀ x ∈ u, x ∈ K.space := fun x hx => K.face_subset_space hs (hu hx)
    refine ⟨?_, fun v hv => ?_⟩
    · obtain ⟨v₀, hv₀⟩ : t.Nonempty := Finset.card_pos.1 (htc ▸ (K.nonempty_of_mem s hs).card_pos)
      obtain ⟨x₀, hx₀, -⟩ := htu.subset hv₀
      refine mem_kuhnGrid_of_shift (fun i => R * g x₀ i) fun v hv => ?_
      obtain ⟨x, hx, rfl⟩ := htu.subset (Finset.mem_coe.2 hv)
      exact ⟨_, hsh0 _, hsh1 _, fun i => (hsh (fun i => R * g x i) (fun i => R * g x₀ i)
        (hδ x₀ (hsp _ hx₀) x (hsp x hx) (hud x₀ hx₀ x hx)) i).symm⟩
    · obtain ⟨x, hx, hxv⟩ := htu.subset (Finset.mem_coe.2 hv)
      exact ⟨x, hu hx, hxv⟩
  let T : Finset (Finset (Fin d → ℤ)) := (univ.filter fun s => s ∈ faceSet K).biUnion fun s =>
    (c s).support.biUnion Finset.powerset
  have hTmem : ∀ t, t ∈ T ↔ ∃ s ∈ faceSet K, ∃ u, c s u ≠ 0 ∧ t ⊆ u := fun t => by
    simp [T, Finset.mem_biUnion]
  have hTdown : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T := fun s hs t hts => by
    obtain ⟨σ, h1, u, h2, h3⟩ := (hTmem s).1 hs
    exact (hTmem t).2 ⟨σ, h1, u, h2, hts.trans h3⟩
  have hTk : ∀ t ∈ T, t ∈ kuhnGrid d := fun t ht => by
    obtain ⟨σ, h1, u, h2, h3⟩ := (hTmem t).1 ht
    refine kuhnGrid_down u ?_ t h3
    rcases h1 with rfl | h1
    · have : u = ∅ := Finset.card_eq_zero.1 ((hcs ∅ u h2).1.trans Finset.card_empty)
      subst this
      intro a ha
      simp at ha
    · exact (hcs' σ h1 u h2).1
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ t ∈ T, ∀ x ∈ t, height x ≤ M := by
    obtain ⟨M, hM⟩ := ((T.biUnion id).image height).bddAbove
    exact ⟨M, fun t ht x hx => hM (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_biUnion.2 ⟨t, ht, hx⟩)))⟩
  -- a vertex of a simplex is close to the images of the faces that hit the simplex
  have hnear : ∀ {t : Finset (Fin d → ℤ)} {v : Fin d → ℤ}, v ∈ t → ∀ s ∈ K.faces, c s t ≠ 0 →
      ∃ x ∈ face s, dist (g x) (fun i => (v i : ℝ) / R) ≤ 1 / R := by
    intro t v hv s hs hst
    obtain ⟨x, hx, rfl⟩ := (hcs' s hs t hst).2 v hv
    refine ⟨x, hx, (dist_pi_le_iff (by positivity)).2 fun i => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact hG x i
  obtain ⟨t, htT, htc, htμ⟩ := exists_pullCochain_ge (N := ν) (S := faceSet K) (D := 3 ^ d)
    (θ := d * ε) hL (by positivity) hμ hν hcof hsys hTdown
    (fun t _ ht => card_cofaces_kuhnGrid_le hTk ht)
    (fun t ht htc => by
      obtain ⟨y, hy⟩ := exists_cobdTwo_eq_indicator hd M (hTk t ht) htc
      exact ⟨y, fun u hu huc => hy u (hTk u hu) huc (hM u hu)⟩)
    hc (fun s hs t ht => ⟨(hTmem t).2 ⟨s, hs, t, ht, subset_rfl⟩, (hcs s t ht).1⟩) hc0
    (fun t ht htne htd => by
      obtain ⟨v, hv⟩ := htne
      have ht0 : 1 ≤ #t := Finset.card_pos.2 ⟨v, hv⟩
      refine norm_le_of_not_disjoint hε hsparse ht0 htd (Finset.filter_subset _ _)
        fun σ hσ hdis => ?_
      have h1 : ∀ i, σ i ∈ K.faces ∧ #(σ i) = #t ∧ c (σ i) t ≠ 0 := fun i => by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (hσ i)
        obtain ⟨h4, h5⟩ := SetChain.mem_facesFin.1 h2
        exact ⟨(mem_faceSet_of_nonempty (Finset.card_pos.1 (by omega))).1 h4, h5, h3⟩
      choose x hx hxd using fun i => hnear hv (σ i) (h1 i).1 (h1 i).2.2
      refine hr σ (fun i => ⟨(h1 i).1, by rw [(h1 i).2.1]; exact htd⟩) hdis x hx fun i j => ?_
      refine (dist_triangle_right _ _ _).trans ((add_le_add (hxd i) (hxd j)).trans ?_)
      rw [← add_div]
      exact (by norm_num : (1 + 1 : ℝ) / R = 2 / R).le.trans hRr)
    (by push_cast; exact hconst)
  obtain ⟨v, hv⟩ : t.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨_, Finset.filter_subset _ _, htμ, fun i => (v i : ℝ) / R, fun σ hσ => ?_⟩
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hσ
  obtain ⟨h4, h5⟩ := SetChain.mem_facesFin.1 h2
  have h6 := (mem_faceSet_of_nonempty (Finset.card_pos.1 (by omega))).1 h4
  obtain ⟨x, hx, hxd⟩ := hnear hv σ h6 h3
  refine ⟨x, hx, (dist_triangle _ (g x) _).trans ?_⟩
  have h7 := hgf x (K.face_subset_space h6 hx)
  rw [← dist_eq_norm, dist_comm] at h7
  linarith

/-! ### The theorem -/

/-- If the points of a family of nonempty compact sets come arbitrarily close to a common point, the
sets have a common point. -/
theorem exists_mem_of_forall_near {ι X : Type*} [MetricSpace X] {F : Finset ι} (hF : F.Nonempty)
    {A : ι → Set X} (hA : ∀ i ∈ F, IsCompact (A i))
    (h : ∀ ρ > 0, ∃ p, ∀ i ∈ F, ∃ x ∈ A i, dist x p ≤ ρ) : ∃ p, ∀ i ∈ F, p ∈ A i := by
  obtain ⟨i₀, hi₀⟩ := hF
  have hne : ∀ i ∈ F, (A i).Nonempty := fun i hi => by
    obtain ⟨p, hp⟩ := h 1 one_pos
    obtain ⟨x, hx, -⟩ := hp i hi
    exact ⟨x, hx⟩
  have hcont : Continuous fun q => ∑ i ∈ F, Metric.infDist q (A i) :=
    continuous_finsetSum _ fun i _ => Metric.continuous_infDist_pt _
  obtain ⟨q, hq, hmin⟩ := (hA i₀ hi₀).exists_isMinOn (hne i₀ hi₀) hcont.continuousOn
  have hle : ∑ i ∈ F, Metric.infDist q (A i) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ρ hρ => ?_
    have hF0 : (0 : ℝ) < #F := by exact_mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
    obtain ⟨p, hp⟩ := h (ρ / (2 * #F)) (by positivity)
    obtain ⟨y, hy, hyp⟩ := hp i₀ hi₀
    refine (hmin hy).trans ?_
    calc ∑ i ∈ F, Metric.infDist y (A i) ≤ ∑ _i ∈ F, ρ / #F := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨x, hx, hxp⟩ := hp i hi
          refine (Metric.infDist_le_dist_of_mem hx).trans ((dist_triangle_right _ _ p).trans ?_)
          calc dist y p + dist x p ≤ ρ / (2 * #F) + ρ / (2 * #F) := add_le_add hyp hxp
            _ = ρ / #F := by field_simp; ring
      _ = 0 + ρ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp; ring
  refine ⟨q, fun i hi => ((hA i hi).isClosed.mem_iff_infDist_zero (hne i hi)).2 ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Metric.infDist_nonneg).1
    (le_antisymm hle (Finset.sum_nonneg fun i _ => Metric.infDist_nonneg)) i hi

open scoped Classical in
/-- **Gromov's topological overlap theorem** for maps to `ℝ^d`, with an explicit constant (compare
Theorem 8 of D. Dotterrer, T. Kaufman and U. Wagner, arXiv:1506.04558). Let `K` be a finite
simplicial complex with a norm on its cochains over `ℤ/2` for which all vertices together have norm
`1`. Suppose that in the degrees `0, …, d - 1` the cofilling inequality with constant `L` holds and
every cocycle that is not a coboundary has norm at least `η`, and that `K` is locally `ε`-sparse. If
`max(1, 3^d L)^d (μ + d² ε) < min(η, 1)`, then for every continuous map `f : |K| → ℝ^d` there is a
point `p` such that the `d`-faces `σ` with `p ∈ f(σ)` have norm greater than `μ`. -/
theorem exists_point_norm_gt (hd : 0 < d) (K : Cx N) {ν : FaceNorm (Fin (N + 1))}
    {L η ε μ : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hν : ν.norm (faceSet K) 1 1 = 1)
    (hcof : ∀ n, 1 ≤ n → n ≤ d → IsCofilling ν (faceSet K) n L)
    (hsys : ∀ n, 1 ≤ n → n ≤ d → IsCosystolic ν (faceSet K) n η)
    (hsparse : IsLocallySparse ν (faceSet K) d ε)
    (hconst : max 1 (3 ^ d * L) ^ d * (μ + d * (d * ε)) < min η 1)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f K.space) :
    ∃ p : Fin d → ℝ,
      μ < ν ((SetChain.facesFin (faceSet K) (d + 1)).filter fun σ => p ∈ f '' face σ) := by
  -- one family of faces works for all `ρ`
  obtain ⟨F, hFsub, hFμ, hF⟩ : ∃ F ⊆ SetChain.facesFin (faceSet K) (d + 1), μ < ν F ∧
      ∀ ρ > 0, ∃ p : Fin d → ℝ, ∀ σ ∈ F, ∃ y ∈ f '' face σ, dist y p ≤ ρ := by
    by_contra! hcon
    have h1 : ∀ F : Finset (Finset (Fin (N + 1))), ∃ ρ > 0,
        F ⊆ SetChain.facesFin (faceSet K) (d + 1) → μ < ν F →
          ∀ p : Fin d → ℝ, ∃ σ ∈ F, ∀ y ∈ f '' face σ, ρ < dist y p := by
      intro F
      by_cases hF : F ⊆ SetChain.facesFin (faceSet K) (d + 1) ∧ μ < ν F
      · obtain ⟨ρ, hρ, h⟩ := hcon F hF.1 hF.2
        exact ⟨ρ, hρ, fun _ _ => h⟩
      · exact ⟨1, one_pos, fun h2 h3 => absurd ⟨h2, h3⟩ hF⟩
    choose ρ hρ0 hρ using h1
    obtain ⟨F₀, hF₀⟩ := Finite.exists_min ρ
    obtain ⟨F, h2, h3, p, hp⟩ := exists_point_near_images hd K hL hε hμ hν hcof hsys hsparse hconst
      hf (hρ0 F₀)
    obtain ⟨σ, hσ, h4⟩ := hρ F h2 h3 p
    obtain ⟨x, hx, hxp⟩ := hp σ hσ
    exact absurd (h4 _ ⟨x, hx, rfl⟩) (not_lt.2 (hxp.trans (hF₀ F)))
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [ν.apply_empty] at hFμ
    exact absurd hFμ (not_lt.2 hμ)
  obtain ⟨p, hp⟩ := exists_mem_of_forall_near hFne (fun σ hσ => by
    obtain ⟨h1, h2⟩ := SetChain.mem_facesFin.1 (hFsub hσ)
    have h3 := (mem_faceSet_of_nonempty (Finset.card_pos.1 (by omega))).1 h1
    exact (isCompact_face σ).image_of_continuousOn (hf.mono (K.face_subset_space h3))) hF
  exact ⟨p, hFμ.trans_le (ν.mono fun σ hσ => Finset.mem_filter.2 ⟨hFsub hσ, hp σ hσ⟩)⟩

open scoped Classical in
/-- **Gromov's topological overlap theorem** for maps to `ℝ^d` (M. Gromov 2010; Theorem 8 of
D. Dotterrer, T. Kaufman and U. Wagner, *On expansion and topological overlap*, arXiv:1506.04558,
for the target `ℝ^d`). For all `d ≥ 1` and `L, η > 0` there are `ε₀ > 0` and `μ > 0` such that the
following holds. Let `K` be a finite simplicial complex with a norm on its cochains over `ℤ/2` for
which all vertices together have norm `1`. If `K` satisfies the `L`-cofilling inequality and has
`η`-large cosystoles in the degrees `0, …, d - 1`, and is locally `ε`-sparse for some `ε ≤ ε₀`, then
for every continuous map `f : |K| → ℝ^d` there is a point `p` such that the `d`-faces `σ` with
`p ∈ f(σ)` have norm at least `μ`. The degree `n - 1` belongs to faces with `n` vertices. -/
theorem topological_overlap (hd : 0 < d) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ ε₀ > 0, ∃ μ > 0, ∀ (N : ℕ) (K : Cx N) (ν : FaceNorm (Fin (N + 1))),
      ν.norm (faceSet K) 1 1 = 1 →
      (∀ n, 1 ≤ n → n ≤ d → IsCofilling ν (faceSet K) n L) →
      (∀ n, 1 ≤ n → n ≤ d → IsCosystolic ν (faceSet K) n η) →
      ∀ ε ≤ ε₀, IsLocallySparse ν (faceSet K) d ε →
      ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space →
        ∃ p : Fin d → ℝ,
          μ ≤ ν ((SetChain.facesFin (faceSet K) (d + 1)).filter fun σ => p ∈ f '' face σ) := by
  set B : ℝ := max 1 (3 ^ d * L) ^ d with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  have hB0 : 0 < B := one_pos.trans_le hB1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set m := min η 1 with hm
  have hm0 : 0 < m := lt_min hη one_pos
  refine ⟨m / (4 * B * d * d), by positivity, m / (4 * B), by positivity,
    fun N K ν hν hcof hsys ε hε hsparse f hf => ?_⟩
  have hsparse' : IsLocallySparse ν (faceSet K) d (m / (4 * B * d * d)) :=
    fun τ hτ hτne n h1 h2 => (hsparse τ hτ hτne n h1 h2).trans hε
  obtain ⟨p, hp⟩ := exists_point_norm_gt (μ := m / (4 * B)) hd K hL.le (by positivity)
    (by positivity) hν hcof hsys hsparse' (by
      have : B * (m / (4 * B) + d * (d * (m / (4 * B * d * d)))) = m / 2 := by field_simp; ring
      rw [← hB, ← hm, this]
      linarith) hf
  exact ⟨p, hp.le⟩

end TopComb.Expansion
