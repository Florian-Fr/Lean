module

public import ColorfulKomiya.BalancedCoalitions
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The core of a balanced game without side payments

H. E. Scarf, *The core of an N person game*, Econometrica 35 (1967), proved that a balanced game
without side payments has a nonempty core. L. S. Shapley, *On balanced games without side payments*,
in: Mathematical Programming, Academic Press (1973), 261–290, derives this from his covering theorem
for the simplex, the KKMS theorem (`ColorfulKomiya.closed_kkms`). This is done here.

A game without side payments has for every nonempty coalition `S` of the players a set `V S` of
payoff vectors that `S` can achieve. Payoffs of players outside of `S` do not matter, and with `u`
the set `V S` contains every vector that is at most `u` on `S`. The core consists of the vectors of
`V N`, for `N` the set of all players, that no coalition can improve for all its members.

For the proof let `x` be a point of the simplex and move on the line `t ↦ b - c x + t (1, …, 1)`,
with a large constant `c`, to the last point `p x` that lies in one of the sets `V S`. The sets
`{x | p x ∈ V S}` satisfy the KKMS covering condition. So there is `x` such that the coalitions `S`
with `p x ∈ V S` contain a balanced family, and then `p x` is in the core.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace ColorfulKomiya

variable {ι : Type*}

/-- A **game without side payments** with players `ι`, where `V S` is the set of payoff vectors that
the coalition `S` can achieve and `b i` is the largest payoff that the player `i` can achieve alone.
Vectors are indexed by all players, and membership in `V S` only depends on the players of `S`. -/
structure IsGame (V : Finset ι → Set (ι → ℝ)) (b : ι → ℝ) : Prop where
  /-- The set of a coalition is closed. -/
  isClosed : ∀ S, S.Nonempty → IsClosed (V S)
  /-- A coalition can achieve every vector that gives its members at most as much. -/
  mem_of_le : ∀ S u v, u ∈ V S → (∀ i ∈ S, v i ≤ u i) → v ∈ V S
  /-- The player `i` alone can achieve the payoffs up to `b i`. -/
  mem_singleton_iff : ∀ i u, u ∈ V {i} ↔ u i ≤ b i
  /-- The payoffs of a coalition that give every member at least what the member can achieve alone
  are bounded. -/
  bounded : ∀ S, ∃ M : ℝ, ∀ u ∈ V S, (∀ i ∈ S, b i ≤ u i) → ∀ i ∈ S, u i ≤ M

/-- A game without side payments is **balanced** if all players together can achieve every vector
that each coalition of a balanced family can achieve. A family is balanced if it has positive
weights whose sum over the coalitions containing any given player is one. -/
def IsBalancedGame [Fintype ι] [DecidableEq ι] (V : Finset ι → Set (ι → ℝ)) : Prop :=
  ∀ w : Finset ι → ℝ, (∀ S, 0 ≤ w S) → (∀ S, 0 < w S → S.Nonempty) →
    (∀ i, ∑ S : Finset ι with i ∈ S, w S = 1) →
      ∀ u, (∀ S, 0 < w S → u ∈ V S) → u ∈ V Finset.univ

/-- The **core** of a game without side payments: the vectors that all players together can achieve
and that no nonempty coalition can improve for all its members. -/
def core [Fintype ι] (V : Finset ι → Set (ι → ℝ)) : Set (ι → ℝ) :=
  {u | u ∈ V Finset.univ ∧ ∀ S : Finset ι, S.Nonempty → ∀ v ∈ V S, ∃ i ∈ S, v i ≤ u i}

/-- **A balanced game without side payments has a nonempty core** (H. E. Scarf, *The core of an N
person game* (1967); derived from the KKMS theorem by L. S. Shapley, *On balanced games without side
payments* (1973)). -/
theorem core_nonempty_of_isBalancedGame [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Finset ι → Set (ι → ℝ)} {b : ι → ℝ} (hV : IsGame V b) (hbal : IsBalancedGame V) :
    (core V).Nonempty := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : ι ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  -- a common strict bound for the payoffs above `b`
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧
      ∀ S, ∀ u ∈ V S, (∀ i ∈ S, b i ≤ u i) → ∀ i ∈ S, u i < b i + M := by
    choose m hm using hV.bounded
    let q := ∑ S, |m S| + ∑ i, |b i| + 1
    have hq : 0 < q := add_pos_of_nonneg_of_pos (add_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      one_pos
    refine ⟨q, hq, fun S u hu hb i hi => ?_⟩
    have h1 := hm S u hu hb i hi
    have h2 := Finset.single_le_sum (f := fun S => |m S|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ S)
    have h3 := Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h4 := le_abs_self (m S)
    have h5 := neg_abs_le (b i)
    simp only [q] at *
    linarith
  let c : ℝ := (k + 1) * M
  have hc : 0 < c := by positivity
  let p (x : SE k) (t : ℝ) : ι → ℝ := fun i => b i - c * x (e i) + t
  let D (x : SE k) : Set ℝ := {t | ∃ S : Finset ι, S.Nonempty ∧ p x t ∈ V S}
  let τ (x : SE k) : ℝ := sSup (D x)
  have hple (x : SE k) (i : ι) : c * x (e i) ∈ D x :=
    ⟨{i}, Finset.singleton_nonempty i, (hV.mem_singleton_iff i _).2 (by simp [p])⟩
  have hcoord {x : SE k} (hx : x ∈ simplexP k) (j) : 0 ≤ x j ∧ x j ≤ 1 := by
    refine ⟨hx.1 j, ?_⟩
    have h := Finset.single_le_sum (f := fun j => x j) (fun j _ => hx.1 j) (Finset.mem_univ j)
    exact h.trans_eq hx.2
  have hbdd {x : SE k} (hx : x ∈ simplexP k) : BddAbove (D x) := by
    refine ⟨c + M, ?_⟩
    rintro t ⟨S, ⟨i, hi⟩, hS⟩
    by_contra! ht
    have hle (j) : c * x (e j) ≤ c := by nlinarith [(hcoord hx (e j)).2]
    have h := hM S _ hS (fun j _ => by simp only [p]; linarith [hle j]) i hi
    simp only [p] at h
    linarith [hle i]
  have hclosed (x : SE k) : IsClosed (D x) := by
    have : D x = ⋃ S ∈ {S : Finset ι | S.Nonempty}, p x ⁻¹' V S := by
      ext t
      simp [D]
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun S hS =>
      (hV.isClosed S hS).preimage (continuous_pi fun i => by fun_prop)
  have hmem {x : SE k} (hx : x ∈ simplexP k) : τ x ∈ D x :=
    (hclosed x).csSup_mem ⟨_, hple x (Classical.arbitrary ι)⟩ (hbdd hx)
  have hcont : ContinuousOn τ (simplexP k) := by
    refine (LipschitzOnWith.of_le_add_mul (K := ⟨c, hc.le⟩) fun x hx y hy => ?_).continuousOn
    obtain ⟨S, hS, hxS⟩ := hmem hx
    have : τ x - c * dist x y ∈ D y := by
      refine ⟨S, hS, hV.mem_of_le S _ _ hxS fun i _ => ?_⟩
      have h1 : x (e i) - y (e i) ≤ dist x y := by
        rw [EuclideanSpace.dist_eq]
        refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
        have h2 := Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (e i))
        simpa [Real.dist_eq, sq_abs] using h2
      simp only [p]
      nlinarith
    have h := le_csSup (hbdd hy) this
    change τ x ≤ τ y + c * dist x y
    change _ ≤ τ y at h
    linarith
  -- the last point on the line is not below any achievable vector
  have hlast {x : SE k} (hx : x ∈ simplexP k) (S : Finset ι) (hS : S.Nonempty) (v) (hv : v ∈ V S) :
      ∃ i ∈ S, v i ≤ p x (τ x) i := by
    by_contra! h
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => v i - p x (τ x) i) hS
    have h1 : τ x + (v i - p x (τ x) i) ∈ D x := by
      refine ⟨S, hS, hV.mem_of_le S _ _ hv fun j hj => ?_⟩
      have := hmin j hj
      simp only [p] at this ⊢
      linarith
    have h2 : _ ≤ τ x := le_csSup (hbdd hx) h1
    linarith [h i hi]
  let A (T : Finset (Fin (k + 1))) : Set (SE k) :=
    simplexP k ∩ (fun x => p x (τ x)) ⁻¹' V (T.map e.symm.toEmbedding)
  have hA (T : Finset (Fin (k + 1))) (hT : T.Nonempty) : IsClosed (A T) := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_
      isPolytope_simplexP.isCompact.isClosed (hV.isClosed _ (hT.map))
    refine continuousOn_pi.2 fun i => ContinuousOn.add ?_ hcont
    exact Continuous.continuousOn (by fun_prop)
  have hcov : IsKKMSCover A := by
    rintro T - x ⟨hx, hxT⟩
    obtain ⟨S, hS, hxS⟩ := hmem hx
    have hSe : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      ext i
      simp
    refine ⟨S.map e.toEmbedding, hS.map, ?_, hx, by rwa [Set.mem_preimage, hSe]⟩
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    by_contra hiT
    have h0 : x (e i) = 0 := hxT _ hiT
    -- the last point is at least `b`
    have hb (l : ι) : b l ≤ p x (τ x) l := by
      obtain ⟨l', hl', h⟩ := hlast hx {l} (Finset.singleton_nonempty l) b
        ((hV.mem_singleton_iff l b).2 le_rfl)
      rwa [Finset.mem_singleton.1 hl'] at h
    have h1 := hM S _ hxS (fun l _ => hb l) i hi
    -- some coordinate of `x` is at least `1 / (k + 1)`
    obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
      (f := fun _ : Fin (k + 1) => (1 : ℝ) / (k + 1)) (g := fun j => x j) Finset.univ_nonempty
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        refine le_of_eq (Eq.trans ?_ hx.2.symm)
        push_cast
        field_simp)
    have h2 : _ ≤ τ x := le_csSup (hbdd hx) (hple x (e.symm j))
    rw [e.apply_symm_apply] at h2
    have h3 : M ≤ c * x j := by
      have : c * (1 / (k + 1)) = M := by simp only [c]; field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left hj hc.le
    simp only [p, h0, mul_zero, sub_zero] at h1
    linarith
  obtain ⟨x, w, hx, hw0, hw, hw1, -⟩ := closed_kkms A hA hcov
  refine ⟨p x (τ x), ?_, fun S hS v hv => hlast hx S hS v hv⟩
  have hinv (S : Finset ι) : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
    ext i
    simp
  refine hbal (fun S => w (S.map e.toEmbedding)) (fun _ => hw0 _)
    (fun S hS => Finset.map_nonempty.1 (hw _ hS).1) (fun i => ?_) _ fun S hS => ?_
  · rw [← hw1 (e i)]
    refine Finset.sum_equiv e.finsetCongr (fun S => ?_) fun S _ => rfl
    simp
  · have := (hw _ hS).2.2
    rwa [Set.mem_preimage, hinv] at this

end ColorfulKomiya
