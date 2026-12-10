module

public import AdmissiblePrescribable.PLApprox.Map

@[expose] public section

/-!
# Kuhn vertices of an arbitrary vector

`PLApprox/Interp.lean` develops the Freudenthal–Kuhn triangulation for the cumulative coordinates
of one simplex. Here the same facts are stated for an arbitrary vector `w ∈ ℝⁿ`, so that they apply
to the product coordinates of `[0,1] × Δ_N^r` (`Obstruction/Lattice.lean`).

Write `w = ⌊w⌋ + fr w` and let `perm w` sort `fr w` decreasingly. The Kuhn vertices of `w` are
`vtx w j = ⌊w⌋ + pre (perm w) j` (`j ≤ n`) with weights `wt w j` (`Kuhn.μ`):
* `hat_sub_eq`: `hat (w - c) = wt w j` if `c = vtx w j`, and `0` otherwise;
* `sum_hat_smul`: `∑_{c ∈ S} hat (w - c) • F c = ∑ⱼ wt w j • F (vtx w j)` for every finset `S`
  containing the vertices of positive weight; `sum_wt`, `sum_wt_smul_vtx`;
* `vtx_eq_rnd`: a vertex of positive weight rounds every coordinate by one rule `rnd c`, which is
  monotone and fixes integers. Hence vertices of positive weight preserve the order relations of
  `w`'s coordinates and their comparisons with integers (`vtx_mono`, `le_vtx`, `vtx_le`);
* `hat_comp`: `hat` is invariant under permutations of the coordinates;
* `exists_affine_sum_hat`: `∑_{c ∈ S} hat (w - c) • F c` is affine on each Kuhn simplex
  `KSet a π`; `affineIndependent_pre`: the vertices of a Kuhn simplex are affinely independent.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace Kuhn

variable {n : ℕ}

/-! ### The Kuhn data of a vector -/

/-- `⌊w⌋`. -/
def fl (w : Fin n → ℝ) : Fin n → ℤ := fun i => ⌊w i⌋

/-- The fractional part `w - ⌊w⌋`. -/
def fr (w : Fin n → ℝ) : Fin n → ℝ := fun i => Int.fract (w i)

/-- A permutation sorting the fractional parts decreasingly. -/
def perm (w : Fin n → ℝ) : Equiv.Perm (Fin n) := Tuple.sortDesc (fr w)

/-- The `j`-th Kuhn vertex `⌊w⌋ + pre π j`. -/
def vtx (w : Fin n → ℝ) (j : ℕ) : Fin n → ℤ := fl w + pre (perm w) j

/-- The weight of the `j`-th Kuhn vertex. -/
def wt (w : Fin n → ℝ) (j : ℕ) : ℝ := μ (perm w) (fr w) j

theorem fr_ordered (w : Fin n → ℝ) : Ordered (perm w) (fr w) :=
  ⟨fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Tuple.antitone_sortDesc _⟩

theorem sub_fl (w : Fin n → ℝ) : (w - fun i => (fl w i : ℝ)) = fr w := by
  funext i
  simp only [Pi.sub_apply, fl, fr, Int.fract]

theorem wt_nonneg (w : Fin n → ℝ) (j : ℕ) : 0 ≤ wt w j := μ_nonneg (fr_ordered w) j

theorem sum_wt (w : Fin n → ℝ) : ∑ j ∈ range (n + 1), wt w j = 1 := sum_μ

/-! ### The hat function on a Kuhn simplex -/

/-- **The hat function on a Kuhn simplex**: if `w - a` is ordered by `π`, then `hat (w - c)` is the
weight of the vertex `c` if `c = a + pre π j`, and `0` otherwise. -/
theorem hat_sub_eq_of_ordered {w : Fin n → ℝ} {a : Fin n → ℤ} {π : Equiv.Perm (Fin n)}
    (h : Ordered π (w - fun i => (a i : ℝ))) (c : Fin n → ℤ) :
    hat (w - fun i => (c i : ℝ)) = ∑ j ∈ range (n + 1),
      if c = a + pre π j then μ π (w - fun i => (a i : ℝ)) j else 0 := by
  have hsub : (w - fun i => (c i : ℝ)) =
      (w - fun i => (a i : ℝ)) - fun i => ((c - a) i : ℝ) := by
    funext i; simp only [Pi.sub_apply, Int.cast_sub]; ring
  by_cases hex : ∃ j ∈ range (n + 1), c = a + pre π j
  · obtain ⟨j, hj, rfl⟩ := hex
    have hjn : j ≤ n := by simp at hj; omega
    rw [sum_eq_single_of_mem j hj (fun j' hj' hne => ?_), ite_eq_left rfl, hsub,
      show a + pre π j - a = pre π j by abel, hat_sub_pre h hjn]
    rw [ite_eq_right]
    intro he
    exact hne (pre_injective (by simp at hj'; omega) hjn (add_left_cancel he).symm)
  · rw [sum_eq_zero fun j hj => ite_eq_right fun he => hex ⟨j, hj, he⟩, hsub]
    refine hat_sub_eq_zero h _ fun j hj he => hex ⟨j, by simp; omega, ?_⟩
    rw [← he]; abel

theorem hat_sub_eq (w : Fin n → ℝ) (c : Fin n → ℤ) :
    hat (w - fun i => (c i : ℝ)) = ∑ j ∈ range (n + 1), if c = vtx w j then wt w j else 0 := by
  rw [hat_sub_eq_of_ordered (a := fl w) (π := perm w) (by rw [sub_fl]; exact fr_ordered w) c,
    sub_fl]
  rfl

theorem exists_vtx_of_hat_pos {w : Fin n → ℝ} {c : Fin n → ℤ}
    (h : 0 < hat (w - fun i => (c i : ℝ))) : ∃ j ≤ n, c = vtx w j ∧ 0 < wt w j := by
  rw [hat_sub_eq] at h
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  by_cases hc : c = vtx w j
  · rw [ite_eq_left hc] at hne
    exact ⟨j, by simp at hj; omega, hc, (wt_nonneg w j).lt_of_ne' hne⟩
  · rw [ite_eq_right hc] at hne
    exact absurd rfl hne

theorem hat_sub_vtx (w : Fin n → ℝ) {j : ℕ} (hj : j ≤ n) :
    hat (w - fun i => (vtx w j i : ℝ)) = wt w j := by
  rw [hat_sub_eq, sum_eq_single_of_mem j (by simp; omega) fun j' hj' hne => ?_, ite_eq_left rfl]
  rw [ite_eq_right]
  intro he
  exact hne (pre_injective hj (by simp at hj'; omega) (add_left_cancel he)).symm

/-- **Partition of unity**: sums against the hat functions are sums over the Kuhn vertices. -/
theorem sum_hat_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (w : Fin n → ℝ)
    (S : Finset (Fin n → ℤ)) (hS : ∀ j, 0 < wt w j → vtx w j ∈ S) (F : (Fin n → ℤ) → M) :
    ∑ c ∈ S, hat (w - fun i => (c i : ℝ)) • F c = ∑ j ∈ range (n + 1), wt w j • F (vtx w j) := by
  simp only [hat_sub_eq, sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq' S (vtx w j) fun c => wt w j • F c]
  split_ifs with hmem
  · rfl
  · have : wt w j = 0 := by
      by_contra hne
      exact hmem (hS j ((wt_nonneg w j).lt_of_ne' hne))
    rw [this, zero_smul]

theorem sum_wt_smul_vtx (w : Fin n → ℝ) :
    ∑ j ∈ range (n + 1), wt w j • (fun i => (vtx w j i : ℝ)) = w := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vtx, Pi.add_apply, Int.cast_add,
    mul_add, sum_add_distrib, ← sum_mul, sum_wt, one_mul]
  have := sum_μ_pre (π := perm w) (t := fr w) i
  simp only [wt] at this ⊢
  rw [this]
  simp [fl, fr, Int.floor_add_fract]

/-! ### Rounding -/

theorem vtx_eq_rnd {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) (i : Fin n) :
    (vtx w j i : ℝ) = PLApprox.rnd (tt (perm w) (fr w) (j + 1)) (w i) := by
  simp only [vtx, Pi.add_apply, Int.cast_add]
  rw [PLApprox.Kuhn.pre_eq_ite (fr_ordered w) hj i]
  rfl

theorem rnd_mono {c : ℝ} (hc0 : 0 ≤ c) : Monotone (PLApprox.rnd c) := by
  intro s s' hss'
  have hfl : ⌊s⌋ ≤ ⌊s'⌋ := Int.floor_mono hss'
  have h1 := Int.floor_add_fract s
  have h2 := Int.floor_add_fract s'
  have hf0 := Int.fract_nonneg s
  have hf1 := Int.fract_lt_one s
  have hf0' := Int.fract_nonneg s'
  simp only [PLApprox.rnd]
  rcases hfl.lt_or_eq with hlt | heq
  · have : (⌊s⌋ : ℝ) + 1 ≤ ⌊s'⌋ := by exact_mod_cast hlt
    split_ifs <;> linarith
  · have hfr : Int.fract s ≤ Int.fract s' := by
      have : (⌊s⌋ : ℝ) = ⌊s'⌋ := by exact_mod_cast heq
      linarith
    rw [heq]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact absurd (ha.trans_le hfr) hb
    · linarith
    · exact le_rfl

theorem rnd_intCast {c : ℝ} (hc0 : 0 ≤ c) (k : ℤ) : PLApprox.rnd c k = k := by
  simp [PLApprox.rnd, not_lt.2 hc0]

theorem tt_succ_bounds {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) :
    0 ≤ tt (perm w) (fr w) (j + 1) ∧ tt (perm w) (fr w) (j + 1) < 1 := by
  have h0 := tt_nonneg (fr_ordered w) (j + 1)
  have h1 := tt_le_one (fr_ordered w) j
  have : 0 < tt (perm w) (fr w) j - tt (perm w) (fr w) (j + 1) := hj
  exact ⟨h0, by linarith⟩

/-- Vertices of positive weight preserve the order of coordinates. -/
theorem vtx_mono {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) {a b : Fin n} (h : w a ≤ w b) :
    vtx w j a ≤ vtx w j b := by
  have := rnd_mono (tt_succ_bounds hj).1 h
  rw [← vtx_eq_rnd hj, ← vtx_eq_rnd hj] at this
  exact_mod_cast this

theorem le_vtx {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) {a : Fin n} {k : ℤ} (h : (k : ℝ) ≤ w a) :
    k ≤ vtx w j a := by
  have := rnd_mono (tt_succ_bounds hj).1 h
  rw [← vtx_eq_rnd hj, rnd_intCast (tt_succ_bounds hj).1] at this
  exact_mod_cast this

theorem vtx_le {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) {a : Fin n} {k : ℤ} (h : w a ≤ k) :
    vtx w j a ≤ k := by
  have := rnd_mono (tt_succ_bounds hj).1 h
  rw [← vtx_eq_rnd hj, rnd_intCast (tt_succ_bounds hj).1] at this
  exact_mod_cast this

theorem vtx_eq_of_eq {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) {a b : Fin n} (h : w a = w b) :
    vtx w j a = vtx w j b :=
  le_antisymm (vtx_mono hj h.le) (vtx_mono hj h.ge)

theorem vtx_eq_int {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) {a : Fin n} {k : ℤ}
    (h : w a = k) : vtx w j a = k :=
  le_antisymm (vtx_le hj h.le) (le_vtx hj h.ge)

/-- Every coordinate of a vertex of positive weight is within `1` of `w`. -/
theorem abs_sub_vtx_lt {w : Fin n → ℝ} {j : ℕ} (hj : 0 < wt w j) (i : Fin n) :
    |w i - vtx w j i| < 1 := by
  have hpos : 0 < hat (w - fun i => (vtx w j i : ℝ)) := by
    rw [hat_sub_vtx w (le_of_not_gt fun hjn => ?_)]
    · exact hj
    · have : wt w j = 0 := by
        simp only [wt, μ, tt_of_lt (π := perm w) (t := fr w) hjn,
          tt_of_lt (π := perm w) (t := fr w) (show n < j + 1 by omega), sub_self]
      linarith
  simpa using abs_lt_one_of_hat_pos hpos i

/-! ### Permutation invariance -/

theorem ext0_comp (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (o : Option (Fin n)) :
    ext0 (w ∘ σ) o = ext0 w (o.map σ) := by
  cases o <;> rfl

theorem spread_comp (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : spread (w ∘ σ) = spread w := by
  refine le_antisymm (spread_le fun o o' => ?_) (spread_le fun o o' => ?_)
  · rw [ext0_comp, ext0_comp]
    exact le_spread _ _ _
  · have e : ∀ o : Option (Fin n), ext0 w o = ext0 (w ∘ σ) (o.map σ.symm) := by
      intro o
      rw [ext0_comp, Option.map_map]
      cases o <;> simp
    rw [e o, e o']
    exact le_spread _ _ _

/-- **`hat` is invariant under permutations of the coordinates.** -/
theorem hat_comp (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : hat (w ∘ σ) = hat w := by
  simp only [hat, spread_comp]

/-! ### Kuhn simplices -/

/-- The closed Kuhn simplex with base `a` and order `π`. -/
def KSet (a : Fin n → ℤ) (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {w | Ordered π (w - fun i => (a i : ℝ))}

theorem mem_KSet_self (w : Fin n → ℝ) : w ∈ KSet (fl w) (perm w) := by
  show Ordered _ _
  rw [sub_fl]
  exact fr_ordered w

theorem convex_KSet (a : Fin n → ℤ) (π : Equiv.Perm (Fin n)) : Convex ℝ (KSet a π) := by
  intro y hy z hz s t hs ht hst
  obtain ⟨hy1, hy2⟩ := (hy : Ordered π (y - fun i => (a i : ℝ)))
  obtain ⟨hz1, hz2⟩ := (hz : Ordered π (z - fun i => (a i : ℝ)))
  have e : s • y + t • z - (fun i => (a i : ℝ)) =
      s • (y - fun i => (a i : ℝ)) + t • (z - fun i => (a i : ℝ)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (a i : ℝ) * hst
  show Ordered π _
  rw [e]
  refine ⟨fun i => ⟨?_, ?_⟩, fun l l' hll' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hy1 i).1, (hz1 i).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hy1 i).2, (hz1 i).2]
  · have h1 := hy2 hll'
    have h2 := hz2 hll'
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    nlinarith

theorem vtx_mem_KSet (w : Fin n → ℝ) (j : ℕ) :
    (fun i => (vtx w j i : ℝ)) ∈ KSet (fl w) (perm w) := by
  show Ordered _ _
  convert PLApprox.ordered_pre (perm w) j using 1
  funext i
  simp [vtx]

/-- **Sums against the hat functions are affine on Kuhn simplices.** -/
theorem exists_affine_sum_hat {M : Type*} [AddCommGroup M] [Module ℝ M]
    (S : Finset (Fin n → ℤ)) (F : (Fin n → ℤ) → M) (a : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    ∃ g : (Fin n → ℝ) →ᵃ[ℝ] M, ∀ w ∈ KSet a π,
      ∑ c ∈ S, hat (w - fun i => (c i : ℝ)) • F c = g w := by
  classical
  have hF : PLApprox.IsAff fun w : Fin n → ℝ => ∑ j ∈ range (n + 1), if a + pre π j ∈ S then
      μ π (w - fun i => (a i : ℝ)) j • F (a + pre π j) else 0 := by
    refine PLApprox.IsAff.sum _ fun j _ => ?_
    by_cases hc : a + pre π j ∈ S
    · simp only [hc, ↓reduceIte]
      exact ((PLApprox.isAff_μ π j).comp ((PLApprox.IsAff.linear LinearMap.id).sub
        (PLApprox.IsAff.const _))).smul_const _
    · simp only [hc, ↓reduceIte]
      exact PLApprox.IsAff.const 0
  obtain ⟨g, hg⟩ := hF
  refine ⟨g, fun w hw => ?_⟩
  have hw' : Ordered π (w - fun i => (a i : ℝ)) := hw
  rw [← hg]
  simp only [hat_sub_eq_of_ordered hw', sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_ite_eq' S (a + pre π j) _

/-- **The vertices of a Kuhn simplex are affinely independent.** -/
theorem affineIndependent_pre (a : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    AffineIndependent ℝ fun j : Fin (n + 1) => (fun i => ((a + pre π j) i : ℝ)) := by
  rw [affineIndependent_iff]
  intro s w hw0 hw1
  have hc : ∀ i, ∑ j ∈ s, w j * (pre π j i : ℝ) = 0 := by
    intro i
    have e1 : ∑ j ∈ s, w j * ((a i : ℝ) + (pre π j i : ℝ)) = 0 := by
      have := congrFun hw1 i
      simpa [Finset.sum_apply] using this
    simpa only [mul_add, sum_add_distrib, ← sum_mul, hw0, zero_mul, zero_add] using e1
  have htail : ∀ k ≤ n, ∑ j ∈ s.filter (fun j : Fin (n + 1) => k ≤ (j : ℕ)), w j = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hw0
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [sum_filter]
      refine (sum_congr rfl fun j _ => ?_).trans (hc (π ⟨l, by omega⟩))
      simp only [pre, Equiv.symm_apply_apply, Fin.val_mk]
      split_ifs <;> first | omega | simp
  intro e he
  have h1 : ∑ j ∈ s.filter (fun j : Fin (n + 1) => (e : ℕ) ≤ j), w j =
      w e + ∑ j ∈ s.filter (fun j : Fin (n + 1) => (e : ℕ) + 1 ≤ j), w j := by
    rw [← add_sum_erase (s.filter fun j : Fin (n + 1) => (e : ℕ) ≤ j) w
      (mem_filter.2 ⟨he, le_rfl⟩)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_erase, mem_filter, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, by omega⟩
    · rintro ⟨h2, h3⟩
      exact ⟨by omega, h2, by omega⟩
  have h2 : ∑ j ∈ s.filter (fun j : Fin (n + 1) => (e : ℕ) + 1 ≤ j), w j = 0 := by
    rcases Nat.lt_or_ge (e : ℕ) n with h | h
    · exact htail _ h
    · refine sum_eq_zero fun j hj => absurd (mem_filter.1 hj).2 ?_
      have := j.2
      omega
  have := htail e (by have := e.2; omega)
  linarith

theorem affineIndependent_vtx (w : Fin n → ℝ) :
    AffineIndependent ℝ fun j : Fin (n + 1) => (fun i => (vtx w j i : ℝ)) :=
  affineIndependent_pre (fl w) (perm w)

end Kuhn

end AdmissiblePrescribable
